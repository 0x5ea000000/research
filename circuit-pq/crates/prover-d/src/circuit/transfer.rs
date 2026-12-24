//! ZKTransfer (spec §6, `zkTransfer(4, 8, 40)`) as bit R1CS with BLAKE3,
//! mirroring [`crate::circuit::native::check_transfer`], in the block layout of
//! [`crate::circuit::blocks`] (the compressions are copies of PoL's two blocks).
//!
//! Scopes: `C1`–`C5` (spec §6.5, in its order), `eq-outputs` (each output
//! bit bound to its public bit, masked by its flag in one row:
//! `a_i·nf_i = N_i`, `b_j·cm'_j = C_j`, and the excess), plus the PoL
//! scopes of the hashes (`blake3`, `blake3-in`, `blake3-out`, `merkle-mux`,
//! `witness`). A row of `eq-outputs` for the nullifiers precedes C2, which
//! reads the public `N_i`; the seed hashes the public `N_i` too.

use std::sync::Arc;

use crate::circuit::blocks::{Blocked, Layout};
use crate::circuit::gadgets::{hash, path_root};
use crate::circuit::instance::Instance;
use crate::circuit::native::{
    DEPTH, MAX_INPUTS, MAX_OUTPUTS, MerklePath, TransferInput, TransferOutput, TransferOutputs,
    TransferPublic, TransferViolation, TransferWitness, ZERO,
};
use crate::circuit::r1cs::{Bits, R1cs, bytes_bits, constant, one, xor, zero};
use crate::config::{DConfig, DParams, Refusal};
use crate::prove::{ProveError, Proven};
use crate::verify::VerifyError;

/// The statement identifier the transcript binds.
pub const STATEMENT: &str = "logos prover-d transfer: zkTransfer(4, 8, 40), spec section 6";

/// ZKTransfer's witness bits in the block layout, which the named sets
/// `transfer/…` were tuned at ([`crate::config::named_sets`]).
pub const WITNESS_BITS: usize = 2_327_979;

/// ZKTransfer's `msg`, bound by the transcript only.
pub const MSG_LEN: usize = 32;

/// Bits of `excess_value` in the public values: a `u128`, little-endian.
const EXCESS_BITS: usize = 128;

/// The prepared statement.
pub struct Transfer {
    /// The configuration.
    pub config: DConfig,
    /// The matrices, which also compute the witness.
    blocked: Arc<Blocked>,
}

impl Transfer {
    /// ZKTransfer at a named parameter set, with the matrices in block form.
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn new(params: DParams) -> Result<Transfer, Refusal> {
        Self::from_blocked(Self::blocked(), params)
    }

    /// The same from matrices already built ([`Self::blocked`]), which take
    /// most of the setup's time.
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn from_blocked(
        blocked: impl Into<Arc<Blocked>>,
        params: DParams,
    ) -> Result<Transfer, Refusal> {
        let blocked = blocked.into();
        let config = DConfig::new_blocked(STATEMENT, blocked.clone(), params, MSG_LEN)?;
        Ok(Transfer { config, blocked })
    }

    /// The matrices in block form; no gadget branches on a value, so an
    /// all-zero assignment builds them.
    pub fn blocked() -> Blocked {
        let (p, out, w) = zero_statement();
        Blocked::from_r1cs(&circuit(&p, &out, &w, true)).0
    }

    /// The instance: the expansion of [`Self::blocked`].
    pub fn instance() -> Instance {
        Self::blocked().expand()
    }

    /// The public values (allocation order: §6.1 without `msg`, then the
    /// outputs of §6.3).
    pub fn publics(p: &TransferPublic, out: &TransferOutputs) -> Vec<bool> {
        let mut v: Vec<bool> = p
            .inputs_active
            .iter()
            .chain(&p.outputs_active)
            .copied()
            .collect();
        v.extend(bytes_bits(&p.tx_cm_root));
        v.extend(
            out.nullifiers
                .iter()
                .chain(&out.commitments)
                .flat_map(|d| bytes_bits(d)),
        );
        v.extend(bytes_bits(&out.excess_value.to_le_bytes()));
        v
    }

    /// The witness bits in the instance's order, by building the circuit: the
    /// reference of [`Self::assign`].
    pub fn witness(p: &TransferPublic, out: &TransferOutputs, w: &TransferWitness) -> Vec<bool> {
        let cs = circuit(p, out, w, false);
        Layout::of(&cs).witness(&cs)
    }

    /// The free witness inputs, in [`build`]'s order.
    fn inputs(w: &TransferWitness) -> Vec<bool> {
        let mut v = Vec::new();
        for i in &w.inputs {
            v.extend(bytes_bits(&i.spending_sk));
            v.extend(bytes_bits(&i.stake_pk));
            v.extend(bytes_bits(&i.nonce));
            v.extend(bytes_bits(&i.value.to_le_bytes()));
            v.extend(&i.path.selectors);
        }
        for o in &w.outputs {
            v.extend(bytes_bits(&o.pk));
            v.extend(bytes_bits(&o.stake_pk));
            v.extend(bytes_bits(&o.value.to_le_bytes()));
        }
        v.extend(bytes_bits(&w.nonce_randomness));
        let siblings = w.inputs.iter().flat_map(|i| &i.path.nodes);
        v.extend(siblings.flat_map(|n| bytes_bits(n)));
        v
    }

    /// The witness bits in the instance's order.
    ///
    /// # Panics
    ///
    /// If `w` does not have the statement's inputs, outputs and depth.
    pub fn assign(
        &self,
        p: &TransferPublic,
        out: &TransferOutputs,
        w: &TransferWitness,
    ) -> Vec<bool> {
        self.blocked
            .witness(&Self::publics(p, out), &Self::inputs(w))
    }

    /// A proof of the statement, with operating-system entropy.
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    pub fn prove(
        &self,
        p: &TransferPublic,
        out: &TransferOutputs,
        w: &TransferWitness,
    ) -> Result<Vec<u8>, ProveError> {
        self.config
            .prove(&Self::publics(p, out), &self.assign(p, out, w), &p.msg)
    }

    /// [`Self::prove`] with the entropy of each attempt from `entropy`
    /// ([`DConfig::prove_with_entropy`]).
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    pub fn prove_with_entropy(
        &self,
        p: &TransferPublic,
        out: &TransferOutputs,
        w: &TransferWitness,
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        self.config.prove_with_entropy(
            &Self::publics(p, out),
            &self.assign(p, out, w),
            &p.msg,
            entropy,
        )
    }

    /// A proof of whatever the witness computes, unchecked
    /// ([`DConfig::prove_unchecked`], feature `test-config`).
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn prove_unchecked(
        &self,
        p: &TransferPublic,
        out: &TransferOutputs,
        w: &TransferWitness,
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        self.config.prove_unchecked(
            &Self::publics(p, out),
            &self.assign(p, out, w),
            &p.msg,
            entropy,
        )
    }

    /// Checks a proof of the statement.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`].
    pub fn verify(
        &self,
        p: &TransferPublic,
        out: &TransferOutputs,
        proof: &[u8],
    ) -> Result<(), VerifyError> {
        self.config.verify(&Self::publics(p, out), &p.msg, proof)
    }
}

fn zero_statement() -> (TransferPublic, TransferOutputs, TransferWitness) {
    let path = || MerklePath {
        nodes: vec![ZERO; DEPTH],
        selectors: vec![false; DEPTH],
    };
    let p = TransferPublic {
        inputs_active: vec![false; MAX_INPUTS],
        outputs_active: vec![false; MAX_OUTPUTS],
        tx_cm_root: ZERO,
        msg: ZERO,
    };
    let out = TransferOutputs {
        nullifiers: vec![ZERO; MAX_INPUTS],
        commitments: vec![ZERO; MAX_OUTPUTS],
        excess_value: 0,
    };
    let w = TransferWitness {
        inputs: vec![
            TransferInput {
                spending_sk: ZERO,
                stake_pk: ZERO,
                nonce: ZERO,
                value: 0,
                path: path()
            };
            MAX_INPUTS
        ],
        outputs: vec![
            TransferOutput {
                pk: ZERO,
                stake_pk: ZERO,
                value: 0
            };
            MAX_OUTPUTS
        ],
        nonce_randomness: ZERO,
    };
    (p, out, w)
}

/// The constraint system with its assignment, rows not kept.
pub fn transfer_r1cs(p: &TransferPublic, out: &TransferOutputs, w: &TransferWitness) -> R1cs {
    circuit(p, out, w, false)
}

/// The same, with the rows kept (`store`) for [`R1cs::check`] and the
/// instance. Satisfied iff the statement holds with these outputs.
pub fn circuit(
    p: &TransferPublic,
    out: &TransferOutputs,
    w: &TransferWitness,
    store: bool,
) -> R1cs {
    assert!(
        p.inputs_active.len() == MAX_INPUTS
            && p.outputs_active.len() == MAX_OUTPUTS
            && out.nullifiers.len() == MAX_INPUTS
            && out.commitments.len() == MAX_OUTPUTS
            && w.inputs.len() == MAX_INPUTS
            && w.outputs.len() == MAX_OUTPUTS
            && w.inputs
                .iter()
                .all(|i| i.path.nodes.len() == DEPTH && i.path.selectors.len() == DEPTH),
        "transfer: shape (4, 8) with paths of DEPTH levels"
    );
    let mut cs = R1cs::new(store);
    build(&mut cs, p, out, w);
    cs
}

fn build(cs: &mut R1cs, p: &TransferPublic, out: &TransferOutputs, w: &TransferWitness) {
    // Public inputs (§6.1, `msg` in the transcript only), then the outputs (§6.3).
    let a = cs.input_bits(p.inputs_active.iter().copied());
    let b = cs.input_bits(p.outputs_active.iter().copied());
    let root = cs.input_bits(bytes_bits(&p.tx_cm_root));
    let n_pub: Vec<Bits> = out
        .nullifiers
        .iter()
        .map(|d| cs.input_bits(bytes_bits(d)))
        .collect();
    let c_pub: Vec<Bits> = out
        .commitments
        .iter()
        .map(|d| cs.input_bits(bytes_bits(d)))
        .collect();
    let excess_pub = cs.input_bits(bytes_bits(&out.excess_value.to_le_bytes()));

    // Witness (§6.2); path siblings are allocated in their node blocks.
    let (ins, outs, rand) = cs.scope("witness", |cs| {
        let d = |cs: &mut R1cs, x: &[u8]| cs.alloc_bits(bytes_bits(x));
        let ins: Vec<[Bits; 5]> = (w.inputs.iter())
            .map(|i| {
                [
                    d(cs, &i.spending_sk),
                    d(cs, &i.stake_pk),
                    d(cs, &i.nonce),
                    d(cs, &i.value.to_le_bytes()),
                    cs.alloc_bits(i.path.selectors.iter().copied()),
                ]
            })
            .collect();
        let outs: Vec<[Bits; 3]> = (w.outputs.iter())
            .map(|o| {
                [
                    d(cs, &o.pk),
                    d(cs, &o.stake_pk),
                    d(cs, &o.value.to_le_bytes()),
                ]
            })
            .collect();
        (ins, outs, d(cs, &w.nonce_randomness))
    });

    // Inputs (§6.4), every slot active or not.
    let mut roots = Vec::with_capacity(MAX_INPUTS);
    let mut nfs = Vec::with_capacity(MAX_INPUTS);
    for ([sk, stake_pk, nonce, value, sel], input) in ins.iter().zip(&w.inputs) {
        let nf_key = hash(cs, "NF_KDF_V1", &[sk]);
        let pk = hash(cs, "KDF", &[&nf_key]);
        let cm = hash(cs, "NOTE_CM_V1", &[value, nonce, &pk, stake_pk]);
        nfs.push(hash(cs, "NOTE_NF_V1", &[&cm, &nf_key]));
        roots.push(path_root(cs, &cm, &input.path.nodes, sel));
    }

    // C1: ¬a_i ⇒ value_i = 0, bit by bit.
    cs.scope("C1", |cs| {
        for (ai, [.., value, _]) in a.iter().zip(&ins) {
            value
                .iter()
                .for_each(|v| cs.enforce(xor(ai, &one()), v.clone(), zero()));
        }
    });
    // N_i = a_i·nf_i, one row per bit.
    cs.scope("eq-outputs", |cs| {
        for ((ai, nf), n) in a.iter().zip(&nfs).zip(&n_pub) {
            nf.iter()
                .zip(n)
                .for_each(|(x, y)| cs.enforce(ai.clone(), x.clone(), y.clone()));
        }
    });
    // C2: a_i ∧ a_j ⇒ N_i ≠ N_j: [a_i a_j]·[N_i = N_j] = 0.
    cs.scope("C2", |cs| {
        for i in 0..MAX_INPUTS {
            for j in i + 1..MAX_INPUTS {
                let diff: Bits = n_pub[i]
                    .iter()
                    .zip(&n_pub[j])
                    .map(|(x, y)| xor(x, y))
                    .collect();
                let ne = cs.nonzero(&diff);
                let both = cs.and(&a[i], &a[j]);
                cs.enforce(both, xor(&ne, &one()), zero());
            }
        }
    });
    // C3: a_i ⇒ root_i = tx_cm_root, bit by bit.
    cs.scope("C3", |cs| {
        for (ai, r) in a.iter().zip(&roots) {
            r.iter()
                .zip(&root)
                .for_each(|(x, y)| cs.enforce(ai.clone(), xor(x, y), zero()));
        }
    });

    // Outputs (§6.4): the seed of the public N_i, each nonce, each commitment.
    let n_refs: Vec<&Bits> = n_pub.iter().chain([&rand]).collect();
    let seed = hash(cs, "NONCE_SEED_V1", &n_refs);
    let cms: Vec<Bits> = (outs.iter().enumerate())
        .map(|(j, [pk, stake_pk, value])| {
            let jb: Bits = bytes_bits(&(j as u32).to_le_bytes())
                .into_iter()
                .chain([false; 224])
                .map(constant)
                .collect();
            let nonce = hash(cs, "MERKLE_NODE_V1", &[&seed, &jb]);
            hash(cs, "NOTE_CM_V1", &[value, &nonce, pk, stake_pk])
        })
        .collect();
    cs.scope("eq-outputs", |cs| {
        for ((bj, cm), c) in b.iter().zip(&cms).zip(&c_pub) {
            cm.iter()
                .zip(c)
                .for_each(|(x, y)| cs.enforce(bj.clone(), x.clone(), y.clone()));
        }
    });

    // C4: ¬b_j ⇒ value'_j = 0.
    cs.scope("C4", |cs| {
        for (bj, [.., value]) in b.iter().zip(&outs) {
            value
                .iter()
                .for_each(|v| cs.enforce(xor(bj, &one()), v.clone(), zero()));
        }
    });
    // C5: Σ value_i ≥ Σ value'_j over 128 bits (no wrap below 2^67); the
    // excess is the difference.
    let wide = |v: &Bits| -> Bits {
        v.iter()
            .cloned()
            .chain(std::iter::repeat_n(zero(), EXCESS_BITS - 64))
            .collect()
    };
    let excess = cs.scope("C5", |cs| {
        let sum = |cs: &mut R1cs, vs: &mut dyn Iterator<Item = &Bits>| -> Bits {
            let first = wide(vs.next().unwrap());
            vs.fold(first, |acc, v| cs.add(&acc, &wide(v)))
        };
        let in_sum = sum(cs, &mut ins.iter().map(|i| &i[3]));
        let out_sum = sum(cs, &mut outs.iter().map(|o| &o[2]));
        let (excess, borrow) = cs.sub(&in_sum, &out_sum);
        cs.assert_eq(&borrow, &zero());
        excess
    });
    cs.scope("eq-outputs", |cs| cs.assert_eq_bits(&excess, &excess_pub));
}

/// The scope of `v`'s constraint in [`transfer_r1cs`].
pub fn scope_of(v: TransferViolation) -> &'static str {
    use TransferViolation::*;
    match v {
        InactiveInputHasValue(_) => "C1",
        DuplicateNullifier(..) => "C2",
        InputNotInTree(_) => "C3",
        InactiveOutputHasValue(_) => "C4",
        Unbalanced => "C5",
    }
}
