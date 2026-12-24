//! PoL (spec §7) as bit R1CS with BLAKE3, mirroring [`crate::circuit::native::check_pol`].
//!
//! Gadget scopes in the count: `blake3` (every compression), `merkle-mux`
//! (left/right swap per level, 256 ANDs), `lottery-mul` (`t1·v` and
//! `v·(t0 + t1·v)` mod 2^256, schoolbook), `lottery-add` (`t0 + …`),
//! `lottery-cmp` (P2), `nullifier-cmp` (P4, P5), `eq-P1`, `eq-P3`,
//! `eq-outputs` (linear equalities with public inputs), `witness`
//! (input bits of the witness).

use std::sync::Arc;

use crate::circuit::blocks::{Blocked, Layout};
use crate::circuit::gadgets::{be_int, hash, path_root, threshold};
use crate::circuit::instance::Instance;
use crate::circuit::native::{DEPTH, Digest, PolOutputs, PolPublic, PolWitness};
use crate::circuit::r1cs::{Bits, R1cs, bytes_bits, one, xor};
use crate::config::{DConfig, DParams, Refusal};
use crate::prove::{ProveError, Proven};
use crate::verify::VerifyError;

/// The statement identifier the transcript binds.
pub const STATEMENT: &str = "logos prover-d pol: proof of leadership, spec section 7";

/// PoL's witness bits in the block layout, which the named sets
/// `pol/…` were tuned at ([`crate::config::named_sets`]).
pub const WITNESS_BITS: usize = 2_009_700;

/// PoL's `msg`, bound by the transcript only.
pub const MSG_LEN: usize = 32;

/// The prepared statement.
pub struct Pol {
    /// The configuration.
    pub config: DConfig,
    /// The matrices, which also compute the witness.
    blocked: Arc<Blocked>,
}

impl Pol {
    /// PoL at a named parameter set ([`crate::config::named_sets`]), with the
    /// matrices in block form ([`crate::circuit::blocks`]).
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn new(params: DParams) -> Result<Pol, Refusal> {
        Self::from_blocked(Self::blocked(), params)
    }

    /// The same from matrices already built ([`Pol::blocked`]), which take
    /// most of the setup's time.
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn from_blocked(blocked: impl Into<Arc<Blocked>>, params: DParams) -> Result<Pol, Refusal> {
        let blocked = blocked.into();
        let config = DConfig::new_blocked(STATEMENT, blocked.clone(), params, MSG_LEN)?;
        Ok(Pol { config, blocked })
    }

    /// The matrices in block form. The shape does not depend on the values
    /// (no gadget branches on a value), so an all-zero assignment builds it.
    pub fn blocked() -> Blocked {
        let (p, out, w) = zero_statement();
        Blocked::from_r1cs(&circuit(&p, &out, &w, true)).0
    }

    /// The instance: the expansion of [`Pol::blocked`].
    pub fn instance() -> Instance {
        Self::blocked().expand()
    }

    /// The public values (allocation order: §7.1, then the outputs).
    pub fn publics(p: &PolPublic, out: &PolOutputs) -> Vec<bool> {
        [
            &p.slot.to_le_bytes()[..],
            &p.epoch_nonce,
            &p.t0,
            &p.t1,
            &p.eligible_aged,
            &p.eligible_latest,
            &p.reward_value.to_le_bytes(),
            &out.entropy_contribution,
            &out.reward_commitment,
        ]
        .iter()
        .flat_map(|b| bytes_bits(b))
        .collect()
    }

    /// The witness bits in the instance's order, by building the circuit: the
    /// reference of [`Self::assign`].
    pub fn witness(p: &PolPublic, out: &PolOutputs, w: &PolWitness) -> Vec<bool> {
        let cs = circuit(p, out, w, false);
        Layout::of(&cs).witness(&cs)
    }

    /// The free witness inputs, in [`build`]'s order.
    fn inputs(w: &PolWitness) -> Vec<bool> {
        let (aged, low) = (&w.cm_aged_path, &w.low_leaf_path);
        let siblings = [
            &aged.nodes,
            &w.set_aged_path,
            &low.nodes,
            &w.set_latest_path,
        ];
        [
            bytes_bits(&w.nf_key),
            bytes_bits(&w.staking_sk),
            bytes_bits(&w.value.to_le_bytes()),
            bytes_bits(&w.nonce),
            w.set_selectors.clone(),
            aged.selectors.clone(),
            bytes_bits(&w.nf_root_aged),
            bytes_bits(&w.low_leaf_nf),
            bytes_bits(&w.low_leaf_next_nf),
            low.selectors.clone(),
            bytes_bits(&w.cm_root_latest),
            bytes_bits(&w.reward_public_key),
            bytes_bits(&w.reward_randomness),
            siblings
                .into_iter()
                .flatten()
                .flat_map(|n| bytes_bits(n))
                .collect(),
        ]
        .concat()
    }

    /// The witness bits in the instance's order.
    ///
    /// # Panics
    ///
    /// If a path does not have the statement's depth.
    pub fn assign(&self, p: &PolPublic, out: &PolOutputs, w: &PolWitness) -> Vec<bool> {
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
        p: &PolPublic,
        out: &PolOutputs,
        w: &PolWitness,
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
        p: &PolPublic,
        out: &PolOutputs,
        w: &PolWitness,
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
        p: &PolPublic,
        out: &PolOutputs,
        w: &PolWitness,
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
    pub fn verify(&self, p: &PolPublic, out: &PolOutputs, proof: &[u8]) -> Result<(), VerifyError> {
        self.config.verify(&Self::publics(p, out), &p.msg, proof)
    }
}

/// A statement of the right shape with every value zero (not satisfying).
fn zero_statement() -> (PolPublic, PolOutputs, PolWitness) {
    use crate::circuit::native::MerklePath;
    let z = [0u8; 32];
    let path = || MerklePath {
        nodes: vec![z; DEPTH],
        selectors: vec![false; DEPTH],
    };
    let p = PolPublic {
        slot: 0,
        epoch_nonce: z,
        t0: z,
        t1: z,
        eligible_aged: z,
        eligible_latest: z,
        msg: z,
        reward_value: 0,
    };
    let out = PolOutputs {
        entropy_contribution: z,
        reward_commitment: z,
    };
    let w = PolWitness {
        nf_key: z,
        staking_sk: z,
        value: 0,
        nonce: z,
        set_selectors: vec![false; DEPTH],
        cm_aged_path: path(),
        nf_root_aged: z,
        set_aged_path: vec![z; DEPTH],
        low_leaf_nf: z,
        low_leaf_next_nf: z,
        low_leaf_path: path(),
        cm_root_latest: z,
        set_latest_path: vec![z; DEPTH],
        reward_public_key: z,
        reward_randomness: z,
    };
    (p, out, w)
}

/// Builds the constraint system of PoL with its assignment from the public
/// values, the claimed outputs and the witness. Satisfied iff the statement
/// holds with these outputs.
pub fn pol_r1cs(p: &PolPublic, out: &PolOutputs, w: &PolWitness) -> R1cs {
    circuit(p, out, w, false)
}

/// The same, with the constraints kept (`store`) for [`R1cs::check`] and the
/// instance.
pub fn circuit(p: &PolPublic, out: &PolOutputs, w: &PolWitness, store: bool) -> R1cs {
    let mut cs = R1cs::new(store);
    build(&mut cs, p, out, w);
    cs
}

fn build(cs: &mut R1cs, p: &PolPublic, out: &PolOutputs, w: &PolWitness) {
    // Public inputs, in the order of §7.1, then the outputs (§7.3).
    let slot = cs.input_bits(bytes_bits(&p.slot.to_le_bytes()));
    let epoch_nonce = cs.input_bits(bytes_bits(&p.epoch_nonce));
    let t0 = cs.input_bits(bytes_bits(&p.t0));
    let t1 = cs.input_bits(bytes_bits(&p.t1));
    let eligible_aged = cs.input_bits(bytes_bits(&p.eligible_aged));
    let eligible_latest = cs.input_bits(bytes_bits(&p.eligible_latest));
    let reward_value = cs.input_bits(bytes_bits(&p.reward_value.to_le_bytes()));
    let entropy_out = cs.input_bits(bytes_bits(&out.entropy_contribution));
    let reward_out = cs.input_bits(bytes_bits(&out.reward_commitment));

    // Witness (§7.2).
    let wit = cs.scope("witness", |cs| {
        let d = |cs: &mut R1cs, x: &Digest| cs.alloc_bits(bytes_bits(x));
        // Path siblings are allocated inside their node blocks ([`path_root`]).
        let ds = |_: &mut R1cs, xs: &[Digest]| xs.to_vec();
        let b = |cs: &mut R1cs, xs: &[bool]| cs.alloc_bits(xs.iter().copied());
        assert!(
            w.cm_aged_path.nodes.len() == DEPTH
                && w.low_leaf_path.nodes.len() == DEPTH
                && w.cm_aged_path.selectors.len() == DEPTH
                && w.low_leaf_path.selectors.len() == DEPTH
        );
        assert!(
            w.set_aged_path.len() == DEPTH
                && w.set_latest_path.len() == DEPTH
                && w.set_selectors.len() == DEPTH
        );
        Wit {
            nf_key: d(cs, &w.nf_key),
            staking_sk: d(cs, &w.staking_sk),
            value: cs.alloc_bits(bytes_bits(&w.value.to_le_bytes())),
            nonce: d(cs, &w.nonce),
            set_sel: b(cs, &w.set_selectors),
            cm_aged_nodes: ds(cs, &w.cm_aged_path.nodes),
            cm_aged_sel: b(cs, &w.cm_aged_path.selectors),
            nf_root_aged: d(cs, &w.nf_root_aged),
            set_aged: ds(cs, &w.set_aged_path),
            low_nf: d(cs, &w.low_leaf_nf),
            next_nf: d(cs, &w.low_leaf_next_nf),
            low_nodes: ds(cs, &w.low_leaf_path.nodes),
            low_sel: b(cs, &w.low_leaf_path.selectors),
            cm_root_latest: d(cs, &w.cm_root_latest),
            set_latest: ds(cs, &w.set_latest_path),
            reward_pk: d(cs, &w.reward_public_key),
            reward_rand: d(cs, &w.reward_randomness),
        }
    });

    // Derivations (§7.4).
    let pk = hash(cs, "KDF", &[&wit.nf_key]);
    let stake_pk = hash(cs, "KDF", &[&wit.staking_sk]);
    let cm = hash(cs, "NOTE_CM_V1", &[&wit.value, &wit.nonce, &pk, &stake_pk]);
    let cm_root_aged = path_root(cs, &cm, &wit.cm_aged_nodes, &wit.cm_aged_sel);
    let aged_leaf = hash(
        cs,
        "ELIGIBLE_SET_LEAF_V1",
        &[&cm_root_aged, &wit.nf_root_aged],
    );
    let aged = path_root(cs, &aged_leaf, &wit.set_aged, &wit.set_sel);
    let ticket = hash(cs, "LEAD_V1", &[&epoch_nonce, &slot, &cm, &wit.staking_sk]);
    let nf = hash(cs, "NOTE_NF_V1", &[&cm, &wit.nf_key]);
    let low_leaf = hash(cs, "NULLIFIER_IMT_LEAF_V1", &[&wit.low_nf, &wit.next_nf]);
    let nf_root_latest = path_root(cs, &low_leaf, &wit.low_nodes, &wit.low_sel);
    let latest_leaf = hash(
        cs,
        "ELIGIBLE_SET_LEAF_V1",
        &[&wit.cm_root_latest, &nf_root_latest],
    );
    let latest = path_root(cs, &latest_leaf, &wit.set_latest, &wit.set_sel);
    let entropy = hash(cs, "NONCE_CONTRIB_V1", &[&slot, &cm, &wit.staking_sk]);
    let reward_nonce = hash(cs, "REWARD_NONCE_V1", &[&slot, &wit.reward_rand]);
    let reward_cm = hash(
        cs,
        "NOTE_CM_V1",
        &[&reward_value, &reward_nonce, &wit.reward_pk, &wit.reward_pk],
    );

    // P0 (t0, t1 < VRF_order = 2^256) holds by the 256-bit width: no constraint.
    // P1: aged = eligible_aged, on all 256 bits.
    cs.scope("eq-P1", |cs| cs.assert_eq_bits(&aged, &eligible_aged));
    // P2: ticket_int(ticket) < v·(t0 + t1·v) mod 2^256.
    let threshold = threshold(cs, &t0, &t1, &wit.value);
    cs.scope("lottery-cmp", |cs| {
        let win = cs.lt(&ticket, &threshold);
        cs.assert_eq(&win, &one());
    });
    // P3: latest = eligible_latest.
    cs.scope("eq-P3", |cs| cs.assert_eq_bits(&latest, &eligible_latest));
    cs.scope("nullifier-cmp", |cs| {
        // P4: low_nf < nf.
        let below = cs.lt(&be_int(&wit.low_nf), &be_int(&nf));
        cs.assert_eq(&below, &one());
        // P5: next_nf = 0 or nf < next_nf, i.e. [next ≠ 0]·[nf ≥ next] = 0.
        let nonzero = cs.nonzero(&wit.next_nf);
        let above = cs.lt(&be_int(&nf), &be_int(&wit.next_nf));
        cs.enforce(nonzero, xor(&above, &one()), Vec::new());
    });
    // Outputs (§7.3).
    cs.scope("eq-outputs", |cs| {
        cs.assert_eq_bits(&entropy, &entropy_out);
        cs.assert_eq_bits(&reward_cm, &reward_out);
    });
}

struct Wit {
    nf_key: Bits,
    staking_sk: Bits,
    value: Bits,
    nonce: Bits,
    set_sel: Bits,
    cm_aged_nodes: Vec<Digest>,
    cm_aged_sel: Bits,
    nf_root_aged: Bits,
    set_aged: Vec<Digest>,
    low_nf: Bits,
    next_nf: Bits,
    low_nodes: Vec<Digest>,
    low_sel: Bits,
    cm_root_latest: Bits,
    set_latest: Vec<Digest>,
    reward_pk: Bits,
    reward_rand: Bits,
}

/// The scope of `v`'s constraint in [`pol_r1cs`].
pub fn scope_of(v: crate::circuit::native::PolViolation) -> &'static str {
    use crate::circuit::native::PolViolation::*;
    match v {
        NotAged => "eq-P1",
        LosesLottery => "lottery-cmp",
        NotLatest => "eq-P3",
        LowLeafNotBelow | NextLeafNotAbove => "nullifier-cmp",
    }
}
