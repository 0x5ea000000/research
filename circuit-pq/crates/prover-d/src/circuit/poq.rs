//! PoQ (spec §8, `ProofOfQuota(20, 20, 40)`) as bit R1CS with BLAKE3,
//! mirroring [`crate::circuit::native::check_poq`], in the block layout of
//! [`crate::circuit::blocks`] (PoL's two blocks). One circuit for the three roles:
//! the role is three one-hot witness flags, every branch is derived whatever
//! the role, and each role's check is gated by its flag.
//!
//! Scopes: `role` (the flags one-hot), `Q1`–`Q5` (spec §8.5, in its order),
//! `mux` (the selected key, `x` and quota), `eq-outputs` (the key nullifier),
//! plus PoL's scopes of the hashes and the lottery (`blake3`, `blake3-in`,
//! `blake3-out`, `merkle-mux`, `witness`, `lottery-*`).

use std::sync::Arc;

use crate::circuit::blocks::{Blocked, Layout};
use crate::circuit::gadgets::{be_int, hash, path_root, threshold};
use crate::circuit::instance::Instance;
use crate::circuit::native::{
    CORE_DEPTH, DEPTH, Digest, MerklePath, PoqPolBranch, PoqPublic, PoqViolation, PoqWitness,
    QUOTA_BITS, QuotaRole, ZERO,
};
use crate::circuit::r1cs::{Bits, Lc, R1cs, bytes_bits, constant, one, xor, zero};
use crate::config::{DConfig, DParams, Refusal};
use crate::prove::{ProveError, Proven};
use crate::verify::VerifyError;

/// The statement identifier the transcript binds.
pub const STATEMENT: &str = "logos prover-d poq: proof of quota, spec section 8";

/// PoQ's witness bits in the block layout, which the named sets `poq/…`
/// were tuned at ([`crate::config::named_sets`]).
pub const WITNESS_BITS: usize = 1_776_940;

/// The transcript's bytes: `k_part_one ‖ k_part_two`, in no constraint.
pub const MSG_LEN: usize = 32;

/// The prepared statement.
pub struct Poq {
    /// The configuration.
    pub config: DConfig,
    /// The matrices, which also compute the witness.
    blocked: Arc<Blocked>,
}

impl Poq {
    /// PoQ at a named parameter set, with the matrices in block form.
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn new(params: DParams) -> Result<Poq, Refusal> {
        Self::from_blocked(Self::blocked(), params)
    }

    /// The same from matrices already built ([`Self::blocked`]), which take
    /// most of the setup's time.
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn from_blocked(blocked: impl Into<Arc<Blocked>>, params: DParams) -> Result<Poq, Refusal> {
        let blocked = blocked.into();
        let config = DConfig::new_blocked(STATEMENT, blocked.clone(), params, MSG_LEN)?;
        Ok(Poq { config, blocked })
    }

    /// The matrices in block form; no gadget branches on a value, so an
    /// all-zero assignment builds them.
    pub fn blocked() -> Blocked {
        let (p, w) = zero_statement();
        Blocked::from_r1cs(&circuit(&p, &ZERO, &w, true)).0
    }

    /// The instance: the expansion of [`Self::blocked`].
    pub fn instance() -> Instance {
        Self::blocked().expand()
    }

    /// The public values (allocation order: §8.1 without `k_part_*`, then
    /// the key nullifier).
    ///
    /// # Panics
    ///
    /// On a quota of `2^20` or more, which has no encoding.
    pub fn publics(p: &PoqPublic, key_nullifier: &Digest) -> Vec<bool> {
        let mut v: Vec<bool> = [p.core_quota, p.leader_quota, p.pow_quota]
            .into_iter()
            .flat_map(quota_bits)
            .collect();
        for d in [&p.core_root, &p.pol_epoch_nonce, &p.pol_t0, &p.pol_t1] {
            v.extend(bytes_bits(d));
        }
        v.extend(bytes_bits(&p.pol_window_first_slot.to_le_bytes()));
        v.extend(bytes_bits(&p.pol_window_last_slot.to_le_bytes()));
        for d in [&p.pol_eligible_aged, &p.pow_blend_difficulty, key_nullifier] {
            v.extend(bytes_bits(d));
        }
        v
    }

    /// The transcript's bytes of `p`.
    pub fn msg(p: &PoqPublic) -> [u8; MSG_LEN] {
        std::array::from_fn(|i| {
            if i < 16 {
                p.k_part_one[i]
            } else {
                p.k_part_two[i - 16]
            }
        })
    }

    /// The witness bits in the instance's order, by building the circuit: the
    /// reference of [`Self::assign`].
    pub fn witness(p: &PoqPublic, out: &Digest, w: &PoqWitness) -> Vec<bool> {
        Self::witness_flags(p, out, w, w.role.flags())
    }

    /// The same with any role flags, one-hot or not ([`circuit_flags`]).
    pub fn witness_flags(
        p: &PoqPublic,
        out: &Digest,
        w: &PoqWitness,
        flags: [bool; 3],
    ) -> Vec<bool> {
        let cs = circuit_flags(p, out, w, flags, false);
        Layout::of(&cs).witness(&cs)
    }

    /// The free witness inputs with the role flags `flags`, in [`build`]'s
    /// order.
    fn inputs(w: &PoqWitness, flags: [bool; 3]) -> Vec<bool> {
        let pol = &w.pol;
        let (aged, low) = (&pol.cm_aged_path, &pol.low_leaf_path);
        let siblings = [
            &w.core_path.nodes,
            &low.nodes,
            &aged.nodes,
            &pol.set_aged_path,
        ];
        [
            flags.to_vec(),
            quota_bits(w.index),
            bytes_bits(&w.core_sk),
            w.core_path.selectors.clone(),
            bytes_bits(&pol.pol_sl.to_le_bytes()),
            bytes_bits(&pol.nf_key),
            bytes_bits(&pol.staking_sk),
            bytes_bits(&pol.value.to_le_bytes()),
            bytes_bits(&pol.nonce),
            pol.set_selectors.clone(),
            aged.selectors.clone(),
            bytes_bits(&pol.low_leaf_nf),
            bytes_bits(&pol.low_leaf_next_nf),
            low.selectors.clone(),
            bytes_bits(&w.pow_nonce),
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
    /// If a path does not have the statement's depth, or on an index of
    /// `2^20` or more.
    pub fn assign(&self, p: &PoqPublic, out: &Digest, w: &PoqWitness) -> Vec<bool> {
        self.assign_flags(p, out, w, w.role.flags())
    }

    /// The same with any role flags, one-hot or not ([`circuit_flags`]).
    pub fn assign_flags(
        &self,
        p: &PoqPublic,
        out: &Digest,
        w: &PoqWitness,
        flags: [bool; 3],
    ) -> Vec<bool> {
        self.blocked
            .witness(&Self::publics(p, out), &Self::inputs(w, flags))
    }

    /// A proof of the statement, with operating-system entropy.
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    pub fn prove(
        &self,
        p: &PoqPublic,
        out: &Digest,
        w: &PoqWitness,
    ) -> Result<Vec<u8>, ProveError> {
        self.config.prove(
            &Self::publics(p, out),
            &self.assign(p, out, w),
            &Self::msg(p),
        )
    }

    /// [`Self::prove`] with the entropy of each attempt from `entropy`
    /// ([`DConfig::prove_with_entropy`]).
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    pub fn prove_with_entropy(
        &self,
        p: &PoqPublic,
        out: &Digest,
        w: &PoqWitness,
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        self.config.prove_with_entropy(
            &Self::publics(p, out),
            &self.assign(p, out, w),
            &Self::msg(p),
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
        p: &PoqPublic,
        out: &Digest,
        w: &PoqWitness,
        flags: [bool; 3],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        self.config.prove_unchecked(
            &Self::publics(p, out),
            &self.assign_flags(p, out, w, flags),
            &Self::msg(p),
            entropy,
        )
    }

    /// Checks a proof of the statement.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`].
    pub fn verify(&self, p: &PoqPublic, out: &Digest, proof: &[u8]) -> Result<(), VerifyError> {
        self.config
            .verify(&Self::publics(p, out), &Self::msg(p), proof)
    }
}

/// A 20-bit integer's bits, least significant first.
fn quota_bits(x: u32) -> Vec<bool> {
    assert!(
        x >> QUOTA_BITS == 0,
        "a quota or index of 2^20 or more has no encoding"
    );
    (0..QUOTA_BITS).map(|i| x >> i & 1 == 1).collect()
}

fn zero_statement() -> (PoqPublic, PoqWitness) {
    let path = |d| MerklePath {
        nodes: vec![ZERO; d],
        selectors: vec![false; d],
    };
    let p = PoqPublic {
        core_quota: 0,
        leader_quota: 0,
        pow_quota: 0,
        core_root: ZERO,
        k_part_one: [0; 16],
        k_part_two: [0; 16],
        pol_epoch_nonce: ZERO,
        pol_t0: ZERO,
        pol_t1: ZERO,
        pol_window_first_slot: 0,
        pol_window_last_slot: 0,
        pol_eligible_aged: ZERO,
        pow_blend_difficulty: ZERO,
    };
    let pol = PoqPolBranch {
        pol_sl: 0,
        nf_key: ZERO,
        staking_sk: ZERO,
        value: 0,
        nonce: ZERO,
        set_selectors: vec![false; DEPTH],
        cm_aged_path: path(DEPTH),
        set_aged_path: vec![ZERO; DEPTH],
        low_leaf_nf: ZERO,
        low_leaf_next_nf: ZERO,
        low_leaf_path: path(DEPTH),
    };
    let w = PoqWitness {
        role: QuotaRole::Core,
        index: 0,
        core_sk: ZERO,
        core_path: path(CORE_DEPTH),
        pol,
        pow_nonce: ZERO,
    };
    (p, w)
}

/// The constraint system with its assignment, rows not kept.
pub fn poq_r1cs(p: &PoqPublic, out: &Digest, w: &PoqWitness) -> R1cs {
    circuit(p, out, w, false)
}

/// The same, with the rows kept (`store`) for [`R1cs::check`] and the
/// instance. Satisfied iff the statement holds with this key nullifier.
pub fn circuit(p: &PoqPublic, out: &Digest, w: &PoqWitness, store: bool) -> R1cs {
    circuit_flags(p, out, w, w.role.flags(), store)
}

/// [`circuit`] with the role flags `(core, leader, pow)` given apart from
/// `w.role`, which is then unused: role-flag mixing for the tests.
/// Satisfied iff the flags are one-hot and the statement holds for their
/// role.
pub fn circuit_flags(
    p: &PoqPublic,
    out: &Digest,
    w: &PoqWitness,
    flags: [bool; 3],
    store: bool,
) -> R1cs {
    let pol = &w.pol;
    assert!(
        w.core_path.nodes.len() == CORE_DEPTH
            && w.core_path.selectors.len() == CORE_DEPTH
            && [&pol.cm_aged_path, &pol.low_leaf_path]
                .iter()
                .all(|q| q.nodes.len() == DEPTH && q.selectors.len() == DEPTH)
            && pol.set_selectors.len() == DEPTH
            && pol.set_aged_path.len() == DEPTH,
        "poq: core path of CORE_DEPTH levels, PoL paths of DEPTH"
    );
    let mut cs = R1cs::new(store);
    build(&mut cs, p, out, w, flags);
    cs
}

fn build(cs: &mut R1cs, p: &PoqPublic, out: &Digest, w: &PoqWitness, flags: [bool; 3]) {
    // Public inputs (§8.1, `k_part_*` in the transcript only), then the output.
    let quotas: Vec<Bits> = [p.core_quota, p.leader_quota, p.pow_quota]
        .into_iter()
        .map(|q| cs.input_bits(quota_bits(q)))
        .collect();
    let d = |cs: &mut R1cs, x: &Digest| cs.input_bits(bytes_bits(x));
    let core_root = d(cs, &p.core_root);
    let epoch_nonce = d(cs, &p.pol_epoch_nonce);
    let t0 = d(cs, &p.pol_t0);
    let t1 = d(cs, &p.pol_t1);
    let first = cs.input_bits(bytes_bits(&p.pol_window_first_slot.to_le_bytes()));
    let last = cs.input_bits(bytes_bits(&p.pol_window_last_slot.to_le_bytes()));
    let eligible_aged = d(cs, &p.pol_eligible_aged);
    let difficulty = d(cs, &p.pow_blend_difficulty);
    let key_nf_pub = d(cs, out);

    // Witness (§8.2); path siblings are allocated in their node blocks.
    let pol = &w.pol;
    let wit = cs.scope("witness", |cs| {
        let d = |cs: &mut R1cs, x: &[u8]| cs.alloc_bits(bytes_bits(x));
        let b = |cs: &mut R1cs, xs: &[bool]| cs.alloc_bits(xs.iter().copied());
        Wit {
            role: b(cs, &flags),
            index: cs.alloc_bits(quota_bits(w.index)),
            core_sk: d(cs, &w.core_sk),
            core_sel: b(cs, &w.core_path.selectors),
            pol_sl: d(cs, &pol.pol_sl.to_le_bytes()),
            nf_key: d(cs, &pol.nf_key),
            staking_sk: d(cs, &pol.staking_sk),
            value: d(cs, &pol.value.to_le_bytes()),
            nonce: d(cs, &pol.nonce),
            set_sel: b(cs, &pol.set_selectors),
            cm_aged_sel: b(cs, &pol.cm_aged_path.selectors),
            low_nf: d(cs, &pol.low_leaf_nf),
            next_nf: d(cs, &pol.low_leaf_next_nf),
            low_sel: b(cs, &pol.low_leaf_path.selectors),
            pow_nonce: d(cs, &w.pow_nonce),
        }
    });
    let [rc, rl, rp] = [0, 1, 2].map(|i| wit.role[i].clone());

    // Every branch (§8.4), whatever the role.
    let zk_id = hash(cs, "KDF", &[&wit.core_sk]);
    let core_root_w = path_root(cs, &zk_id, &w.core_path.nodes, &wit.core_sel);
    let low_leaf = hash(cs, "NULLIFIER_IMT_LEAF_V1", &[&wit.low_nf, &wit.next_nf]);
    let nf_root_aged = path_root(cs, &low_leaf, &pol.low_leaf_path.nodes, &wit.low_sel);
    let pk = hash(cs, "KDF", &[&wit.nf_key]);
    let stake_pk = hash(cs, "KDF", &[&wit.staking_sk]);
    let cm = hash(cs, "NOTE_CM_V1", &[&wit.value, &wit.nonce, &pk, &stake_pk]);
    let cm_root_aged = path_root(cs, &cm, &pol.cm_aged_path.nodes, &wit.cm_aged_sel);
    let aged_leaf = hash(cs, "ELIGIBLE_SET_LEAF_V1", &[&cm_root_aged, &nf_root_aged]);
    let aged = path_root(cs, &aged_leaf, &pol.set_aged_path, &wit.set_sel);
    let ticket = hash(
        cs,
        "LEAD_V1",
        &[&epoch_nonce, &wit.pol_sl, &cm, &wit.staking_sk],
    );
    let nf = hash(cs, "NOTE_NF_V1", &[&cm, &wit.nf_key]);
    let pow_ticket = hash(cs, "", &[&wit.pow_nonce, &epoch_nonce]);
    let threshold = threshold(cs, &t0, &t1, &wit.value);
    let wins = cs.scope("lottery-cmp", |cs| cs.lt(&ticket, &threshold));

    // The role: exactly one flag, `rc ⊕ rl ⊕ rp = 1` and no two set.
    cs.scope("role", |cs| {
        cs.assert_eq(&xor(&xor(&rc, &rl), &rp), &one());
        for (a, b) in [(&rc, &rl), (&rc, &rp), (&rl, &rp)] {
            cs.enforce(a.clone(), b.clone(), zero());
        }
    });
    // Q1: first ≤ pol_sl ≤ last, for every role.
    cs.scope("Q1", |cs| {
        let below = cs.lt(&wit.pol_sl, &first);
        cs.assert_eq(&below, &zero());
        let above = cs.lt(&last, &wit.pol_sl);
        cs.assert_eq(&above, &zero());
    });
    // Q2: index < quota(role), both 20 bits by type. The quota's mux
    // relies on the flags being one-hot: `q_c ⊕ rl·(q_l ⊕ q_c) ⊕ rp·(q_p ⊕ q_c)`.
    let quota = cs.scope("mux", |cs| {
        mux3(cs, &rl, &rp, &quotas[0], &quotas[1], &quotas[2])
    });
    cs.scope("Q2", |cs| {
        let lt = cs.lt(&wit.index, &quota);
        cs.assert_eq(&lt, &one());
    });
    // Q3: rc ⇒ the zk_id's root is core_root, bit by bit.
    cs.scope("Q3", |cs| {
        core_root_w
            .iter()
            .zip(&core_root)
            .for_each(|(x, y)| cs.enforce(rc.clone(), xor(x, y), zero()))
    });
    // Q4: rl ⇒ aged ∧ wins ∧ low_nf < nf ∧ (next_nf = 0 ∨ nf < next_nf).
    cs.scope("Q4", |cs| {
        aged.iter()
            .zip(&eligible_aged)
            .for_each(|(x, y)| cs.enforce(rl.clone(), xor(x, y), zero()));
        cs.enforce(rl.clone(), xor(&wins, &one()), zero());
        let below = cs.lt(&be_int(&wit.low_nf), &be_int(&nf));
        cs.enforce(rl.clone(), xor(&below, &one()), zero());
        let nonzero = cs.nonzero(&wit.next_nf);
        let above = cs.lt(&be_int(&nf), &be_int(&wit.next_nf));
        let gate = cs.and(&rl, &nonzero);
        cs.enforce(gate, xor(&above, &one()), zero());
    });
    // Q5: rp ⇒ ticket_int(pow_ticket) < pow_blend_difficulty (both little-endian).
    cs.scope("Q5", |cs| {
        let pow_wins = cs.lt(&pow_ticket, &difficulty);
        cs.enforce(rp.clone(), xor(&pow_wins, &one()), zero());
    });

    // Key nullifier (§8.4): the key of the role, the index as 4 bytes, and
    // x = the slot padded with zeros (Leader) or the epoch nonce.
    let (key, x) = cs.scope("mux", |cs| {
        let key = mux3(cs, &rl, &rp, &wit.core_sk, &wit.staking_sk, &wit.pow_nonce);
        let slot_pad: Bits = wit
            .pol_sl
            .iter()
            .cloned()
            .chain(std::iter::repeat_n(zero(), 192))
            .collect();
        let x: Bits = epoch_nonce
            .iter()
            .zip(&slot_pad)
            .map(|(e, s)| xor(e, &cs.and(&rl, &xor(s, e))))
            .collect();
        (key, x)
    });
    let index: Bits = wit
        .index
        .iter()
        .cloned()
        .chain(std::iter::repeat_n(
            constant(false),
            32 - QUOTA_BITS as usize,
        ))
        .collect();
    let sr = hash(cs, "SELECTION_RANDOMNESS_V1", &[&key, &index, &x]);
    let key_nf = hash(cs, "KEY_NULLIFIER_V1", &[&sr]);
    cs.scope("eq-outputs", |cs| cs.assert_eq_bits(&key_nf, &key_nf_pub));
}

/// `c ⊕ l1·(a ⊕ c) ⊕ l2·(b ⊕ c)` per bit: `a` when `l1`, `b` when `l2`,
/// else `c`, for one-hot flags. Two ANDs per bit.
fn mux3(cs: &mut R1cs, l1: &Lc, l2: &Lc, c: &Bits, a: &Bits, b: &Bits) -> Bits {
    (0..c.len())
        .map(|i| {
            let pa = cs.and(l1, &xor(&a[i], &c[i]));
            let pb = cs.and(l2, &xor(&b[i], &c[i]));
            xor(&xor(&c[i], &pa), &pb)
        })
        .collect()
}

struct Wit {
    role: Bits,
    index: Bits,
    core_sk: Bits,
    core_sel: Bits,
    pol_sl: Bits,
    nf_key: Bits,
    staking_sk: Bits,
    value: Bits,
    nonce: Bits,
    set_sel: Bits,
    cm_aged_sel: Bits,
    low_nf: Bits,
    next_nf: Bits,
    low_sel: Bits,
    pow_nonce: Bits,
}

/// The scope of `v`'s constraint in [`poq_r1cs`].
pub fn scope_of(v: PoqViolation) -> &'static str {
    use PoqViolation::*;
    match v {
        SlotOutOfWindow => "Q1",
        IndexOverQuota => "Q2",
        NotRegistered => "Q3",
        NotLeader => "Q4",
        PowNotWinning => "Q5",
    }
}
