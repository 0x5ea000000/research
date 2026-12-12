//! The PoQ circuit (spec §8, `ProofOfQuota(20, 20, 40)`): one AIR per suite
//! proving the statement of §8.5 with the obligations of §2.6 O1 (limb
//! ranges, canonical digest order, canonical ticket digits), O3 (the
//! lottery threshold and both ticket comparisons), O4 (constant lanes: the
//! hash part, and the Leader `x` padding (f)) and O5 (every root compared on
//! all `D` elements, the zero test of `next_nf` on all `D`).
//!
//! # Public values (O6)
//!
//! [`poq_public_layout`]: `core_quota`, `leader_quota`, `pow_quota` (one
//! element each), `core_root` (`D`), `k_part_one`, `k_part_two` (3 / 6
//! elements each, bound by the transcript only), `pol_epoch_nonce` (`D`),
//! `pol_t0`, `pol_t1` ([`vrf_limb_count`] = 6 / 10 limbs of `b` = 32 / 16
//! bits), `pol_window_first_slot`, `pol_window_last_slot` (`L` limbs each),
//! `pol_eligible_aged` (`D`), `pow_blend_difficulty` (6 / 10 limbs), then
//! the output `key_nullifier` (`D`).
//!
//! # Roles and the mux
//!
//! The role is three witness flags `r_c, r_l, r_p` (Core, Leader, Pow), each
//! a bit (`r·r − r = 0`) with `r_c + r_l + r_p = 1`: exactly one is 1, so the
//! role is one of three values (§8.2). One set of flags drives every
//! role-dependent value (§8.4 Mux; security review §6B):
//!
//! - the key, element-wise `key_j = r_c·core_sk_j + r_l·staking_sk_j +
//!   r_p·pow_nonce_j`;
//! - `x`, element-wise `x_e = r_l ? leader_e : pol_epoch_nonce_e`
//!   ([`select`], `r_l·(leader_e − en_e) + en_e`, which is `r_l·leader_e +
//!   (r_c + r_p)·en_e` since the flags sum to 1), with `leader = limbs(
//!   pol_sl) ‖ 0^{D−L}`: the `D − L` padding elements are the constant 0
//!   (O4 (f)), folded into the gate coefficients, never a witness;
//! - the selected quota `quota = r_c·core_quota + r_l·leader_quota +
//!   r_p·pow_quota`;
//! - the role check `r_c·registered + r_l·leader + r_p·pow_wins = 1`.
//!
//! Every branch is computed for every role, its result an output bit
//! (`registered`, `leader`, `pow_wins`); only the role check reads them, and
//! with one-hot flags it is `bit(role) = 1`, the circom's `:185-188`. The
//! two other bits are unconstrained, so the unselected branches may hold
//! any data of the statement's shape (completeness). Every
//! range check (limbs, borrows, differences, canonical decompositions) is
//! unconditional, whatever the role.
//!
//! # The circuit, constraint by constraint
//!
//! - Role flags (above).
//! - Q1 (§8.5 Range, O1): every limb of `pol_sl`, `pol_window_first_slot`
//!   and `pol_window_last_slot` range-checked to `b` bits; `first ≤ pol_sl`
//!   and `pol_sl ≤ last` by two borrow chains on the `b`-bit limbs
//!   ([`assert_le`], last borrow 0).
//! - Q2 (O1): `index < 2^20`, `quota < 2^20` and `quota − index − 1 < 2^20`
//!   (`range_bits`), sound as a comparison since both operands are below
//!   `2^20` and `2^21 ≤ p`.
//! - Q3: `zk_id = hash(KDF, core_sk)`, its 20-level path to a root, and
//!   `registered` = the product of the `D` per-element equality bits with
//!   `core_root` (O5, inverse gadgets).
//! - Q4: the aged nullifier root `nf_root_aged`, the 40-level path of
//!   `imt_leaf(low_nf, next_nf)` (no witness root); the aged branch of PoL
//!   (`aged_note`: keys, `cm`, its path, the aged set leaf
//!   `eligible_leaf(cm_root_aged, nf_root_aged)` and its path under
//!   `set_selectors`) and `aged` = the equality bit with `pol_eligible_aged`
//!   on all `D` elements (O5); the lottery (`pol_lottery`: `pol_t0`,
//!   `pol_t1 < VRF_order` (Q0, required), `r = threshold(value, pol_t0,
//!   pol_t1)` (O3), the ticket integer of `hash(LEAD_V1, pol_epoch_nonce ‖
//!   pol_sl ‖ cm ‖ staking_sk)` on canonical digits) and `wins` =
//!   [`wins_bit`]`(ticket_int, r)` (an output bit: `1 − β` of the strict
//!   chain); `nf = hash(NOTE_NF_V1, cm ‖ nf_key)` and `unspent` =
//!   [`unspent_bit`] (both comparisons in the per-element form, `nf`
//!   decomposed once; the zero test on all `D`); `leader = aged·wins·unspent`.
//! - Q5: `pow_ticket = hash(Empty, pow_nonce ‖ pol_epoch_nonce)`, its
//!   ticket integer (canonical digits), `pow_blend_difficulty` split into
//!   multiplication limbs ([`from_encoding`]: each limb `< 2^b`) and below
//!   `VRF_order` (Q0, required), `pow_wins` = [`wins_bit`]`(ticket_int,
//!   difficulty)` (strict, no reduction).
//! - The role check (above).
//! - `sr = hash(SELECTION_RANDOMNESS_V1, key ‖ [index] ‖ x)` (`SE + 1 + D`
//!   elements), `key_nullifier = hash(KEY_NULLIFIER_V1, sr)`, equal to the
//!   public output on every element.
//!
//! Q0's quota part: each quota is one field element, so `< p` by its
//! encoding ([`poq_public_values`] refuses a quota `≥ p`); the other roles'
//! quotas enter no other constraint (§8.1). Every Merkle selector is a bit
//! (the hash part's bit constraint), every path is linked to its leaf's
//! call. `k_part_one`, `k_part_two` are public values with no constraint
//! (`public_unconstrained`).

use std::ops::Range;

use p3_field::PrimeCharacteristicRing;
use pq_air::AirSuite;
use pq_primitives::{Digest, Dst, limb_layout};
use pq_statements::poq::{
    CORE_DEPTH, DEPTH, PoqPublic, PoqViolation, PoqWitness, QUOTA_BITS, check_poq,
};

use super::component::{KEYS, LOTTERY, MERKLE, POW, RANGES};
use super::encoding::{
    PublicEncodingError, check_poq_public_digests, k_part_elem_count, poq_public_layout,
    poq_public_values, poq_witness, vrf_limb_count,
};
use super::pol::{AgedNoteInputs, AgedNoteWires, LotteryWires, aged_note, pol_lottery};
use crate::gadgets::{
    BigLimbs, CanonicalDigest, ChainWires, DigestEqWires, RangedLimbs, TicketWires,
    assert_below_vrf_order, assert_le, canonical_limbs, digest_eq_bit_wires, digest_is_zero_bit,
    digest_lt_bit_canonical, from_encoding, gate, range_limbs, select, ticket_int_wires, wins_bit,
};
use crate::{
    Circuit, CircuitBuilder, CircuitConfig, HashOut, Prepared, Proof, ProveError, VerifyError, Wire,
};

fn witnesses<S: AirSuite>(b: &mut CircuitBuilder<S>, n: usize) -> Vec<Wire> {
    (0..n).map(|_| b.witness()).collect()
}

/// `Σ_i r_i·v_i` over the role flags `r` (bits summing to 1, constrained by
/// the caller): the value of the selected role. Three gate rows.
fn mux3<S: AirSuite>(b: &mut CircuitBuilder<S>, r: [Wire; 3], v: [Wire; 3]) -> Wire {
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let t = b.mul(r[0], v[0]);
    let u = b.hint1(&[t, r[1], v[1]], |x| x[0] + x[1] * x[2]);
    // r_l·v_l + t − u = 0.
    gate(b, one, [zero, zero, one, -one], zero, [r[1], v[1], t, u]);
    let out = b.hint1(&[u, r[2], v[2]], |x| x[0] + x[1] * x[2]);
    // r_p·v_p + u − out = 0.
    gate(b, one, [zero, zero, one, -one], zero, [r[2], v[2], u, out]);
    out
}

/// Each limb `< 2^bits` ([`range_limbs`], one limb at a time), with the
/// gate rows of each.
fn range_rows<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    limbs: &[Wire],
    bits: usize,
) -> (RangedLimbs, Vec<Range<usize>>) {
    let rows = limbs
        .iter()
        .map(|&x| {
            let start = b.num_gate_rows();
            range_limbs(b, &[x], bits);
            start..b.num_gate_rows()
        })
        .collect();
    (RangedLimbs::proven(limbs.to_vec(), bits), rows)
}

/// The wires of Q4's unspent part ([`unspent_bit`]).
#[derive(Clone, Debug)]
pub struct UnspentBitWires {
    /// The canonical limbs of every element of `low_nf`.
    pub low_limbs: CanonicalDigest,
    /// The canonical limbs of every element of `nf` (decomposed once, read by
    /// both comparisons).
    pub nf_limbs: CanonicalDigest,
    /// The canonical limbs of every element of `next_nf`.
    pub next_limbs: CanonicalDigest,
    /// The gate rows of each element's canonical decomposition of `next_nf`.
    pub next_canonical_rows: Vec<Range<usize>>,
    /// The bit `low_nf < nf` (per-element form).
    pub low_lt: Wire,
    /// The bit `nf < next_nf` (per-element form).
    pub next_lt: Wire,
    /// The bit `next_nf = 0^D`.
    pub is_zero: Wire,
    /// The bit `next_nf = 0^D ∨ nf < next_nf`.
    pub above: Wire,
    /// The bit `unspent = low_lt · above`.
    pub bit: Wire,
    /// The gate rows of the whole part.
    pub rows: Range<usize>,
}

/// Q4's unspent part (§8.4 "unspent at the freeze", §2.3), an output bit:
/// `low_nf < nf ∧ (next_nf = 0^D ∨ nf < next_nf)`.
///
/// Both comparisons are [`digest_lt_bit_canonical`] (the per-element form:
/// the bit is computed whatever its value, so a Core or Pow proof with a
/// failing Leader branch is complete) on the [`canonical_limbs`] of every
/// element of `low_nf`, `nf` (once) and `next_nf` (O1). `z` =
/// [`digest_is_zero_bit`]`(next_nf)` (all `D` elements, O5); `above = z +
/// next_lt − z·next_lt` (one gate: the disjunction of two bits);
/// `bit = low_lt·above`.
///
/// Sound: each gadget gives the right bit whatever its hints, so `bit` is
/// the right bit; no comparison is required here (the role check reads it).
pub fn unspent_bit<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    low_nf: &[Wire],
    nf: &[Wire],
    next_nf: &[Wire],
) -> UnspentBitWires {
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let start = b.num_gate_rows();
    let low_limbs: CanonicalDigest = low_nf.iter().map(|&x| canonical_limbs(b, x)).collect();
    let nf_limbs: CanonicalDigest = nf.iter().map(|&x| canonical_limbs(b, x)).collect();
    let mut next_limbs = Vec::with_capacity(next_nf.len());
    let mut next_canonical_rows = Vec::with_capacity(next_nf.len());
    for &x in next_nf {
        let s = b.num_gate_rows();
        next_limbs.push(canonical_limbs(b, x));
        next_canonical_rows.push(s..b.num_gate_rows());
    }
    let next_limbs: CanonicalDigest = next_limbs.into_iter().collect();
    let low_lt = digest_lt_bit_canonical(b, &low_limbs, &nf_limbs);
    let next_lt = digest_lt_bit_canonical(b, &nf_limbs, &next_limbs);
    let is_zero = digest_is_zero_bit(b, next_nf);
    let above = b.hint1(&[is_zero, next_lt], |v| v[0] + v[1] - v[0] * v[1]);
    // −z·lt + z + lt − above = 0.
    gate(
        b,
        -one,
        [one, one, -one, zero],
        zero,
        [is_zero, next_lt, above, above],
    );
    let bit = b.mul(low_lt, above);
    UnspentBitWires {
        low_limbs,
        nf_limbs,
        next_limbs,
        next_canonical_rows,
        low_lt,
        next_lt,
        is_zero,
        above,
        bit,
        rows: start..b.num_gate_rows(),
    }
}

/// The witness wires of the PoQ circuit, in the order of §8.2.
#[derive(Clone, Debug)]
pub struct PoqWitnessWires {
    /// The role flags `[r_c, r_l, r_p]`.
    pub role: [Wire; 3],
    /// `index`.
    pub index: Wire,
    /// `core_sk` (`SE`).
    pub core_sk: Vec<Wire>,
    /// `core_path`: siblings (leaf level up).
    pub core_siblings: Vec<Vec<Wire>>,
    /// `core_path`: selectors.
    pub core_bits: Vec<Wire>,
    /// The `L` limbs of `pol_sl`.
    pub pol_sl: Vec<Wire>,
    /// `nf_key` (`SE`).
    pub nf_key: Vec<Wire>,
    /// `staking_sk` (`SE`).
    pub staking_sk: Vec<Wire>,
    /// The `L` limbs of `value`.
    pub value: Vec<Wire>,
    /// `nonce`.
    pub nonce: Vec<Wire>,
    /// `cm_aged_path`: siblings.
    pub cm_aged_siblings: Vec<Vec<Wire>>,
    /// `cm_aged_path`: selectors.
    pub cm_aged_bits: Vec<Wire>,
    /// `low_nf`.
    pub low_nf: Vec<Wire>,
    /// `next_nf`.
    pub next_nf: Vec<Wire>,
    /// `low_leaf_path`: siblings.
    pub low_leaf_siblings: Vec<Vec<Wire>>,
    /// `low_leaf_path`: selectors.
    pub low_leaf_bits: Vec<Wire>,
    /// `set_aged_path`: siblings.
    pub set_aged_siblings: Vec<Vec<Wire>>,
    /// `set_selectors`.
    pub set_selectors: Vec<Wire>,
    /// `pow_nonce` (`SE`).
    pub pow_nonce: Vec<Wire>,
}

/// The wires of the PoQ circuit (negative tests, costs).
#[derive(Clone, Debug)]
pub struct PoqWires {
    /// Public: `core_quota`.
    pub core_quota: Wire,
    /// Public: `leader_quota`.
    pub leader_quota: Wire,
    /// Public: `pow_quota`.
    pub pow_quota: Wire,
    /// Public: `core_root`.
    pub core_root: Vec<Wire>,
    /// Public: `k_part_one`'s elements (no constraint).
    pub k_part_one: Vec<Wire>,
    /// Public: `k_part_two`'s elements (no constraint).
    pub k_part_two: Vec<Wire>,
    /// Public: `pol_epoch_nonce`.
    pub pol_epoch_nonce: Vec<Wire>,
    /// Public: the limbs of `pol_t0`.
    pub pol_t0: Vec<Wire>,
    /// Public: the limbs of `pol_t1`.
    pub pol_t1: Vec<Wire>,
    /// Public: the `L` limbs of `pol_window_first_slot`.
    pub window_first: Vec<Wire>,
    /// Public: the `L` limbs of `pol_window_last_slot`.
    pub window_last: Vec<Wire>,
    /// Public: `pol_eligible_aged`.
    pub pol_eligible_aged: Vec<Wire>,
    /// Public: the limbs of `pow_blend_difficulty`.
    pub pow_blend_difficulty: Vec<Wire>,
    /// Public output: `key_nullifier`.
    pub key_nullifier: Vec<Wire>,
    /// The witness.
    pub witness: PoqWitnessWires,
    /// The row of each flag's bit constraint.
    pub flag_rows: [usize; 3],
    /// The row of `r_c + r_l + r_p = 1`.
    pub flag_sum_row: usize,
    /// Q1: the range-check rows of each limb of `pol_sl`.
    pub slot_range_rows: Vec<Range<usize>>,
    /// Q1: the range-check rows of each limb of the first window slot.
    pub first_range_rows: Vec<Range<usize>>,
    /// Q1: the range-check rows of each limb of the last window slot.
    pub last_range_rows: Vec<Range<usize>>,
    /// Q1: the chain `first ≤ pol_sl`.
    pub first_le: ChainWires,
    /// Q1: the chain `pol_sl ≤ last`.
    pub last_le: ChainWires,
    /// Q2: the selected quota.
    pub quota: Wire,
    /// Q2: the rows of `index < 2^20`.
    pub index_rows: Range<usize>,
    /// Q2: the rows of `quota < 2^20`.
    pub quota_rows: Range<usize>,
    /// Q2: the rows of `quota − index − 1 < 2^20`.
    pub diff_rows: Range<usize>,
    /// Q3: `zk_id`.
    pub zk_id: HashOut,
    /// Q3: the root of `zk_id`'s path.
    pub core_root_out: HashOut,
    /// Q3: `registered`, the bit `root = core_root`.
    pub registered: DigestEqWires,
    /// Q4: the aged IMT leaf `imt_leaf(low_nf, next_nf)`.
    pub imt_leaf: HashOut,
    /// Q4: `nf_root_aged`, the root of the low leaf's path.
    pub nf_root_aged: HashOut,
    /// Q4: the aged branch.
    pub aged: AgedNoteWires,
    /// Q4: `aged`, the bit `root = pol_eligible_aged`.
    pub aged_eq: DigestEqWires,
    /// Q4: the lottery ticket.
    pub ticket: HashOut,
    /// Q0 (`pol_t0`, `pol_t1`) and Q4's lottery.
    pub lottery: LotteryWires,
    /// Q4: the bit `ticket_int < r`.
    pub wins: Wire,
    /// The gate rows of Q0 (`pol_t0`, `pol_t1`), the lottery and `wins`.
    pub lottery_rows: Range<usize>,
    /// Q4: `nf`.
    pub nf: HashOut,
    /// Q4: the unspent part.
    pub unspent: UnspentBitWires,
    /// Q4: `leader = aged·wins·unspent`.
    pub leader: Wire,
    /// Q5: the PoW ticket.
    pub pow_ticket: HashOut,
    /// Q5: the PoW ticket integer and its canonical digits.
    pub pow_int: TicketWires,
    /// Q5: `pow_blend_difficulty` in multiplication limbs.
    pub difficulty: BigLimbs,
    /// Q0: the chain `pow_blend_difficulty < VRF_order`.
    pub below_difficulty: ChainWires,
    /// Q5: `pow_wins`, the bit `ticket_int < pow_blend_difficulty`.
    pub pow_wins: Wire,
    /// The gate rows of Q0 (`pow_blend_difficulty`) and Q5.
    pub pow_rows: Range<usize>,
    /// The selected key (`SE`).
    pub key: Vec<Wire>,
    /// The selected `x` (`D`).
    pub x: Vec<Wire>,
    /// The gate rows of each element of `x`.
    pub x_rows: Vec<Range<usize>>,
    /// The row of the role check `r_c·registered + r_l·leader + r_p·pow_wins
    /// = 1`.
    pub role_row: usize,
    /// The selection randomness.
    pub selection_randomness: HashOut,
    /// The key nullifier.
    pub key_nullifier_out: HashOut,
    /// The row of each element's equality with the public `key_nullifier`.
    pub key_nullifier_rows: Vec<usize>,
}

/// The PoQ circuit with its wires.
pub struct PoqCircuit<S: AirSuite> {
    /// The circuit.
    pub circuit: Circuit<S>,
    /// Its wires.
    pub wires: PoqWires,
}

/// The PoQ circuit of `S` (module documentation).
pub fn poq_circuit<S: AirSuite>() -> Circuit<S> {
    poq_circuit_wires::<S>().circuit
}

/// The PoQ circuit of `S`, with its wires (module documentation).
pub fn poq_circuit_wires<S: AirSuite>() -> PoqCircuit<S> {
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let k = vrf_limb_count::<S>();
    let quota_bits = QUOTA_BITS as usize;
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let mut b = CircuitBuilder::<S>::new();

    // Public values (O6): §8.1, then §8.3, in the encodings of §2.5.
    let core_quota = b.public(1)[0];
    let leader_quota = b.public(1)[0];
    let pow_quota = b.public(1)[0];
    let core_root = b.public(d);
    let k_part_one = b.public_unconstrained(k_part_elem_count::<S::F>());
    let k_part_two = b.public_unconstrained(k_part_elem_count::<S::F>());
    let pol_epoch_nonce = b.public(d);
    let pol_t0 = b.public(k);
    let pol_t1 = b.public(k);
    let window_first = b.public(l);
    let window_last = b.public(l);
    let pol_eligible_aged = b.public(d);
    let pow_blend_difficulty = b.public(k);
    let key_nullifier = b.public(d);
    debug_assert_eq!(
        b.program.n_public,
        poq_public_layout::<S>().len,
        "the public layout"
    );

    // Witness (§8.2 order).
    let paths = |b: &mut CircuitBuilder<S>, depth: usize| -> Vec<Vec<Wire>> {
        (0..depth).map(|_| witnesses(b, d)).collect()
    };
    let role = [b.witness(), b.witness(), b.witness()];
    let index = b.witness();
    let core_sk = witnesses(&mut b, se);
    let core_siblings = paths(&mut b, CORE_DEPTH);
    let core_bits = witnesses(&mut b, CORE_DEPTH);
    let pol_sl = witnesses(&mut b, l);
    let nf_key = witnesses(&mut b, se);
    let staking_sk = witnesses(&mut b, se);
    let value = witnesses(&mut b, l);
    let nonce = witnesses(&mut b, d);
    let cm_aged_siblings = paths(&mut b, DEPTH);
    let cm_aged_bits = witnesses(&mut b, DEPTH);
    let low_nf = witnesses(&mut b, d);
    let next_nf = witnesses(&mut b, d);
    let low_leaf_siblings = paths(&mut b, DEPTH);
    let low_leaf_bits = witnesses(&mut b, DEPTH);
    let set_aged_siblings = paths(&mut b, DEPTH);
    let set_selectors = witnesses(&mut b, DEPTH);
    let pow_nonce = witnesses(&mut b, se);

    // The role flags: bits, one-hot.
    let (flag_rows, flag_sum_row) = b.scoped(&format!("{RANGES} / role flags"), |b| {
        let flag_rows = role.map(|r| {
            let row = b.num_gate_rows();
            b.assert_bool(r);
            row
        });
        let flag_sum_row = b.num_gate_rows();
        b.assert_lin(&[(one, role[0]), (one, role[1]), (one, role[2])], -one);
        (flag_rows, flag_sum_row)
    });

    // Q1: the slots' limbs below 2^b (O1), first ≤ pol_sl ≤ last.
    let q1 = format!("{RANGES} / Q1");
    let (slot_ranged, slot_range_rows) = b.scoped(&format!("{q1} / pol_sl range"), |b| {
        range_rows(b, &pol_sl, bits)
    });
    let (first_ranged, first_range_rows) = b.scoped(&format!("{q1} / first slot range"), |b| {
        range_rows(b, &window_first, bits)
    });
    let (last_ranged, last_range_rows) = b.scoped(&format!("{q1} / last slot range"), |b| {
        range_rows(b, &window_last, bits)
    });
    let first_le = b.scoped(&format!("{q1} / first ≤ pol_sl"), |b| {
        assert_le(b, &first_ranged, &slot_ranged)
    });
    let last_le = b.scoped(&format!("{q1} / pol_sl ≤ last"), |b| {
        assert_le(b, &slot_ranged, &last_ranged)
    });

    // Q2: index, quota < 2^20, index < quota.
    let q2 = format!("{RANGES} / Q2");
    let start = b.num_gate_rows();
    b.scoped(&format!("{q2} / index < 2^20"), |b| {
        b.range_bits(index, quota_bits);
    });
    let index_rows = start..b.num_gate_rows();
    let quota = b.scoped(&format!("{q2} / quota mux"), |b| {
        mux3(b, role, [core_quota, leader_quota, pow_quota])
    });
    let start = b.num_gate_rows();
    b.scoped(&format!("{q2} / quota < 2^20"), |b| {
        b.range_bits(quota, quota_bits);
    });
    let quota_rows = start..b.num_gate_rows();
    let start = b.num_gate_rows();
    b.scoped(&format!("{q2} / index < quota"), |b| {
        let diff = b.lin(&[(one, quota), (-one, index)], -one);
        b.range_bits(diff, quota_bits);
    });
    let diff_rows = start..b.num_gate_rows();

    // Q3: registered.
    let zk_id = b.scoped(&format!("{KEYS} / Q3 / zk_id"), |b| {
        b.hash(Dst::Kdf, &core_sk)
    });
    let core_root_out = b.scoped(&format!("{MERKLE} / Q3 / core path"), |b| {
        b.merkle_root(&zk_id, &core_siblings, &core_bits)
    });
    let registered = b.scoped(&format!("{MERKLE} / Q3 / registered"), |b| {
        digest_eq_bit_wires(b, &core_root_out.digest, &core_root)
    });

    // Q4: the aged nullifier root (a path follows its leaf: first), the
    // aged branch, the lottery, the unspent part.
    let imt_leaf = b.scoped(&format!("{MERKLE} / Q4 / IMT low leaf"), |b| {
        b.hash(Dst::NullifierImtLeafV1, &[&low_nf[..], &next_nf].concat())
    });
    let nf_root_aged = b.scoped(&format!("{MERKLE} / Q4 / low_leaf path"), |b| {
        b.merkle_root(&imt_leaf, &low_leaf_siblings, &low_leaf_bits)
    });
    let aged = aged_note(
        &mut b,
        &AgedNoteInputs {
            nf_key: &nf_key,
            staking_sk: &staking_sk,
            value: &value,
            nonce: &nonce,
            cm_aged_siblings: &cm_aged_siblings,
            cm_aged_bits: &cm_aged_bits,
            nf_root_aged: &nf_root_aged.digest,
            set_aged_siblings: &set_aged_siblings,
            set_selectors: &set_selectors,
            section: "Q4 aged branch",
        },
    );
    let aged_eq = b.scoped(
        &format!("{MERKLE} / Q4 aged branch / aged root check"),
        |b| digest_eq_bit_wires(b, &aged.root.digest, &pol_eligible_aged),
    );
    let ticket_input = [&pol_epoch_nonce[..], &pol_sl, &aged.cm.digest, &staking_sk].concat();
    let ticket = b.scoped(&format!("{LOTTERY} / Q4 / ticket"), |b| {
        b.hash(Dst::LeadV1, &ticket_input)
    });
    let lottery_start = b.num_gate_rows();
    let (lottery, wins) = b.scoped(&format!("{LOTTERY} / Q4"), |b| {
        let lottery = pol_lottery(b, &value, &pol_t0, &pol_t1, &ticket.digest);
        let wins = b.scoped("wins", |b| {
            wins_bit(b, &lottery.ticket.ticket, &lottery.threshold.r)
        });
        (lottery, wins)
    });
    let lottery_rows = lottery_start..b.num_gate_rows();
    let nf = b.scoped(&format!("{KEYS} / Q4 / nf"), |b| {
        b.hash(Dst::NoteNfV1, &[&aged.cm.digest[..], &nf_key].concat())
    });
    let unspent = b.scoped(&format!("{KEYS} / Q4 / unspent"), |b| {
        unspent_bit(b, &low_nf, &nf.digest, &next_nf)
    });
    let leader = b.scoped(
        &format!("{RANGES} / Q4 / leader = aged·wins·unspent"),
        |b| {
            let aged_wins = b.mul(aged_eq.bit, wins);
            b.mul(aged_wins, unspent.bit)
        },
    );

    // Q0 (pow_blend_difficulty) and Q5.
    let pow_start = b.num_gate_rows();
    let q5 = format!("{POW} / Q5");
    let difficulty = b.scoped(&format!("{q5} / difficulty limbs"), |b| {
        from_encoding(b, &pow_blend_difficulty, bits)
    });
    let below_difficulty = b.scoped(&format!("{q5} / difficulty < VRF order"), |b| {
        assert_below_vrf_order(b, &difficulty)
    });
    let pow_ticket = b.scoped(&format!("{q5} / PoW ticket"), |b| {
        b.hash(Dst::Empty, &[&pow_nonce[..], &pol_epoch_nonce].concat())
    });
    let pow_int = b.scoped(&format!("{q5} / ticket integer"), |b| {
        ticket_int_wires(b, &pow_ticket.digest)
    });
    let pow_wins = b.scoped(&format!("{q5} / wins"), |b| {
        wins_bit(b, &pow_int.ticket, &difficulty)
    });
    let pow_rows = pow_start..b.num_gate_rows();

    // The mux: key and x (the Leader padding the constant 0, O4 (f)).
    let key: Vec<Wire> = b.scoped(&format!("{RANGES} / mux / key"), |b| {
        (0..se)
            .map(|j| mux3(b, role, [core_sk[j], staking_sk[j], pow_nonce[j]]))
            .collect()
    });
    let zero_wire = b.constant(zero);
    let leader_x: Vec<Wire> = pol_sl
        .iter()
        .copied()
        .chain(std::iter::repeat_n(zero_wire, d - l))
        .collect();
    let mut x = Vec::with_capacity(d);
    let mut x_rows = Vec::with_capacity(d);
    b.scoped(&format!("{RANGES} / mux / x"), |b| {
        for e in 0..d {
            let start = b.num_gate_rows();
            x.push(select(b, role[1], leader_x[e], pol_epoch_nonce[e]));
            x_rows.push(start..b.num_gate_rows());
        }
    });

    // The role check: r_c·registered + r_l·leader + r_p·pow_wins = 1.
    let role_row = b.scoped(&format!("{RANGES} / role check"), |b| {
        let t = b.mul(role[0], registered.bit);
        let u = b.hint1(&[t, role[1], leader], |v| v[0] + v[1] * v[2]);
        // r_l·leader + t − u = 0.
        gate(
            b,
            one,
            [zero, zero, one, -one],
            zero,
            [role[1], leader, t, u],
        );
        let role_row = b.num_gate_rows();
        // r_p·pow_wins + u − 1 = 0.
        gate(
            b,
            one,
            [zero, zero, one, zero],
            -one,
            [role[2], pow_wins, u, u],
        );
        role_row
    });

    // The key nullifier (§8.4).
    let kn = format!("{KEYS} / key nullifier");
    let sr_input = [&key[..], &[index], &x].concat();
    let selection_randomness = b.scoped(&format!("{kn} / selection randomness"), |b| {
        b.hash(Dst::SelectionRandomnessV1, &sr_input)
    });
    let key_nullifier_out = b.scoped(&format!("{kn} / key_nullifier"), |b| {
        b.hash(Dst::KeyNullifierV1, &selection_randomness.digest)
    });
    let start = b.num_gate_rows();
    b.scoped(&format!("{kn} / output check"), |b| {
        crate::gadgets::assert_digest_eq(b, &key_nullifier_out.digest, &key_nullifier);
    });
    let key_nullifier_rows: Vec<usize> = (start..b.num_gate_rows()).collect();
    debug_assert_eq!(key_nullifier_rows.len(), d, "one gate per element");

    PoqCircuit {
        circuit: b.build(),
        wires: PoqWires {
            core_quota,
            leader_quota,
            pow_quota,
            core_root,
            k_part_one,
            k_part_two,
            pol_epoch_nonce,
            pol_t0,
            pol_t1,
            window_first,
            window_last,
            pol_eligible_aged,
            pow_blend_difficulty,
            key_nullifier,
            witness: PoqWitnessWires {
                role,
                index,
                core_sk,
                core_siblings,
                core_bits,
                pol_sl,
                nf_key,
                staking_sk,
                value,
                nonce,
                cm_aged_siblings,
                cm_aged_bits,
                low_nf,
                next_nf,
                low_leaf_siblings,
                low_leaf_bits,
                set_aged_siblings,
                set_selectors,
                pow_nonce,
            },
            flag_rows,
            flag_sum_row,
            slot_range_rows,
            first_range_rows,
            last_range_rows,
            first_le,
            last_le,
            quota,
            index_rows,
            quota_rows,
            diff_rows,
            zk_id,
            core_root_out,
            registered,
            imt_leaf,
            nf_root_aged,
            aged,
            aged_eq,
            ticket,
            lottery,
            wins,
            lottery_rows,
            nf,
            unspent,
            leader,
            pow_ticket,
            pow_int,
            difficulty,
            below_difficulty,
            pow_wins,
            pow_rows,
            key,
            x,
            x_rows,
            role_row,
            selection_randomness,
            key_nullifier_out,
            key_nullifier_rows,
        },
    }
}

/// Why [`prove_poq`] produced no proof; `P` is the prover's error (prover
/// A's zero-knowledge wrappers, `pq_prover::statements`, use
/// `pq_prover::ZkProveError`).
#[derive(Debug)]
pub enum PoqProveError<P = ProveError> {
    /// A public input has no encoding (a digest of another length).
    Malformed(PublicEncodingError),
    /// The instance violates the statement (`check_poq`).
    Statement(PoqViolation),
    /// The prover failed.
    Prove(P),
}

/// Why [`verify_poq`] rejected a proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PoqVerifyError {
    /// A public input or the output has no encoding (an `Err`, never a
    /// panic).
    Malformed(PublicEncodingError),
    /// The circuit's verifier rejected the proof.
    Verify(VerifyError),
}

/// The public values of a PoQ instance and its output.
pub type PoqInstance<F> = super::Instance<F, Digest<F>>;

/// The public values of a PoQ instance and its output: the encoding checks
/// and `check_poq` before any proof.
pub fn poq_instance<S: AirSuite, P>(
    public: &PoqPublic<S::F>,
    witness: &PoqWitness<S::F>,
) -> Result<PoqInstance<S::F>, PoqProveError<P>> {
    check_poq_public_digests::<S>(public).map_err(PoqProveError::Malformed)?;
    let key_nullifier = check_poq::<S>(public, witness).map_err(PoqProveError::Statement)?;
    let publics =
        poq_public_values::<S>(public, &key_nullifier).map_err(PoqProveError::Malformed)?;
    Ok((publics, key_nullifier))
}

/// The PoQ circuit of `S` with its prover data and verifier key under one
/// configuration, built once ([`Prepared`]): repeated proofs and
/// verifications pay no circuit build and no preprocessed commitment. One
/// circuit serves every role (the role is witness data).
pub struct PreparedPoq<S: AirSuite, SC: CircuitConfig<S>>(Prepared<S, SC>);

impl<S: AirSuite, SC: CircuitConfig<S>> PreparedPoq<S, SC> {
    /// The circuit ([`poq_circuit`]) under `config`.
    pub fn new(config: SC) -> Result<Self, ProveError> {
        Prepared::new(poq_circuit::<S>(), config).map(Self)
    }

    /// The prepared circuit.
    pub fn prepared(&self) -> &Prepared<S, SC> {
        &self.0
    }

    /// [`prove_poq`] with the prepared circuit.
    pub fn prove(
        &self,
        public: &PoqPublic<S::F>,
        witness: &PoqWitness<S::F>,
    ) -> Result<(Proof<SC>, Digest<S::F>), PoqProveError> {
        let (publics, key_nullifier) = poq_instance::<S, _>(public, witness)?;
        let proof = self
            .0
            .prove(&publics, &poq_witness::<S>(witness))
            .map_err(PoqProveError::Prove)?;
        Ok((proof, key_nullifier))
    }

    /// [`verify_poq`] with the prepared verifier key.
    pub fn verify(
        &self,
        public: &PoqPublic<S::F>,
        key_nullifier: &Digest<S::F>,
        proof: &Proof<SC>,
    ) -> Result<(), PoqVerifyError> {
        let publics =
            poq_public_values::<S>(public, key_nullifier).map_err(PoqVerifyError::Malformed)?;
        self.0
            .verify(&publics, proof)
            .map_err(PoqVerifyError::Verify)
    }
}

/// A proof of the PoQ statement for `public` and `witness`, with its output
/// `key_nullifier` (`check_poq`'s); the public values [`poq_public_values`],
/// the witness [`poq_witness`]. A public digest of another length is
/// [`PoqProveError::Malformed`]; a witness of another shape panics (spec
/// §8.2: it is not a witness of the statement). One-shot: it builds the
/// circuit and its prover data on every call; [`PreparedPoq`] builds them
/// once.
pub fn prove_poq<S: AirSuite, SC: CircuitConfig<S>>(
    config: &SC,
    public: &PoqPublic<S::F>,
    witness: &PoqWitness<S::F>,
) -> Result<(Proof<SC>, Digest<S::F>), PoqProveError> {
    let (publics, key_nullifier) = poq_instance::<S, _>(public, witness)?;
    let proof = poq_circuit::<S>()
        .prove(config, &publics, &poq_witness::<S>(witness))
        .map_err(PoqProveError::Prove)?;
    Ok((proof, key_nullifier))
}

/// Verifies a PoQ proof of `public` with the output `key_nullifier`.
/// Malformed input — a digest of another length, a constant or difficulty
/// with no encoding, a quota `≥ p` — is an `Err`, never a panic. One-shot,
/// as [`prove_poq`]: [`PreparedPoq::verify`] reuses the key.
pub fn verify_poq<S: AirSuite, SC: CircuitConfig<S>>(
    config: &SC,
    public: &PoqPublic<S::F>,
    key_nullifier: &Digest<S::F>,
    proof: &Proof<SC>,
) -> Result<(), PoqVerifyError> {
    let publics =
        poq_public_values::<S>(public, key_nullifier).map_err(PoqVerifyError::Malformed)?;
    poq_circuit::<S>()
        .verify(config, &publics, proof)
        .map_err(PoqVerifyError::Verify)
}
