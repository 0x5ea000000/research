//! PoQ's negatives (`tests/poq.rs`, spec §8, §2.6 O1, O3, O4, O5).
//!
//! - Boundaries: `pol_sl` equal to the first and to the
//!   last window slot, `index = quota − 1`, the quotas of the other roles
//!   unconstrained (`< p` only, Q0): accepted; N1e `index = quota`, a
//!   selected quota of `2^20`: rejected. A PoW ticket integer equal to the
//!   difficulty loses, one below it wins (N3c, Q5).
//! - Non-canonical slot limbs: the limbs `(v_0 + 2^b, v_1 − 1, …)` of `pol_sl`, with a window they
//!   pass by the borrow chains alone (shown on the chains): rejected by the
//!   limb range checks. A window slot with a limb `≥ 2^b` (the same
//!   integer): rejected (O1).
//! - Role flags: two flags set, none, or a flag 2 (the sum kept 1):
//!   rejected. The mix attack (`(1, 1, −1)` on a Core instance, one case per
//!   flag position and `(1, a, −a)`: the role check holds, the key is free)
//!   is rejected by exactly the non-bit flag's bit constraint.
//! - N1a (Q4's unspent part), N1b on the PoW ticket, N1c (`pol_t0`,
//!   `pol_t1`, `pow_blend_difficulty` equal to `VRF_order`), N1d at both
//!   comparisons of Q4; N3a at Q4's lottery.
//! - N4: one padding element of the Leader `x` (the mux output overridden;
//!   the absorbed lane changed), one tail lane of the key nullifier and of
//!   the PoW ticket (Goldilocks; none on KoalaBear).
//! - N5a: `core_root` (Q3) and `pol_eligible_aged` (Q4) differing from the
//!   computed root in the last, and in the first, element.

use std::sync::Arc;

use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, PermutationAir, PermutationWitness};
use pq_primitives::{
    Digest, Dst, Limbs, MerklePath, imt_leaf, limb_layout, lottery_constants, path_root,
    ticket_int, vrf_order, wins,
};
use pq_statements::notes::{
    eligible_leaf, lottery_ticket, note_commitment, note_nullifier, public_key,
};
use pq_statements::poq::{
    PoqPublic, PoqViolation, PoqWitness, QUOTA_BITS, QuotaRole, build_poq, check_poq,
};
use pq_statements::random::random_elems;
use rand::SeedableRng;
use rand::rngs::SmallRng;

use super::{
    Case, CircuitRef, Mutation, Verdict, alias_bound, container_limbs, down, first_perm,
    forged_residue_overrides, is_goldilocks, last_chain_row, perm_witness, rows_of, up, value,
};
use crate::gadgets::{RangedLimbs, assert_le, mul_limb_bits};
use crate::statements::encoding::{poq_public_layout, poq_public_values, poq_witness};
use crate::statements::poq::{PoqCircuit, poq_circuit_wires, unspent_bit};
use crate::{CheckError, Circuit, CircuitBuilder, HashOut, Trace, Wire};

impl<S: AirSuite> AsRef<Circuit<S>> for PoqCircuit<S> {
    fn as_ref(&self) -> &Circuit<S> {
        &self.circuit
    }
}

/// The three roles.
pub const ROLES: [QuotaRole; 3] = [QuotaRole::Core, QuotaRole::Leader, QuotaRole::Pow];

/// A public instance and its witness.
pub type Instance<S> = (
    PoqPublic<<S as pq_primitives::Suite>::F>,
    PoqWitness<<S as pq_primitives::Suite>::F>,
);

/// PoQ's negatives, in `tests/poq.rs` order.
pub(super) fn negatives<S: AirSuite>() -> Vec<Mutation<S>> {
    let m = |name, cases| Mutation {
        name,
        statement: "poq",
        cases,
    };
    vec![
        m("poq/boundaries", boundaries::<S> as fn() -> Vec<Case<S>>),
        m("poq/pow_difficulty_strict", pow_difficulty_strict::<S>),
        m(
            "poq/non_canonical_slot_limbs_rejected",
            non_canonical_slot_limbs_rejected::<S>,
        ),
        m(
            "poq/window_slot_limbs_ranged",
            window_slot_limbs_ranged::<S>,
        ),
        m("poq/role_flags", role_flags::<S>),
        m("poq/role_flag_mix_rejected", role_flag_mix_rejected::<S>),
        m(
            "poq/public_at_vrf_order_rejected",
            public_at_vrf_order_rejected::<S>,
        ),
        m(
            "poq/spent_note_aliased_next_rejected",
            spent_note_aliased_next_rejected::<S>,
        ),
        m("poq/later_index_rejected", later_index_rejected::<S>),
        m(
            "poq/pow_ticket_element_plus_p_rejected",
            pow_ticket_element_plus_p_rejected::<S>,
        ),
        m("poq/forged_residue_rejected", forged_residue_rejected::<S>),
        m("poq/leader_padding_rejected", leader_padding_rejected::<S>),
        m(
            "poq/key_nullifier_tail_lane_rejected",
            key_nullifier_tail_lane_rejected::<S>,
        ),
        m(
            "poq/pow_ticket_tail_lane_rejected",
            pow_ticket_tail_lane_rejected::<S>,
        ),
        m(
            "poq/core_root_element_rejected",
            core_root_element_rejected::<S>,
        ),
        m(
            "poq/aged_root_element_rejected",
            aged_root_element_rejected::<S>,
        ),
    ]
}

/// An honest instance of `role` (`build_poq`).
pub fn instance<S: AirSuite>(seed: u64, role: QuotaRole) -> Instance<S> {
    build_poq::<S>(&mut SmallRng::seed_from_u64(seed), role)
}

/// The quota of `role`.
pub fn quota_of<F>(p: &PoqPublic<F>, role: QuotaRole) -> u32 {
    match role {
        QuotaRole::Core => p.core_quota,
        QuotaRole::Leader => p.leader_quota,
        QuotaRole::Pow => p.pow_quota,
    }
}

/// The note commitment of the PoL branch.
pub fn note_cm<S: AirSuite>(w: &PoqWitness<S::F>) -> Digest<S::F> {
    let pk = public_key::<S>(&w.pol.nf_key);
    let stake_pk = public_key::<S>(&w.pol.staking_sk);
    note_commitment::<S>(w.pol.value, &w.pol.nonce, &pk, &stake_pk)
}

/// The note nullifier of the PoL branch.
pub fn note_nf<S: AirSuite>(w: &PoqWitness<S::F>) -> Digest<S::F> {
    note_nullifier::<S>(&note_cm::<S>(w), &w.pol.nf_key)
}

/// The lottery ticket of the PoL branch.
pub fn ticket<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> Digest<S::F> {
    lottery_ticket::<S>(
        &p.pol_epoch_nonce,
        w.pol.pol_sl,
        &note_cm::<S>(w),
        &w.pol.staking_sk,
    )
}

/// The PoW ticket (§8.4).
pub fn pow_ticket<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> Digest<S::F> {
    S::hash(
        Dst::Empty,
        &[&w.pow_nonce[..], &p.pol_epoch_nonce.0].concat(),
    )
}

/// The aged eligible root the PoL branch proves (§8.4 "aged"): the public
/// `pol_eligible_aged` that makes Q4's root comparison hold for it.
pub fn aged_root<S: AirSuite>(w: &PoqWitness<S::F>) -> Digest<S::F> {
    let pol = &w.pol;
    let nf_root = path_root::<S>(
        &imt_leaf::<S>(&pol.low_leaf_nf, &pol.low_leaf_next_nf),
        &pol.low_leaf_path,
    );
    let cm_root = path_root::<S>(&note_cm::<S>(w), &pol.cm_aged_path);
    let leaf = eligible_leaf::<S>(&cm_root, &nf_root);
    let path = MerklePath {
        nodes: pol.set_aged_path.clone(),
        selectors: pol.set_selectors.clone(),
    };
    path_root::<S>(&leaf, &path)
}

/// The role's key and `x` (§8.4).
pub fn key_and_x<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> (Vec<S::F>, Vec<S::F>) {
    let key = match w.role {
        QuotaRole::Core => w.core_sk.clone(),
        QuotaRole::Leader => w.pol.staking_sk.clone(),
        QuotaRole::Pow => w.pow_nonce.clone(),
    };
    let x = match w.role {
        QuotaRole::Leader => {
            let mut x = Limbs::<S::F>::from_u64(w.pol.pol_sl).0;
            x.resize(S::DIGEST_LEN, S::F::ZERO);
            x
        }
        _ => p.pol_epoch_nonce.0.clone(),
    };
    (key, x)
}

/// The selection randomness of `key ‖ [index] ‖ x`.
pub fn selection_randomness<S: AirSuite>(key: &[S::F], index: S::F, x: &[S::F]) -> Digest<S::F> {
    S::hash(Dst::SelectionRandomnessV1, &[key, &[index], x].concat())
}

/// The key nullifier the statement derives from `p`, `w` (§8.4), with no
/// constraint checked: what a cheating prover publishes with its witness.
pub fn key_nullifier_unchecked<S: AirSuite>(
    p: &PoqPublic<S::F>,
    w: &PoqWitness<S::F>,
) -> Digest<S::F> {
    let (key, x) = key_and_x::<S>(p, w);
    let sr = selection_randomness::<S>(&key, S::F::from_u32(w.index), &x);
    S::hash(Dst::KeyNullifierV1, &sr.0)
}

/// The public values (with the unchecked key nullifier) and witness.
pub fn io<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> [Vec<S::F>; 2] {
    let kn = key_nullifier_unchecked::<S>(p, w);
    [
        poq_public_values::<S>(p, &kn).expect("encodable"),
        poq_witness::<S>(w),
    ]
}

/// The single-wire sweep of PoQ, on a Leader instance.
pub fn sweep<S: AirSuite>() -> Vec<Case<S>> {
    let t: CircuitRef<S> = Arc::new(poq_circuit_wires::<S>());
    let (p, w) = instance::<S>(5, QuotaRole::Leader);
    let [publics, witness] = io::<S>(&p, &w);
    super::sweep(&t, &publics, &witness)
}

/// The permutations of a sponge call (`perms[first..first + n]`) with lane
/// `lane` of permutation `first + j` (input and absorbed cell) increased by
/// `delta`, every later permutation of the call re-chained from the changed
/// state (its absorbed block kept): as a prover would recompute a hash with
/// that lane free. Returns the call's permutations and its new digest.
fn tampered_call<S: AirSuite>(
    honest: &[PermutationWitness<S::F>],
    (first, n): (usize, usize),
    j: usize,
    lane: usize,
    delta: u64,
) -> (Vec<PermutationWitness<S::F>>, Vec<S::F>) {
    let mut perms = honest[first..first + n].to_vec();
    perms[j].input[lane] += S::F::from_u64(delta);
    perms[j].absorbed[lane] += S::F::from_u64(delta);
    for i in j + 1..n {
        let mut state = perms[i - 1].input.clone();
        S::permute(&mut state);
        for (s, &a) in state.iter_mut().zip(&perms[i].absorbed) {
            *s += a;
        }
        perms[i].input = state;
    }
    let mut state = perms[n - 1].input.clone();
    S::permute(&mut state);
    let digest = state[S::DIGEST_LEN..2 * S::DIGEST_LEN].to_vec();
    (perms, digest)
}

/// The trace with sponge call `call`'s permutation `j` changed in `lane` by
/// the least `δ ≥ 1` whose digest `accept`s (a prover grinding the lane),
/// the new digest carried into the call's digest wires and, by `publish`,
/// into `publics` (which it may edit).
#[allow(clippy::too_many_arguments)]
fn lane_tampered<S: AirSuite>(
    t: &PoqCircuit<S>,
    publics: &mut [S::F],
    witness: &[S::F],
    call: &HashOut,
    j: usize,
    lane: usize,
    accept: impl Fn(&[S::F]) -> bool,
    publish: impl Fn(&mut [S::F], &[S::F]),
) -> Trace<S::F> {
    let honest = perm_witness(&t.circuit, publics, witness);
    let first = first_perm(&t.circuit, call.call());
    let n = t.circuit.hash_schedule()[call.call()].permutations::<S>();
    let (perms, digest) = (1u64..)
        .map(|delta| tampered_call::<S>(&honest, (first, n), j, lane, delta))
        .find(|(_, d)| accept(d))
        .expect("a δ");
    publish(publics, &digest);
    let overrides: Vec<(Wire, S::F)> = call.digest.iter().copied().zip(digest).collect();
    t.circuit
        .trace_with_overrides_and_hash_witness(publics, witness, &overrides, |ps| {
            ps[first..first + n].clone_from_slice(&perms);
        })
        .expect("trace")
}

/// Boundaries: `pol_sl` equal to the first, then the last, window slot;
/// `index = quota − 1`; the other roles' quotas at `p − 1` (only `< p`, Q0):
/// accepted. N1e `index = quota` and a selected quota of `2^20`: rejected
/// by Q2's range checks.
fn boundaries<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let mut cases = Vec::new();
    let mut ok = |p: &PoqPublic<S::F>, w: &PoqWitness<S::F>, what: String| {
        check_poq::<S>(p, w).unwrap_or_else(|e| panic!("{what}: {e}"));
        let [publics, witness] = io::<S>(p, w);
        cases.push(Case::with_overrides(
            what,
            &c,
            &publics,
            &witness,
            &[],
            Verdict::Accepted,
        ));
    };
    let mut rejected = Vec::new();
    for (i, role) in ROLES.into_iter().enumerate() {
        let (p, w) = instance::<S>(100 + i as u64, role);
        let mut q = p.clone();
        q.pol_window_first_slot = w.pol.pol_sl;
        ok(&q, &w, format!("{role:?}: pol_sl = first"));
        let mut q = p.clone();
        q.pol_window_last_slot = w.pol.pol_sl;
        ok(&q, &w, format!("{role:?}: pol_sl = last"));
        let mut v = w.clone();
        v.index = quota_of(&p, role) - 1;
        ok(&p, &v, format!("{role:?}: index = quota − 1"));
        let mut q = p.clone();
        let big = u32::try_from(S::F::ORDER_U64 - 1).unwrap_or(u32::MAX);
        for r in ROLES.into_iter().filter(|&r| r != role) {
            match r {
                QuotaRole::Core => q.core_quota = big,
                QuotaRole::Leader => q.leader_quota = big,
                QuotaRole::Pow => q.pow_quota = big,
            }
        }
        ok(&q, &w, format!("{role:?}: the other quotas at p − 1 (u32)"));

        // N1e: index = quota.
        let mut v = w.clone();
        v.index = quota_of(&p, role);
        assert_eq!(check_poq::<S>(&p, &v), Err(PoqViolation::IndexOverQuota));
        let [publics, witness] = io::<S>(&p, &v);
        rejected.push(Case::with_overrides(
            format!("{role:?}: N1e: index = quota"),
            &c,
            &publics,
            &witness,
            &[],
            Verdict::ConstraintIn(t.wires.diff_rows.clone()),
        ));

        // The selected quota 2^20, index below it.
        let mut q = p.clone();
        match role {
            QuotaRole::Core => q.core_quota = 1 << QUOTA_BITS,
            QuotaRole::Leader => q.leader_quota = 1 << QUOTA_BITS,
            QuotaRole::Pow => q.pow_quota = 1 << QUOTA_BITS,
        }
        assert_eq!(check_poq::<S>(&q, &w), Err(PoqViolation::IndexOverQuota));
        // Its bytes (0, 0, 16) satisfy the sum gate; the top byte's range
        // check (2^4 · 16 = 256) is the only failure.
        let [publics, witness] = io::<S>(&q, &w);
        rejected.push(
            Case::with_overrides(
                format!("{role:?}: quota = 2^20"),
                &c,
                &publics,
                &witness,
                &[],
                Verdict::Rejected(CheckError::Byte),
            )
            .constraints(Verdict::Accepted),
        );
    }
    cases.extend(rejected);
    cases
}

/// N3c at Q5: `pow_blend_difficulty` equal to the PoW ticket integer loses
/// (strict); one above it wins.
fn pow_difficulty_strict<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (p, w) = instance::<S>(150, QuotaRole::Pow);
    let ticket = ticket_int::<S>(&pow_ticket::<S>(&p, &w));
    let mut q = p.clone();
    q.pow_blend_difficulty = &ticket + 1u8;
    check_poq::<S>(&q, &w).expect("ticket_int < difficulty: wins");
    let [publics, witness] = io::<S>(&q, &w);
    let mut cases = vec![Case::with_overrides(
        "difficulty = ticket + 1",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::Accepted,
    )];
    q.pow_blend_difficulty = ticket;
    assert_eq!(check_poq::<S>(&q, &w), Err(PoqViolation::PowNotWinning));
    let [publics, witness] = io::<S>(&q, &w);
    cases.push(Case::with_overrides(
        "difficulty = ticket",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::constraint(t.wires.role_row),
    ));
    cases
}

/// Non-canonical slot limbs: `pol_sl = v_0 + 2^b·v_1` (`v_1 = 5`, `v_0 = 100`) in the window
/// `[pol_sl − v_0 − 1, pol_sl + 1]`, whose first slot has the low limb
/// `2^b − 1 > v_0`. The limbs `(v_0 + 2^b, v_1 − 1, …)` (the same integer)
/// pass both borrow chains of Q1 (shown on the chains alone), so only the
/// limb range checks reject them: their first failure is limb 0's range
/// check. Core role: the Leader branch takes the slot as data only.
fn non_canonical_slot_limbs_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let (v0, v1) = (100u64, 5u64);
    let slot = v0 + (v1 << bits);
    let (mut p, mut w) = instance::<S>(200, QuotaRole::Core);
    w.pol.pol_sl = slot;
    p.pol_window_first_slot = slot - v0 - 1;
    p.pol_window_last_slot = slot + 1;
    check_poq::<S>(&p, &w).expect("the honest slot is in the window");
    let [publics, witness] = io::<S>(&p, &w);
    let mut cases = vec![Case::with_overrides(
        "the honest slot",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::Accepted,
    )];

    let mut alias = Limbs::<S::F>::from_u64(slot).0;
    alias[0] += S::F::from_u64(1 << bits);
    alias[1] -= S::F::ONE;
    assert_eq!(alias.len(), l);
    // The two chains alone (their operands taken as ranged, unchecked)
    // accept the alias.
    let mut b = CircuitBuilder::<S>::new();
    let mut limbs = || {
        let w: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
        RangedLimbs::assume_ranged(&w, bits)
    };
    let (first, sl, last) = (limbs(), limbs(), limbs());
    assert_le(&mut b, &first, &sl);
    assert_le(&mut b, &sl, &last);
    let chains: CircuitRef<S> = Arc::new(b.build());
    let chain_witness = [
        Limbs::<S::F>::from_u64(p.pol_window_first_slot).0,
        alias.clone(),
        Limbs::<S::F>::from_u64(p.pol_window_last_slot).0,
    ]
    .concat();
    cases.push(Case::with_overrides(
        "the borrow chains alone accept the alias",
        &chains,
        &[],
        &chain_witness,
        &[],
        Verdict::Accepted,
    ));
    // The circuit: limb 0 is not below 2^b.
    let overrides: Vec<(Wire, S::F)> = t.wires.witness.pol_sl.iter().copied().zip(alias).collect();
    cases.push(Case::with_overrides(
        "pol_sl limb 0",
        &c,
        &publics,
        &witness,
        &overrides,
        Verdict::ConstraintIn(t.wires.slot_range_rows[0].clone()),
    ));
    cases
}

/// O1: a window slot is a 64-bit integer, every limb `< 2^b`. The first
/// (then the last) slot written `(s_0 + 2^b, s_1 − 1, …)`, the same
/// integer: rejected by its limb 0's range check.
fn window_slot_limbs_ranged<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (_, bits) = limb_layout::<S::F>();
    let layout = poq_public_layout::<S>();
    let (p, w) = instance::<S>(210, QuotaRole::Core);
    let mut cases = Vec::new();
    for (what, range, rows, slot) in [
        (
            "first",
            &layout.pol_window_first_slot,
            &t.wires.first_range_rows,
            p.pol_window_first_slot,
        ),
        (
            "last",
            &layout.pol_window_last_slot,
            &t.wires.last_range_rows,
            p.pol_window_last_slot,
        ),
    ] {
        assert!(slot >> bits >= 1, "a slot with a non-zero limb 1");
        let [mut publics, witness] = io::<S>(&p, &w);
        publics[range.start] += S::F::from_u64(1 << bits);
        publics[range.start + 1] -= S::F::ONE;
        cases.push(Case::with_overrides(
            format!("{what} window slot limb 0"),
            &c,
            &publics,
            &witness,
            &[],
            Verdict::ConstraintIn(rows[0].clone()),
        ));
    }
    cases
}

/// The role flags are bits summing to 1: two flags set, none, or a flag 2
/// with another `−1` (the sum kept 1), each rejected by its flag constraint,
/// the first failing constraint of the trace (later rows fail too: the
/// role check and the key nullifier follow the cheating flags; the
/// mix-attack mutation isolates the flag constraints). Quotas `3000, 2000,
/// 1000` and `index = 500` keep the muxed quota of every case but "none"
/// in `(index, 2^20)`; with no flag the muxed quota is 0 and Q2's range
/// check fails too (the byte bus, checked first).
fn role_flags<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (mut p, mut w) = instance::<S>(300, QuotaRole::Core);
    (p.core_quota, p.leader_quota, p.pow_quota) = (3000, 2000, 1000);
    w.index = 500;
    check_poq::<S>(&p, &w).expect("honest");
    let [publics, witness] = io::<S>(&p, &w);
    let flags = t.wires.witness.role;
    let set = |v: [S::F; 3]| -> Vec<(Wire, S::F)> { flags.into_iter().zip(v).collect() };
    let (one, zero, two, minus) = (S::F::ONE, S::F::ZERO, S::F::TWO, S::F::NEG_ONE);
    let mut cases = Vec::new();
    for (v, row, byte, what) in [
        ([one, one, zero], t.wires.flag_sum_row, false, "two flags"),
        ([zero, zero, zero], t.wires.flag_sum_row, true, "no flag"),
        (
            [one, zero, one],
            t.wires.flag_sum_row,
            false,
            "Core and Pow",
        ),
        (
            [two, minus, zero],
            t.wires.flag_rows[0],
            false,
            "r_c = 2, r_l = −1",
        ),
        (
            [zero, two, minus],
            t.wires.flag_rows[1],
            false,
            "r_l = 2, r_p = −1",
        ),
        (
            [two, zero, minus],
            t.wires.flag_rows[0],
            false,
            "r_c = 2, r_p = −1",
        ),
    ] {
        let expected = if byte {
            Verdict::Rejected(CheckError::Byte)
        } else {
            Verdict::constraint(row)
        };
        // The first failing constraint is the flag's.
        cases.push(
            Case::with_overrides(what, &c, &publics, &witness, &set(v), expected)
                .constraints(Verdict::constraint(row)),
        );
    }
    cases
}

/// The role-flag mix attack: flags summing to 1 with one of them not a bit,
/// chosen so that the role check holds — e.g. `(1, 1, −1)` on a Core
/// instance (`registered = 1`, `leader = pow_wins = 0`), whose key
/// `core_sk + staking_sk − pow_nonce` is free (`staking_sk`, `pow_nonce` are
/// any witness): unlimited key nullifiers for one registered key. Each case
/// publishes the key nullifier its cheating key and `x` give (read from the
/// trace), so that Q2, the role check and the key-nullifier equality all
/// hold (checked on the cells), and only the bit constraint of the non-bit
/// flag rejects it: `check` and `constraints_hold` fail exactly on its row.
/// One case per flag position, and the general `(1, a, −a)`.
fn role_flag_mix_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let layout = poq_public_layout::<S>();
    let flags = t.wires.witness.role;
    let (one, minus) = (S::F::ONE, S::F::NEG_ONE);
    let a = S::F::from_u64(5);
    let mix = [
        (
            QuotaRole::Core,
            (4000, 2000, 1000),
            [one, one, minus],
            2,
            "(1, 1, −1), Core",
        ),
        (
            QuotaRole::Core,
            (4000, 2000, 1000),
            [one, minus, one],
            1,
            "(1, −1, 1), Core",
        ),
        (
            QuotaRole::Pow,
            (1000, 2000, 4000),
            [minus, one, one],
            0,
            "(−1, 1, 1), Pow",
        ),
        (
            QuotaRole::Core,
            (4000, 2000, 1000),
            [one, a, -a],
            1,
            "(1, 5, −5), Core",
        ),
    ];
    let mut cases = Vec::new();
    // One instance per case: seeds 310, 311, 312, 313.
    for (seed, (role, quotas, v, i, what)) in (310..).zip(mix) {
        let (mut p, mut w) = instance::<S>(seed, role);
        (p.core_quota, p.leader_quota, p.pow_quota) = quotas;
        w.index = 500;
        let honest_kn = check_poq::<S>(&p, &w).expect("honest");
        let [mut publics, witness] = io::<S>(&p, &w);
        let overrides: Vec<(Wire, S::F)> = flags.into_iter().zip(v).collect();
        // The cheating key and x, from the trace; their key nullifier.
        let trace = t
            .circuit
            .trace_with_overrides(&publics, &witness, &overrides)
            .expect("trace");
        let cells = |ws: &[Wire]| -> Vec<S::F> {
            ws.iter().map(|&x| value(&t.circuit, &trace, x)).collect()
        };
        let index = value(&t.circuit, &trace, t.wires.witness.index);
        let sr = selection_randomness::<S>(&cells(&t.wires.key), index, &cells(&t.wires.x));
        let kn = S::hash(Dst::KeyNullifierV1, &sr.0);
        assert_ne!(kn, honest_kn, "{what}: a fresh key nullifier");
        publics[layout.key_nullifier.clone()].copy_from_slice(&kn.0);
        let trace = t
            .circuit
            .trace_with_overrides(&publics, &witness, &overrides)
            .expect("trace");
        let cells = |ws: &[Wire]| -> Vec<S::F> {
            ws.iter().map(|&x| value(&t.circuit, &trace, x)).collect()
        };
        // Every other part holds: the role check and the key nullifier.
        let bits = cells(&[t.wires.registered.bit, t.wires.leader, t.wires.pow_wins]);
        let check: S::F = v.iter().zip(&bits).map(|(&r, &b)| r * b).sum();
        assert_eq!(check, one, "{what}: the role check holds");
        assert_eq!(cells(&t.wires.key_nullifier_out.digest), kn.0, "{what}");
        let quota = value(&t.circuit, &trace, t.wires.quota).as_canonical_u64();
        assert!((501..1 << QUOTA_BITS).contains(&quota), "{what}: Q2 holds");
        let row = t.wires.flag_rows[i];
        cases.push(
            Case::with_overrides(
                what,
                &c,
                &publics,
                &witness,
                &overrides,
                Verdict::constraint(row),
            )
            .constraints(Verdict::constraint(row)),
        );
    }
    cases
}

/// N1c (Q0): `pol_t0`, `pol_t1`, then `pow_blend_difficulty` equal to
/// `VRF_order`, limbs in range: rejected by its chain `< VRF_order`, for
/// every role.
fn public_at_vrf_order_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let mut cases = Vec::new();
    for (i, role) in ROLES.into_iter().enumerate() {
        let (p, w) = instance::<S>(400 + i as u64, role);
        for (which, chain) in [
            (0, &t.wires.lottery.below_t0),
            (1, &t.wires.lottery.below_t1),
            (2, &t.wires.below_difficulty),
        ] {
            let mut q = p.clone();
            match which {
                0 => q.pol_t0 = vrf_order::<S>(),
                1 => q.pol_t1 = vrf_order::<S>(),
                _ => q.pow_blend_difficulty = vrf_order::<S>(),
            }
            assert_eq!(check_poq::<S>(&q, &w), Err(PoqViolation::PublicOutOfRange));
            let [publics, witness] = io::<S>(&q, &w);
            cases.push(Case::with_overrides(
                format!("{role:?}: constant {which} = VRF_order"),
                &c,
                &publics,
                &witness,
                &[],
                Verdict::constraint(last_chain_row(&t.circuit, chain)),
            ));
        }
    }
    cases
}

/// `w` with the low leaf `(low_nf, next_nf)` and `pol_eligible_aged` the
/// root it proves (Q4's root comparison holds; an aged IMT that does not
/// keep the invariants of §5.3, which the circuit does not check).
fn with_low_leaf<S: AirSuite>(
    p: &PoqPublic<S::F>,
    w: &PoqWitness<S::F>,
    low_nf: Digest<S::F>,
    next_nf: Digest<S::F>,
) -> Instance<S> {
    let mut w = w.clone();
    w.pol.low_leaf_nf = low_nf;
    w.pol.low_leaf_next_nf = next_nf;
    let mut p = p.clone();
    p.pol_eligible_aged = aged_root::<S>(&w);
    (p, w)
}

/// A Leader instance whose nullifier has `nf_0, nf_1 ∉ {0, p − 1}`.
fn interior_leader<S: AirSuite>(from: u64) -> Instance<S> {
    (from..)
        .map(|seed| instance::<S>(seed, QuotaRole::Leader))
        .find(|(_, w)| {
            note_nf::<S>(w).0[..2]
                .iter()
                .all(|x| (1..S::F::ORDER_U64 - 1).contains(&x.as_canonical_u64()))
        })
        .expect("a seed")
}

/// A spent note at the freeze (Leader): the low leaf `(low_nf, nf)`, the
/// aged root recomputed so that the root comparison holds; `NotLeader`.
fn spent_leader<S: AirSuite>(seed: u64) -> Instance<S> {
    let (p, w) = instance::<S>(seed, QuotaRole::Leader);
    let nf = note_nf::<S>(&w);
    let (p, w) = with_low_leaf::<S>(&p, &w, w.pol.low_leaf_nf.clone(), nf);
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));
    (p, w)
}

/// N1a at Q4: the low leaf `(low_nf, nf)` of a note spent at the freeze is
/// rejected by the role check (honest hints); each element `e` of
/// `next_nf = nf` decomposed as `[nf_e] + p` (canonical limbs overridden:
/// the comparison bit becomes 1, the role check holds) is rejected by the
/// canonical decomposition (KoalaBear full witness; on Goldilocks a
/// hash-output element has no alias in 64 bits but below `2^32 − 1`, so
/// the alias runs on [`unspent_bit`], the circuit's function, with chosen
/// digests, in every suite).
fn spent_note_aliased_next_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let u = &t.wires.unspent;
    let order = S::F::ORDER_U64;
    let p_ord = u128::from(order);
    let (p, w) = (500..)
        .map(spent_leader::<S>)
        .find(|(_, w)| {
            is_goldilocks::<S>()
                || w.pol
                    .low_leaf_next_nf
                    .0
                    .iter()
                    .any(|x| x.as_canonical_u64() < alias_bound::<S>())
        })
        .expect("a seed");
    let [publics, witness] = io::<S>(&p, &w);
    let mut cases = vec![Case::with_overrides(
        "the spent note, honest hints: the role check",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::constraint(t.wires.role_row),
    )];
    for (e, x) in w.pol.low_leaf_next_nf.0.iter().enumerate() {
        let x = x.as_canonical_u64();
        match container_limbs::<S>(u128::from(x) + p_ord) {
            Some(alias) => {
                let overrides: Vec<(Wire, S::F)> =
                    u.next_limbs[e].iter().copied().zip(alias).collect();
                cases.push(Case::with_overrides(
                    format!("e = {e}"),
                    &c,
                    &publics,
                    &witness,
                    &overrides,
                    Verdict::alias::<S>(x, &u.next_canonical_rows[e]),
                ));
            }
            None => assert!(is_goldilocks::<S>() && x >= alias_bound::<S>()),
        }
    }
    // On the builder function: low = 0^D, next = nf with nf_e below the
    // alias bound, the bit required 1.
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let low: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let nf: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let next: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let ub = unspent_bit(&mut b, &low, &nf, &next);
    let one = b.constant(S::F::ONE);
    let bit_row = b.num_gate_rows();
    b.assert_eq(ub.bit, one);
    let circuit: CircuitRef<S> = Arc::new(b.build());
    let mut rng = SmallRng::seed_from_u64(510);
    for e in 0..d {
        let mut nf_v = random_elems::<S>(&mut rng, d);
        nf_v[0] = S::F::from_u64(1 + nf_v[0].as_canonical_u64() % (order - 1));
        let x = alias_bound::<S>() - 1 - e as u64;
        nf_v[e] = S::F::from_u64(x);
        let witness: Vec<S::F> = [vec![S::F::ZERO; d], nf_v.clone(), nf_v].concat();
        cases.push(Case::with_overrides(
            format!("builder, e = {e}: next_nf = nf"),
            &circuit,
            &[],
            &witness,
            &[],
            Verdict::constraint(bit_row),
        ));
        let alias = container_limbs::<S>(u128::from(x) + p_ord).expect("fits");
        let overrides: Vec<(Wire, S::F)> = ub.next_limbs[e].iter().copied().zip(alias).collect();
        cases.push(Case::with_overrides(
            format!("builder, e = {e}"),
            &circuit,
            &[],
            &witness,
            &overrides,
            Verdict::ConstraintIn(ub.next_canonical_rows[e].clone()),
        ));
    }
    cases
}

/// N1d at Q4: `low_nf` with `[low_0] > [nf_0]`, `[low_1] < [nf_1]` (so
/// `low_nf > nf`), then `next_nf` with `[nf_0] > [next_0]`,
/// `[nf_1] < [next_1]`: rejected by the role check, and, with the
/// comparison bit claimed 1, by the per-element accumulation.
fn later_index_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let u = &t.wires.unspent;
    let (p, w) = interior_leader::<S>(520);
    let nf = note_nf::<S>(&w);
    let mut low = nf.clone();
    low.0[0] = up::<S>(nf.0[0], 1);
    low.0[1] = down::<S>(nf.0[1], 1);
    let mut next = nf.clone();
    next.0[0] = down::<S>(nf.0[0], 1);
    next.0[1] = up::<S>(nf.0[1], 1);
    let mut cases = Vec::new();
    for (low, next, bit, what) in [
        (low, w.pol.low_leaf_next_nf.clone(), u.low_lt, "low_nf"),
        (w.pol.low_leaf_nf.clone(), next, u.next_lt, "next_nf"),
    ] {
        let (q, v) = with_low_leaf::<S>(&p, &w, low, next);
        assert_eq!(check_poq::<S>(&q, &v), Err(PoqViolation::NotLeader));
        let [publics, witness] = io::<S>(&q, &v);
        cases.push(Case::with_overrides(
            what,
            &c,
            &publics,
            &witness,
            &[],
            Verdict::constraint(t.wires.role_row),
        ));
        cases.push(Case::with_overrides(
            format!("{what}: the bit claimed 1"),
            &c,
            &publics,
            &witness,
            &[(bit, S::F::ONE)],
            Verdict::ConstraintIn(u.rows.clone()),
        ));
    }
    cases
}

/// N1b on the PoW ticket (Q5): a digit `d_i` (`i < k`) decomposed as
/// `[d_i] + p`: rejected within its decomposition (below `2^24 − 1`) or by
/// the top-byte check (KoalaBear full witness, a seed with such a digit).
/// On Goldilocks no hash-output digit has an alias in 64 bits but below
/// `2^32 − 1`; the chosen-digit case is `tests/lottery.rs`.
fn pow_ticket_element_plus_p_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let digits = &t.wires.pow_int.digits;
    let k = S::TICKET_LIMBS;
    let p_ord = u128::from(S::F::ORDER_U64);
    let (p, w) = (600..)
        .map(|seed| instance::<S>(seed, QuotaRole::Pow))
        .find(|(p, w)| {
            is_goldilocks::<S>()
                || pow_ticket::<S>(p, w).0[..k]
                    .iter()
                    .any(|x| x.as_canonical_u64() < alias_bound::<S>())
        })
        .expect("a seed");
    let [publics, witness] = io::<S>(&p, &w);
    let first_row = |limbs: &[Wire]| {
        limbs
            .iter()
            .flat_map(|&l| rows_of(&t.circuit, l))
            .min()
            .expect("a row")
    };
    let d = pow_ticket::<S>(&p, &w);
    let mut cases = Vec::new();
    for i in 0..k {
        let x = d.0[i].as_canonical_u64();
        let Some(alias) = container_limbs::<S>(u128::from(x) + p_ord) else {
            assert!(is_goldilocks::<S>() && x >= alias_bound::<S>(), "d_{i}");
            continue;
        };
        let overrides: Vec<(Wire, S::F)> = digits[i].iter().copied().zip(alias).collect();
        let end = digits.get(i + 1).map_or_else(
            || first_row(t.wires.pow_int.ticket.limbs()),
            |l| first_row(l),
        );
        let rows = first_row(&digits[i])..end;
        cases.push(Case::with_overrides(
            format!("d_{i}"),
            &c,
            &publics,
            &witness,
            &overrides,
            Verdict::alias::<S>(x, &rows),
        ));
    }
    cases
}

/// N3a: a Leader whose note loses honestly against
/// `lottery_constants(2^64 − 1)`; the residue `(q − 1, r + V)`, every limb in
/// range, satisfies the identity and makes the lottery bit 1 (the role
/// check holds); only `r < V` rejects it.
fn forged_residue_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let thr = &t.wires.lottery.threshold;
    let m = mul_limb_bits::<S::F>();
    let order = vrf_order::<S>();
    let (t0, t1) = lottery_constants::<S>(u64::MAX);
    let n_r = thr.r.limbs().len();
    let (p, w, q, r) = (700..)
        .find_map(|seed| {
            let (mut p, w) = instance::<S>(seed, QuotaRole::Leader);
            p.pol_t0 = t0.clone();
            p.pol_t1 = t1.clone();
            let v = BigUint::from(w.pol.value);
            let prod = &v * (&p.pol_t0 + &p.pol_t1 * &v);
            let (q, r) = (&prod / &order, &prod % &order);
            let fits = ((&r + &order).bits() as usize) <= m * n_r;
            let loses = !wins::<S>(&ticket::<S>(&p, &w), w.pol.value, &p.pol_t0, &p.pol_t1);
            (fits && loses && q >= BigUint::from(1u8)).then_some((p, w, q, r))
        })
        .expect("a seed");
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));
    let [publics, witness] = io::<S>(&p, &w);
    let mut cases = vec![Case::with_overrides(
        "honest hints: the lottery bit is 0",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::constraint(t.wires.role_row),
    )];
    let overrides = forged_residue_overrides::<S>(thr, &q, &r);
    let trace = t
        .circuit
        .trace_with_overrides(&publics, &witness, &overrides)
        .expect("trace");
    assert_eq!(value(&t.circuit, &trace, t.wires.wins), S::F::ONE);
    cases.push(Case::with_overrides(
        "residue (q − 1, r + V)",
        &c,
        &publics,
        &witness,
        &overrides,
        Verdict::constraint(last_chain_row(&t.circuit, &thr.below)),
    ));
    cases
}

/// N4 (f): one padding element `x_e` (`e = L`) of the Leader `x` set to 1.
/// The mux output overridden (the key nullifier recomputed and published):
/// rejected by its mux gate (`x_e = r_l·0 + (1 − r_l)·en_e`). The absorbed
/// lane of the selection randomness changed instead (the permutation and
/// the key nullifier recomputed): the lane is a port of the wire `x_e`, so
/// the wire bus rejects it, and nothing else does.
fn leader_padding_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (l, _) = limb_layout::<S::F>();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let e = l;
    let (p, w) = instance::<S>(800, QuotaRole::Leader);
    let layout = poq_public_layout::<S>();

    // The mux output.
    let (key, mut x) = key_and_x::<S>(&p, &w);
    x[e] = S::F::ONE;
    let sr = selection_randomness::<S>(&key, S::F::from_u32(w.index), &x);
    let kn = S::hash(Dst::KeyNullifierV1, &sr.0);
    let [mut publics, witness] = io::<S>(&p, &w);
    publics[layout.key_nullifier.clone()].copy_from_slice(&kn.0);
    let mut cases = vec![Case::with_overrides(
        "the mux output",
        &c,
        &publics,
        &witness,
        &[(t.wires.x[e], S::F::ONE)],
        Verdict::constraint(t.wires.x_rows[e].end - 1),
    )];

    // The absorbed lane.
    let [mut publics, witness] = io::<S>(&p, &w);
    let r_len = S::WIDTH - d;
    let at = se + 1 + e;
    let sr_call = &t.wires.selection_randomness;
    let kn_range = layout.key_nullifier.clone();
    let trace = lane_tampered(
        &t,
        &mut publics,
        &witness,
        sr_call,
        at / r_len,
        d + at % r_len,
        |_| true,
        |publics, sr| {
            let kn = S::hash(Dst::KeyNullifierV1, sr);
            publics[kn_range.clone()].copy_from_slice(&kn.0);
        },
    );
    cases.push(
        Case::new(
            "the absorbed lane",
            &c,
            &publics,
            trace,
            Verdict::Rejected(CheckError::Bus),
        )
        .constraints(Verdict::Accepted)
        .bus(vec![t.wires.x[e]], true),
    );
    cases
}

/// N4 (c): lane `W − 1`, a tail lane of the key nullifier (`n = D`) in every
/// suite, set with the new key nullifier published: rejected by the mask on
/// the permutation's first row.
fn key_nullifier_tail_lane_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let call = &t.wires.key_nullifier_out;
    assert_eq!(
        t.circuit.hash_schedule()[call.call()].permutations::<S>(),
        1
    );
    assert!(2 * S::DIGEST_LEN < S::WIDTH, "a tail lane");
    let kn_range = poq_public_layout::<S>().key_nullifier;
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let mut cases = Vec::new();
    for (i, role) in ROLES.into_iter().enumerate() {
        let (p, w) = instance::<S>(810 + i as u64, role);
        let [mut publics, witness] = io::<S>(&p, &w);
        let trace = lane_tampered(
            &t,
            &mut publics,
            &witness,
            call,
            0,
            S::WIDTH - 1,
            |_| true,
            |publics, kn| publics[kn_range.clone()].copy_from_slice(kn),
        );
        cases.push(Case::new(
            format!("{role:?}"),
            &c,
            &publics,
            trace,
            Verdict::constraint(first_perm(&t.circuit, call.call()) * rpp),
        ));
    }
    cases
}

/// N4 (c): the PoW ticket (`n = SE + D`) has a tail lane on Goldilocks only
/// (7 of 8 rate lanes; 15 of 15 on KoalaBear). Lane `W − 1` ground until the
/// ticket still wins (Pow role): rejected by the mask. No case on KoalaBear.
fn pow_ticket_tail_lane_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let call = &t.wires.pow_ticket;
    if se + d >= S::WIDTH - d {
        assert!(!is_goldilocks::<S>(), "no tail lane on KoalaBear only");
        return Vec::new();
    }
    assert_eq!(
        t.circuit.hash_schedule()[call.call()].permutations::<S>(),
        1
    );
    let (p, w) = instance::<S>(820, QuotaRole::Pow);
    let [mut publics, witness] = io::<S>(&p, &w);
    let difficulty = p.pow_blend_difficulty.clone();
    let trace = lane_tampered(
        &t,
        &mut publics,
        &witness,
        call,
        0,
        S::WIDTH - 1,
        |dg| ticket_int::<S>(&Digest(dg.to_vec())) < difficulty,
        |_, _| {},
    );
    let rpp = PermutationAir::<S>::rows_per_permutation();
    vec![Case::new(
        "PoW ticket tail lane",
        &c,
        &publics,
        trace,
        Verdict::constraint(first_perm(&t.circuit, call.call()) * rpp),
    )]
}

/// N5a: `core_root` (Q3, Core) or `pol_eligible_aged` (Q4, Leader) increased
/// by one in its last, then its first, element: the comparison bit is 0 and
/// the role check rejects it; with that element's equality bit claimed 1,
/// its inverse gadget rejects it.
fn root_element_case<S: AirSuite>(aged: bool) -> Vec<Case<S>> {
    let t = Arc::new(poq_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let layout = poq_public_layout::<S>();
    let (role, range, eq, violation) = if aged {
        (
            QuotaRole::Leader,
            layout.pol_eligible_aged,
            &t.wires.aged_eq,
            PoqViolation::NotLeader,
        )
    } else {
        (
            QuotaRole::Core,
            layout.core_root,
            &t.wires.registered,
            PoqViolation::NotRegistered,
        )
    };
    let (p, w) = instance::<S>(900, role);
    let mut cases = Vec::new();
    for e in [S::DIGEST_LEN - 1, 0] {
        let mut q = p.clone();
        let root = if aged {
            &mut q.pol_eligible_aged
        } else {
            &mut q.core_root
        };
        root.0[e] += S::F::ONE;
        let changed = root.0[e];
        assert_eq!(check_poq::<S>(&q, &w), Err(violation));
        let [publics, witness] = io::<S>(&q, &w);
        assert_eq!(publics[range.start + e], changed);
        cases.push(Case::with_overrides(
            format!("element {e}"),
            &c,
            &publics,
            &witness,
            &[],
            Verdict::constraint(t.wires.role_row),
        ));
        cases.push(Case::with_overrides(
            format!("element {e}, eq claimed 1"),
            &c,
            &publics,
            &witness,
            &[(eq.eqs[e], S::F::ONE)],
            Verdict::ConstraintIn(eq.rows[e].clone()),
        ));
    }
    cases
}

fn core_root_element_rejected<S: AirSuite>() -> Vec<Case<S>> {
    root_element_case::<S>(false)
}

fn aged_root_element_rejected<S: AirSuite>() -> Vec<Case<S>> {
    root_element_case::<S>(true)
}
