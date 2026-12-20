//! ZKTransfer's negatives (`tests/transfer.rs`, spec §6, §2.6 O2, O4, O5).
//!
//! - N2a: an inactive input whose limbs are those of `p` (`(1, 2^32 − 1)` /
//!   `(1, 32512, 0, 0)`), and outputs carrying `p` more than the active
//!   input: the limb-wise balance holds over the integers, C1 rejects.
//! - N2b, N2c: outputs exceeding the inputs by `p` and by 1, with every
//!   carry the field solution of its column (every column equation holds in
//!   `F_p`, the last carry 0): the carry range checks reject. The last
//!   carry is 0 (O2).
//! - N4: the second element of an output nonce's right input `[j, 0, …, 0]`
//!   (a constant port) and Jive lane `2D` of an output-nonce compression,
//!   each set non-zero with the permutation recomputed and the new nonce
//!   carried into the output commitment: rejected.
//! - N5a: `tx_cm_root` differing from an active input's root in its last,
//!   and in its first, element: C3 rejects. N5c: two active inputs of one
//!   note (equal nullifiers) are rejected whatever the distinctness hints;
//!   two active nullifiers differing in one element only are accepted.

use std::sync::Arc;

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, PermutationWitness};
use pq_primitives::{Digest, limb_layout};
use pq_statements::notes::{
    nonce_seed, note_commitment, note_nullifier, nullifier_key, output_nonce, public_key,
};
use pq_statements::random::random_elems;
use pq_statements::transfer::{
    MAX_INPUTS, MAX_OUTPUTS, TransferOutputs, TransferPublic, TransferViolation, TransferWitness,
    build_transfer, check_transfer,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use super::{Case, CircuitRef, Mutation, Verdict, first_perm, value};
use crate::statements::encoding::{
    excess_limb_count, excess_limbs, transfer_public_layout, transfer_public_values,
    transfer_witness,
};
use crate::statements::transfer::{
    TransferCircuit, assert_active_nullifiers_distinct, transfer_circuit_wires,
};
use crate::{CheckError, Circuit, CircuitBuilder, Trace, Wire};

impl<S: AirSuite> AsRef<Circuit<S>> for TransferCircuit<S> {
    fn as_ref(&self) -> &Circuit<S> {
        &self.circuit
    }
}

/// A public instance and its witness.
pub type Instance<F> = (TransferPublic<F>, TransferWitness<F>);

/// ZKTransfer's negatives, in `tests/transfer.rs` order.
pub(super) fn negatives<S: AirSuite>() -> Vec<Mutation<S>> {
    let m = |name, cases| Mutation {
        name,
        statement: "transfer",
        cases,
    };
    vec![
        m(
            "transfer/inactive_input_aliasing_p_rejected",
            inactive_input_aliasing_p_rejected::<S> as fn() -> Vec<Case<S>>,
        ),
        m(
            "transfer/field_carries_p_rejected",
            field_carries_p_rejected::<S>,
        ),
        m(
            "transfer/field_carries_plus_one_rejected",
            field_carries_plus_one_rejected::<S>,
        ),
        m("transfer/last_carry_rejected", last_carry_rejected::<S>),
        m(
            "transfer/nonce_padding_lane_rejected",
            nonce_padding_lane_rejected::<S>,
        ),
        m(
            "transfer/root_last_element_rejected",
            root_last_element_rejected::<S>,
        ),
        m(
            "transfer/root_first_element_rejected",
            root_first_element_rejected::<S>,
        ),
        m(
            "transfer/duplicate_nullifiers_rejected",
            duplicate_nullifiers_rejected::<S>,
        ),
        m(
            "transfer/nullifiers_differing_in_one_element_accepted",
            nullifiers_differing_in_one_element_accepted::<S>,
        ),
    ]
}

/// The encoding limb count and width of a 64-bit value (§2.1): `(L, b)`.
pub fn enc_layout<S: AirSuite>() -> (usize, usize) {
    let (l, b) = limb_layout::<S::F>();
    (l, b as usize)
}

/// An honest instance of `build_transfer`.
pub fn instance<S: AirSuite>(seed: u64, n_in: usize, n_out: usize) -> Instance<S::F> {
    let mut rng = SmallRng::seed_from_u64(seed);
    let (_, p, w) = build_transfer::<S>(&mut rng, n_in, n_out);
    (p, w)
}

/// The nullifiers and commitments the statement derives from `p`, `w`
/// (spec §6.4), with no constraint checked, and `excess_value` as given:
/// the public outputs a cheating prover publishes with its witness.
pub fn outputs_unchecked<S: AirSuite>(
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
    excess_value: u128,
) -> TransferOutputs<S::F> {
    let zero = Digest(vec![S::F::ZERO; S::DIGEST_LEN]);
    let nullifiers: Vec<Digest<S::F>> = w
        .inputs
        .iter()
        .zip(&p.inputs_active)
        .map(|(input, &active)| {
            let nf_key = nullifier_key::<S>(&input.spending_sk);
            let pk = public_key::<S>(&nf_key);
            let cm = note_commitment::<S>(input.value, &input.nonce, &pk, &input.stake_pk);
            if active {
                note_nullifier::<S>(&cm, &nf_key)
            } else {
                zero.clone()
            }
        })
        .collect();
    let seed = nonce_seed::<S>(&nullifiers, &w.nonce_randomness);
    let commitments = w
        .outputs
        .iter()
        .zip(&p.outputs_active)
        .enumerate()
        .map(|(j, (out, &active))| {
            let nonce = output_nonce::<S>(&seed, j as u32);
            if active {
                note_commitment::<S>(out.value, &nonce, &out.pk, &out.stake_pk)
            } else {
                zero.clone()
            }
        })
        .collect();
    TransferOutputs {
        nullifiers,
        commitments,
        excess_value,
    }
}

/// The public values and witness of an honest instance.
pub fn honest_io<S: AirSuite>(
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
) -> [Vec<S::F>; 2] {
    let outputs = check_transfer::<S>(p, w).expect("an honest instance");
    [
        transfer_public_values::<S>(p, &outputs).expect("encodable"),
        transfer_witness::<S>(w),
    ]
}

/// `x` as a signed integer in `(−p/2, p/2]`.
pub fn signed<S: AirSuite>(x: S::F) -> i128 {
    let (v, order) = (x.as_canonical_u64(), S::F::ORDER_U64);
    if v > order / 2 {
        i128::from(v) - i128::from(order)
    } else {
        i128::from(v)
    }
}

/// The single-wire sweep of ZKTransfer, on a `(2, 3)` instance.
pub fn sweep<S: AirSuite>() -> Vec<Case<S>> {
    let t: CircuitRef<S> = Arc::new(transfer_circuit_wires::<S>());
    let (p, w) = instance::<S>(5, 2, 3);
    let [publics, witness] = honest_io::<S>(&p, &w);
    super::sweep(&t, &publics, &witness)
}

/// `p` as a 64-bit value: its limbs are `(1, 2^32 − 1)` (Goldilocks) or
/// `(1, 32512, 0, 0)` (KoalaBear), each in range.
fn p_value<S: AirSuite>() -> u64 {
    S::F::ORDER_U64
}

/// N2a.
fn inactive_input_aliasing_p_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(transfer_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (mut p, mut w) = instance::<S>(30, 1, 1);
    let excess = check_transfer::<S>(&p, &w).expect("honest").excess_value;
    let limbs = pq_primitives::Limbs::<S::F>::from_u64(p_value::<S>()).0;
    let expected: Vec<u64> = if enc_layout::<S>().0 == 2 {
        vec![1, (1 << 32) - 1]
    } else {
        vec![1, 32512, 0, 0]
    };
    assert_eq!(
        limbs,
        expected
            .iter()
            .map(|&x| S::F::from_u64(x))
            .collect::<Vec<_>>()
    );
    // Inactive input 1 carries p; output 1 (active) carries p more.
    w.inputs[1].value = p_value::<S>();
    p.outputs_active[1] = true;
    w.outputs[1].value = p_value::<S>();
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::InactiveInputHasValue(1))
    );
    let outputs = outputs_unchecked::<S>(&p, &w, excess);
    let publics = transfer_public_values::<S>(&p, &outputs).expect("encodable");
    let witness = transfer_witness::<S>(&w);
    // The limb-wise balance holds over the integers (the alias p is on both
    // sides); C1 on limb 0 (= 1) of the inactive input is the first failure.
    vec![Case::with_overrides(
        "inactive input of value p",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::constraint(t.wires.inputs[1].c1_rows[0]),
    )]
}

/// The field solution of every C5 column but the last, as overrides of the
/// carries: `c_k = (Σ_i v_{i,k} + c_{k−1} − Σ_j v'_{j,k} − e_k) · 2^{−b}`
/// in `F_p`. Also returns the last column's value in `F_p` with its carry 0
/// (zero iff the last column holds).
fn field_carries<S: AirSuite>(
    t: &TransferCircuit<S>,
    w: &TransferWitness<S::F>,
    excess: u128,
) -> (Vec<(Wire, S::F)>, S::F) {
    let (l, bits) = enc_layout::<S>();
    let k = excess_limb_count::<S::F>();
    let inv = S::F::from_u64(1 << bits).inverse();
    let limbs = |v: u64| pq_primitives::Limbs::<S::F>::from_u64(v).0;
    let mut carry = S::F::ZERO;
    let mut overrides = Vec::new();
    let mut last = S::F::ZERO;
    for (col, e) in excess_limbs::<S::F>(excess)
        .expect("encodable")
        .into_iter()
        .enumerate()
    {
        let mut s = carry - e;
        if col < l {
            s += w.inputs.iter().map(|i| limbs(i.value)[col]).sum::<S::F>();
            s -= w.outputs.iter().map(|o| limbs(o.value)[col]).sum::<S::F>();
        }
        if col + 1 == k {
            last = s;
        } else {
            carry = s * inv;
            overrides.push((t.wires.c5.carries[col], carry));
        }
    }
    // The field solution is not the integer one: some carry is outside
    // [−8, 7].
    assert!(
        overrides
            .iter()
            .any(|&(_, c)| !(-8..=7).contains(&signed::<S>(c))),
        "a field carry out of range"
    );
    (overrides, last)
}

/// Outputs `0..n` active, carrying `total` LEPTA in all (each at most
/// `2^64 − 1`), the others empty.
fn set_outputs<S: AirSuite>(
    p: &mut TransferPublic<S::F>,
    w: &mut TransferWitness<S::F>,
    total: u128,
) {
    let mut rem = total;
    for j in 0..MAX_OUTPUTS {
        let v = rem.min(u128::from(u64::MAX));
        rem -= v;
        w.outputs[j].value = v as u64;
        p.outputs_active[j] = v > 0;
    }
    assert_eq!(rem, 0);
}

/// An instance of two active inputs whose active outputs carry `surplus`
/// more, with `excess_value = excess` (no statement: `Unbalanced`), and its
/// public values and witness. The excess limbs are encoded as is
/// (`excess_limbs`), even at or above `2^66`, which `transfer_public_values`
/// refuses: these cases are of the circuit's own checks.
fn unbalanced<S: AirSuite>(
    seed: u64,
    surplus: u128,
    excess: u128,
) -> (Instance<S::F>, [Vec<S::F>; 2]) {
    let (mut p, mut w) = instance::<S>(seed, 2, 1);
    let in_sum: u128 = w.inputs.iter().map(|i| u128::from(i.value)).sum();
    set_outputs::<S>(&mut p, &mut w, in_sum + surplus);
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::Unbalanced)
    );
    let outputs = outputs_unchecked::<S>(&p, &w, 0);
    let mut publics = transfer_public_values::<S>(&p, &outputs).expect("encodable");
    let layout = transfer_public_layout::<S>();
    publics[layout.excess].copy_from_slice(&excess_limbs::<S::F>(excess).expect("encodable"));
    let witness = transfer_witness::<S>(&w);
    ((p, w), [publics, witness])
}

/// Outputs exceeding the inputs by `surplus`, `excess_value = excess`, and
/// every carry the field solution of its column: rejected by the carries'
/// range checks (the byte bus). `last_holds`: whether the last column (carry
/// 0) holds in `F_p` as well, i.e. every column equation holds.
fn field_carry_case<S: AirSuite>(
    seed: u64,
    surplus: u128,
    excess: u128,
    last_holds: bool,
) -> Case<S> {
    let t = Arc::new(transfer_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let ((_, w), [publics, witness]) = unbalanced::<S>(seed, surplus, excess);
    let (overrides, last) = field_carries(&t, &w, excess);
    assert_eq!(last == S::F::ZERO, last_holds, "the last column in F_p");
    Case::with_overrides(
        format!("surplus {surplus}, excess {excess}"),
        &c,
        &publics,
        &witness,
        &overrides,
        Verdict::Rejected(CheckError::Byte),
    )
}

/// N2b: `Σ_j value'_j = Σ_i value_i + p`, `excess_value = 0`: the single
/// field equation holds, and so does every column with its field carry.
fn field_carries_p_rejected<S: AirSuite>() -> Vec<Case<S>> {
    vec![field_carry_case::<S>(
        40,
        u128::from(S::F::ORDER_U64),
        0,
        true,
    )]
}

/// N2c: `Σ_j value'_j = Σ_i value_i + 1`, each carry the field solution of
/// its column. Literally (`excess_value = 0`) the last column then fails in
/// `F_p` too; with `excess_value = p − 1` (≡ −1, limbs in range) every
/// column holds in `F_p`, the carry range checks alone reject.
fn field_carries_plus_one_rejected<S: AirSuite>() -> Vec<Case<S>> {
    vec![
        field_carry_case::<S>(41, 1, 0, false),
        field_carry_case::<S>(42, 1, u128::from(S::F::ORDER_U64 - 1), true),
    ]
}

/// The last carry is 0 (O2): `Σ_j value'_j = Σ_i value_i + 1` with
/// `excess_value = 2^{bK} − 1` (every limb `2^b − 1`) satisfies every column
/// over the integers with in-range carries if the last carry may be −1
/// (`Σ_i value_i − Σ_j value'_j − excess_value = −2^{bK}`). The honest
/// carries (`c_{K−2} = −1`) are in range; the last column, whose carry is
/// the constant 0, is the only failure.
fn last_carry_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let (_, bits) = enc_layout::<S>();
    let k = excess_limb_count::<S::F>();
    let excess = (1u128 << (bits * k)) - 1;
    let t = Arc::new(transfer_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (_, [publics, witness]) = unbalanced::<S>(43, 1, excess);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    let carries: Vec<i128> = t
        .wires
        .c5
        .carries
        .iter()
        .map(|&w| signed::<S>(value(&t.circuit, &trace, w)))
        .collect();
    assert!(carries.iter().all(|x| (-8..=7).contains(x)), "{carries:?}");
    assert_eq!(carries[k - 2], -1, "the carry into the last column");
    vec![Case::with_overrides(
        "excess 2^{bK} − 1",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::constraint(t.wires.c5.rows[k - 1]),
    )]
}

/// A trace whose output-nonce `j` compression has `lane` of its input
/// increased by one (permutation recomputed), the new nonce carried into
/// output `j`'s commitment and `C_j`: everything else consistent.
fn nonce_lane_tampered<S: AirSuite>(
    t: &TransferCircuit<S>,
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
    j: usize,
    lane: usize,
) -> (Trace<S::F>, Vec<S::F>) {
    let [publics, witness] = honest_io::<S>(p, w);
    let nonce = &t.wires.outputs[j].nonce;
    let k = first_perm(&t.circuit, nonce.call());
    let edit = |perms: &mut Vec<PermutationWitness<S::F>>| {
        perms[k].input[lane] += S::F::ONE;
        perms[k].absorbed[lane] += S::F::ONE;
    };
    let trace = t
        .circuit
        .trace_with_hash_witness(&publics, &witness, edit)
        .expect("trace");
    let digest_cols = t.circuit.hash_columns().expect("hash part").digest;
    let digest_row = t.circuit.hash_call_rows(nonce.call()).end - 1;
    let tampered: Vec<S::F> = digest_cols.map(|c| trace.get(digest_row, c)).collect();
    let out = &w.outputs[j];
    let cm = note_commitment::<S>(out.value, &Digest(tampered.clone()), &out.pk, &out.stake_pk);
    assert!(p.outputs_active[j]);
    let mut publics = publics;
    let range = transfer_public_layout::<S>().commitments[j].clone();
    publics[range].copy_from_slice(&cm.0);
    let overrides: Vec<(Wire, S::F)> = nonce.digest.iter().copied().zip(tampered).collect();
    let trace = t
        .circuit
        .trace_with_overrides_and_hash_witness(&publics, &witness, &overrides, edit)
        .expect("trace");
    (trace, publics)
}

/// N4: O4 (e), the second element of `[j, 0, …, 0]` is a port of the
/// constant 0; O4 (d), Jive lane `2D` is zero (mask 0: the absorbed cell is
/// constrained to 0 from row 0 of the permutation). The honest instance
/// under the same circuit is accepted.
fn nonce_padding_lane_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let d = S::DIGEST_LEN;
    let t = Arc::new(transfer_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (p, w) = instance::<S>(50, 2, 3);
    let mut cases = Vec::new();
    for j in [0, 2] {
        let (trace, publics) = nonce_lane_tampered(&t, &p, &w, j, d + 1);
        cases.push(Case::new(
            format!("j = {j}: constant port"),
            &c,
            &publics,
            trace,
            Verdict::Rejected(CheckError::Bus),
        ));
        let (trace, publics) = nonce_lane_tampered(&t, &p, &w, j, 2 * d);
        let start = t
            .circuit
            .hash_call_rows(t.wires.outputs[j].nonce.call())
            .start;
        cases.push(Case::new(
            format!("j = {j}: Jive lane 2D"),
            &c,
            &publics,
            trace,
            Verdict::constraint(start),
        ));
    }
    let [publics, witness] = honest_io::<S>(&p, &w);
    cases.push(Case::with_overrides(
        "honest",
        &c,
        &publics,
        &witness,
        &[],
        Verdict::Accepted,
    ));
    cases
}

/// N5a: `tx_cm_root` increased by one in element `e`: every active input's
/// C3 fails on element `e`; input 0's row is first.
fn root_element_case<S: AirSuite>(e: usize) -> Vec<Case<S>> {
    let t = Arc::new(transfer_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (p, w) = instance::<S>(60, 2, 2);
    let [mut publics, witness] = honest_io::<S>(&p, &w);
    let at = transfer_public_layout::<S>().tx_cm_root.start + e;
    publics[at] += S::F::ONE;
    vec![Case::with_overrides(
        format!("element {e}"),
        &c,
        &publics,
        &witness,
        &[],
        Verdict::constraint(t.wires.inputs[0].c3_rows[e]),
    )]
}

fn root_last_element_rejected<S: AirSuite>() -> Vec<Case<S>> {
    root_element_case::<S>(S::DIGEST_LEN - 1)
}

fn root_first_element_rejected<S: AirSuite>() -> Vec<Case<S>> {
    root_element_case::<S>(0)
}

/// N5c: two active inputs of one note (equal nullifiers), rejected by C2
/// whatever the selector and inverse hints (`z = 0` for equal digests).
fn duplicate_nullifiers_rejected<S: AirSuite>() -> Vec<Case<S>> {
    let t = Arc::new(transfer_circuit_wires::<S>());
    let c: CircuitRef<S> = t.clone();
    let (mut p, mut w) = instance::<S>(70, 1, 1);
    w.inputs[1] = w.inputs[0].clone();
    p.inputs_active[1] = true;
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::DuplicateNullifier(0, 1))
    );
    let excess = 2 * u128::from(w.inputs[0].value) - u128::from(w.outputs[0].value);
    let outputs = outputs_unchecked::<S>(&p, &w, excess);
    assert_eq!(outputs.nullifiers[0], outputs.nullifiers[1]);
    let publics = transfer_public_values::<S>(&p, &outputs).expect("encodable");
    let witness = transfer_witness::<S>(&w);
    let c2 = t
        .wires
        .c2
        .iter()
        .find(|c| c.pair == (0, 1))
        .expect("pair (0, 1)");
    let row = Verdict::constraint(c2.row);
    let mut cases = vec![Case::with_overrides(
        "honest hints",
        &c,
        &publics,
        &witness,
        &[],
        row.clone(),
    )];
    let order = S::F::ORDER_U64;
    let mut rng = SmallRng::seed_from_u64(71);
    for i in 0..4 {
        let mut overrides: Vec<(Wire, S::F)> = c2
            .distinct
            .selector
            .iter()
            .map(|&s| (s, S::F::from_u64(rng.random::<u64>() % order)))
            .collect();
        overrides.push((c2.distinct.inv, S::F::from_u64(rng.random_range(1..order))));
        cases.push(Case::with_overrides(
            format!("random hints {i}"),
            &c,
            &publics,
            &witness,
            &overrides,
            row.clone(),
        ));
    }
    cases
}

/// The C2 part of the circuit alone (`assert_active_nullifiers_distinct`),
/// on nullifier witnesses: four active nullifiers, `N_1` equal to `N_0` but
/// in element `e`, are accepted for every `e`; `N_1 = N_0` is rejected;
/// inactive, no comparison.
fn nullifiers_differing_in_one_element_accepted<S: AirSuite>() -> Vec<Case<S>> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let active = b.public(MAX_INPUTS);
    let nfs: Vec<Vec<Wire>> = (0..MAX_INPUTS)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    for &a in &active {
        b.assert_bool(a);
    }
    let c2 = assert_active_nullifiers_distinct(&mut b, &active, &nfs);
    let c: CircuitRef<S> = Arc::new(b.build());
    let mut rng = SmallRng::seed_from_u64(80);
    let base: Vec<Vec<S::F>> = (0..MAX_INPUTS)
        .map(|_| random_elems::<S>(&mut rng, d))
        .collect();
    let publics = vec![S::F::ONE; MAX_INPUTS];
    let mut cases = Vec::new();
    for e in 0..d {
        let mut nfs = base.clone();
        nfs[1] = nfs[0].clone();
        nfs[1][e] += S::F::ONE;
        cases.push(Case::with_overrides(
            format!("e = {e}"),
            &c,
            &publics,
            &nfs.concat(),
            &[],
            Verdict::Accepted,
        ));
    }
    let mut nfs = base.clone();
    nfs[1] = nfs[0].clone();
    let row = c2.iter().find(|c| c.pair == (0, 1)).expect("pair").row;
    cases.push(Case::with_overrides(
        "N_1 = N_0",
        &c,
        &publics,
        &nfs.concat(),
        &[],
        Verdict::constraint(row),
    ));
    let mut publics = publics;
    publics[1] = S::F::ZERO;
    cases.push(Case::with_overrides(
        "N_1 = N_0, inactive",
        &c,
        &publics,
        &nfs.concat(),
        &[],
        Verdict::Accepted,
    ));
    cases
}
