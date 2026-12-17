//! Input length and permutation count of every derivation of spec §3–§8
//! (§5.2 "Permutation counts"), measured on the reference checkers with the
//! `trace` instrumentation of `pq-primitives`, for all six suites.
//!
//! Each row states the input length as a function of `(SE, D, L)` and the
//! table of the spec for each field. The test checks, per suite: the formula
//! gives the table; the table's permutation count is `max(1, ⌈len/R⌉)`;
//! every hash and compression the checkers apply has the length and the
//! permutation count of its row; every row is exercised; and, against
//! `SE − 1` (the earlier `SECRET_LEN` 2 / 5), exactly one derivation
//! costs one more permutation: `NONCE_CONTRIB_V1` on Goldilocks and
//! `SELECTION_RANDOMNESS_V1` on KoalaBear. It also checks that no checker
//! hashes with a DST reserved for proof-system hashing (spec §1.5) or with the
//! wallet tag `REWARD_RANDOMNESS_V1`, and pins the length and permutation count
//! of the wallet derivation (spec §11.3).

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use pq_primitives::trace::{self, Call};
use pq_primitives::{
    Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite, limb_layout, proof_leaf_hash,
    proof_rate,
};
use pq_statements::notes::reward_randomness;
use pq_statements::pol::{build_pol, check_pol};
use pq_statements::poq::{QuotaRole, build_poq, check_poq};
use pq_statements::transfer::{build_transfer, check_transfer};
use rand::SeedableRng;
use rand::rngs::SmallRng;

/// A derivation: its DST (`None` for the compression), its input length
/// `len(SE, D, L)`, and `(len, permutations)` on Goldilocks and KoalaBear.
struct Row {
    name: &'static str,
    dst: Option<Dst>,
    len: fn(usize, usize, usize) -> usize,
    gl: (usize, u64),
    kb: (usize, u64),
}

/// The spec table (§5.2 "Permutation counts").
#[rustfmt::skip]
const TABLE: [Row; 14] = [
    Row { name: "nullifier key",        dst: Some(Dst::NfKdfV1),               len: |se, _, _| se,             gl: (3, 1),  kb: (6, 1) },
    Row { name: "public key",           dst: Some(Dst::Kdf),                   len: |se, _, _| se,             gl: (3, 1),  kb: (6, 1) },
    Row { name: "note commitment",      dst: Some(Dst::NoteCmV1),              len: |_, d, l| l + 3 * d,       gl: (14, 2), kb: (31, 3) },
    Row { name: "note nullifier",       dst: Some(Dst::NoteNfV1),              len: |se, d, _| d + se,         gl: (7, 1),  kb: (15, 1) },
    Row { name: "eligible set leaf",    dst: Some(Dst::EligibleSetLeafV1),     len: |_, d, _| 2 * d,           gl: (8, 1),  kb: (18, 2) },
    Row { name: "nullifier IMT leaf",   dst: Some(Dst::NullifierImtLeafV1),    len: |_, d, _| 2 * d,           gl: (8, 1),  kb: (18, 2) },
    Row { name: "nonce seed",           dst: Some(Dst::NonceSeedV1),           len: |se, d, _| 4 * d + se,     gl: (19, 3), kb: (42, 3) },
    Row { name: "compression",          dst: None,                             len: |_, d, _| 2 * d,           gl: (8, 1),  kb: (18, 1) },
    Row { name: "lottery ticket",       dst: Some(Dst::LeadV1),                len: |se, d, l| 2 * d + l + se, gl: (13, 2), kb: (28, 2) },
    Row { name: "entropy contribution", dst: Some(Dst::NonceContribV1),        len: |se, d, l| l + d + se,     gl: (9, 2),  kb: (19, 2) },
    Row { name: "reward nonce",         dst: Some(Dst::RewardNonceV1),         len: |se, _, l| l + se,         gl: (5, 1),  kb: (10, 1) },
    Row { name: "PoW ticket",           dst: Some(Dst::Empty),                 len: |se, d, _| se + d,         gl: (7, 1),  kb: (15, 1) },
    Row { name: "selection randomness", dst: Some(Dst::SelectionRandomnessV1), len: |se, d, _| se + 1 + d,     gl: (8, 1),  kb: (16, 2) },
    Row { name: "key nullifier",        dst: Some(Dst::KeyNullifierV1),        len: |_, d, _| d,               gl: (4, 1),  kb: (9, 1) },
];

fn is_goldilocks<S: Suite>() -> bool {
    S::F::ORDER_U64 == Goldilocks::ORDER_U64
}

/// Permutations of a hash of `len` elements (§1.2); the compression is one.
fn permutations<S: Suite>(row: &Row, len: usize) -> u64 {
    let rate = S::WIDTH - S::DIGEST_LEN;
    match row.dst {
        None => 1,
        Some(_) => len.div_ceil(rate).max(1) as u64,
    }
}

/// `(len, permutations)` of `row` for `S`, from the table.
fn expected<S: Suite>(row: &Row) -> (usize, u64) {
    if is_goldilocks::<S>() { row.gl } else { row.kb }
}

/// Every call of the hash layer made by the three checkers on honest
/// instances (PoQ: every role).
fn checker_calls<S: Suite>() -> Vec<Call> {
    let mut rng = SmallRng::seed_from_u64(0x5e);
    let (_, tp, tw) = build_transfer::<S>(&mut rng, 4, 8);
    let (_, pp, pw) = build_pol::<S>(&mut rng);
    let poq: Vec<_> = [QuotaRole::Core, QuotaRole::Leader, QuotaRole::Pow]
        .into_iter()
        .map(|role| build_poq::<S>(&mut rng, role))
        .collect();
    // Builders' calls, and the one-time tag derivation, are not counted.
    trace::take();
    check_transfer::<S>(&tp, &tw).expect("honest transfer");
    check_pol::<S>(&pp, &pw).expect("honest PoL");
    for (p, w) in &poq {
        check_poq::<S>(p, w).expect("honest PoQ");
    }
    trace::take()
}

fn permutation_counts<S: Suite>() {
    let (se, d, l) = (S::SECRET_LEN, S::DIGEST_LEN, limb_layout::<S::F>().0);

    // The formulas give the table, and the table's counts are ⌈len/R⌉.
    for row in &TABLE {
        let (len, perms) = expected::<S>(row);
        assert_eq!(
            (row.len)(se, d, l),
            len,
            "{}: {} input length",
            S::NAME,
            row.name
        );
        assert_eq!(
            permutations::<S>(row, len),
            perms,
            "{}: {} permutations",
            S::NAME,
            row.name
        );
    }

    let calls = checker_calls::<S>();

    // No statement uses the DSTs reserved for proof-system hashing (spec §1.3,
    // §1.5): the separation of proof hashing from statement hashing relies on it.
    // Nor the wallet's REWARD_RANDOMNESS_V1 (spec §11.3): the wallet derives a
    // witness with it, outside every statement.
    for call in &calls {
        if let Call::Hash { dst, .. } = call {
            assert!(
                !matches!(
                    dst,
                    Dst::ProofLeafV1
                        | Dst::ProofTranscriptV1
                        | Dst::ProofRngV1
                        | Dst::ProofRngCtrV1
                        | Dst::RewardRandomnessV1
                ),
                "{}: a checker hashes with the reserved {dst:?}",
                S::NAME
            );
        }
    }

    // The checkers apply exactly these lengths and counts, and every row.
    let mut seen = [false; TABLE.len()];
    for call in calls {
        let (dst, len, perms) = match call {
            Call::Hash {
                dst,
                len,
                permutations,
            } => (Some(dst), len, permutations),
            Call::Compress { permutations } => (None, 2 * d, permutations),
        };
        let i = TABLE
            .iter()
            .position(|row| row.dst == dst)
            .unwrap_or_else(|| panic!("{}: {dst:?} is not in the table", S::NAME));
        assert_eq!(
            (len, perms),
            expected::<S>(&TABLE[i]),
            "{}: {}",
            S::NAME,
            TABLE[i].name
        );
        seen[i] = true;
    }
    for (row, seen) in TABLE.iter().zip(seen) {
        assert!(seen, "{}: {} not exercised", S::NAME, row.name);
    }

    // Against SE − 1 (SECRET_LEN 2 / 5): one extra permutation, in one row.
    let grown: Vec<_> = TABLE
        .iter()
        .filter_map(|row| {
            let before = permutations::<S>(row, (row.len)(se - 1, d, l));
            let now = expected::<S>(row).1;
            assert!(
                before <= now && now <= before + 1,
                "{}: {} went from {before} to {now} permutations",
                S::NAME,
                row.name
            );
            (now != before).then_some(row.dst)
        })
        .collect();
    let expected_grown = if is_goldilocks::<S>() {
        Dst::NonceContribV1
    } else {
        Dst::SelectionRandomnessV1
    };
    assert_eq!(grown, [Some(expected_grown)], "{}", S::NAME);
}

/// The wallet derivation of the reward randomness (spec §11.3), which no
/// checker applies: `SE + L` elements (5 / 10), one permutation, against
/// `SE − 1` too.
fn reward_randomness_permutations<S: Suite>() {
    let (se, l) = (S::SECRET_LEN, limb_layout::<S::F>().0);
    let rate = S::WIDTH - S::DIGEST_LEN;
    let len = se + l;
    assert_eq!(
        len,
        if is_goldilocks::<S>() { 5 } else { 10 },
        "{}",
        S::NAME
    );
    assert_eq!(len.div_ceil(rate), 1);
    assert_eq!((len - 1).div_ceil(rate), 1);
    let staking_sk = vec![S::F::ONE; se];
    trace::take();
    let r = reward_randomness::<S>(&staking_sk, 7);
    assert_eq!(r.len(), se);
    let calls = trace::take();
    assert!(
        matches!(
            calls[..],
            [Call::Hash { dst: Dst::RewardRandomnessV1, len: n, permutations: 1 }] if n == len
        ),
        "{}: {calls:?}",
        S::NAME
    );
}

#[test]
fn reward_randomness_permutations_all_suites() {
    reward_randomness_permutations::<GlP2>();
    reward_randomness_permutations::<GlRpo>();
    reward_randomness_permutations::<KbP2>();
    reward_randomness_permutations::<KbRpo>();
    reward_randomness_permutations::<GlRpoP2>();
    reward_randomness_permutations::<KbRpoP2>();
}

#[test]
fn permutation_counts_gl_p2() {
    permutation_counts::<GlP2>();
}

#[test]
fn permutation_counts_gl_rpo() {
    permutation_counts::<GlRpo>();
}

#[test]
fn permutation_counts_kb_p2() {
    permutation_counts::<KbP2>();
}

#[test]
fn permutation_counts_kb_rpo() {
    permutation_counts::<KbRpo>();
}

#[test]
fn permutation_counts_mixed() {
    permutation_counts::<GlRpoP2>();
    permutation_counts::<KbRpoP2>();
}

/// The permutation count includes a mixed suite's proof permutation
/// (Poseidon2, not its statement permutation): a two-block proof leaf counts
/// two, a packed proof permutation one per lane.
fn proof_permutations_counted<S: Suite>() {
    use p3_field::{Field, PackedValue};
    let x = vec![S::F::ONE; proof_rate::<S>() + 1];
    proof_leaf_hash::<S>(&x); // the tags, derived once
    let before = trace::permutations();
    proof_leaf_hash::<S>(&x);
    assert_eq!(trace::permutations() - before, 2, "{}", S::NAME);
    let mut state = vec![<S::F as Field>::Packing::ZERO; S::WIDTH];
    let before = trace::permutations();
    S::proof_permute_packed(&mut state);
    assert_eq!(
        trace::permutations() - before,
        <S::F as Field>::Packing::WIDTH as u64,
        "{}",
        S::NAME
    );
}

#[test]
fn proof_permutations_counted_all_suites() {
    proof_permutations_counted::<GlP2>();
    proof_permutations_counted::<GlRpo>();
    proof_permutations_counted::<KbP2>();
    proof_permutations_counted::<KbRpo>();
    proof_permutations_counted::<GlRpoP2>();
    proof_permutations_counted::<KbRpoP2>();
}
