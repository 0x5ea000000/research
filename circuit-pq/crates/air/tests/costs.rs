//! The cost-table generator (`pq_air::costs`, binary `hash_costs`) runs on
//! 2^4 permutations for every suite, the mixed ones included: each proof
//! verifies against a verifier key derived from the AIR alone, and the table
//! and CSV carry every suite. No timing is asserted.

use pq_air::costs::{Shape, Threads, csv, markdown, measure_all, shapes};
use pq_air::{HashAir, PermutationAir};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};

const SUITES: [&str; 6] = [
    "gl-p2",
    "gl-rpo",
    "kb-p2",
    "kb-rpo",
    "gl-rpo-p2",
    "kb-rpo-p2",
];

#[test]
fn generator_runs_on_all_suites() {
    let shapes = shapes();
    assert_eq!(shapes.iter().map(|s| s.suite).collect::<Vec<_>>(), SUITES);
    let rpp = [
        PermutationAir::<GlP2>::rows_per_permutation(),
        PermutationAir::<GlRpo>::rows_per_permutation(),
        PermutationAir::<KbP2>::rows_per_permutation(),
        PermutationAir::<KbRpo>::rows_per_permutation(),
        PermutationAir::<GlRpoP2>::rows_per_permutation(),
        PermutationAir::<KbRpoP2>::rows_per_permutation(),
    ];
    for (shape, rpp) in shapes.iter().zip(rpp) {
        assert_eq!(shape.rows_per_permutation, rpp, "{}", shape.suite);
        // The RPO rounds (one per row) have degree 4; a mixed suite's AIR is
        // its RPO parent's.
        let degree = if shape.suite.contains("rpo") { 4 } else { 3 };
        assert_eq!(shape.max_degree, degree, "{}", shape.suite);
        // The round constants and selectors are periodic: no preprocessed
        // column.
        assert!(shape.main_columns > 0 && shape.periodic_columns > 0);
        assert_eq!(shape.preprocessed_columns, 0, "{}", shape.suite);
        assert!(rpp.is_power_of_two(), "{}", shape.suite);
    }
    // The sponge / Jive AIR's shape, from `HashAir` itself.
    let hash = [
        (
            HashAir::<GlP2>::main_width(),
            HashAir::<GlP2>::prep_width_of(2),
        ),
        (
            HashAir::<GlRpo>::main_width(),
            HashAir::<GlRpo>::prep_width_of(2),
        ),
        (
            HashAir::<KbP2>::main_width(),
            HashAir::<KbP2>::prep_width_of(2),
        ),
        (
            HashAir::<KbRpo>::main_width(),
            HashAir::<KbRpo>::prep_width_of(2),
        ),
        (
            HashAir::<GlRpoP2>::main_width(),
            HashAir::<GlRpoP2>::prep_width_of(2),
        ),
        (
            HashAir::<KbRpoP2>::main_width(),
            HashAir::<KbRpoP2>::prep_width_of(2),
        ),
    ];
    for (shape, (main, prep)) in shapes.iter().zip(hash) {
        assert_eq!(shape.hash_main_columns, main, "{}", shape.suite);
        assert_eq!(shape.hash_preprocessed_columns, prep, "{}", shape.suite);
        assert_eq!(
            shape.hash_periodic_columns,
            shape.periodic_columns + 2,
            "{}",
            shape.suite
        );
        let degree = if shape.suite.contains("rpo") { 4 } else { 3 };
        assert_eq!(shape.hash_max_degree, degree, "{}", shape.suite);
        // The hash AIR holds the permutation's columns, not the standalone
        // AIR's input block.
        let standalone_input = if shape.suite.starts_with("kb-rpo") {
            shape.width
        } else {
            0
        };
        assert_eq!(
            main,
            shape.main_columns - standalone_input + shape.width + shape.digest,
            "{}",
            shape.suite
        );
    }
    assert_eq!(
        (
            shapes[0].hash_main_columns,
            shapes[0].hash_preprocessed_columns
        ),
        (52, 11),
        "gl-p2"
    );
    // kb-rpo's standalone AIR: the 24-element state and its input block,
    // as measured (the hash-cost table's main columns).
    assert_eq!(shapes[3].main_columns, 48, "kb-rpo");
    // A mixed suite's AIR shapes are its RPO parent's.
    for (mixed, parent) in [(4, 1), (5, 3)] {
        assert_eq!(
            Shape {
                suite: "",
                ..shapes[mixed].clone()
            },
            Shape {
                suite: "",
                ..shapes[parent].clone()
            },
            "{}",
            shapes[mixed].suite
        );
    }
    assert_eq!(
        (
            shapes[2].hash_main_columns,
            shapes[2].hash_preprocessed_columns
        ),
        (81, 16),
        "kb-p2"
    );

    let rows = measure_all(&[4], 1, &[Threads::One]);
    assert_eq!(rows.iter().map(|m| m.suite).collect::<Vec<_>>(), SUITES);
    for (m, shape) in rows.iter().zip(&shapes) {
        assert_eq!(m.log_perms, 4);
        assert_eq!(m.threads, 1);
        assert_eq!(
            m.trace_rows,
            (16 * shape.rows_per_permutation).next_power_of_two(),
            "{}",
            m.suite
        );
        assert!(m.proof_bytes > 0, "{}", m.suite);
        // The tests build with `test-config`: the Keccak reference runs.
        assert!(
            m.keccak_prove_ms.is_some_and(|t| t > 0.0),
            "{}: Keccak reference",
            m.suite
        );
    }

    let table = markdown(&shapes, &rows, "test machine");
    for needle in SUITES.into_iter().chain([
        "non-ZK",
        "preliminary",
        "no security claim",
        "§1.5",
        "76–98%",
        "prove ms (Keccak proof hash, reference only)",
        "not a permitted proof hash",
        "Sponge / Jive AIR shape",
        "periodic columns",
        "proof bytes before (preprocessed constants)",
    ]) {
        assert!(table.contains(needle), "table lacks {needle:?}");
    }
    let csv = csv(&shapes, &rows);
    assert_eq!(csv.lines().count(), 1 + rows.len());
    assert!(
        csv.lines()
            .next()
            .is_some_and(|h| h.ends_with(",prove_ms_keccak_reference")),
        "CSV header lacks the Keccak reference column"
    );
    for suite in SUITES {
        assert!(
            csv.lines().any(|l| l.starts_with(suite)),
            "CSV lacks {suite}"
        );
    }
}

/// The proof-hash permutation of the cost-table configuration is the suite's
/// native proof permutation, on scalars and lane by lane on packed values.
#[test]
fn suite_permutation_is_native() {
    use p3_field::{Field, PackedValue, PrimeCharacteristicRing};
    use p3_symmetric::Permutation;
    use pq_air::config::SuitePermutation;
    use pq_primitives::Suite;

    fn check<S: Suite, const W: usize>() {
        let x: [S::F; W] = core::array::from_fn(|i| S::F::from_usize(3 * i + 1));
        let mut native = x.to_vec();
        S::proof_permute(&mut native);
        assert_eq!(SuitePermutation::<S>::new().permute(x).to_vec(), native);
        let width = <S::F as Field>::Packing::WIDTH;
        let packed: [<S::F as Field>::Packing; W] = core::array::from_fn(|i| {
            <S::F as Field>::Packing::from_fn(|lane| x[i] + S::F::from_usize(lane))
        });
        let out = SuitePermutation::<S>::new().permute(packed);
        for lane in 0..width {
            let mut native: Vec<S::F> = x.iter().map(|&v| v + S::F::from_usize(lane)).collect();
            S::proof_permute(&mut native);
            let got: Vec<S::F> = out.iter().map(|p| p.as_slice()[lane]).collect();
            assert_eq!(got, native, "{} lane {lane}", S::NAME);
        }
    }
    check::<GlP2, 12>();
    check::<GlRpo, 12>();
    check::<KbP2, 24>();
    check::<KbRpo, 24>();
    check::<GlRpoP2, 12>();
    check::<KbRpoP2, 24>();
}

/// Each suite's cost-table configuration is built over that suite: its
/// Merkle trees and transcript hash with `SuitePermutation<S>` of the suite
/// itself, never another suite's permutation (the associated type alone does
/// not tie them).
#[test]
fn proof_config_is_built_over_its_suite() {
    use std::any::type_name;

    use pq_air::config::ProofHashSuite;

    fn permutation<S>() -> String {
        format!("SuitePermutation<{}>", type_name::<S>())
    }
    let all = [
        permutation::<GlP2>(),
        permutation::<GlRpo>(),
        permutation::<KbP2>(),
        permutation::<KbRpo>(),
        permutation::<GlRpoP2>(),
        permutation::<KbRpoP2>(),
    ];
    fn check<S: ProofHashSuite>(all: &[String]) {
        let config = type_name::<S::Config>();
        let own = permutation::<S>();
        assert!(config.contains(&own), "{}: {config}", S::NAME);
        for other in all.iter().filter(|p| **p != own) {
            assert!(!config.contains(other), "{}: {other} in {config}", S::NAME);
        }
    }
    check::<GlP2>(&all);
    check::<GlRpo>(&all);
    check::<KbP2>(&all);
    check::<KbRpo>(&all);
    check::<GlRpoP2>(&all);
    check::<KbRpoP2>(&all);
}

/// The historical proof bytes (`PROOF_BYTES_BEFORE`) are printed only at the
/// parameters they were measured at: this build's are those, so every
/// measured size is returned; the guard itself compares every parameter.
#[test]
fn proof_bytes_before_carries_its_parameters() {
    use pq_air::costs::{
        CURRENT_PARAMETERS, PROOF_BYTES_BEFORE, PROOF_BYTES_BEFORE_AT, proof_bytes_before,
    };

    assert_eq!(CURRENT_PARAMETERS, PROOF_BYTES_BEFORE_AT);
    for &(suite, k, bytes) in &PROOF_BYTES_BEFORE {
        assert_eq!(proof_bytes_before(suite, k), Some(bytes), "{suite} 2^{k}");
    }
    assert_eq!(proof_bytes_before("gl-p2", 9), None, "not measured");
    for other in [
        pq_air::costs::MeasuredAt {
            plonky3_rev: "another revision",
            ..PROOF_BYTES_BEFORE_AT
        },
        pq_air::costs::MeasuredAt {
            log_blowup: 2,
            ..PROOF_BYTES_BEFORE_AT
        },
        pq_air::costs::MeasuredAt {
            num_queries: 37,
            ..PROOF_BYTES_BEFORE_AT
        },
        pq_air::costs::MeasuredAt {
            query_pow_bits: 0,
            ..PROOF_BYTES_BEFORE_AT
        },
    ] {
        assert_ne!(other, CURRENT_PARAMETERS, "{other:?}");
    }
}

/// `PLONKY3_REV` is the revision the workspace builds with: every Plonky3
/// dependency of the workspace manifest is pinned to it (so the guard on
/// `PROOF_BYTES_BEFORE` fires when Plonky3 is bumped).
#[test]
fn plonky3_rev_is_the_workspace_pin() {
    use pq_air::costs::PLONKY3_REV;

    let manifest = include_str!("../../../Cargo.toml");
    let revs: Vec<&str> = manifest
        .lines()
        .filter(|l| l.contains("github.com/Plonky3/Plonky3"))
        .map(|l| {
            let rest = l
                .split("rev = \"")
                .nth(1)
                .unwrap_or_else(|| panic!("a Plonky3 dependency without rev: {l}"));
            &rest[..rest.find('"').expect("a closing quote")]
        })
        .collect();
    assert!(revs.len() >= 10, "the Plonky3 dependencies: {revs:?}");
    for rev in revs {
        assert_eq!(rev, PLONKY3_REV, "the workspace pins Plonky3 to {rev}");
    }
}
