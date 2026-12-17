//! The statement cost-table generator (`pq_circuit::costs`, binary
//! `statement_costs`): its shapes cover the three statements in the six
//! suites with consistent heights and lottery figures; in release builds it
//! proves and verifies every case (ZKTransfer, PoL, PoQ in each role) in
//! every suite with the suite proof hash, every byte of each proof is
//! attributed, and the table and CSV carry every row. No timing is asserted.

use pq_circuit::costs::{
    CASES, MAIN, PREP, STATEMENTS, SUITES, Threads, csv, markdown, measure_all, shapes,
};

#[test]
fn shapes_cover_every_statement_and_suite() {
    let shapes = shapes();
    assert_eq!(shapes.len(), STATEMENTS.len() * SUITES.len());
    for suite in SUITES {
        for statement in STATEMENTS {
            let s = shapes
                .iter()
                .find(|s| s.suite == suite && s.statement == statement)
                .unwrap_or_else(|| panic!("{statement} {suite}"));
            assert_eq!(s.hash_rows, s.permutations * s.rows_per_permutation);
            assert_eq!(
                s.height,
                s.gate_rows.max(s.hash_rows).max(256).next_power_of_two()
            );
            assert!(s.height_without_lottery <= s.height);
            // The AIR's 3 (kb-rpo: 4), the non-zero-knowledge LogUp packing
            // within the quotient bucket up to 5.
            assert!(s.max_degree <= 5, "{statement} {suite}");
            assert!(s.periodic_columns > 0 && s.preprocessed_columns > 0);
            assert_eq!(s.lottery_rows.is_some(), statement != "ZKTransfer");
            assert_eq!(s.pow_rows.is_some(), statement == "PoQ");
        }
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
fn generator_proves_every_case() {
    let shapes = shapes();
    // `measure_all` panics if a proof does not verify.
    let rows = measure_all(&shapes, 1, &[Threads::One]);
    assert_eq!(rows.len(), CASES.len() * SUITES.len());
    for suite in SUITES {
        for case in CASES {
            let m = rows
                .iter()
                .find(|m| m.suite == suite && m.case == case)
                .unwrap_or_else(|| panic!("{case} {suite}"));
            assert_eq!(m.threads, 1);
            let b = &m.breakdown;
            assert_eq!(b.total, m.proof_bytes);
            assert!(b.class(MAIN) > 0 && b.class(PREP) > 0 && b.fri() > 0);
            // Every byte is attributed but container lengths.
            assert!(
                b.other < 64,
                "{case} {suite}: {} unattributed bytes",
                b.other
            );
        }
    }
    let table = markdown(&shapes, &rows, "test machine");
    for needle in SUITES.into_iter().chain(CASES).chain([
        "Preliminary — non-ZK — no security claim",
        "Where the bytes go",
        "VRF_order = p^k",
        "pre-private-UTXO PoL baseline",
        "≈ 45 KB",
        "≈ 47 KB",
        "periodic",
    ]) {
        assert!(table.contains(needle), "table lacks {needle:?}");
    }
    assert!(!table.contains("Keccak"), "no Keccak row or column");
    let csv = csv(&shapes, &rows);
    assert_eq!(csv.lines().count(), 1 + rows.len());
}
