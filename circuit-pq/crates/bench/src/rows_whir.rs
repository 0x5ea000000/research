//! Prover B's WHIR candidate (`--prover b-whir`): its constants, its shape
//! sweep, its extended sweep with the frontier, its model check and its
//! calibration rows. The main, PoQ, baseline and grinding sections are built
//! by [`crate::rows_b`] for any candidate, at WHIR's main shape here.
//!
//! - **main** ([`crate::rows_b::main_rows`]): {ZKTransfer, PoL} × suite and
//!   extension × regime × blowup 2 to 32 at the main shape: a first fold of
//!   one variable ([`WHIR_FIRST_MAIN`]: the input leaves hold 2 rows), later
//!   folds of four variables to a final polynomial of 64 ([`WHIR_MAIN`]), the
//!   root as the cap, independent batching, query proof of work 16 and every
//!   other site at most 16;
//! - **PoQ**, **grinding**: as FRI's, on WHIR's main rows;
//! - **baseline** ([`crate::rows_b::baseline_rows`]): `ρ = 1/8`, every
//!   query count A's 38, [`WHIR_BASELINE_OOD_SAMPLES`] out-of-domain sample,
//!   the main shape, 16 bits at the commit and query sites, nothing
//!   elsewhere, no level claimed;
//! - **WHIR shape** ([`whir_cells`]): first fold × later folds × final
//!   length × cap × batching at the blowup of each cell's smallest main
//!   row, ranked by expected bytes (`pq_security::prover_b_size::size_whir`),
//!   the top [`TOP`](crate::rows::TOP) measured;
//! - **extended** ([`whir_extended_cells`]): blowups up to 128 × final
//!   lengths up to 128 × every first and later fold × cap, widened up to
//!   1024 while the smallest shape sits at the edge, on the smallest suite
//!   and the best Goldilocks one per statement and regime (over KB⁶, on
//!   every suite: [`crate::rows_b::extended_suites`]), the top
//!   [`TOP`](crate::rows::TOP) of each cell measured, and its frontier
//!   ([`crate::rows_b::frontier`]);
//! - **model check** ([`model_check_rows`]): shapes the top ranks never
//!   reach (later folds of one or two variables, final lengths 8 to 16, caps
//!   3 and 4, every first fold), proven only to check the size model there,
//!   at a blowup of 32, which keeps every round's query count small.

use core::ops::RangeInclusive;

use pq_prover_b::Batching;
use pq_security::Regime;

use crate::rows::{CAPS, MAX_GRINDING, QUERY_POW};
use crate::rows_b::{self, BATCHINGS, BFriCell, BInstances, BRow, Shape, main_spec};
use crate::spec::{Prover, Section, Spec, Statement, SuiteExt};

/// The CSV of the WHIR matrix (in `docs/benchmarks`).
pub const WHIR_CSV_STEM: &str = "2026-12-15-prover-b-whir";
/// The main shape's first fold, as `k_0` (variables, `log2` of the input
/// leaves' rows).
pub const WHIR_FIRST_MAIN: usize = 1;
/// The main shape's later folds and final polynomial, as `(k, log2` of the
/// final length`)`: folds of four variables to a final polynomial of 64.
pub const WHIR_MAIN: (usize, usize) = (4, 6);
/// The first folds of the shape and extended sweeps (`k_0`).
pub const WHIR_LOG_FIRST_FOLDINGS: RangeInclusive<usize> = 1..=4;
/// The later folds of the shape and extended sweeps (`k`).
pub const WHIR_LOG_FOLDINGS: RangeInclusive<usize> = 1..=4;
/// The final lengths of the shape sweep (as `log2`).
pub const WHIR_LOG_FINALS: RangeInclusive<usize> = 0..=7;
/// The shapes of one WHIR shape cell: first fold × later folds × final
/// length × cap × batching.
pub const WHIR_SHAPES: usize = 4 * 4 * 8 * CAPS.len() * BATCHINGS.len();
/// The baseline's out-of-domain samples per round.
pub const WHIR_BASELINE_OOD_SAMPLES: usize = 1;
/// The baseline's commit proof of work, bits (its `max_grinding`).
pub const WHIR_BASELINE_COMMIT_POW: usize = 16;
/// The model check's shapes, `(k_0, k, log2` of the final length`, cap)`:
/// later folds of one or two variables (the top ranks fold three or four),
/// final lengths 8 to 16, caps 3 and 4, one per first fold at least.
pub const WHIR_MODEL_CHECK_SHAPES: [(usize, usize, usize, usize); 4] =
    [(1, 1, 4, 3), (2, 1, 4, 4), (3, 2, 4, 3), (4, 2, 3, 4)];
/// The model check's blowup (as `log2`): 32, which keeps every round's
/// query count small at final lengths of 8 and 16.
pub const WHIR_MODEL_CHECK_LOG_BLOWUP: usize = 5;
/// The calibration's rows ([`calibration_keys`]).
pub const CALIBRATION_ROWS: usize = 24;

/// WHIR's main matrix specs on `suites` at query proof of work 16 and
/// every other site at most 16.
pub fn whir_main_specs(suites: &[SuiteExt]) -> Vec<Spec> {
    rows_b::main_specs(Prover::BWhir, suites, QUERY_POW, MAX_GRINDING)
}

/// The shapes of a WHIR shape cell, without the caps: first fold × later
/// folds × final length × batching, the input leaves the first fold's
/// cosets.
pub fn whir_shapes() -> Vec<Shape> {
    let mut out = Vec::new();
    for log_first_folding in WHIR_LOG_FIRST_FOLDINGS {
        for log_folding in WHIR_LOG_FOLDINGS {
            for log_final in WHIR_LOG_FINALS {
                for batching in BATCHINGS {
                    out.push((log_first_folding, log_folding, log_final, true, batching));
                }
            }
        }
    }
    out
}

/// The WHIR shape sweep: for every (ZKTransfer or PoL, suite and extension,
/// regime) with a feasible row in WHIR's `main`, every shape of
/// [`whir_shapes`] × cap at the blowup of its smallest main row, re-tuned,
/// the feasible ones ranked by expected bytes.
pub fn whir_cells(instances: &BInstances, main: &[BRow]) -> Vec<BFriCell> {
    rows_b::shape_cells(instances, main, Section::WhirShape, &whir_shapes())
}

/// WHIR's extended sweep (`rows_b`'s rule): every first fold of
/// [`WHIR_LOG_FIRST_FOLDINGS`] × later fold of [`WHIR_LOG_FOLDINGS`] at
/// every blowup and final length of the extended grid, widened while the
/// smallest shape sits at its edge; each cell with its frontier.
pub fn whir_extended_cells(
    instances: &BInstances,
    main: &[BRow],
    cells: &[BFriCell],
) -> Vec<BFriCell> {
    rows_b::extended_cells(
        instances,
        main,
        cells,
        Prover::BWhir,
        Section::WhirExtended,
        &whir_folds(),
    )
}

/// The folds of WHIR's extended sweep, `(log_first_folding, log_folding,
/// coset_leaves)`.
pub fn whir_folds() -> Vec<(usize, usize, bool)> {
    let mut folds = Vec::new();
    for log_first_folding in WHIR_LOG_FIRST_FOLDINGS {
        for log_folding in WHIR_LOG_FOLDINGS {
            folds.push((log_first_folding, log_folding, true));
        }
    }
    folds
}

/// The first-fold sweep's cells, from the size model alone (nothing
/// proven): WHIR's shape cells ([`whir_cells`]) and extended cells
/// ([`whir_extended_cells`]) on the main rows of `suites` at query proof of
/// work 16 and every other site at most 16, as the run builds them
/// (`report_whir::first_fold_table` reads them).
pub fn first_fold_cells(
    instances: &BInstances,
    suites: &[SuiteExt],
) -> (Vec<BFriCell>, Vec<BFriCell>) {
    let main = rows_b::main_rows(instances, Prover::BWhir, suites, QUERY_POW, MAX_GRINDING);
    let cells = whir_cells(instances, &main);
    let extended = whir_extended_cells(instances, &main, &cells);
    (cells, extended)
}

/// The model check: PoL in the conjectured regime at blowup
/// 2^[`WHIR_MODEL_CHECK_LOG_BLOWUP`] on one suite per field of `suites`
/// (`SuiteExt::model_check`: gl-p2 GL³ and kb-p2 KB⁵ by default) in every
/// shape of [`WHIR_MODEL_CHECK_SHAPES`], independent batching: these shapes
/// check `pq_security::prover_b_size::size_whir` where no top-ranked row
/// does.
pub fn model_check_rows(instances: &BInstances, suites: &[SuiteExt]) -> Vec<BRow> {
    let mut specs = Vec::new();
    for suite_ext in SuiteExt::model_check(suites) {
        for (log_first_folding, log_folding, log_final, cap) in WHIR_MODEL_CHECK_SHAPES {
            specs.push(Spec {
                section: Section::ModelCheck,
                log_first_folding,
                log_arity: log_folding,
                log_final,
                cap,
                batching: Batching::Independent,
                ..main_spec(
                    Prover::BWhir,
                    Statement::Pol,
                    suite_ext,
                    Regime::Conjectured,
                    WHIR_MODEL_CHECK_LOG_BLOWUP,
                )
            });
        }
    }
    rows_b::evaluate_all(instances, &specs)
}

/// The calibration's [`CALIBRATION_ROWS`] row keys, picked among the proven
/// rows of `rows` (every row a full run builds, its section in its spec) by
/// [`rows_b::calibration_keys`]: 8 main rows (each statement and field at its
/// smallest and largest feasible blowup), then 2 PoQ, 2 baseline, 2
/// grinding, 3 WHIR shape, 3 model-check and 4 extended rows. `matrix
/// --prover b-whir --dry-run` prints them for `--keys … --phase
/// calibration`.
pub fn calibration_keys(rows: &[&BRow]) -> Vec<String> {
    rows_b::calibration_keys(
        rows,
        &[
            (Section::Poq, 2),
            (Section::Baseline, 2),
            (Section::Grinding, 2),
            (Section::WhirShape, 3),
            (Section::ModelCheck, 3),
            (Section::WhirExtended, 4),
        ],
    )
}
