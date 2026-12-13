//! Prover B's STIR candidate (`--prover b-stir`): its constants, its shape
//! sweep, its extended sweep with the frontier, its model check and its
//! calibration rows. The main, PoQ, baseline and grinding sections are built
//! by [`crate::rows_b`] for either candidate, at STIR's main shape here.
//!
//! - **main** ([`crate::rows_b::main_rows`]): {ZKTransfer, PoL} × suite and
//!   extension × regime × blowup 2 to 32 at the main shape: first fold by
//!   2 ([`STIR_FIRST_MAIN`]), later folds by 16 to a final polynomial of 64
//!   ([`STIR_MAIN`]), the root as the cap, independent batching, query proof
//!   of work 16 and every other site at most 16; the input trees' leaves
//!   are the first fold's cosets (STIR's construction);
//! - **PoQ**, **grinding**: as FRI's, on STIR's main rows;
//! - **baseline** ([`crate::rows_b::baseline_rows`]): `ρ = 1/8`, every
//!   query count A's 38, [`STIR_BASELINE_OOD_SAMPLES`] out-of-domain sample,
//!   the main shape, 16 bits at the commit and query sites, nothing
//!   elsewhere, no level claimed;
//! - **STIR shape** ([`stir_cells`]): first fold × later folds × final
//!   length × cap × batching at the blowup of each cell's smallest main
//!   row, ranked by expected bytes (`pq_security::prover_b_size::size_stir`),
//!   the top [`TOP`](crate::rows::TOP) measured;
//! - **extended** ([`stir_extended_cells`]): blowups up to 128 × final
//!   lengths up to 128 × every first and later fold × cap, widened up to
//!   1024 while the smallest shape sits at the edge, on the smallest suite
//!   and the best Goldilocks one per statement and regime, the top
//!   [`TOP`](crate::rows::TOP) of each cell measured, and its frontier
//!   ([`crate::rows_b::frontier`]: at each blowup up to 128, the model's
//!   smallest shape with a final length of at most 128);
//! - **model check** ([`model_check_rows`]): shapes the top ranks never reach
//!   (later folds by 4, final lengths 8 to 16, caps 3 and 4, every first
//!   fold), proven only to check the size model there. STIR needs
//!   `t_{M−1} + s` below the last round's degree `d_M`, four times the
//!   final length with folds by 4, so final lengths of 2 or 4 are refused at
//!   the query counts the conjectured regime needs; the blowup of 32 keeps
//!   those counts low enough for finals of 8 and 16.

use core::ops::RangeInclusive;

use pq_prover_b::Batching;
use pq_security::Regime;

use crate::rows::{CAPS, MAX_GRINDING, QUERY_POW, Status};
use crate::rows_b::{self, BATCHINGS, BFriCell, BInstances, BRow, Shape, main_spec};
use crate::spec::{Prover, Section, Spec, Statement, SuiteExt};

/// The CSV of the STIR matrix (in `docs/benchmarks`).
pub const STIR_CSV_STEM: &str = "2026-12-13-prover-b-stir";
/// The main shape's first fold, as `log2 k_0`.
pub const STIR_FIRST_MAIN: usize = 1;
/// The main shape's later folds and final polynomial, as `(log2 k, log2`
/// of the final length`)`: folds by 16 to a final polynomial of 64.
pub const STIR_MAIN: (usize, usize) = (4, 6);
/// The first folds of the shape and extended sweeps (`log2 k_0`).
pub const STIR_LOG_FIRST_FOLDINGS: RangeInclusive<usize> = 1..=4;
/// The later folds of the shape and extended sweeps (`log2 k`).
pub const STIR_LOG_FOLDINGS: RangeInclusive<usize> = 2..=4;
/// The final lengths of the shape sweep (as `log2`).
pub const STIR_LOG_FINALS: RangeInclusive<usize> = 0..=6;
/// The shapes of one STIR shape cell: first fold × later folds × final
/// length × cap × batching.
pub const STIR_SHAPES: usize = 4 * 3 * 7 * CAPS.len() * BATCHINGS.len();
/// The baseline's out-of-domain samples per round.
pub const STIR_BASELINE_OOD_SAMPLES: usize = 1;
/// The baseline's commit proof of work, bits (its `max_grinding`).
pub const STIR_BASELINE_COMMIT_POW: usize = 16;
/// The model check's shapes, `(log2 k_0, log2 k, log2` of the final length`,
/// cap)`: later folds by 4, final lengths 8 to 16, caps 3 and 4, one per
/// first fold at least. Final lengths of 2 or 4 are refused with folds by 4
/// (`t_{M−1} + s` must stay below `d_M`, four times the final length, and
/// the conjectured regime needs more queries than that).
pub const STIR_MODEL_CHECK_SHAPES: [(usize, usize, usize, usize); 4] =
    [(1, 2, 4, 3), (2, 2, 4, 4), (3, 2, 3, 3), (4, 2, 4, 4)];
/// The model check's blowup (as `log2`): 32, so that the last round's
/// queries stay below `d_M` at final lengths of 8 and 16.
pub const STIR_MODEL_CHECK_LOG_BLOWUP: usize = 5;
/// The calibration's rows ([`calibration_keys`]).
pub const CALIBRATION_ROWS: usize = 24;

/// STIR's main matrix specs at query proof of work 16 and every other site
/// at most 16.
pub fn stir_main_specs() -> Vec<Spec> {
    rows_b::main_specs(Prover::BStir, QUERY_POW, MAX_GRINDING)
}

/// The shapes of a STIR shape cell, without the caps: first fold × later
/// folds × final length × batching, the input leaves the first fold's
/// cosets.
pub fn stir_shapes() -> Vec<Shape> {
    let mut out = Vec::new();
    for log_first_folding in STIR_LOG_FIRST_FOLDINGS {
        for log_folding in STIR_LOG_FOLDINGS {
            for log_final in STIR_LOG_FINALS {
                for batching in BATCHINGS {
                    out.push((log_first_folding, log_folding, log_final, true, batching));
                }
            }
        }
    }
    out
}

/// The STIR shape sweep: for every (ZKTransfer or PoL, suite and extension,
/// regime) with a feasible row in STIR's `main`, every shape of
/// [`stir_shapes`] × cap at the blowup of its smallest main row, re-tuned,
/// the feasible ones ranked by expected bytes.
pub fn stir_cells(instances: &BInstances, main: &[BRow]) -> Vec<BFriCell> {
    rows_b::shape_cells(instances, main, Section::StirShape, &stir_shapes())
}

/// STIR's extended sweep (`rows_b`'s rule): every first fold of
/// [`STIR_LOG_FIRST_FOLDINGS`] × later fold of [`STIR_LOG_FOLDINGS`] at
/// every blowup and final length of the extended grid, widened while the
/// smallest shape sits at its edge; each cell with its frontier.
pub fn stir_extended_cells(
    instances: &BInstances,
    main: &[BRow],
    cells: &[BFriCell],
) -> Vec<BFriCell> {
    let mut folds = Vec::new();
    for log_first_folding in STIR_LOG_FIRST_FOLDINGS {
        for log_folding in STIR_LOG_FOLDINGS {
            folds.push((log_first_folding, log_folding, true));
        }
    }
    rows_b::extended_cells(
        instances,
        main,
        cells,
        Prover::BStir,
        Section::StirExtended,
        &folds,
    )
}

/// The first-fold sweep's cells, from the size model alone (nothing
/// proven): STIR's shape cells ([`stir_cells`]) and extended cells
/// ([`stir_extended_cells`]) on the main rows at query proof of work 16 and
/// every other site at most 16, as the run builds them; each cell ranks
/// every feasible shape of every first fold of [`STIR_LOG_FIRST_FOLDINGS`]
/// (`report_stir::first_fold_table` reads them).
pub fn first_fold_cells(instances: &BInstances) -> (Vec<BFriCell>, Vec<BFriCell>) {
    let main = rows_b::main_rows(instances, Prover::BStir, QUERY_POW, MAX_GRINDING);
    let cells = stir_cells(instances, &main);
    let extended = stir_extended_cells(instances, &main, &cells);
    (cells, extended)
}

/// The model check: PoL in the conjectured regime at blowup
/// 2^[`STIR_MODEL_CHECK_LOG_BLOWUP`] on gl-p2 GL³ and kb-p2 KB⁵ (one suite
/// per field) in every shape of [`STIR_MODEL_CHECK_SHAPES`], independent
/// batching: the shape sweep's top ranks fold by 8 or 16 later, so these
/// shapes check `pq_security::prover_b_size::size_stir` where no top-ranked
/// row does.
pub fn model_check_rows(instances: &BInstances) -> Vec<BRow> {
    let mut specs = Vec::new();
    for suite_ext in [SuiteExt::GlP2Gl3, SuiteExt::KbP2Kb5] {
        for (log_first_folding, log_folding, log_final, cap) in STIR_MODEL_CHECK_SHAPES {
            specs.push(Spec {
                section: Section::ModelCheck,
                log_first_folding,
                log_arity: log_folding,
                log_final,
                cap,
                batching: Batching::Independent,
                ..main_spec(
                    Prover::BStir,
                    Statement::Pol,
                    suite_ext,
                    Regime::Conjectured,
                    STIR_MODEL_CHECK_LOG_BLOWUP,
                )
            });
        }
    }
    rows_b::evaluate_all(instances, &specs)
}

/// `n` rows of `rows` spread evenly over them (all of them if fewer).
fn spread<'r>(rows: &[&'r BRow], n: usize) -> Vec<&'r BRow> {
    if rows.len() <= n {
        return rows.to_vec();
    }
    (0..n)
        .map(|i| rows[i * (rows.len() - 1) / (n - 1).max(1)])
        .collect()
}

/// The calibration's [`CALIBRATION_ROWS`] row keys, picked among the proven
/// rows of `rows` (every row a full run builds, its section in its spec):
/// in the main matrix, for each statement and field, the feasible row with
/// the smallest blowup and the one with the largest (8 rows); then, spread
/// evenly over each section's proven rows in order, 2 PoQ, 2 baseline, 2
/// grinding, 3 STIR shape, 3 model-check and 4 extended rows (fewer where a
/// section has fewer). Both statements, both fields and low and high
/// blowups are among them; `matrix --prover b-stir --dry-run` prints them
/// for `--keys … --phase calibration`.
pub fn calibration_keys(rows: &[&BRow]) -> Vec<String> {
    let proven = |section: Section| -> Vec<&BRow> {
        rows.iter()
            .copied()
            .filter(|r| r.spec.section == section && r.status.is_proven())
            .collect()
    };
    let mut out: Vec<&BRow> = Vec::new();
    let main = proven(Section::Main);
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for field in [
            pq_security::BaseField::Goldilocks,
            pq_security::BaseField::KoalaBear,
        ] {
            let of: Vec<&BRow> = main
                .iter()
                .copied()
                .filter(|r| {
                    r.status == Status::Feasible
                        && r.spec.statement == statement
                        && r.spec.suite_ext.ext().field == field
                })
                .collect();
            let low = of.iter().min_by_key(|r| r.spec.log_blowup);
            let high = of.iter().max_by_key(|r| r.spec.log_blowup);
            out.extend(low.into_iter().chain(high).copied());
        }
    }
    for (section, n) in [
        (Section::Poq, 2),
        (Section::Baseline, 2),
        (Section::Grinding, 2),
        (Section::StirShape, 3),
        (Section::ModelCheck, 3),
        (Section::StirExtended, 4),
    ] {
        let picked: Vec<&BRow> = proven(section)
            .into_iter()
            .filter(|r| !out.iter().any(|o| o.spec == r.spec))
            .collect();
        out.extend(spread(&picked, n));
    }
    let mut keys: Vec<String> = Vec::new();
    for r in out {
        let key = r.spec.key();
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    keys
}
