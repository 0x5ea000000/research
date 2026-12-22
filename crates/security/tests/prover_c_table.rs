//! The comparison table of prover C against prover B, printed as markdown by
//! one ignored test (`c_against_b_table`): for ZKTransfer and PoL, every
//! suite, extension and regime, the tuned prover-C row of each blowup from 2
//! to 128 (`pq_security::prover_c::tune`, its level confirmed by
//! `pq_security::prover_c::evaluate` and its size by
//! `pq_security::prover_c_size`), the best of them, and prover B's smallest
//! expected bytes from its own calculator (`tune_fri`, `tune_stir`,
//! `tune_whir` at the shapes of its main matrix) over the same blowups and
//! over its whole range of blowups, 2 to 1024.
//!
//! It runs no prover and measures nothing: every figure is the calculator's.
//! A mixed suite takes its statement suite's shape (the circuit is compiled
//! with the statement permutation) and its proof hash's digest and salts.
//!
//! `proven_jb_reaches_further` checks the proven-JB rows the fold grinding
//! site and Jo26's interleaving invariance make feasible.

use core::ops::RangeInclusive;

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_circuit::Circuit;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover::StatementId;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::{Batching, Fri, Prepared, ProofShape};
use pq_security::prover_b::{self, BTuneTarget, BTuned, Instance, ZkShape};
use pq_security::prover_b_stir::{self, BStirTuneTarget, BTunedStir};
use pq_security::prover_b_whir::{self, BTunedWhir, BWhirTuneTarget};
use pq_security::prover_c::{self, CShape};
use pq_security::{Extension, HashConfig, Regime, TuneTarget, prover_b_size, prover_c_size};

/// The blowups of the comparison (as `log2`): 2 to 128.
const LOG_BLOWUPS: RangeInclusive<usize> = 1..=7;
/// Prover B's whole range of blowups (as `log2`): 2 to 1024.
const B_LOG_BLOWUPS: RangeInclusive<usize> = 1..=10;

fn regime_name(regime: Regime) -> &'static str {
    match regime {
        Regime::ProvenUdr => "proven-UDR",
        Regime::ProvenJb => "proven-JB",
        Regime::Conjectured => "conjectured",
    }
}

fn salt<S: Suite>() -> usize {
    pq_prover_b::zk::salt_elems::<S::F>()
}

/// A statement's name, identifier and circuit.
type Named<S> = (&'static str, StatementId, fn() -> Circuit<S>);

fn statements<S: AirSuite>() -> [Named<S>; 2] {
    [
        (
            "ZKTransfer",
            StatementId::ZK_TRANSFER,
            transfer_circuit::<S>,
        ),
        ("PoL", StatementId::POL, pol_circuit::<S>),
    ]
}

/// Prover B's instance of a statement (its shape does not depend on the
/// configuration).
fn b_instance<S, EF>(id: StatementId, circuit: Circuit<S>) -> Instance
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let p = Prepared::<S, EF, Fri>::new(
        id,
        circuit,
        BParams {
            log_blowup: 1,
            num_queries: 1,
            pow: PowSites::default(),
            batching: Batching::Powers,
            cap_height: 2,
            salt_elems: salt::<S>(),
        },
        FriParams {
            log_arity: 1,
            log_final_len: 0,
            input_coset_leaves: false,
        },
    )
    .expect("the baseline configuration");
    Instance::from_shape(&ProofShape::of(&p))
}

fn base_target(regime: Regime, log_blowup: usize, fold: usize, final_len: usize) -> TuneTarget {
    TuneTarget {
        regime,
        log_blowup,
        log_folding_factor: fold,
        log_final_poly_len: final_len,
        cap_height: 0,
        query_pow: 16,
        max_grinding: 16,
    }
}

/// The Merkle cap heights the comparison gives prover B, as prover C's
/// search takes: the cap enters no soundness term of either prover, only the
/// size.
const B_CAPS: RangeInclusive<usize> = 0..=4;

/// Prover B's smallest expected bytes over `blowups`: its three candidates at
/// the shapes of its main matrix (FRI folding by two to a single
/// coefficient; STIR and WHIR a first fold of one variable, later folds of
/// four to a final polynomial of 64; independent batching, query proof of
/// work 16 and every other site at most 16), each sized at every cap height
/// of [`B_CAPS`]. It is not prover B's whole shape sweep: its matrix also
/// varies the folds, the final lengths and the batching, where it finds
/// smaller proofs still.
fn b_smallest(
    instance: &Instance,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
    regime: Regime,
    blowups: RangeInclusive<usize>,
) -> Option<f64> {
    let mut best: Option<f64> = None;
    for log_blowup in blowups {
        let mut keep = |bytes: f64| {
            if best.is_none_or(|b| bytes < b) {
                best = Some(bytes);
            }
        };
        let fri_target = BTuneTarget {
            base: base_target(regime, log_blowup, 1, 0),
            batching: Batching::Independent,
            coset_leaves: false,
        };
        if let Ok(BTuned::Feasible { params, fri, .. }) =
            prover_b::tune_fri(instance, &fri_target, ext, hash, zk)
        {
            for cap_height in B_CAPS {
                let params = BParams {
                    cap_height,
                    ..params.clone()
                };
                if let Ok(size) = prover_b_size::size(instance, &params, &fri, ext, hash) {
                    keep(size.total());
                }
            }
        }
        let stir_target = BStirTuneTarget {
            base: base_target(regime, log_blowup, 4, 6),
            log_first_folding: 1,
            batching: Batching::Independent,
        };
        if let Ok(BTunedStir::Feasible { params, stir, .. }) =
            prover_b_stir::tune_stir(instance, &stir_target, ext, hash, zk)
        {
            for cap_height in B_CAPS {
                let params = BParams {
                    cap_height,
                    ..params.clone()
                };
                if let Ok(size) = prover_b_size::size_stir(instance, &params, &stir, ext, hash) {
                    keep(size.total());
                }
            }
        }
        let whir_target = BWhirTuneTarget {
            base: base_target(regime, log_blowup, 4, 6),
            log_first_folding: 1,
            batching: Batching::Independent,
        };
        if let Ok(BTunedWhir::Feasible { params, whir, .. }) =
            prover_b_whir::tune_whir(instance, &whir_target, ext, hash, zk)
        {
            for cap_height in B_CAPS {
                let params = BParams {
                    cap_height,
                    ..params.clone()
                };
                if let Ok(size) = prover_b_size::size_whir(instance, &params, &whir, ext, hash) {
                    keep(size.total());
                }
            }
        }
    }
    best
}

/// One prover-C cell: the tuned row of one blowup.
struct CCell {
    log_blowup: usize,
    params: String,
    bits: f64,
    bytes: f64,
    binding: &'static str,
}

/// One line of the comparison: a statement, suite, extension and regime.
struct Row {
    statement: &'static str,
    suite: &'static str,
    ext: &'static str,
    regime: Regime,
    cells: Vec<CCell>,
    b_same: Option<f64>,
    b_all: Option<f64>,
}

impl Row {
    /// The cell with the fewest expected bytes.
    fn best(&self) -> Option<&CCell> {
        self.cells
            .iter()
            .filter(|c| c.bytes.is_finite())
            .reduce(|a, b| if b.bytes < a.bytes { b } else { a })
    }
}

/// Prover C's tuned row at every blowup of [`LOG_BLOWUPS`].
fn c_cells(shape: &CShape, hash: &HashConfig, ext: Extension, regime: Regime) -> Vec<CCell> {
    LOG_BLOWUPS
        .map(
            |log_blowup| match prover_c::tune(shape, hash, ext, regime, log_blowup) {
                None => CCell {
                    log_blowup,
                    params: "infeasible".into(),
                    bits: 0.0,
                    bytes: f64::INFINITY,
                    binding: "-",
                },
                Some(params) => {
                    let dims = prover_c::dims_for(shape, &params, ext, hash).expect("dims");
                    let reports = prover_c::evaluate(shape, &params, ext, hash).expect("evaluate");
                    let r = reports
                        .iter()
                        .find(|r| r.regime == regime)
                        .expect("a report per regime");
                    assert!(r.passes_128 && r.zk.passes_128, "a tuned row passes");
                    CCell {
                        log_blowup,
                        params: format!(
                            "n={} k={:?} t={:?} g={}/{}/{}/{}/{} c{}{}",
                            params.stages(),
                            params.foldings,
                            params.queries,
                            params.pow.zero,
                            params.pow.ood,
                            params.pow.batch,
                            params.pow.query,
                            params.pow.fold,
                            params.cap_height,
                            r.m.map_or(String::new(), |m| format!(" m={m}")),
                        ),
                        bits: r.composed_bits,
                        bytes: prover_c_size::expected_bytes(&dims),
                        binding: r.binding_term,
                    }
                }
            },
        )
        .collect()
}

/// Every row of one suite and extension.
fn rows_of<S, EF>(ext: Extension, ext_name: &'static str, out: &mut Vec<Row>)
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let hash = HashConfig::of_suite::<S>();
    let zk = ZkShape {
        salt_elems: salt::<S>(),
    };
    for (statement, id, circuit) in statements::<S>() {
        let shape = CShape::from_r1cs(&circuit().r1cs());
        let instance = b_instance::<S, EF>(id, circuit());
        for regime in Regime::ALL {
            out.push(Row {
                statement,
                suite: S::NAME,
                ext: ext_name,
                regime,
                cells: c_cells(&shape, &hash, ext, regime),
                b_same: b_smallest(&instance, ext, &hash, &zk, regime, LOG_BLOWUPS),
                b_all: b_smallest(&instance, ext, &hash, &zk, regime, B_LOG_BLOWUPS),
            });
        }
    }
}

fn kb(bytes: f64) -> String {
    if bytes.is_finite() {
        format!("{:.1}", bytes / 1000.0)
    } else {
        "-".into()
    }
}

fn kb_opt(bytes: Option<f64>) -> String {
    bytes.map_or("-".into(), kb)
}

#[test]
#[ignore = "prints the comparison table: hundreds of parameter searches"]
fn c_against_b_table() {
    let mut rows = Vec::new();
    rows_of::<GlP2, Gl3>(Extension::GL3, "GL3", &mut rows);
    rows_of::<GlP2, Gl5>(Extension::GL5, "GL5", &mut rows);
    rows_of::<GlRpo, Gl3>(Extension::GL3, "GL3", &mut rows);
    rows_of::<GlRpo, Gl5>(Extension::GL5, "GL5", &mut rows);
    rows_of::<GlRpoP2, Gl3>(Extension::GL3, "GL3", &mut rows);
    rows_of::<GlRpoP2, Gl5>(Extension::GL5, "GL5", &mut rows);
    rows_of::<KbP2, Kb5>(Extension::KB5, "KB5", &mut rows);
    rows_of::<KbP2, Kb6>(Extension::KB6, "KB6", &mut rows);
    rows_of::<KbP2, Kb8>(Extension::KB8, "KB8", &mut rows);
    rows_of::<KbRpo, Kb5>(Extension::KB5, "KB5", &mut rows);
    rows_of::<KbRpo, Kb6>(Extension::KB6, "KB6", &mut rows);
    rows_of::<KbRpo, Kb8>(Extension::KB8, "KB8", &mut rows);
    rows_of::<KbRpoP2, Kb5>(Extension::KB5, "KB5", &mut rows);
    rows_of::<KbRpoP2, Kb6>(Extension::KB6, "KB6", &mut rows);
    rows_of::<KbRpoP2, Kb8>(Extension::KB8, "KB8", &mut rows);

    println!("TABLE-START");
    println!("## The best prover-C row per cell, against prover B\n");
    println!(
        "| Statement | Suite | Ext | Regime | C blowup | C bits | C kB | C binding term | B kB (blowup ≤ 128) | B kB (every blowup) | C/B |"
    );
    println!("|---|---|---|---|---:|---:|---:|---|---:|---:|---:|");
    for row in &rows {
        let (blowup, bits, bytes, binding) = row.best().map_or(
            (String::from("-"), String::from("-"), f64::INFINITY, "-"),
            |c| {
                (
                    format!("{}", 1usize << c.log_blowup),
                    format!("{:.2}", c.bits),
                    c.bytes,
                    c.binding,
                )
            },
        );
        let ratio = match (bytes.is_finite(), row.b_same) {
            (true, Some(b)) => format!("{:.2}", bytes / b),
            _ => "-".into(),
        };
        println!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |",
            row.statement,
            row.suite,
            row.ext,
            regime_name(row.regime),
            blowup,
            bits,
            kb(bytes),
            binding,
            kb_opt(row.b_same),
            kb_opt(row.b_all),
            ratio,
        );
    }
    println!("\n## The full grid\n");
    println!(
        "| Statement | Suite | Ext | Regime | Blowup | Bits | kB | Binding term | Parameters |"
    );
    println!("|---|---|---|---|---:|---:|---:|---|---|");
    for row in &rows {
        for c in &row.cells {
            println!(
                "| {} | {} | {} | {} | {} | {} | {} | {} | {} |",
                row.statement,
                row.suite,
                row.ext,
                regime_name(row.regime),
                1usize << c.log_blowup,
                if c.bytes.is_finite() {
                    format!("{:.2}", c.bits)
                } else {
                    "-".into()
                },
                kb(c.bytes),
                c.binding,
                c.params,
            );
        }
    }
    println!("TABLE-END");
}

/// ZKTransfer in proven-JB reaches 128.00 composed bits where the stage
/// fold term cut it before C had a fold grinding site and before Jo26's
/// interleaving invariance replaced CFW Lemma 3.20's union bound: on KB⁶ at
/// blowups 32, 64 and 128 and on GL³ at blowups 64 and 128 (KB⁶ stopped at
/// 16, GL³ at 32). Every tuned row is confirmed by
/// `evaluate`, zero knowledge included, and its fold grinding is the least
/// at the multiplicity it was solved at: one bit fewer and it fails there.
#[test]
fn proven_jb_reaches_further() {
    fn check<S: AirSuite>(ext: Extension, log_blowups: &[usize]) {
        let hash = HashConfig::of_suite::<S>();
        let shape = CShape::from_r1cs(&transfer_circuit::<S>().r1cs());
        let regime = Regime::ProvenJb;
        for &log_blowup in log_blowups {
            let what = format!("{ext:?} blowup {}", 1usize << log_blowup);
            let params = prover_c::tune(&shape, &hash, ext, regime, log_blowup)
                .unwrap_or_else(|| panic!("{what}: no proven-JB row"));
            let r = prover_c::evaluate(&shape, &params, ext, &hash)
                .expect("evaluate")
                .into_iter()
                .find(|r| r.regime == regime)
                .expect("a report");
            assert!(
                r.passes_128 && r.composed_bits >= 128.0 && r.zk.passes_128,
                "{what}: {:.2} bits",
                r.composed_bits
            );
            // At the multiplicity the row was solved at, one fold bit fewer
            // is short.
            if params.pow.fold > 0 {
                let mut fewer = params.clone();
                fewer.pow.fold -= 1;
                let at = |p: &prover_c::CParams, m| {
                    prover_c::evaluate_at(&shape, p, ext, &hash, regime, m)
                        .expect("evaluate")
                        .passes_128
                };
                assert!(
                    prover_c::JB_MULTIPLICITIES
                        .into_iter()
                        .any(|m| at(&params, m) && !at(&fewer, m)),
                    "{what}: one fold bit fewer still passes"
                );
            }
        }
    }
    check::<GlP2>(Extension::GL3, &[6, 7]);
    check::<KbP2>(Extension::KB6, &[5, 6, 7]);
}
