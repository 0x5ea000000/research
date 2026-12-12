//! Prover B's row sets (FRI candidate), sized by its calculator
//! (`pq_security::prover_b`) without proving anything.
//!
//! A row is feasible when `tune_fri` reaches 128 composed bits in its regime
//! within the leakage budget and the salt rule (the prover accepts it), and
//! `assess_fri` confirms the zero-knowledge target D4 for it. A
//! configuration the prover's checks refuse (the LDE coset beyond the
//! field's two-adicity, query indices of more than 24 bits on KoalaBear, a
//! fold FRI refuses) is recorded infeasible with the refusal as its reason,
//! never proven. "Smallest" means the fewest expected bytes
//! (`pq_security::prover_b_size`).
//!
//! The sections follow prover A's ([`crate::rows`]) with B's axes:
//! - **main**: {ZKTransfer, PoL} × suite and extension × regime × blowup
//!   2 to 32, binary folding to a constant, the root as the cap, no input
//!   coset leaves, independent batching, query proof of work 16 and every
//!   other site at most 16;
//! - **PoQ**: the three roles at the main shape with the fewest PoQ bytes per
//!   regime;
//! - **baseline**: every statement at A's baseline (`ρ = 1/8`, 38 queries,
//!   query proof of work 16), no level claimed;
//! - **grinding**: A's trade-off on B's smallest main rows;
//! - **FRI shape**: arity × final length × cap × input coset leaves ×
//!   batching at the blowup of each cell's smallest main row, ranked by
//!   expected bytes, the top [`TOP`](crate::rows::TOP) measured;
//! - **extended**: blowups up to 128 × final lengths up to 128 × every arity
//!   × cap × coset leaves, widened beyond while the smallest shape sits at
//!   the edge ([`EXTENDED_LOG_BLOWUP_LIMIT`], [`EXTENDED_LOG_FINAL_LIMIT`]);
//!   the top [`TOP`](crate::rows::TOP) of each cell are measured, and its [`frontier`]
//!   within prover A's search range (the model's smallest shape at each
//!   blowup up to 128, final length at most 128).

use std::collections::{BTreeMap, BTreeSet};

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
use pq_prover::ZkParams;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb8};
use pq_prover_b::iopp::fri::{FriParams, fold_schedule};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::{Batching, Fri, Prepared, ProofShape};
use pq_security::prover_b::{self as calc, BTuneTarget, BTuned, Instance, ZkShape};
use pq_security::prover_b_size::{self, ProofSize};
use pq_security::{BaseField, Regime, Report, TuneTarget};

use crate::MatrixRow;
use crate::measure::Measured;
use crate::rows::{
    CAPS, Figures, GRINDING_BUDGETS, LOG_ARITIES, LOG_BLOWUPS, LOG_FINALS, MAX_GRINDING, QUERY_POW,
    Status,
};
use crate::spec::{CircuitKind, Prover, Section, Spec, Statement, SuiteExt, batching_name};
use crate::table::{self, Record, RowView};

/// The CSV of prover B's matrix (in `docs/benchmarks`).
pub const CSV_STEM: &str = "2026-12-11-prover-b-fri";
/// The batchings of the FRI shape sweep, the main matrix's first.
pub const BATCHINGS: [Batching; 2] = [Batching::Independent, Batching::Powers];
/// The shapes of one FRI shape cell: arity × final length × cap × input
/// coset leaves × batching.
pub const FRI_SHAPES: usize =
    LOG_ARITIES.len() * LOG_FINALS.len() * CAPS.len() * 2 * BATCHINGS.len();
/// The extended sweep's first grid: blowups 2 to 128, final lengths 1 to
/// 128 (as `log2`), every arity of [`LOG_ARITIES`], every cap, with and
/// without input coset leaves.
pub const EXTENDED_LOG_BLOWUPS: core::ops::RangeInclusive<usize> = 1..=7;
/// The extended sweep's first final lengths (as `log2`).
pub const EXTENDED_LOG_FINALS: core::ops::RangeInclusive<usize> = 0..=7;
/// The largest blowup (as `log2`) the extended sweep widens to while its
/// smallest shape sits at the blowup edge.
pub const EXTENDED_LOG_BLOWUP_LIMIT: usize = 10;
/// The largest final length (as `log2`) it widens to.
pub const EXTENDED_LOG_FINAL_LIMIT: usize = 10;

/// `SALT_ELEMS` of prover B on `suite_ext`'s field.
pub fn salt_elems(suite_ext: SuiteExt) -> usize {
    match suite_ext.ext().field {
        BaseField::Goldilocks => pq_prover_b::zk::salt_elems::<p3_goldilocks::Goldilocks>(),
        BaseField::KoalaBear => pq_prover_b::zk::salt_elems::<p3_koala_bear::KoalaBear>(),
    }
}

fn shape_instance<S, EF>(statement: Statement) -> Instance
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let circuit = match statement.circuit() {
        CircuitKind::Transfer => transfer_circuit::<S>(),
        CircuitKind::Pol => pol_circuit::<S>(),
        CircuitKind::Poq => poq_circuit::<S>(),
    };
    let params = BParams {
        log_blowup: 1,
        num_queries: 1,
        pow: PowSites::default(),
        batching: Batching::Powers,
        cap_height: 0,
        salt_elems: pq_prover_b::zk::salt_elems::<S::F>(),
    };
    let fri = FriParams {
        log_arity: 1,
        log_final_len: 0,
        input_coset_leaves: false,
    };
    let prepared = Prepared::<S, EF, Fri>::new(statement.id(), circuit, params, fri)
        .expect("prover B accepts the shape configuration");
    Instance::from_shape(&ProofShape::of(&prepared))
}

/// Prover B's instance of `statement`'s circuit in `suite_ext` (its shape
/// read from the prover at a configuration it accepts: lb 1, one query).
pub fn instance_of(suite_ext: SuiteExt, statement: Statement) -> Instance {
    match suite_ext {
        SuiteExt::GlP2Gl3 => shape_instance::<GlP2, Gl3>(statement),
        SuiteExt::GlP2Gl5 => shape_instance::<GlP2, Gl5>(statement),
        SuiteExt::GlRpoGl3 => shape_instance::<GlRpo, Gl3>(statement),
        SuiteExt::GlRpoGl5 => shape_instance::<GlRpo, Gl5>(statement),
        SuiteExt::KbP2Kb5 => shape_instance::<KbP2, Kb5>(statement),
        SuiteExt::KbP2Kb8 => shape_instance::<KbP2, Kb8>(statement),
        SuiteExt::KbRpoKb5 => shape_instance::<KbRpo, Kb5>(statement),
        SuiteExt::KbRpoKb8 => shape_instance::<KbRpo, Kb8>(statement),
    }
}

/// Prover B's instance of every statement circuit in every suite and
/// extension.
pub struct BInstances(BTreeMap<(SuiteExt, CircuitKind), Instance>);

impl BInstances {
    /// Reads every shape once.
    pub fn build() -> Self {
        let mut map = BTreeMap::new();
        for suite_ext in SuiteExt::ALL {
            for statement in [Statement::ZkTransfer, Statement::Pol, Statement::PoqCore] {
                map.insert(
                    (suite_ext, statement.circuit()),
                    instance_of(suite_ext, statement),
                );
            }
        }
        Self(map)
    }

    /// The instance of `statement` in `suite_ext`.
    pub fn get(&self, suite_ext: SuiteExt, statement: Statement) -> &Instance {
        &self.0[&(suite_ext, statement.circuit())]
    }
}

/// One prover-B row as its calculator sizes it.
#[derive(Clone, Debug)]
pub struct BRow {
    /// What was asked.
    pub spec: Spec,
    /// The verdict.
    pub status: Status,
    /// The shared parameters (tuned, or the baseline's).
    pub params: Option<BParams>,
    /// FRI's parameters.
    pub fri: Option<FriParams>,
    /// `assess_fri`'s three reports.
    pub reports: Vec<Report>,
    /// The expected bytes.
    pub model: Option<ProofSize>,
    /// `log2 T`, the tested degree.
    pub log_degree: usize,
    /// The fold rounds of the FRI schedule.
    pub fold_rounds: usize,
    /// Whether the instance has lookups (the lookup grinding site).
    pub has_lookups: bool,
}

impl BRow {
    /// The figures, if the calculator gave a configuration.
    pub fn figures(&self) -> Option<Figures> {
        let (params, fri) = (self.params.as_ref()?, self.fri.as_ref()?);
        (self.reports.len() == 3).then(|| {
            Figures::of(
                &self.reports,
                &calc::fri_shape(params, fri, self.log_degree),
                self.fold_rounds,
                self.has_lookups,
            )
        })
    }

    /// The expected bytes, `+∞` without a model.
    pub fn model_bytes(&self) -> f64 {
        self.model.map_or(f64::INFINITY, |m| m.total())
    }
}

/// The compact form of a configuration (the measurement-sharing key).
pub fn params_string(params: &BParams, fri: &FriParams) -> String {
    let g = params.pow;
    format!(
        "lb{} q{} g{}/{}/{}/{}/{} {} a{} f{} c{} cl{}",
        params.log_blowup,
        params.num_queries,
        g.lookup,
        g.ood,
        g.batch,
        g.commit,
        g.query,
        batching_name(params.batching),
        fri.log_arity,
        fri.log_final_len,
        params.cap_height,
        u8::from(fri.input_coset_leaves)
    )
}

impl MatrixRow for BRow {
    fn spec(&self) -> &Spec {
        &self.spec
    }

    fn status(&self) -> &Status {
        &self.status
    }

    fn with_status(&self, status: Status) -> Self {
        Self {
            status,
            ..self.clone()
        }
    }

    fn record(&self, one: Option<&Measured>, pool: Option<&Measured>) -> Record {
        table::record_of(
            &RowView {
                spec: &self.spec,
                status: &self.status,
                params: self.params_string(),
                figures: self.figures(),
                reports: &self.reports,
                model: self.model.map(|m| (m.total(), m.merkle_digests)),
            },
            one,
            pool,
        )
    }

    fn params_string(&self) -> String {
        match (&self.params, &self.fri) {
            (Some(p), Some(f)) => params_string(p, f),
            _ => String::new(),
        }
    }

    fn model_bytes(&self) -> f64 {
        BRow::model_bytes(self)
    }
}

/// FRI's parameters of `spec`.
pub fn fri_of(spec: &Spec) -> FriParams {
    FriParams {
        log_arity: spec.log_arity,
        log_final_len: spec.log_final,
        input_coset_leaves: spec.coset_leaves,
    }
}

/// `tune_fri` for `spec` on `instance`: `Err` with the reason when the
/// prover's checks refuse the configuration.
pub fn tune(spec: &Spec, instance: &Instance) -> Result<BTuned, String> {
    let regime = spec.regime.ok_or("a baseline row is not tuned")?;
    let se = spec.suite_ext;
    let target = BTuneTarget {
        base: TuneTarget {
            regime,
            log_blowup: spec.log_blowup,
            log_folding_factor: spec.log_arity,
            log_final_poly_len: spec.log_final,
            cap_height: spec.cap,
            query_pow: spec.query_pow,
            max_grinding: spec.max_grinding,
        },
        batching: spec.batching,
        coset_leaves: spec.coset_leaves,
    };
    calc::tune_fri(
        instance,
        &target,
        se.ext(),
        &se.hash(),
        &ZkShape {
            salt_elems: salt_elems(se),
        },
    )
    .map_err(|e| format!("refused: {e}"))
}

/// Sizes `spec` (a prover-B spec) on `instance`: `tune_fri` in its regime,
/// then `assess_fri` and the zero-knowledge check, then the size model. A
/// baseline spec takes A's baseline queries and query proof of work.
pub fn evaluate(spec: &Spec, instance: &Instance) -> BRow {
    let tuned = spec.regime.map(|_| tune(spec, instance));
    evaluate_tuned(spec, instance, tuned)
}

/// [`evaluate`] with the outcome of [`tune`] given (`None` for a baseline
/// spec); its cap is taken from `spec` (the cap changes no soundness or
/// zero-knowledge term, so a sweep tunes once per shape and caps it).
fn evaluate_tuned(spec: &Spec, instance: &Instance, tuned: Option<Result<BTuned, String>>) -> BRow {
    assert_eq!(spec.prover, Prover::BFri, "a prover-B spec");
    let se = spec.suite_ext;
    let ext = se.ext();
    let hash = se.hash();
    let fri = fri_of(spec);
    let mut row = BRow {
        spec: *spec,
        status: Status::Feasible,
        params: None,
        fri: None,
        reports: Vec::new(),
        model: None,
        log_degree: instance.log_degree(),
        fold_rounds: fold_schedule(instance.log_degree(), fri.log_arity, fri.log_final_len).len(),
        has_lookups: instance.logup.is_some(),
    };
    let params = match tuned {
        None => {
            row.status = Status::Baseline;
            let a = ZkParams::baseline(ext.degree);
            BParams {
                log_blowup: spec.log_blowup,
                num_queries: a.num_queries,
                pow: PowSites {
                    query: spec.query_pow,
                    ..PowSites::default()
                },
                batching: spec.batching,
                cap_height: spec.cap,
                salt_elems: salt_elems(se),
            }
        }
        Some(Err(reason)) | Some(Ok(BTuned::Infeasible { reason })) => {
            row.status = Status::Infeasible(reason);
            return row;
        }
        Some(Ok(BTuned::Feasible { params, .. })) => BParams {
            cap_height: spec.cap,
            ..params
        },
    };
    let reports = match calc::assess_fri(instance, &params, &fri, ext, &hash) {
        Ok(r) => r,
        Err(e) => {
            row.status = Status::Infeasible(format!("refused: {e}"));
            return row;
        }
    };
    let zk = &reports[0].zk;
    let zk_ok = zk.budget_ok && zk.salts_ok && (spec.regime.is_none() || zk.passes_128);
    if !zk_ok {
        row.status = Status::Infeasible(format!(
            "zero knowledge (D4): leakage budget {}, salts {} (s = {:.0} bits, log2 L = {:.2}), \
             total {:.2} bits",
            if zk.budget_ok { "ok" } else { "exceeded" },
            if zk.salts_ok { "ok" } else { "short" },
            zk.salt_bits,
            zk.log2_leaves,
            zk.total,
        ));
    }
    if let Some(regime) = spec.regime {
        let report = reports.iter().find(|r| r.regime == regime);
        if !report.is_some_and(|r| r.passes_128) {
            row.status = Status::Infeasible("the tuned configuration does not confirm".into());
        }
    }
    row.model = prover_b_size::size(instance, &params, &fri, ext, &hash).ok();
    row.params = Some(params);
    row.fri = Some(fri);
    row.reports = reports;
    row
}

/// The main matrix's spec of `statement`, `suite_ext`, `regime` at
/// `log_blowup` (module documentation).
pub fn main_spec(
    statement: Statement,
    suite_ext: SuiteExt,
    regime: Regime,
    log_blowup: usize,
) -> Spec {
    Spec {
        section: Section::Main,
        statement,
        suite_ext,
        regime: Some(regime),
        log_blowup,
        log_arity: 1,
        log_final: 0,
        cap: 0,
        query_pow: QUERY_POW,
        max_grinding: MAX_GRINDING,
        prover: Prover::BFri,
        batching: Batching::Independent,
        coset_leaves: false,
    }
}

/// The main matrix's specs, with the query proof of work `query_pow` and
/// at most `max_grinding` bits at every other site (the harness's
/// `--query-pow` and `--max-grinding`, as for prover A).
pub fn main_specs(query_pow: usize, max_grinding: usize) -> Vec<Spec> {
    let mut specs = Vec::new();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for suite_ext in SuiteExt::ALL {
            for regime in Regime::ALL {
                for log_blowup in LOG_BLOWUPS {
                    specs.push(Spec {
                        query_pow,
                        max_grinding,
                        ..main_spec(statement, suite_ext, regime, log_blowup)
                    });
                }
            }
        }
    }
    specs
}

/// Evaluates `specs`.
pub fn evaluate_all(instances: &BInstances, specs: &[Spec]) -> Vec<BRow> {
    specs
        .iter()
        .map(|s| evaluate(s, instances.get(s.suite_ext, s.statement)))
        .collect()
}

/// The main matrix ([`main_specs`]), sized.
pub fn main_rows(instances: &BInstances, query_pow: usize, max_grinding: usize) -> Vec<BRow> {
    evaluate_all(instances, &main_specs(query_pow, max_grinding))
}

/// The feasible row of `rows` with the fewest expected bytes that `keep`
/// accepts.
pub fn smallest_by(rows: &[BRow], keep: impl Fn(&Spec) -> bool) -> Option<&BRow> {
    rows.iter()
        .filter(|r| r.status == Status::Feasible && keep(&r.spec))
        .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()))
}

/// The smallest feasible row of `statement` in `regime`.
pub fn smallest(rows: &[BRow], statement: Statement, regime: Regime) -> Option<&BRow> {
    smallest_by(rows, |s| {
        s.statement == statement && s.regime == Some(regime)
    })
}

/// PoQ's rows: per regime, the main matrix's shape with the fewest expected
/// PoQ bytes, in the three roles.
pub fn poq_rows(instances: &BInstances) -> Vec<BRow> {
    let mut rows = Vec::new();
    for regime in Regime::ALL {
        let candidates: Vec<BRow> = main_specs(QUERY_POW, MAX_GRINDING)
            .into_iter()
            .filter(|s| s.statement == Statement::Pol && s.regime == Some(regime))
            .map(|s| Spec {
                section: Section::Poq,
                statement: Statement::PoqCore,
                ..s
            })
            .map(|s| evaluate(&s, instances.get(s.suite_ext, s.statement)))
            .collect();
        if let Some(best) = smallest_by(&candidates, |_| true) {
            for statement in Statement::POQ {
                let spec = Spec {
                    statement,
                    ..best.spec
                };
                rows.push(evaluate(&spec, instances.get(spec.suite_ext, statement)));
            }
        }
    }
    rows
}

/// The baseline rows: every statement, suite and extension at A's baseline
/// (`ZkParams::baseline`: `ρ = 1/8`, 38 queries, query proof of work 16,
/// binary folding to a constant, the root as the cap), independent
/// batching.
pub fn baseline_rows(instances: &BInstances) -> Vec<BRow> {
    let mut specs = Vec::new();
    for statement in Statement::ALL {
        for suite_ext in SuiteExt::ALL {
            let p = ZkParams::baseline(suite_ext.ext().degree);
            specs.push(Spec {
                section: Section::Baseline,
                statement,
                suite_ext,
                regime: None,
                log_blowup: p.log_blowup,
                log_arity: p.max_log_arity,
                log_final: p.log_final_poly_len,
                cap: p.cap_height,
                query_pow: p.query_pow_bits,
                max_grinding: 0,
                prover: Prover::BFri,
                batching: Batching::Independent,
                coset_leaves: false,
            });
        }
    }
    evaluate_all(instances, &specs)
}

/// The grinding trade-off, as A's ([`crate::rows::grinding_rows`]): for the
/// smallest ZKTransfer and PoL main row per regime, both budgets over
/// [`GRINDING_BUDGETS`]; then the same for the smallest KB⁵ proven-JB PoL
/// row unless it is already the smallest proven-JB PoL row.
pub fn grinding_rows(instances: &BInstances, main: &[BRow]) -> Vec<BRow> {
    let mut bases = Vec::new();
    for regime in Regime::ALL {
        for statement in [Statement::ZkTransfer, Statement::Pol] {
            bases.extend(smallest(main, statement, regime));
        }
    }
    if let Some(kb5) = smallest_by(main, |s| {
        s.statement == Statement::Pol
            && s.suite_ext.ext() == pq_security::Extension::KB5
            && s.regime == Some(Regime::ProvenJb)
    }) && !bases.iter().any(|b| b.spec == kb5.spec)
    {
        bases.push(kb5);
    }
    let mut specs = Vec::new();
    for best in bases {
        for query_pow in GRINDING_BUDGETS {
            for max_grinding in GRINDING_BUDGETS {
                specs.push(Spec {
                    section: Section::Grinding,
                    query_pow,
                    max_grinding,
                    ..best.spec
                });
            }
        }
    }
    evaluate_all(instances, &specs)
}

/// One cell of a FRI shape sweep.
#[derive(Clone, Debug)]
pub struct BFriCell {
    /// The cell: its statement, suite and extension, regime (and, in the
    /// FRI shape sweep, the main row whose blowup it keeps).
    pub base: Spec,
    /// The shapes evaluated.
    pub evaluated: usize,
    /// The feasible ones, by expected bytes.
    pub ranked: Vec<BRow>,
    /// The largest blowup evaluated (as `log2`).
    pub max_log_blowup: usize,
    /// The largest final length evaluated (as `log2`).
    pub max_log_final: usize,
    /// The extended sweep's frontier within prover A's search range
    /// ([`frontier`]); empty in the FRI shape sweep.
    pub frontier: Vec<BRow>,
}

/// The largest blowup and final length (as `log2`) of the frontier: prover
/// A's search range, 128 each.
pub const FRONTIER_LOG_MAX: usize = 7;

/// The frontier of an extended cell's `ranked` shapes (by expected bytes):
/// at each blowup up to 128, the shape with the fewest expected bytes whose
/// final length is at most 128 ([`FRONTIER_LOG_MAX`]), the first of equals
/// in the ranking. Chosen by the size model alone, it places the proof size
/// along the blowups of prover A's search range, where the prove time sets
/// the wallet budget's edge.
pub fn frontier(ranked: &[BRow]) -> Vec<BRow> {
    (1..=FRONTIER_LOG_MAX)
        .filter_map(|lb| {
            ranked
                .iter()
                .find(|r| r.spec.log_blowup == lb && r.spec.log_final <= FRONTIER_LOG_MAX)
                .cloned()
        })
        .collect()
}

/// Evaluates `spec` at every cap of [`CAPS`] with one tuning (the cap
/// changes no term), pushing the feasible rows to `ranked`; the count
/// evaluated.
fn every_cap(spec: Spec, instance: &Instance, ranked: &mut Vec<BRow>) -> usize {
    let tuned = tune(&Spec { cap: 0, ..spec }, instance);
    for cap in CAPS {
        let row = evaluate_tuned(&Spec { cap, ..spec }, instance, Some(tuned.clone()));
        if row.status == Status::Feasible {
            ranked.push(row);
        }
    }
    CAPS.len()
}

/// The FRI shape sweep: for every (ZKTransfer or PoL, suite and extension,
/// regime) with a feasible main row, every arity, final length, cap, input
/// coset leaves and batching at the blowup of its smallest main row,
/// re-tuned, the feasible ones ranked by expected bytes.
pub fn fri_cells(instances: &BInstances, main: &[BRow]) -> Vec<BFriCell> {
    let mut cells = Vec::new();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for suite_ext in SuiteExt::ALL {
            for regime in Regime::ALL {
                let Some(best) = smallest_by(main, |s| {
                    s.statement == statement && s.suite_ext == suite_ext && s.regime == Some(regime)
                }) else {
                    continue;
                };
                let instance = instances.get(suite_ext, statement);
                let mut evaluated = 0;
                let mut ranked = Vec::new();
                for log_arity in LOG_ARITIES {
                    for log_final in LOG_FINALS {
                        for coset_leaves in [false, true] {
                            for batching in BATCHINGS {
                                let spec = Spec {
                                    section: Section::FriShape,
                                    log_arity,
                                    log_final,
                                    coset_leaves,
                                    batching,
                                    ..best.spec
                                };
                                evaluated += every_cap(spec, instance, &mut ranked);
                            }
                        }
                    }
                }
                ranked.sort_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()));
                cells.push(BFriCell {
                    base: best.spec,
                    evaluated,
                    ranked,
                    max_log_blowup: best.spec.log_blowup,
                    max_log_final: LOG_FINALS[LOG_FINALS.len() - 1],
                    frontier: Vec::new(),
                });
            }
        }
    }
    cells
}

/// The suites and extensions of the extended sweep for `statement` in
/// `regime`: the one with the fewest expected bytes over `rows`, and the
/// best Goldilocks one if that is not already it.
pub fn extended_suites(rows: &[&BRow], statement: Statement, regime: Regime) -> Vec<SuiteExt> {
    let best = |gl_only: bool| {
        rows.iter()
            .filter(|r| {
                r.status == Status::Feasible
                    && r.spec.statement == statement
                    && r.spec.regime == Some(regime)
                    && (!gl_only || r.spec.suite_ext.ext().field == BaseField::Goldilocks)
            })
            .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()))
            .map(|r| r.spec.suite_ext)
    };
    let mut out: Vec<SuiteExt> = best(false).into_iter().collect();
    if let Some(gl) = best(true)
        && !out.contains(&gl)
    {
        out.push(gl);
    }
    out
}

/// The extended sweep: for ZKTransfer and PoL in every regime, on
/// [`extended_suites`] (from `main` and the sweep's `cells`), every blowup
/// of [`EXTENDED_LOG_BLOWUPS`] × final length of [`EXTENDED_LOG_FINALS`] ×
/// arity of [`LOG_ARITIES`] × cap × input coset leaves, independent
/// batching, re-tuned and ranked by expected bytes; then, while the
/// smallest shape sits at the largest blowup (or final length) evaluated,
/// one more blowup (final length), up to [`EXTENDED_LOG_BLOWUP_LIMIT`]
/// ([`EXTENDED_LOG_FINAL_LIMIT`]). Each cell also carries its
/// [`frontier`] within prover A's search range.
pub fn fri_extended_cells(
    instances: &BInstances,
    main: &[BRow],
    cells: &[BFriCell],
) -> Vec<BFriCell> {
    let pool: Vec<&BRow> = main
        .iter()
        .chain(cells.iter().flat_map(|c| &c.ranked))
        .collect();
    let mut out = Vec::new();
    for regime in Regime::ALL {
        for statement in [Statement::ZkTransfer, Statement::Pol] {
            for suite_ext in extended_suites(&pool, statement, regime) {
                let base = Spec {
                    section: Section::FriExtended,
                    log_blowup: 0,
                    log_arity: 0,
                    log_final: 0,
                    cap: 0,
                    ..main_spec(statement, suite_ext, regime, 0)
                };
                let instance = instances.get(suite_ext, statement);
                let mut evaluated = 0;
                let mut ranked = Vec::new();
                let mut done = BTreeSet::new();
                let mut max_lb = *EXTENDED_LOG_BLOWUPS.end();
                let mut max_lf = *EXTENDED_LOG_FINALS.end();
                loop {
                    for log_blowup in *EXTENDED_LOG_BLOWUPS.start()..=max_lb {
                        for log_final in *EXTENDED_LOG_FINALS.start()..=max_lf {
                            if !done.insert((log_blowup, log_final)) {
                                continue;
                            }
                            for log_arity in LOG_ARITIES {
                                for coset_leaves in [false, true] {
                                    let spec = Spec {
                                        log_blowup,
                                        log_arity,
                                        log_final,
                                        coset_leaves,
                                        ..base
                                    };
                                    evaluated += every_cap(spec, instance, &mut ranked);
                                }
                            }
                        }
                    }
                    ranked.sort_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()));
                    match ranked.first().map(|r| r.spec) {
                        Some(s) if s.log_blowup == max_lb && max_lb < EXTENDED_LOG_BLOWUP_LIMIT => {
                            max_lb += 1;
                        }
                        Some(s) if s.log_final == max_lf && max_lf < EXTENDED_LOG_FINAL_LIMIT => {
                            max_lf += 1;
                        }
                        _ => break,
                    }
                }
                out.push(BFriCell {
                    base,
                    evaluated,
                    frontier: frontier(&ranked),
                    ranked,
                    max_log_blowup: max_lb,
                    max_log_final: max_lf,
                });
            }
        }
    }
    out
}
