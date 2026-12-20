//! The row sets of the matrix, sized by the calculator without proving
//! anything.
//!
//! A row is feasible when `pq_security::tune` reaches 128 bits in its regime
//! **and** `pq_security::assess` passes the zero-knowledge target D4 for the
//! tuned configuration (Plonky3's masking budget, the salt check
//! `s ≥ 128 + log2 L` and the statistical total): `tune` decides on soundness
//! alone. "Smallest" always means the fewest expected bytes
//! (`pq_security::size`); the measured bytes of one proof scatter around that
//! expectation with the query positions.

use std::collections::BTreeMap;

use pq_air::AirSuite;
use pq_circuit::Circuit;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover::ZkParams;
use pq_security::size::{ProofSize, size};
use pq_security::{
    FriShape, Grinding, Instance, Regime, Report, TuneTarget, Tuned, ZkShape, assess, tune,
};

use crate::spec::{CircuitKind, Prover, Section, Spec, Statement, SuiteExt};
use pq_prover_b::Batching;

/// The blowups of the main matrix, as `log2`: 2, 4, 8, 16, 32.
pub const LOG_BLOWUPS: [usize; 5] = [1, 2, 3, 4, 5];
/// The main table's query proof of work (security review §4.8).
pub const QUERY_POW: usize = 16;
/// The main table's cap on every other grinding site (security review §4.4).
pub const MAX_GRINDING: usize = 16;
/// The grinding budgets of the trade-off, for both the query proof of work
/// and the cap on the other sites.
pub const GRINDING_BUDGETS: [usize; 6] = [0, 8, 12, 16, 20, 24];
/// The folding arities of the FRI shape sweep, as `log2`: 2, 4, 8, 16.
pub const LOG_ARITIES: [usize; 4] = [1, 2, 3, 4];
/// The final polynomial lengths of the sweep, as `log2`.
pub const LOG_FINALS: [usize; 6] = [0, 1, 2, 3, 4, 5];
/// The Merkle cap heights of the sweep.
pub const CAPS: [usize; 5] = [0, 1, 2, 3, 4];
/// Configurations measured per cell of the FRI shape sweeps, prover A's and
/// prover B's.
pub const TOP: usize = 3;
/// The blowups of the extended sweep, as `log2`: 2 to 128.
pub const EXTENDED_LOG_BLOWUPS: [usize; 7] = [1, 2, 3, 4, 5, 6, 7];
/// The final polynomial lengths of the extended sweep, as `log2`: 32, 64,
/// 128.
pub const EXTENDED_LOG_FINALS: [usize; 3] = [5, 6, 7];
/// The folding arities of the extended sweep, as `log2`: 8 and 16, the
/// arities the sweep's top ranks use.
pub const EXTENDED_LOG_ARITIES: [usize; 2] = [3, 4];

/// The zero-knowledge instance of every statement circuit of every suite
/// (`Instance::from_circuit(circuit, true)`).
pub struct Instances(BTreeMap<(&'static str, CircuitKind), Instance>);

/// The circuit `kind` on suite `S`.
pub(crate) fn circuit_of<S: AirSuite>(kind: CircuitKind) -> Circuit<S> {
    match kind {
        CircuitKind::Transfer => transfer_circuit::<S>(),
        CircuitKind::Pol => pol_circuit::<S>(),
        CircuitKind::Poq => poq_circuit::<S>(),
    }
}

fn circuit_instance<S: AirSuite>(kind: CircuitKind) -> Instance {
    Instance::from_circuit(&circuit_of::<S>(kind), true)
}

/// The zero-knowledge instance of `statement`'s circuit in `suite_ext`'s
/// suite (the circuit built once for it).
///
/// # Panics
///
/// For a suite other than the six (a new `SuiteExt` must be added here).
pub fn instance_of(suite_ext: SuiteExt, statement: Statement) -> Instance {
    let kind = statement.circuit();
    match suite_ext.suite() {
        "gl-p2" => circuit_instance::<GlP2>(kind),
        "gl-rpo" => circuit_instance::<GlRpo>(kind),
        "kb-p2" => circuit_instance::<KbP2>(kind),
        "kb-rpo" => circuit_instance::<KbRpo>(kind),
        "gl-rpo-p2" => circuit_instance::<GlRpoP2>(kind),
        "kb-rpo-p2" => circuit_instance::<KbRpoP2>(kind),
        suite => panic!("unknown suite {suite}"),
    }
}

impl Instances {
    /// Builds every circuit once.
    pub fn build() -> Self {
        let mut map = BTreeMap::new();
        for suite_ext in [
            SuiteExt::GlP2Gl3,
            SuiteExt::GlRpoGl3,
            SuiteExt::KbP2Kb5,
            SuiteExt::KbRpoKb5,
        ] {
            for statement in [Statement::ZkTransfer, Statement::Pol, Statement::PoqCore] {
                map.insert(
                    (suite_ext.suite(), statement.circuit()),
                    instance_of(suite_ext, statement),
                );
            }
        }
        Self(map)
    }

    /// The instance of `statement` in `suite_ext`'s suite: its statement
    /// suite's (`SuiteExt::statement`), the same circuit.
    pub fn get(&self, suite_ext: SuiteExt, statement: Statement) -> &Instance {
        &self.0[&(suite_ext.statement().suite(), statement.circuit())]
    }

    /// The zero-knowledge instances of AIR version 1, the AIR the matrix of
    /// `docs/benchmarks/2026-12-09-prover-a-matrix.csv` was sized and
    /// measured on (RPO checked one half-round per row, kb-rpo in the paired
    /// layout, the schedule's preprocessed columns uncompressed), recorded
    /// from its circuits before the AIR optimization: the committed rows are
    /// evaluated against these, never against the current circuits.
    pub fn air_v1() -> Self {
        let mut map = BTreeMap::new();
        for &(suite, circuit, v) in AIR_V1 {
            let [
                log_trace,
                n_constraints,
                degree,
                chunks,
                points,
                lookups,
                interactions,
                width,
                row0,
                weight,
            ] = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9]];
            let instance = Instance {
                log_trace,
                n_constraints,
                degree,
                quotient_chunks: chunks,
                opening_points: points,
                heights: vec![log_trace],
                lookups: Some(pq_security::LogUp {
                    columns: lookups,
                    interactions,
                    max_message_width: width,
                    row0_interactions: row0,
                    count_weight: weight,
                }),
                columns: pq_security::Columns::Committed {
                    main: v[10],
                    main_next: v[11] == 1,
                    prep: v[12],
                    prep_next: v[13] == 1,
                },
            };
            map.insert((suite, circuit), instance);
        }
        Self(map)
    }
}

/// AIR version 1's zero-knowledge instances ([`Instances::air_v1`]): per
/// suite and circuit, `[log_trace, constraints, degree, quotient chunks,
/// opening points, LogUp columns, LogUp interactions, widest tuple, row-0
/// tuples, LogUp count weight, main, main read on the next row,
/// preprocessed, preprocessed read on the next row]`.
///
/// The row-0 tuples (the count opening their section of the circuit
/// digest's AIR serialization, item 3) and the count weights
/// (`Circuit::logup_count_weight`) were read from the AIR-v1 circuits, built
/// at the commit before the AIR optimization: 75 / 36 / 41 tuples on
/// Goldilocks and 142 / 73 / 77 on KoalaBear for ZKTransfer / PoL / PoQ.
/// An independent recount of the KoalaBear ZKTransfer and PoL tuples gives
/// 142 and 73, which these match; the Goldilocks
/// and PoQ counts come from those circuits alone. The weights equal
/// `docs/benchmarks/2026-12-08-statement-air-costs.csv`'s.
#[rustfmt::skip]
const AIR_V1: &[(&str, CircuitKind, [usize; 14])] = &[
    ("gl-p2", CircuitKind::Transfer, [14, 134, 4, 8, 2, 4, 83, 2, 75, 308, 58, 1, 45, 0]),
    ("gl-p2", CircuitKind::Pol, [14, 134, 4, 8, 2, 4, 44, 2, 36, 96, 58, 1, 45, 0]),
    ("gl-p2", CircuitKind::Poq, [14, 134, 4, 8, 2, 4, 49, 2, 41, 112, 58, 1, 45, 0]),
    ("gl-rpo", CircuitKind::Transfer, [13, 218, 4, 8, 2, 4, 83, 2, 75, 308, 70, 1, 45, 0]),
    ("gl-rpo", CircuitKind::Pol, [13, 218, 4, 8, 2, 4, 44, 2, 36, 96, 70, 1, 45, 0]),
    ("gl-rpo", CircuitKind::Poq, [13, 218, 4, 8, 2, 4, 49, 2, 41, 112, 70, 1, 45, 0]),
    ("kb-p2", CircuitKind::Transfer, [14, 214, 4, 8, 2, 4, 150, 2, 142, 616, 87, 1, 62, 0]),
    ("kb-p2", CircuitKind::Pol, [14, 214, 4, 8, 2, 4, 81, 2, 73, 173, 87, 1, 62, 0]),
    ("kb-p2", CircuitKind::Poq, [14, 214, 4, 8, 2, 4, 85, 2, 77, 194, 87, 1, 62, 0]),
    ("kb-rpo", CircuitKind::Transfer, [13, 287, 4, 8, 2, 5, 151, 2, 142, 617, 87, 1, 64, 0]),
    ("kb-rpo", CircuitKind::Pol, [13, 287, 4, 8, 2, 5, 82, 2, 73, 174, 87, 1, 64, 0]),
    ("kb-rpo", CircuitKind::Poq, [13, 287, 4, 8, 2, 5, 86, 2, 77, 194, 87, 1, 64, 0]),
];

/// Whether a row is proven.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    /// 128 bits in its regime and D4: proven and measured.
    Feasible,
    /// A baseline row: the non-ZK baseline's parameters, no level claimed; proven and
    /// measured.
    Baseline,
    /// Not proven: the calculator's reason.
    Infeasible(String),
    /// Feasible, but Plonky3 failed to prove or verify it (the failure).
    Unbuildable(String),
}

impl Status {
    /// The name in the CSV.
    pub fn name(&self) -> &'static str {
        match self {
            Self::Feasible => "feasible",
            Self::Baseline => "baseline",
            Self::Infeasible(_) => "infeasible",
            Self::Unbuildable(_) => "unbuildable",
        }
    }

    /// The reason, if any.
    pub fn reason(&self) -> &str {
        match self {
            Self::Infeasible(r) | Self::Unbuildable(r) => r,
            _ => "",
        }
    }

    /// Whether the row is proven.
    pub fn is_proven(&self) -> bool {
        matches!(self, Self::Feasible | Self::Baseline)
    }
}

/// One row as the calculator sizes it.
#[derive(Clone, Debug)]
pub struct Row {
    /// What was asked.
    pub spec: Spec,
    /// The verdict.
    pub status: Status,
    /// The configuration (tuned, or the baseline); `None` when `tune` found
    /// none.
    pub fri: Option<FriShape>,
    /// `assess`'s three reports for [`Self::fri`].
    pub reports: Vec<Report>,
    /// The expected bytes.
    pub model: Option<ProofSize>,
    /// The fold rounds of the FRI schedule.
    pub fold_rounds: usize,
    /// Whether the instance has lookups (the lookup grinding site).
    pub has_lookups: bool,
}

/// The zero-knowledge shape of a suite and extension as prover A runs it:
/// the suite's salt length, one random codeword per extension coordinate
/// (Plonky3's minimum), the retry loop on `α` and `ζ`.
pub fn zk_shape(suite_ext: SuiteExt) -> ZkShape {
    ZkShape {
        salt_elems: suite_ext.salt_elems(),
        num_random_codewords: suite_ext.ext().degree,
        retry_mitigated: true,
    }
}

/// Prover A's parameters for `fri` over an extension of degree `degree`.
pub fn params_of(fri: &FriShape, degree: usize) -> ZkParams {
    ZkParams {
        log_blowup: fri.log_blowup,
        num_queries: fri.num_queries,
        lookup_pow_bits: fri.grinding.lookup,
        ood_pow_bits: fri.grinding.ood,
        batch_pow_bits: fri.grinding.batch,
        commit_pow_bits: fri.grinding.commit_per_round,
        query_pow_bits: fri.grinding.query,
        num_random_codewords: degree,
        max_log_arity: fri.log_folding_factor,
        log_final_poly_len: fri.log_final_poly_len,
        cap_height: fri.cap_height,
    }
}

/// Sizes `spec` on `instance` (the instance of its statement): `tune` in its
/// regime, then `assess` and the D4 check, then `size`. A baseline spec
/// takes `ZkParams::baseline`. KB⁶, which prover A does not take, is
/// infeasible.
pub fn evaluate(spec: &Spec, instance: &Instance) -> Row {
    let se = spec.suite_ext;
    let ext = se.ext();
    let hash = se.hash();
    let zk = zk_shape(se);
    let mut row = Row {
        spec: *spec,
        status: Status::Feasible,
        fri: None,
        reports: Vec::new(),
        model: None,
        fold_rounds: 0,
        has_lookups: instance.lookups.is_some(),
    };
    if let Err(refusal) = Prover::A.check_takes(se) {
        row.status = Status::Infeasible(refusal);
        return row;
    }
    let fri = match spec.regime {
        None => {
            row.status = Status::Baseline;
            FriShape::from(&ZkParams::baseline(ext.degree))
        }
        Some(regime) => {
            let target = TuneTarget {
                regime,
                log_blowup: spec.log_blowup,
                log_folding_factor: spec.log_arity,
                log_final_poly_len: spec.log_final,
                cap_height: spec.cap,
                query_pow: spec.query_pow,
                max_grinding: spec.max_grinding,
            };
            match tune(instance, &target, ext, &hash, &zk) {
                Err(e) => {
                    row.status = Status::Infeasible(e.to_string());
                    return row;
                }
                Ok(Tuned::Infeasible { reason }) => {
                    row.status = Status::Infeasible(reason);
                    return row;
                }
                Ok(Tuned::Feasible { fri, .. }) => fri,
            }
        }
    };
    let reports = match assess(instance, &fri, ext, &hash, &zk) {
        Ok(r) => r,
        Err(e) => {
            row.status = Status::Infeasible(e.to_string());
            return row;
        }
    };
    let zk_terms = &reports[0].zk;
    if spec.regime.is_some() && !(zk_terms.passes_128 && zk_terms.salts_ok) {
        row.status = Status::Infeasible(format!(
            "zero knowledge (D4): masking budget {}, salts {} (s = {:.0} bits, log2 L = {:.2}), \
             total {:.2} bits",
            if zk_terms.budget_ok { "ok" } else { "exceeded" },
            if zk_terms.salts_ok { "ok" } else { "short" },
            zk_terms.salt_bits,
            zk_terms.log2_leaves,
            zk_terms.total,
        ));
    }
    row.fold_rounds = fri.fold_schedule(instance.log_trace + fri.log_blowup).len();
    row.model = size(instance, &fri, ext, &hash, &zk).ok();
    row.fri = Some(fri);
    row.reports = reports;
    row
}

/// What a row reports, every figure from `pq-security`.
#[derive(Clone, Debug, PartialEq)]
pub struct Figures {
    /// FRI queries.
    pub queries: usize,
    /// Grinding bits per site.
    pub grinding: Grinding,
    /// Fold rounds.
    pub fold_rounds: usize,
    /// The honest prover's expected proof-of-work permutations
    /// (`Grinding::work`: `2^g` per site, the commit site once per round).
    pub expected_hashes: f64,
    /// The composed level per regime (`Report::composed_bits`), in
    /// `Regime::ALL` order.
    pub bits: [f64; 3],
    /// The binding term per regime.
    pub binding: [&'static str; 3],
    /// The Johnson multiplicity of the proven-JB report.
    pub jb_m: Option<usize>,
    /// The quantum estimate per regime.
    pub quantum: [f64; 3],
    /// D4's statistical total, in bits.
    pub zk_total: f64,
    /// Salt bits per leaf, `s`.
    pub salt_bits: f64,
    /// `log2 L`, the salted private leaves.
    pub log2_leaves: f64,
    /// `s ≥ 128 + log2 L`.
    pub salts_ok: bool,
    /// Plonky3's masking budget.
    pub budget_ok: bool,
}

/// The report of `regime` among `reports` (`assess`'s, one per regime).
pub(crate) fn report_of(reports: &[Report], regime: Regime) -> &Report {
    reports
        .iter()
        .find(|r| r.regime == regime)
        .expect("a report per regime")
}

impl Figures {
    /// The figures of `reports` (`assess`'s, in `Regime::ALL` order) for
    /// `fri`.
    pub fn of(reports: &[Report], fri: &FriShape, fold_rounds: usize, has_lookups: bool) -> Self {
        let pick = |f: fn(&Report) -> f64| -> [f64; 3] { core::array::from_fn(|i| f(&reports[i])) };
        let zk = &reports[0].zk;
        Self {
            queries: fri.num_queries,
            grinding: fri.grinding,
            fold_rounds,
            expected_hashes: fri.grinding.work(fold_rounds, has_lookups),
            bits: pick(|r| r.composed_bits),
            binding: core::array::from_fn(|i| reports[i].binding_term),
            jb_m: report_of(reports, Regime::ProvenJb).m,
            quantum: pick(|r| r.quantum_bits),
            zk_total: zk.total,
            salt_bits: zk.salt_bits,
            log2_leaves: zk.log2_leaves,
            salts_ok: zk.salts_ok,
            budget_ok: zk.budget_ok,
        }
    }
}

impl Row {
    /// The figures, if the calculator gave a configuration.
    pub fn figures(&self) -> Option<Figures> {
        let fri = self.fri.as_ref()?;
        (self.reports.len() == 3)
            .then(|| Figures::of(&self.reports, fri, self.fold_rounds, self.has_lookups))
    }

    /// Prover A's parameters, if the calculator gave a configuration.
    pub fn params(&self) -> Option<ZkParams> {
        self.fri
            .as_ref()
            .map(|f| params_of(f, self.spec.suite_ext.ext().degree))
    }

    /// The expected bytes, `+∞` without a model.
    pub fn model_bytes(&self) -> f64 {
        self.model.map_or(f64::INFINITY, |m| m.total())
    }
}

/// The main matrix's specs: {ZKTransfer, PoL} × suite and extension of
/// `suites` (the run's selection, [`SuiteExt::ALL`] by default) × regime ×
/// blowup, binary folding to a constant, the root as the cap, `query_pow`
/// and `max_grinding` as given.
pub fn main_specs(suites: &[SuiteExt], query_pow: usize, max_grinding: usize) -> Vec<Spec> {
    let mut specs = Vec::new();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for &suite_ext in suites {
            for regime in Regime::ALL {
                for log_blowup in LOG_BLOWUPS {
                    specs.push(Spec {
                        section: Section::Main,
                        statement,
                        suite_ext,
                        regime: Some(regime),
                        log_blowup,
                        log_arity: 1,
                        log_final: 0,
                        cap: 0,
                        query_pow,
                        max_grinding,
                        prover: Prover::A,
                        batching: Batching::Powers,
                        coset_leaves: false,
                        log_first_folding: 0,
                    });
                }
            }
        }
    }
    specs
}

/// Evaluates `specs`.
pub fn evaluate_all(instances: &Instances, specs: &[Spec]) -> Vec<Row> {
    specs
        .iter()
        .map(|s| evaluate(s, instances.get(s.suite_ext, s.statement)))
        .collect()
}

/// The main matrix ([`main_specs`]) on `suites`, sized.
pub fn main_rows(
    instances: &Instances,
    suites: &[SuiteExt],
    query_pow: usize,
    max_grinding: usize,
) -> Vec<Row> {
    evaluate_all(instances, &main_specs(suites, query_pow, max_grinding))
}

/// The feasible row of `rows` with the fewest expected bytes that `keep`
/// accepts.
pub fn smallest_by(rows: &[Row], keep: impl Fn(&Spec) -> bool) -> Option<&Row> {
    rows.iter()
        .filter(|r| r.status == Status::Feasible && keep(&r.spec))
        .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()))
}

/// The smallest feasible row of `statement` in `regime`.
pub fn smallest(rows: &[Row], statement: Statement, regime: Regime) -> Option<&Row> {
    smallest_by(rows, |s| {
        s.statement == statement && s.regime == Some(regime)
    })
}

/// PoQ's rows: per regime, the suite, extension (of `suites`) and blowup
/// of the main matrix's shape with the fewest expected PoQ bytes, in the
/// three roles.
pub fn poq_rows(instances: &Instances, suites: &[SuiteExt]) -> Vec<Row> {
    let mut rows = Vec::new();
    for regime in Regime::ALL {
        let candidates: Vec<Row> = main_specs(suites, QUERY_POW, MAX_GRINDING)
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

/// The baseline rows: every statement, suite and extension of `suites` at
/// `ZkParams::baseline` (the non-ZK baseline's FRI parameters, in zero knowledge).
pub fn baseline_rows(instances: &Instances, suites: &[SuiteExt]) -> Vec<Row> {
    evaluate_all(instances, &baseline_specs(suites))
}

/// The specs of [`baseline_rows`].
pub fn baseline_specs(suites: &[SuiteExt]) -> Vec<Spec> {
    let mut specs = Vec::new();
    for statement in Statement::ALL {
        for &suite_ext in suites {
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
                prover: Prover::A,
                batching: Batching::Powers,
                coset_leaves: false,
                log_first_folding: 0,
            });
        }
    }
    specs
}

/// The grinding trade-off: for the smallest ZKTransfer and PoL row of `main`
/// per regime, both budgets over [`GRINDING_BUDGETS`]; then the same for the
/// smallest KB⁵ proven-JB PoL row, an extension whose other sites need
/// grinding, unless it is already the smallest proven-JB PoL row.
pub fn grinding_rows(instances: &Instances, main: &[Row]) -> Vec<Row> {
    let mut bases = Vec::new();
    for regime in Regime::ALL {
        for statement in [Statement::ZkTransfer, Statement::Pol] {
            bases.extend(smallest(main, statement, regime));
        }
    }
    // Once, if it is not already the smallest proven-JB PoL.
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

/// The FRI shapes of the model check: arity 4 and 16, final lengths 8, 16
/// and 32, caps 3 and 4, as `(log_arity, log_final, cap)`.
pub const MODEL_CHECK_SHAPES: [(usize, usize, usize); 5] =
    [(2, 3, 3), (2, 5, 4), (4, 4, 4), (4, 3, 3), (1, 4, 3)];

/// The model check: PoL in the conjectured regime at ρ = 1/8 on one suite
/// per field of `suites` (`SuiteExt::model_check`: gl-p2 GL³ and kb-p2 KB⁵
/// by default, the fastest to prove) in every shape of
/// [`MODEL_CHECK_SHAPES`]: the sweep's top ranks are all arity 8 or 16 with
/// a final polynomial of 32, so these shapes check `pq_security::size`
/// where no top-ranked row does.
pub fn model_check_rows(instances: &Instances, suites: &[SuiteExt]) -> Vec<Row> {
    evaluate_all(instances, &model_check_specs(suites))
}

/// The specs of [`model_check_rows`].
pub fn model_check_specs(suites: &[SuiteExt]) -> Vec<Spec> {
    let mut specs = Vec::new();
    for suite_ext in SuiteExt::model_check(suites) {
        for (log_arity, log_final, cap) in MODEL_CHECK_SHAPES {
            specs.push(Spec {
                section: Section::ModelCheck,
                statement: Statement::Pol,
                suite_ext,
                regime: Some(Regime::Conjectured),
                log_blowup: 3,
                log_arity,
                log_final,
                cap,
                query_pow: QUERY_POW,
                max_grinding: MAX_GRINDING,
                prover: Prover::A,
                batching: Batching::Powers,
                coset_leaves: false,
                log_first_folding: 0,
            });
        }
    }
    specs
}

/// One cell of the FRI shape sweep: a statement, suite and extension and
/// regime at the blowup of its smallest main row.
#[derive(Clone, Debug)]
pub struct FriCell {
    /// The main row whose blowup the cell keeps.
    pub base: Spec,
    /// The shapes evaluated (arity × final length × cap).
    pub evaluated: usize,
    /// The feasible ones, by expected bytes.
    pub ranked: Vec<Row>,
}

/// The shapes of one FRI shape cell without the caps, `(log_arity,
/// log_final)`: every arity of [`LOG_ARITIES`] × final length of
/// [`LOG_FINALS`].
pub fn fri_shapes() -> Vec<(usize, usize)> {
    LOG_ARITIES
        .into_iter()
        .flat_map(|log_arity| LOG_FINALS.map(|log_final| (log_arity, log_final)))
        .collect()
}

/// The FRI shape sweep: for every (ZKTransfer or PoL, suite and extension,
/// regime) with a feasible main row (the suites of `main`, in table order),
/// every folding arity, final length and cap at the blowup of its smallest
/// main row, the feasible ones ranked by expected bytes (queries and
/// grinding re-tuned for each).
pub fn fri_cells(instances: &Instances, main: &[Row]) -> Vec<FriCell> {
    let mut cells = Vec::new();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for suite_ext in SuiteExt::every() {
            for regime in Regime::ALL {
                let Some(best) = smallest_by(main, |s| {
                    s.statement == statement && s.suite_ext == suite_ext && s.regime == Some(regime)
                }) else {
                    continue;
                };
                let instance = instances.get(suite_ext, statement);
                let mut evaluated = 0;
                let mut ranked = Vec::new();
                for (log_arity, log_final) in fri_shapes() {
                    for cap in CAPS {
                        let spec = Spec {
                            section: Section::FriShape,
                            log_arity,
                            log_final,
                            cap,
                            ..best.spec
                        };
                        evaluated += 1;
                        let row = evaluate(&spec, instance);
                        if row.status == Status::Feasible {
                            ranked.push(row);
                        }
                    }
                }
                ranked.sort_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()));
                cells.push(FriCell {
                    base: best.spec,
                    evaluated,
                    ranked,
                });
            }
        }
    }
    cells
}

/// The suites and extensions of the extended sweep for `statement` in
/// `regime`: the one with the fewest expected bytes over the main matrix and
/// the FRI shape sweep (`rows`), and the best Goldilocks one if that is not
/// already it.
pub fn extended_suites(rows: &[&Row], statement: Statement, regime: Regime) -> Vec<SuiteExt> {
    let best = |gl_only: bool| {
        rows.iter()
            .filter(|r| {
                r.status == Status::Feasible
                    && r.spec.statement == statement
                    && r.spec.regime == Some(regime)
                    && (!gl_only
                        || r.spec.suite_ext.ext().field == pq_security::BaseField::Goldilocks)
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

/// The extended FRI shape sweep: for ZKTransfer and PoL in every regime, on
/// [`extended_suites`] (from `main` and the sweep's `cells`), every blowup of
/// [`EXTENDED_LOG_BLOWUPS`] × final length of [`EXTENDED_LOG_FINALS`] ×
/// arity of [`EXTENDED_LOG_ARITIES`] × cap of [`CAPS`], re-tuned and ranked
/// by expected bytes, the feasible ones kept (tune and D4).
pub fn fri_extended_cells(instances: &Instances, main: &[Row], cells: &[FriCell]) -> Vec<FriCell> {
    let pool: Vec<&Row> = main
        .iter()
        .chain(cells.iter().flat_map(|c| &c.ranked))
        .collect();
    let mut out = Vec::new();
    for regime in Regime::ALL {
        for statement in [Statement::ZkTransfer, Statement::Pol] {
            for suite_ext in extended_suites(&pool, statement, regime) {
                let base = Spec {
                    section: Section::FriExtended,
                    statement,
                    suite_ext,
                    regime: Some(regime),
                    log_blowup: 0,
                    log_arity: 0,
                    log_final: 0,
                    cap: 0,
                    query_pow: QUERY_POW,
                    max_grinding: MAX_GRINDING,
                    prover: Prover::A,
                    batching: Batching::Powers,
                    coset_leaves: false,
                    log_first_folding: 0,
                };
                let instance = instances.get(suite_ext, statement);
                let mut evaluated = 0;
                let mut ranked = Vec::new();
                for log_blowup in EXTENDED_LOG_BLOWUPS {
                    for log_final in EXTENDED_LOG_FINALS {
                        for log_arity in EXTENDED_LOG_ARITIES {
                            for cap in CAPS {
                                evaluated += 1;
                                let row = evaluate(
                                    &Spec {
                                        log_blowup,
                                        log_arity,
                                        log_final,
                                        cap,
                                        ..base
                                    },
                                    instance,
                                );
                                if row.status == Status::Feasible {
                                    ranked.push(row);
                                }
                            }
                        }
                    }
                }
                ranked.sort_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()));
                out.push(FriCell {
                    base,
                    evaluated,
                    ranked,
                });
            }
        }
    }
    out
}

/// The AIR optimization's rows ([`Section::AirOpt`]), from the matrix's
/// committed records `v1` (AIR version 1): for ZKTransfer and PoL on
/// kb-rpo KB⁵ and gl-rpo GL³, in every regime, the measured configuration
/// with the fewest bytes among the main matrix and the FRI shape sweeps
/// (query proof of work 16, other sites at most 16); then kb-rpo KB⁵ in
/// proven-JB at the FRI shape of the proven-JB winners (`ρ = 1/128`, arity
/// 8, final polynomial 128, cap 0), out of reach before (its batch term
/// needed 41 bits of grinding). Each sized again on `instances` (the
/// current AIR).
pub fn air_opt_rows(instances: &Instances, v1: &[crate::table::Record]) -> Vec<Row> {
    let mut specs: Vec<Spec> = Vec::new();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for suite_ext in [SuiteExt::KbRpoKb5, SuiteExt::GlRpoGl3] {
            for regime in Regime::ALL {
                let best = v1
                    .iter()
                    .filter_map(|r| Spec::from_key(&r.get("key")).map(|s| (s, r)))
                    .filter(|(s, r)| {
                        matches!(
                            s.section,
                            Section::Main
                                | Section::FriShape
                                | Section::FriExtended
                                | Section::ModelCheck
                        ) && s.statement == statement
                            && s.suite_ext == suite_ext
                            && s.regime == Some(regime)
                            && (s.query_pow, s.max_grinding) == (QUERY_POW, MAX_GRINDING)
                            && r.get("status") == "feasible"
                            && !r.get("bytes_mean").is_empty()
                    })
                    .min_by(|a, b| {
                        let bytes = |r: &crate::table::Record| -> f64 {
                            r.get("bytes_mean").parse().unwrap_or(f64::INFINITY)
                        };
                        bytes(a.1).total_cmp(&bytes(b.1))
                    });
                if let Some((spec, _)) = best {
                    specs.push(Spec {
                        section: Section::AirOpt,
                        ..spec
                    });
                }
            }
        }
        specs.push(Spec {
            section: Section::AirOpt,
            statement,
            suite_ext: SuiteExt::KbRpoKb5,
            regime: Some(Regime::ProvenJb),
            log_blowup: 7,
            log_arity: 3,
            log_final: 7,
            cap: 0,
            query_pow: QUERY_POW,
            max_grinding: MAX_GRINDING,
            prover: Prover::A,
            batching: Batching::Powers,
            coset_leaves: false,
            log_first_folding: 0,
        });
    }
    specs.sort();
    specs.dedup();
    specs
        .iter()
        .map(|s| evaluate(s, instances.get(s.suite_ext, s.statement)))
        .collect()
}
