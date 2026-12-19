//! Prover A2's row sets (`--prover a2`), sized by its calculator
//! (`pq_security::prover_a2`, the size model `pq_security::prover_a2_size`)
//! without proving anything.
//!
//! A row is feasible when A2's tuner reaches 128 composed bits in its regime
//! with the zero-knowledge target D4; a configuration A2 refuses (spec
//! §13.6, *Refusals*) is recorded infeasible with the refusal as its reason,
//! never proven. "Smallest" means the fewest expected bytes.
//!
//! The sections and their axes:
//! - **main**, **PoQ**, **baseline**, **grinding**, **model check**: prover
//!   A's specs ([`crate::rows`]: the same statements, suites, regimes,
//!   blowups, shapes and proof-of-work budgets), under A2;
//! - **FRI shape** ([`fri_cells`]): prover A's sweep (arity × final length ×
//!   cap) at the blowup of each cell's smallest main row;
//! - **extended** ([`fri_extended_cells`]): B-FRI's sweep
//!   ([`crate::rows_b::extended_cells_of`]: every arity and cap, blowups and
//!   final lengths up to 128, widened up to 1024 while the smallest shape
//!   sits at the edge), each cell with its frontier
//!   ([`crate::rows_b::frontier`]).
//!
//! B-FRI's sweeps have two axes A2 has not: input trees whose leaves are the
//! first fold's cosets, and independent batching challenges (Plonky3's
//! opening takes the powers of one challenge).

use std::collections::BTreeMap;

use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover::ZkParams;
use pq_prover_b::Batching;
use pq_security::prover_a2::{self as calc, A2Params, A2Shape, A2Tuned};
use pq_security::prover_a2_size::{SizeBreakdown, model_bytes};
use pq_security::{FriShape, Regime, Report, TuneTarget};

use crate::MatrixRow;
use crate::measure::Measured;
use crate::rows::{
    self, CAPS, Figures, LOG_ARITIES, LOG_FINALS, MAX_GRINDING, QUERY_POW, Status, circuit_of,
};
use crate::rows_b::{self, BFriCell};
use crate::spec::{CircuitKind, Prover, Section, Spec, Statement, SuiteExt};
use crate::table::{self, Record, RowView};

/// The CSV of the A2 matrix (in `docs/benchmarks`).
pub const A2_CSV_STEM: &str = "2026-12-18-prover-a2";
/// The shapes of one FRI shape cell: arity × final length × cap.
pub const FRI_SHAPES: usize = LOG_ARITIES.len() * LOG_FINALS.len() * CAPS.len();
/// The calibration's rows ([`calibration_keys`]).
pub const CALIBRATION_ROWS: usize = 24;

/// The A2 shape of `statement`'s circuit in `suite_ext`'s suite
/// (`A2Shape::from_circuit`; its proof hash is the suite's, a mixed suite's
/// own). It depends on the suite alone; the calculator refuses KB⁶
/// (`Refusal::Extension`).
pub fn shape_of(suite_ext: SuiteExt, statement: Statement) -> A2Shape {
    fn of<S: AirSuite>(kind: CircuitKind) -> A2Shape {
        A2Shape::from_circuit(&circuit_of::<S>(kind))
    }
    let kind = statement.circuit();
    match suite_ext {
        SuiteExt::GlP2Gl3 | SuiteExt::GlP2Gl5 => of::<GlP2>(kind),
        SuiteExt::GlRpoGl3 | SuiteExt::GlRpoGl5 => of::<GlRpo>(kind),
        SuiteExt::KbP2Kb5 | SuiteExt::KbP2Kb6 | SuiteExt::KbP2Kb8 => of::<KbP2>(kind),
        SuiteExt::KbRpoKb5 | SuiteExt::KbRpoKb6 | SuiteExt::KbRpoKb8 => of::<KbRpo>(kind),
        SuiteExt::GlRpoP2Gl3 | SuiteExt::GlRpoP2Gl5 => of::<GlRpoP2>(kind),
        SuiteExt::KbRpoP2Kb5 | SuiteExt::KbRpoP2Kb6 | SuiteExt::KbRpoP2Kb8 => of::<KbRpoP2>(kind),
    }
}

/// The A2 shape of every statement circuit of the six suites.
pub struct A2Shapes(BTreeMap<(&'static str, CircuitKind), A2Shape>);

impl A2Shapes {
    /// Builds every circuit once.
    pub fn build() -> Self {
        let mut map = BTreeMap::new();
        for suite_ext in SuiteExt::every() {
            for statement in [Statement::ZkTransfer, Statement::Pol, Statement::PoqCore] {
                map.entry((suite_ext.suite(), statement.circuit()))
                    .or_insert_with(|| shape_of(suite_ext, statement));
            }
        }
        Self(map)
    }

    /// The shape of `statement` in `suite_ext`'s suite.
    pub fn get(&self, suite_ext: SuiteExt, statement: Statement) -> &A2Shape {
        &self.0[&(suite_ext.suite(), statement.circuit())]
    }
}

/// One A2 row as the calculator sizes it.
#[derive(Clone, Debug)]
pub struct A2Row {
    /// What was asked.
    pub spec: Spec,
    /// The verdict.
    pub status: Status,
    /// The configuration (tuned, or the baseline's); `None` when the tuner
    /// found none.
    pub params: Option<A2Params>,
    /// The calculator's three reports for [`Self::params`].
    pub reports: Vec<Report>,
    /// The expected bytes, part by part.
    pub model: Option<SizeBreakdown>,
    /// The fold rounds of the FRI schedule.
    pub fold_rounds: usize,
    /// Whether the circuit has lookups (the lookup grinding site).
    pub has_lookups: bool,
}

impl A2Row {
    /// The figures, if the calculator gave a configuration.
    pub fn figures(&self) -> Option<Figures> {
        let p = self.params.as_ref()?;
        let fri = FriShape {
            log_blowup: p.log_blowup,
            num_queries: p.num_queries,
            log_folding_factor: p.log_arity,
            log_final_poly_len: p.log_final_len,
            cap_height: p.cap_height,
            grinding: p.grinding,
        };
        (self.reports.len() == 3)
            .then(|| Figures::of(&self.reports, &fri, self.fold_rounds, self.has_lookups))
    }
}

/// The compact form of a configuration (the measurement-sharing key).
pub fn params_string(p: &A2Params) -> String {
    let g = p.grinding;
    format!(
        "lb{} q{} g{}/{}/{}/{}/{} a{} f{} c{}",
        p.log_blowup,
        p.num_queries,
        g.lookup,
        g.ood,
        g.batch,
        g.commit_per_round,
        g.query,
        p.log_arity,
        p.log_final_len,
        p.cap_height,
    )
}

impl MatrixRow for A2Row {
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
                model: self
                    .model
                    .map(|m| (m.total(), m.input_digests + m.fri_digests)),
                iopp: Vec::new(),
            },
            one,
            pool,
        )
    }

    fn params_string(&self) -> String {
        self.params.as_ref().map_or(String::new(), params_string)
    }

    fn model_bytes(&self) -> f64 {
        self.model.map_or(f64::INFINITY, |m| m.total())
    }
}

/// A2's tuner for `spec` in `regime` on `shape`: the configuration, or
/// `Err` with the reason the row is infeasible.
fn tune(spec: &Spec, regime: Regime, shape: &A2Shape) -> Result<A2Params, String> {
    let target = TuneTarget {
        regime,
        log_blowup: spec.log_blowup,
        log_folding_factor: spec.log_arity,
        log_final_poly_len: spec.log_final,
        cap_height: spec.cap,
        query_pow: spec.query_pow,
        max_grinding: spec.max_grinding,
    };
    let se = spec.suite_ext;
    match calc::tune(shape, &target, se.ext(), se.salt_elems()).map_err(|e| e.to_string())? {
        A2Tuned::Feasible { params, .. } => Ok(params),
        A2Tuned::Infeasible { reason } => Err(reason),
    }
}

/// Prover A's baseline (`ZkParams::baseline`: `ρ = 1/8`, 38 queries, query
/// proof of work 16, binary folding to a constant, the root as the cap) as
/// A2's configuration.
fn baseline(suite_ext: SuiteExt) -> A2Params {
    let fri = FriShape::from(&ZkParams::baseline(suite_ext.ext().degree));
    A2Params {
        ext: suite_ext.ext(),
        log_blowup: fri.log_blowup,
        num_queries: fri.num_queries,
        grinding: fri.grinding,
        log_arity: fri.log_folding_factor,
        log_final_len: fri.log_final_poly_len,
        cap_height: fri.cap_height,
        salt_elems: suite_ext.salt_elems(),
    }
}

/// Sizes `spec` (an A2 spec) on `shape`, its statement's in its suite: the
/// tuner in its regime ([`baseline_rows`]' configuration for a baseline
/// spec), then the calculator's reports and the size model.
pub fn evaluate(spec: &Spec, shape: &A2Shape) -> A2Row {
    let params = match spec.regime {
        Some(regime) => tune(spec, regime, shape),
        None => Ok(baseline(spec.suite_ext)),
    };
    sized(spec, shape, params)
}

/// The row of `spec` with the configuration `params`, its cap taken from
/// `spec` (the cap changes no soundness or zero-knowledge term, so a sweep
/// tunes once per shape and caps it).
fn sized(spec: &Spec, shape: &A2Shape, params: Result<A2Params, String>) -> A2Row {
    assert_eq!(spec.prover, Prover::A2, "an A2 spec");
    let mut row = A2Row {
        spec: *spec,
        status: match spec.regime {
            Some(_) => Status::Feasible,
            None => Status::Baseline,
        },
        params: None,
        reports: Vec::new(),
        model: None,
        fold_rounds: 0,
        has_lookups: shape.logup.is_some(),
    };
    let sizes = params.and_then(|p| {
        let p = A2Params {
            cap_height: spec.cap,
            ..p
        };
        let dims = calc::dims_for(shape, &p).map_err(|r| format!("refused: {r}"))?;
        let reports = calc::evaluate(shape, &p).map_err(|e| e.to_string())?;
        Ok((p, dims, reports))
    });
    let (params, dims, reports) = match sizes {
        Ok(sizes) => sizes,
        Err(reason) => {
            row.status = Status::Infeasible(reason);
            return row;
        }
    };
    if let Some(regime) = spec.regime
        && !reports
            .iter()
            .any(|r| r.regime == regime && r.passes_128 && r.zk.passes_128)
    {
        row.status = Status::Infeasible("the tuned configuration does not confirm".into());
    }
    row.model = Some(model_bytes(&dims, &params));
    row.fold_rounds = dims.fold_schedule.len();
    row.params = Some(params);
    row.reports = reports;
    row
}

/// Evaluates `specs`.
pub fn evaluate_all(shapes: &A2Shapes, specs: &[Spec]) -> Vec<A2Row> {
    specs
        .iter()
        .map(|s| evaluate(s, shapes.get(s.suite_ext, s.statement)))
        .collect()
}

/// Prover A's `specs` under A2.
fn under_a2(specs: Vec<Spec>) -> Vec<Spec> {
    specs
        .into_iter()
        .map(|s| Spec {
            prover: Prover::A2,
            ..s
        })
        .collect()
}

/// The main matrix's specs: prover A's ([`rows::main_specs`]).
pub fn main_specs(suites: &[SuiteExt], query_pow: usize, max_grinding: usize) -> Vec<Spec> {
    under_a2(rows::main_specs(suites, query_pow, max_grinding))
}

/// The main matrix ([`main_specs`]) on `suites`, sized.
pub fn main_rows(
    shapes: &A2Shapes,
    suites: &[SuiteExt],
    query_pow: usize,
    max_grinding: usize,
) -> Vec<A2Row> {
    evaluate_all(shapes, &main_specs(suites, query_pow, max_grinding))
}

/// PoQ's rows: per regime, the main matrix's configuration on `suites` with
/// the fewest expected PoQ bytes, in the three roles.
pub fn poq_rows(shapes: &A2Shapes, suites: &[SuiteExt]) -> Vec<A2Row> {
    rows_b::poq_rows_of(&main_specs(suites, QUERY_POW, MAX_GRINDING), |s| {
        evaluate(s, shapes.get(s.suite_ext, s.statement))
    })
}

/// The baseline rows: every statement, suite and extension of `suites` at
/// prover A's baseline, no level claimed.
pub fn baseline_rows(shapes: &A2Shapes, suites: &[SuiteExt]) -> Vec<A2Row> {
    evaluate_all(shapes, &under_a2(rows::baseline_specs(suites)))
}

/// The grinding trade-off on the smallest rows of `main`
/// ([`rows_b::grinding_specs`], prover A's rule).
pub fn grinding_rows(shapes: &A2Shapes, main: &[A2Row]) -> Vec<A2Row> {
    evaluate_all(shapes, &rows_b::grinding_specs(main))
}

/// The model check: prover A's shapes ([`rows::model_check_specs`]), which
/// the sweeps' top ranks never reach, proven only to check the size model
/// there.
pub fn model_check_rows(shapes: &A2Shapes, suites: &[SuiteExt]) -> Vec<A2Row> {
    evaluate_all(shapes, &under_a2(rows::model_check_specs(suites)))
}

/// Evaluates `spec` at every cap of [`CAPS`] with one tuning, pushing the
/// feasible rows to `ranked`; the count evaluated.
fn every_cap(shapes: &A2Shapes, spec: Spec, ranked: &mut Vec<A2Row>) -> usize {
    let shape = shapes.get(spec.suite_ext, spec.statement);
    let regime = spec.regime.expect("a sweep's regime");
    let tuned = tune(&Spec { cap: 0, ..spec }, regime, shape);
    ranked.extend(
        CAPS.into_iter()
            .map(|cap| sized(&Spec { cap, ..spec }, shape, tuned.clone()))
            .filter(|row| row.status == Status::Feasible),
    );
    CAPS.len()
}

/// The FRI shape sweep: for every (ZKTransfer or PoL, suite and extension,
/// regime) with a feasible row in `main`, every arity, final length and cap
/// of prover A's sweep ([`FRI_SHAPES`]) at the blowup of its smallest main
/// row, re-tuned, the feasible ones ranked by expected bytes.
pub fn fri_cells(shapes: &A2Shapes, main: &[A2Row]) -> Vec<BFriCell<A2Row>> {
    rows_b::shape_cells_of(main, Section::FriShape, &fri_shapes(), |spec, ranked| {
        every_cap(shapes, spec, ranked)
    })
}

/// The shapes of one FRI shape cell without the caps: prover A's
/// ([`rows::fri_shapes`]; [`FRI_SHAPES`] with the caps).
pub fn fri_shapes() -> Vec<rows_b::Shape> {
    rows::fri_shapes()
        .into_iter()
        .map(|(log_arity, log_final)| (0, log_arity, log_final, false, Batching::Powers))
        .collect()
}

/// The folds of the extended sweep, `(log_first_folding, log_arity,
/// coset_leaves)`.
pub fn fri_folds() -> Vec<(usize, usize, bool)> {
    LOG_ARITIES.map(|a| (0, a, false)).to_vec()
}

/// The main matrix's spec an extended cell starts from: its budgets and
/// batching.
pub fn extended_base(statement: Statement, suite_ext: SuiteExt, regime: Regime) -> Spec {
    Spec {
        statement,
        regime: Some(regime),
        ..main_specs(&[suite_ext], QUERY_POW, MAX_GRINDING)[0]
    }
}

/// The extended sweep (module documentation) on the suites
/// [`rows_b::extended_suites`] picks from `main` and the shape sweep's
/// `cells`, each cell with its frontier.
pub fn fri_extended_cells(
    shapes: &A2Shapes,
    main: &[A2Row],
    cells: &[BFriCell<A2Row>],
) -> Vec<BFriCell<A2Row>> {
    rows_b::extended_cells_of(
        main,
        cells,
        Section::FriExtended,
        extended_base,
        &fri_folds(),
        |spec, ranked| every_cap(shapes, spec, ranked),
    )
}

/// The calibration's [`CALIBRATION_ROWS`] row keys, picked among the proven
/// rows of `rows` (every row a full run builds) by
/// [`rows_b::calibration_keys`]: 8 main rows (each statement and field at its
/// smallest and largest feasible blowup), then 2 PoQ, 2 baseline, 2
/// grinding, 3 FRI shape, 3 model-check and 4 extended rows. `matrix
/// --prover a2 --dry-run` prints them for `--keys … --phase calibration`.
pub fn calibration_keys(rows: &[&A2Row]) -> Vec<String> {
    rows_b::calibration_keys(
        rows,
        &[
            (Section::Poq, 2),
            (Section::Baseline, 2),
            (Section::Grinding, 2),
            (Section::FriShape, 3),
            (Section::ModelCheck, 3),
            (Section::FriExtended, 4),
        ],
    )
}
