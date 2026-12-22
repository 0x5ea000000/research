//! Prover C's row sets (`--prover c`), sized by its calculator
//! (`pq_security::prover_c`, the size model `pq_security::prover_c_size`)
//! without proving anything.
//!
//! **Provisional.** C's calculator is not reviewed yet: its parameters and
//! expected bytes are inputs of the prover and of this matrix, not checked
//! figures, and every row of C carries them as such.
//!
//! C has no low-degree test of its own to sweep: one tuner
//! (`pq_security::prover_c::tune`) chooses a row's stages, foldings, query
//! counts, grinding and cap for a statement, suite, extension, regime and
//! blowup, with the fewest expected bytes. A row is feasible when the tuner
//! finds a configuration whose report composes to 128.00 bits in its regime
//! with zero knowledge; otherwise it is recorded infeasible with the reason,
//! never proven.
//!
//! - **main** ([`main_specs`]): ZKTransfer and PoL × suite and extension ×
//!   regime × blowups 2 to 32, as the other provers' main matrices;
//! - **PoQ** ([`poq_rows`]): per regime, the main matrix's suite, extension
//!   and blowup with the fewest expected PoQ bytes, in PoQ's three roles, as
//!   the other provers' PoQ sections (`crate::rows_b::poq_rows_of`);
//! - **c-extended** ([`extended_specs`]): ZKTransfer and PoL × the same
//!   suites and extensions × regime × blowups 64 and 128, on every suite of
//!   the run.
//!
//! **The 128-bit refusal.** Neither C's prover nor its verifier checks the
//! level (spec §14.6, *Security level*): a configuration below 128.00
//! composed bits is forbidden, and this harness is where it is refused
//! ([`check_level`]): no such row is proven ([`crate::measure_c`]), written
//! to a CSV as feasible ([`CRow`]'s record) or printed in a table
//! ([`crate::report_c`]).

use std::cell::RefCell;
use std::collections::BTreeMap;

use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_security::prover_c::{
    self as calc, CDims, CParams, CPow, CShape, TUNE_CAPS, TUNE_FOLDINGS, TUNE_MAX_GRINDING,
    TUNE_QUERY_POW, TUNE_STAGES,
};
use pq_security::prover_c_size::{self, CProofSize};
use pq_security::{Regime, Report, TARGET_BITS};

use crate::MatrixRow;
use crate::measure::Measured;
use crate::rows::{LOG_BLOWUPS, Status, circuit_of, report_of};
use crate::spec::{CircuitKind, Section, Spec, Statement, SuiteExt, regime_name};
use crate::table::{Record, median};

/// The CSV of prover C's matrix of the four suites (in `docs/benchmarks`),
/// which a run without `--csv` writes.
pub const C_CSV_STEM: &str = "2026-12-22-prover-c";
/// The blowups of the extended section, as `log2`: 64 and 128.
pub const EXTENDED_LOG_BLOWUPS: [usize; 2] = [6, 7];
/// The statements of the main and extended sections.
pub const STATEMENTS: [Statement; 2] = [Statement::ZkTransfer, Statement::Pol];

/// What a row of C reads of its statement's constraint system
/// (`Circuit::r1cs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CCircuit {
    /// The calculator's shape: `log_witness`, the constraints, the public
    /// values.
    pub shape: CShape,
    /// The witness variables.
    pub num_witness: usize,
}

/// The constraint system of `statement` in `suite_ext`'s suite (its own
/// type: a mixed suite's circuits are compiled with its statement
/// permutation, as its parent's).
pub fn circuit_in(suite_ext: SuiteExt, statement: Statement) -> CCircuit {
    fn of<S: AirSuite>(kind: CircuitKind) -> CCircuit {
        let r1cs = circuit_of::<S>(kind).r1cs();
        CCircuit {
            shape: CShape::from_r1cs(&r1cs),
            num_witness: r1cs.num_witness(),
        }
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

/// The constraint systems of the statement circuits, each built once, when
/// first asked for: they depend on the suite alone.
#[derive(Default)]
pub struct CCircuits(RefCell<BTreeMap<(&'static str, CircuitKind), CCircuit>>);

impl CCircuits {
    /// None built yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// The constraint system of `statement` in `suite_ext`'s suite.
    pub fn get(&self, suite_ext: SuiteExt, statement: Statement) -> CCircuit {
        *self
            .0
            .borrow_mut()
            .entry((suite_ext.suite(), statement.circuit()))
            .or_insert_with(|| circuit_in(suite_ext, statement))
    }
}

/// `Ok` if `reports` give `regime` 128.00 composed bits or more and the
/// zero-knowledge target (D4): the only configurations of C this harness
/// proves, writes as feasible or prints (module documentation).
///
/// # Errors
///
/// The refusal, in words, with the composed level.
pub fn check_level(reports: &[Report], regime: Regime) -> Result<(), String> {
    let Some(r) = reports.iter().find(|r| r.regime == regime) else {
        return Err(format!("no report of {}", regime_name(regime)));
    };
    if !(r.passes_128 && r.composed_bits >= TARGET_BITS) {
        return Err(format!(
            "below 128.00 bits: {:.2} composed bits in {}",
            r.composed_bits,
            regime_name(regime)
        ));
    }
    if !r.zk.passes_128 {
        return Err(format!(
            "zero knowledge below 128 bits: {:.2} bits",
            r.zk.total
        ));
    }
    Ok(())
}

/// One row of C as its calculator sizes it.
#[derive(Clone, Debug)]
pub struct CRow {
    /// What was asked.
    pub spec: Spec,
    /// The verdict.
    pub status: Status,
    /// Its statement's constraint system.
    pub circuit: CCircuit,
    /// The tuned configuration; `None` when the tuner found none.
    pub params: Option<CParams>,
    /// The lengths it derives.
    pub dims: Option<CDims>,
    /// The calculator's three reports for [`Self::params`], in
    /// `Regime::ALL` order.
    pub reports: Vec<Report>,
    /// The expected bytes, part by part.
    pub model: Option<CProofSize>,
}

impl CRow {
    /// [`check_level`] of the row's reports in its regime.
    ///
    /// # Errors
    ///
    /// As [`check_level`]; a row without a regime is refused too.
    pub fn check_level(&self) -> Result<(), String> {
        let regime = self.spec.regime.ok_or("a row of C claims a regime")?;
        check_level(&self.reports, regime)
    }
}

/// The compact form of a configuration (the measurement-sharing key):
/// blowup, stages, foldings `k_1-…-k_n`, queries `t_1-…-t_n`, the grinding
/// of the zerocheck, out-of-domain, batch, query and fold sites, and the cap.
pub fn params_string(p: &CParams) -> String {
    let join = |v: &[usize]| {
        v.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("-")
    };
    let CPow {
        zero,
        ood,
        batch,
        query,
        fold,
    } = p.pow;
    format!(
        "lb{} n{} k{} t{} g{zero}/{ood}/{batch}/{query}/{fold} c{}",
        p.log_blowup,
        p.stages(),
        join(&p.foldings),
        join(&p.queries),
        p.cap_height,
    )
}

/// `v` joined by `/`.
fn slashed(v: impl IntoIterator<Item = usize>) -> String {
    v.into_iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join("/")
}

fn f2(x: f64) -> String {
    format!("{x:.2}")
}

fn f0(x: f64) -> String {
    format!("{x:.0}")
}

impl MatrixRow for CRow {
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
        record(self, one, pool)
    }

    fn params_string(&self) -> String {
        self.params.as_ref().map_or(String::new(), params_string)
    }

    fn model_bytes(&self) -> f64 {
        self.model.map_or(f64::INFINITY, |m| m.total())
    }
}

/// The record of `row` (columns `table::C_COLUMNS`), measured by a
/// one-thread child (`one`) and a pool child (`pool`), if any. A row given
/// as proven whose level [`check_level`] refuses is recorded infeasible with
/// the refusal, its measurement dropped: no row of C below 128.00 bits is
/// written as feasible.
pub fn record(row: &CRow, one: Option<&Measured>, pool: Option<&Measured>) -> Record {
    let (status, one, pool) = match row.check_level() {
        Err(e) if row.status.is_proven() => {
            (Status::Infeasible(format!("refused: {e}")), None, None)
        }
        _ => (row.status.clone(), one, pool),
    };
    let s = &row.spec;
    let mut r = Record::default();
    r.set("key", s.key());
    r.set("section", s.section.name());
    r.set("statement", s.statement.name());
    r.set("suite", s.suite_ext.suite());
    r.set("ext", s.suite_ext.ext_name());
    r.set("regime", s.regime.map_or("baseline", regime_name));
    r.set("log_blowup", s.log_blowup.to_string());
    r.set("query_pow_budget", s.query_pow.to_string());
    r.set("max_grinding", s.max_grinding.to_string());
    r.set("status", status.name());
    r.set("reason", status.reason());
    r.set("params", row.params_string());
    let c = &row.circuit;
    r.set("num_witness", c.num_witness.to_string());
    r.set("log_witness", c.shape.log_witness.to_string());
    r.set("num_constraints", c.shape.num_constraints.to_string());
    r.set("num_public", c.shape.num_public.to_string());
    if let (Some(p), Some(d)) = (&row.params, &row.dims) {
        r.set("stages", p.stages().to_string());
        r.set("foldings", slashed(p.foldings.iter().copied()));
        r.set("queries", slashed(p.queries.iter().copied()));
        r.set(
            "log_domains",
            slashed(d.stages.iter().map(|s| s.log_domain)),
        );
        r.set("g_zero", p.pow.zero.to_string());
        r.set("g_ood", p.pow.ood.to_string());
        r.set("g_batch", p.pow.batch.to_string());
        r.set("g_query", p.pow.query.to_string());
        r.set("g_fold", p.pow.fold.to_string());
        r.set("cap", p.cap_height.to_string());
    }
    if row.reports.len() == 3 {
        for (regime, name) in Regime::ALL.into_iter().zip(["udr", "jb", "conj"]) {
            let report = report_of(&row.reports, regime);
            r.set(&format!("{name}_bits"), f2(report.composed_bits));
            r.set(&format!("{name}_binding"), report.binding_term);
        }
        let jb = report_of(&row.reports, Regime::ProvenJb);
        r.set("jb_m", jb.m.map_or(String::new(), |m| m.to_string()));
        r.set("bchks25_bits", jb.bchks25_bits.map_or(String::new(), f2));
        if let Some(regime) = s.regime {
            let report = report_of(&row.reports, regime);
            r.set("algebraic_bits", f2(report.algebraic_bits));
            r.set("composed_bits", f2(report.composed_bits));
            r.set("passes_128", row.check_level().is_ok().to_string());
            let zk = &report.zk;
            r.set("zk_total", f2(zk.total));
            r.set("salt_bits", f2(zk.salt_bits));
            r.set("log2_leaves", f2(zk.log2_leaves));
            r.set("salts_ok", zk.salts_ok.to_string());
        }
    }
    if let Some(m) = &row.model {
        r.set("model_bytes", f0(m.total()));
        r.set("model_digests", format!("{:.1}", m.merkle_digests));
    }
    let measured: Vec<&Measured> = [one, pool].into_iter().flatten().collect();
    if measured.is_empty() {
        return r;
    }
    let proofs: Vec<_> = measured.iter().flat_map(|m| &m.proofs).collect();
    let bytes: Vec<f64> = proofs.iter().map(|p| p.bytes as f64).collect();
    let mean = bytes.iter().sum::<f64>() / bytes.len().max(1) as f64;
    r.set("proofs", proofs.len().to_string());
    r.set("bytes_mean", f0(mean));
    r.set(
        "bytes_min",
        f0(bytes.iter().copied().fold(f64::INFINITY, f64::min)),
    );
    r.set("bytes_max", f0(bytes.iter().copied().fold(0.0, f64::max)));
    if let Some(m) = &row.model {
        r.set("model_err_pct", f2(100.0 * (m.total() - mean) / mean));
    }
    let med = |m: Option<&Measured>, v: fn(&Measured) -> Vec<f64>, digits: usize| {
        m.and_then(|m| median(v(m)))
            .map_or(String::new(), |x| format!("{x:.digits$}"))
    };
    let prove = |m: &Measured| m.proofs.iter().map(|p| p.prove_ms).collect();
    let config = |m: &Measured| m.verify_config_ms.clone();
    let read = |m: &Measured| m.verify_read_ms.clone();
    let verify = |m: &Measured| m.verify_ms.clone();
    r.set("prove_ms_1t", med(one, prove, 0));
    r.set("prove_ms_pool", med(pool, prove, 0));
    r.set("verify_config_ms_1t", med(one, config, 1));
    r.set("verify_read_ms_1t", med(one, read, 1));
    r.set("verify_ms_1t", med(one, verify, 1));
    r.set("verify_config_ms_pool", med(pool, config, 1));
    r.set("verify_read_ms_pool", med(pool, read, 1));
    r.set("verify_ms_pool", med(pool, verify, 1));
    r.set(
        "setup_ms",
        f0(measured
            .iter()
            .map(|m| m.setup_ms)
            .fold(f64::INFINITY, f64::min)),
    );
    let rss = |m: Option<&Measured>| m.map_or(String::new(), |m| f0(m.max_rss_kib as f64 / 1024.0));
    r.set("rss_1t_mib", rss(one));
    r.set("rss_pool_mib", rss(pool));
    r.set(
        "retries",
        proofs
            .iter()
            .map(|p| p.attempts.saturating_sub(1))
            .sum::<usize>()
            .to_string(),
    );
    r.set(
        "fresh_key_ok",
        measured.iter().all(|m| m.fresh_key_ok).to_string(),
    );
    let parts: Vec<_> = measured.iter().flat_map(|m| &m.c_parts).copied().collect();
    let p = crate::measure_c::CParts::mean(&parts);
    for (column, value) in [
        ("b_caps", p.caps),
        ("b_pow", p.pow),
        ("b_reduction", p.reduction),
        ("b_stage_messages", p.stage_messages),
        ("b_disclosure", p.disclosure),
        ("b_values", p.values),
        ("b_salts", p.salts),
        ("b_merkle", p.merkle),
        ("b_other", p.other),
    ] {
        r.set(column, f0(value));
    }
    r.set("b_merkle_digests", format!("{:.1}", p.merkle_digests));
    r
}

/// Why no configuration of the tuner's grid is feasible in `regime`: every
/// one is refused (spec §14.6, *Refusals*) or below 128.00 bits.
fn infeasible_reason(regime: Regime) -> String {
    format!(
        "no configuration of {}–{} stages, foldings {}–{} and caps {}–{} composes to 128.00 bits \
         in {} with zero knowledge (query proof of work {}, every other site at most {})",
        TUNE_STAGES.start(),
        TUNE_STAGES.end(),
        1usize << TUNE_FOLDINGS.start(),
        1usize << TUNE_FOLDINGS.end(),
        TUNE_CAPS.start(),
        TUNE_CAPS.end(),
        regime_name(regime),
        TUNE_QUERY_POW,
        TUNE_MAX_GRINDING,
    )
}

/// The tuner's configuration for `spec` on `circuit`, or the reason there is
/// none.
fn tune(spec: &Spec, circuit: &CCircuit) -> Result<CParams, String> {
    let regime = spec.regime.ok_or("a row of C claims a regime")?;
    let se = spec.suite_ext;
    calc::tune(
        &circuit.shape,
        &se.hash(),
        se.ext(),
        regime,
        spec.log_blowup,
    )
    .ok_or_else(|| infeasible_reason(regime))
}

/// The row of `spec` with the configuration `params`, or the reason it has
/// none: its lengths, the calculator's reports, the size model, and the
/// verdict of [`check_level`].
fn sized(spec: &Spec, circuit: CCircuit, params: Result<CParams, String>) -> CRow {
    assert_eq!(spec.prover, crate::spec::Prover::C, "a spec of prover C");
    let mut row = CRow {
        spec: *spec,
        status: Status::Feasible,
        circuit,
        params: None,
        dims: None,
        reports: Vec::new(),
        model: None,
    };
    let se = spec.suite_ext;
    let sizes = params.and_then(|p| {
        let dims = calc::dims_for(&circuit.shape, &p, se.ext(), &se.hash())
            .map_err(|r| format!("refused: {r}"))?;
        let reports =
            calc::evaluate(&circuit.shape, &p, se.ext(), &se.hash()).map_err(|e| e.to_string())?;
        Ok((p, dims, reports))
    });
    match sizes {
        Ok((params, dims, reports)) => {
            row.model = Some(prover_c_size::size(&dims));
            row.params = Some(params);
            row.dims = Some(dims);
            row.reports = reports;
            if let Err(e) = row.check_level() {
                row.status =
                    Status::Infeasible(format!("the tuned configuration does not confirm: {e}"));
            }
        }
        Err(reason) => row.status = Status::Infeasible(reason),
    }
    row
}

/// Sizes `spec` (a spec of prover C) on `circuit`, its statement's
/// constraint system in its suite.
pub fn evaluate(spec: &Spec, circuit: CCircuit) -> CRow {
    sized(spec, circuit, tune(spec, &circuit))
}

/// Evaluates `specs`, tuning once per suite and extension, circuit, regime
/// and blowup (PoQ's three roles share one circuit).
pub fn evaluate_all(circuits: &CCircuits, specs: &[Spec]) -> Vec<CRow> {
    type Cell = (SuiteExt, CircuitKind, Option<usize>, usize);
    let mut tuned: BTreeMap<Cell, Result<CParams, String>> = BTreeMap::new();
    specs
        .iter()
        .map(|spec| {
            let circuit = circuits.get(spec.suite_ext, spec.statement);
            let regime = spec
                .regime
                .map(|r| Regime::ALL.iter().position(|x| *x == r).unwrap_or(0));
            let cell = (
                spec.suite_ext,
                spec.statement.circuit(),
                regime,
                spec.log_blowup,
            );
            let params = tuned
                .entry(cell)
                .or_insert_with(|| tune(spec, &circuit))
                .clone();
            sized(spec, circuit, params)
        })
        .collect()
}

/// The main matrix's specs on `suites` (module documentation).
pub fn main_specs(suites: &[SuiteExt]) -> Vec<Spec> {
    let mut specs = Vec::new();
    for statement in STATEMENTS {
        for &suite_ext in suites {
            for regime in Regime::ALL {
                for log_blowup in LOG_BLOWUPS {
                    specs.push(Spec::of_c(
                        Section::Main,
                        statement,
                        suite_ext,
                        regime,
                        log_blowup,
                    ));
                }
            }
        }
    }
    specs
}

/// The extended section's specs on `suites` (module documentation).
pub fn extended_specs(suites: &[SuiteExt]) -> Vec<Spec> {
    let mut specs = Vec::new();
    for statement in STATEMENTS {
        for &suite_ext in suites {
            for regime in Regime::ALL {
                for log_blowup in EXTENDED_LOG_BLOWUPS {
                    specs.push(Spec::of_c(
                        Section::CExtended,
                        statement,
                        suite_ext,
                        regime,
                        log_blowup,
                    ));
                }
            }
        }
    }
    specs
}

/// The main matrix on `suites`, sized.
pub fn main_rows(circuits: &CCircuits, suites: &[SuiteExt]) -> Vec<CRow> {
    evaluate_all(circuits, &main_specs(suites))
}

/// The extended section on `suites`, sized.
pub fn extended_rows(circuits: &CCircuits, suites: &[SuiteExt]) -> Vec<CRow> {
    evaluate_all(circuits, &extended_specs(suites))
}

/// PoQ's rows on `suites`: per regime, the main matrix's configuration with
/// the fewest expected PoQ bytes, in the three roles
/// (`crate::rows_b::poq_rows_of`, the other provers' rule).
pub fn poq_rows(circuits: &CCircuits, suites: &[SuiteExt]) -> Vec<CRow> {
    crate::rows_b::poq_rows_of(&main_specs(suites), |s| {
        evaluate(s, circuits.get(s.suite_ext, s.statement))
    })
}
