//! Prover B's row sets, sized by its calculator (`pq_security::prover_b`,
//! `pq_security::prover_b_stir`, `pq_security::prover_b_whir`) without
//! proving anything. A row's candidate is its spec's prover: FRI (`b-fri`),
//! STIR (`b-stir`, whose own sweeps are [`crate::rows_stir`]'s) or WHIR
//! (`b-whir`, whose own sweeps are [`crate::rows_whir`]'s).
//!
//! A row is feasible when the candidate's tuner (`tune_fri`, `tune_stir`,
//! `tune_whir`) reaches 128 composed bits in its regime within the leakage
//! budget and the salt rule (the prover accepts it), and its assessment
//! (`assess_fri`, `assess_stir`, `assess_whir`) confirms the zero-knowledge
//! target D4 for it. A
//! configuration the prover's checks refuse (the LDE coset beyond the
//! field's two-adicity, query indices of more than 24 bits on KoalaBear, a
//! fold the IOPP refuses) is recorded infeasible with the refusal as its
//! reason, never proven. "Smallest" means the fewest expected bytes
//! (`pq_security::prover_b_size`).
//!
//! The main, PoQ, baseline and grinding sections are built here for either
//! candidate, at the candidate's main shape ([`main_spec`]: STIR's is
//! [`crate::rows_stir::STIR_MAIN`], WHIR's [`crate::rows_whir::WHIR_MAIN`]). FRI's sections follow prover A's
//! ([`crate::rows`]) with B's axes:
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
//! - **extended**: on the suites of [`extended_suites`], blowups up to 128 ×
//!   final lengths up to 128 × every arity × cap × coset leaves, widened
//!   beyond while the smallest shape sits at the edge
//!   ([`EXTENDED_LOG_BLOWUP_LIMIT`], [`EXTENDED_LOG_FINAL_LIMIT`]);
//!   the top [`TOP`](crate::rows::TOP) of each cell are measured, and its [`frontier`]
//!   within prover A's search range (the model's smallest shape at each
//!   blowup up to 128, final length at most 128).

use std::collections::{BTreeMap, BTreeSet};

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover::ZkParams;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::fri::{FriParams, fold_schedule};
use pq_prover_b::iopp::stir::{self, StirParams};
use pq_prover_b::iopp::whir::{self, WhirParams};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::{Batching, Fri, Prepared, ProofShape};
use pq_security::prover_b::{self as calc, BTuneTarget, BTuned, Instance, IoppChoice, ZkShape};
use pq_security::prover_b_size::{self, ProofSize};
use pq_security::prover_b_stir::{self as calc_stir, BStirTuneTarget, BTunedStir};
use pq_security::prover_b_whir::{self as calc_whir, BTunedWhir, BWhirTuneTarget};
use pq_security::{BaseField, FriShape, Regime, Report, TuneTarget};

use crate::MatrixRow;
use crate::measure::Measured;
use crate::rows::{
    CAPS, Figures, GRINDING_BUDGETS, LOG_ARITIES, LOG_BLOWUPS, LOG_FINALS, MAX_GRINDING, QUERY_POW,
    Status,
};
use crate::spec::{CircuitKind, Prover, Section, Spec, Statement, SuiteExt, batching_name};
use crate::table::{self, Record, RowView};
use crate::{rows_stir, rows_whir};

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
        SuiteExt::GlRpoP2Gl3 => shape_instance::<GlRpoP2, Gl3>(statement),
        SuiteExt::GlRpoP2Gl5 => shape_instance::<GlRpoP2, Gl5>(statement),
        SuiteExt::KbRpoP2Kb5 => shape_instance::<KbRpoP2, Kb5>(statement),
        SuiteExt::KbRpoP2Kb8 => shape_instance::<KbRpoP2, Kb8>(statement),
        SuiteExt::KbP2Kb6 => shape_instance::<KbP2, Kb6>(statement),
        SuiteExt::KbRpoKb6 => shape_instance::<KbRpo, Kb6>(statement),
        SuiteExt::KbRpoP2Kb6 => shape_instance::<KbRpoP2, Kb6>(statement),
    }
}

/// Prover B's instance of every statement circuit in every suite and
/// extension.
pub struct BInstances(BTreeMap<(SuiteExt, CircuitKind), Instance>);

impl BInstances {
    /// Reads every shape once, those of the statement suites
    /// (`SuiteExt::statement`).
    pub fn build() -> Self {
        let mut map = BTreeMap::new();
        for suite_ext in SuiteExt::known().filter(|s| s.statement() == *s) {
            for statement in [Statement::ZkTransfer, Statement::Pol, Statement::PoqCore] {
                map.insert(
                    (suite_ext, statement.circuit()),
                    instance_of(suite_ext, statement),
                );
            }
        }
        Self(map)
    }

    /// The instance of `statement` in `suite_ext`: its statement suite's
    /// (`SuiteExt::statement`), the same circuit and proof shape.
    pub fn get(&self, suite_ext: SuiteExt, statement: Statement) -> &Instance {
        &self.0[&(suite_ext.statement(), statement.circuit())]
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
    /// The IOPP's parameters (none for a row without a configuration).
    pub iopp: Option<IoppChoice>,
    /// The assessment's three reports (`assess_fri`, `assess_stir`,
    /// `assess_whir`).
    pub reports: Vec<Report>,
    /// The expected bytes.
    pub model: Option<ProofSize>,
    /// `log2 T`, the tested degree.
    pub log_degree: usize,
    /// The commit-site grindings: one per fold of the FRI schedule, STIR's
    /// `M + 1`, WHIR's `k_0 + Σ_{i≥1} (1 + k_i)` (one per folding challenge
    /// and one per round's combination).
    pub fold_rounds: usize,
    /// Whether the instance has lookups (the lookup grinding site).
    pub has_lookups: bool,
}

impl BRow {
    /// FRI's parameters, if the row is a FRI row with a configuration.
    pub fn fri(&self) -> Option<FriParams> {
        match &self.iopp {
            Some(IoppChoice::Fri(f)) => Some(*f),
            _ => None,
        }
    }

    /// STIR's parameters, if the row is a STIR row with a configuration.
    pub fn stir(&self) -> Option<&StirParams> {
        match &self.iopp {
            Some(IoppChoice::Stir(s)) => Some(s),
            _ => None,
        }
    }

    /// WHIR's parameters, if the row is a WHIR row with a configuration.
    pub fn whir(&self) -> Option<&WhirParams> {
        match &self.iopp {
            Some(IoppChoice::Whir(w)) => Some(w),
            _ => None,
        }
    }

    /// The figures, if the calculator gave a configuration: STIR's and
    /// WHIR's `queries` are `t_0`.
    pub fn figures(&self) -> Option<Figures> {
        let params = self.params.as_ref()?;
        let shape = match self.iopp.as_ref()? {
            IoppChoice::Fri(fri) => calc::fri_shape(params, fri, self.log_degree),
            IoppChoice::Stir(s) => FriShape {
                log_blowup: params.log_blowup,
                num_queries: params.num_queries,
                log_folding_factor: s.log_folding,
                log_final_poly_len: s.log_final_len,
                cap_height: params.cap_height,
                grinding: calc::grinding(&params.pow),
            },
            IoppChoice::Whir(w) => FriShape {
                log_blowup: params.log_blowup,
                num_queries: params.num_queries,
                log_folding_factor: w.log_folding,
                log_final_poly_len: w.log_final_len,
                cap_height: params.cap_height,
                grinding: calc::grinding(&params.pow),
            },
        };
        (self.reports.len() == 3)
            .then(|| Figures::of(&self.reports, &shape, self.fold_rounds, self.has_lookups))
    }

    /// STIR's and WHIR's own record columns: `ood_samples`, `round_queries`
    /// (STIR's `t_1/…/t_M`; WHIR's `t_1/…/t_{M−1}`, its `t_0` being
    /// `queries`) and `round_m` (proven-JB's round multiplicities); none for
    /// FRI.
    pub fn iopp_columns(&self) -> Vec<(&'static str, String)> {
        let (ood_samples, round_queries) = match &self.iopp {
            Some(IoppChoice::Stir(s)) => (s.ood_samples, &s.round_queries[..]),
            Some(IoppChoice::Whir(w)) => (w.ood_samples, w.round_queries.get(1..).unwrap_or(&[])),
            _ => return Vec::new(),
        };
        let join = |v: &[usize]| {
            v.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("/")
        };
        let round_m = self
            .reports
            .get(1)
            .map_or(String::new(), |r| join(&r.round_m));
        vec![
            ("ood_samples", ood_samples.to_string()),
            ("round_queries", join(round_queries)),
            ("round_m", round_m),
        ]
    }

    /// The expected bytes, `+∞` without a model.
    pub fn model_bytes(&self) -> f64 {
        self.model.map_or(f64::INFINITY, |m| m.total())
    }
}

/// The compact form of a configuration (the measurement-sharing key):
/// FRI's ([`params_string`]) or STIR's ([`stir_params_string`]).
pub fn iopp_params_string(params: &BParams, iopp: &IoppChoice) -> String {
    match iopp {
        IoppChoice::Fri(fri) => params_string(params, fri),
        IoppChoice::Stir(s) => stir_params_string(params, s),
        IoppChoice::Whir(w) => whir_params_string(params, w),
    }
}

/// The compact form of a WHIR configuration: the shared parameters as
/// FRI's (`q` is `t_0`), then `t<t_0>-…-<t_{M−1}> s<s> k<2^{k_0}>/<2^k>
/// f<log2 final length> c<cap>`, prefixed `whir` to keep it apart from
/// STIR's.
pub fn whir_params_string(params: &BParams, w: &WhirParams) -> String {
    let g = params.pow;
    format!(
        "whir lb{} q{} g{}/{}/{}/{}/{} {} t{} s{} k{}/{} f{} c{}",
        params.log_blowup,
        params.num_queries,
        g.lookup,
        g.ood,
        g.batch,
        g.commit,
        g.query,
        batching_name(params.batching),
        w.round_queries
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("-"),
        w.ood_samples,
        1u64 << w.log_first_folding,
        1u64 << w.log_folding,
        w.log_final_len,
        params.cap_height,
    )
}

/// The compact form of a STIR configuration: the shared parameters as
/// FRI's (`q` is `t_0`), then `t<t_1>-…-<t_M> s<s> k<k_0>/<k> f<log2 final
/// length> c<cap>`.
pub fn stir_params_string(params: &BParams, s: &StirParams) -> String {
    let g = params.pow;
    format!(
        "lb{} q{} g{}/{}/{}/{}/{} {} t{} s{} k{}/{} f{} c{}",
        params.log_blowup,
        params.num_queries,
        g.lookup,
        g.ood,
        g.batch,
        g.commit,
        g.query,
        batching_name(params.batching),
        s.round_queries
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("-"),
        s.ood_samples,
        1u64 << s.log_first_folding,
        1u64 << s.log_folding,
        s.log_final_len,
        params.cap_height,
    )
}

/// The compact form of a FRI configuration (the measurement-sharing key).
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
                iopp: self.iopp_columns(),
            },
            one,
            pool,
        )
    }

    fn params_string(&self) -> String {
        match (&self.params, &self.iopp) {
            (Some(p), Some(i)) => iopp_params_string(p, i),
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

/// STIR's parameters of `spec` without queries or samples (its shape).
pub fn stir_shape_of(spec: &Spec) -> StirParams {
    StirParams {
        log_first_folding: spec.log_first_folding,
        log_folding: spec.log_arity,
        log_final_len: spec.log_final,
        ood_samples: 0,
        round_queries: Vec::new(),
    }
}

/// WHIR's parameters of `spec` without queries or samples (its shape).
pub fn whir_shape_of(spec: &Spec) -> WhirParams {
    WhirParams {
        log_first_folding: spec.log_first_folding,
        log_folding: spec.log_arity,
        log_final_len: spec.log_final,
        ood_samples: 0,
        round_queries: Vec::new(),
    }
}

/// The candidate's tuner for `spec` on `instance` (`tune_fri` for a FRI
/// spec, `tune_stir` for a STIR one, `tune_whir` for a WHIR one): the tuned
/// parameters, or `Err` with
/// the reason the row is infeasible (the prover's checks refuse the
/// configuration, or no configuration reaches the target).
pub fn tune(spec: &Spec, instance: &Instance) -> Result<(BParams, IoppChoice), String> {
    let regime = spec.regime.ok_or("a baseline row is not tuned")?;
    let se = spec.suite_ext;
    let base = TuneTarget {
        regime,
        log_blowup: spec.log_blowup,
        log_folding_factor: spec.log_arity,
        log_final_poly_len: spec.log_final,
        cap_height: spec.cap,
        query_pow: spec.query_pow,
        max_grinding: spec.max_grinding,
    };
    let zk = ZkShape {
        salt_elems: salt_elems(se),
    };
    match spec.prover {
        Prover::BFri => {
            let target = BTuneTarget {
                base,
                batching: spec.batching,
                coset_leaves: spec.coset_leaves,
            };
            match calc::tune_fri(instance, &target, se.ext(), &se.hash(), &zk)
                .map_err(|e| format!("refused: {e}"))?
            {
                BTuned::Feasible { params, fri, .. } => Ok((params, IoppChoice::Fri(fri))),
                BTuned::Infeasible { reason } => Err(reason),
            }
        }
        Prover::BStir => {
            let target = BStirTuneTarget {
                base,
                log_first_folding: spec.log_first_folding,
                batching: spec.batching,
            };
            match calc_stir::tune_stir(instance, &target, se.ext(), &se.hash(), &zk)
                .map_err(|e| format!("refused: {e}"))?
            {
                BTunedStir::Feasible { params, stir, .. } => Ok((params, IoppChoice::Stir(stir))),
                BTunedStir::Infeasible { reason } => Err(reason),
            }
        }
        Prover::BWhir => {
            let target = BWhirTuneTarget {
                base,
                log_first_folding: spec.log_first_folding,
                batching: spec.batching,
            };
            match calc_whir::tune_whir(instance, &target, se.ext(), &se.hash(), &zk)
                .map_err(|e| format!("refused: {e}"))?
            {
                BTunedWhir::Feasible { params, whir, .. } => Ok((params, IoppChoice::Whir(whir))),
                BTunedWhir::Infeasible { reason } => Err(reason),
            }
        }
        Prover::A | Prover::A2 | Prover::C => Err("not a prover-B spec".into()),
    }
}

/// Sizes `spec` (a prover-B spec, either candidate) on `instance`: the
/// candidate's tuner in its regime, then its assessment and the
/// zero-knowledge check, then the size model. A baseline spec takes the
/// candidate's baseline ([`baseline_rows`]).
pub fn evaluate(spec: &Spec, instance: &Instance) -> BRow {
    let tuned = spec.regime.map(|_| tune(spec, instance));
    evaluate_tuned(spec, instance, tuned)
}

/// The baseline configuration of `spec` (module documentation of
/// [`baseline_rows`]): FRI's with A's queries and query proof of work;
/// STIR's with `t_0 = … = t_M` A's queries, its out-of-domain samples and
/// its commit and query proof of work; WHIR's likewise, `t_0 = … = t_{M−1}`.
fn baseline_of(spec: &Spec, instance: &Instance) -> (BParams, IoppChoice) {
    let se = spec.suite_ext;
    let a = ZkParams::baseline(se.ext().degree);
    let params = BParams {
        log_blowup: spec.log_blowup,
        num_queries: a.num_queries,
        pow: PowSites {
            query: spec.query_pow,
            commit: if spec.prover.has_rounds() {
                spec.max_grinding
            } else {
                0
            },
            ..PowSites::default()
        },
        batching: spec.batching,
        cap_height: spec.cap,
        salt_elems: salt_elems(se),
    };
    let iopp = match spec.prover {
        Prover::BStir => {
            let shape = stir_shape_of(spec);
            let log_degree = instance.log_degree();
            let m = stir::rounds(log_degree + spec.log_blowup, log_degree, &shape)
                .len()
                .saturating_sub(1);
            IoppChoice::Stir(StirParams {
                ood_samples: rows_stir::STIR_BASELINE_OOD_SAMPLES,
                round_queries: vec![a.num_queries; m],
                ..shape
            })
        }
        Prover::BWhir => {
            let shape = whir_shape_of(spec);
            let log_degree = instance.log_degree();
            let m = whir::rounds(log_degree + spec.log_blowup, log_degree, &shape).len();
            IoppChoice::Whir(WhirParams {
                ood_samples: rows_whir::WHIR_BASELINE_OOD_SAMPLES,
                round_queries: vec![a.num_queries; m],
                ..shape
            })
        }
        _ => IoppChoice::Fri(fri_of(spec)),
    };
    (params, iopp)
}

/// The commit-site grindings of `spec`'s IOPP on `instance` (FRI's
/// schedule; STIR's `M + 1` folds; WHIR's `k_0 + Σ_{i≥1} (1 + k_i)`; none
/// for a shape STIR or WHIR refuses).
fn folds_of(spec: &Spec, instance: &Instance) -> usize {
    let log_degree = instance.log_degree();
    match spec.prover {
        Prover::BStir => stir::rounds(
            log_degree + spec.log_blowup,
            log_degree,
            &stir_shape_of(spec),
        )
        .len(),
        Prover::BWhir => {
            let rounds = whir::rounds(
                log_degree + spec.log_blowup,
                log_degree,
                &whir_shape_of(spec),
            );
            rounds.first().map_or(0, |r0| {
                r0.log_fold + rounds[1..].iter().map(|r| 1 + r.log_fold).sum::<usize>()
            })
        }
        _ => fold_schedule(log_degree, spec.log_arity, spec.log_final).len(),
    }
}

/// [`evaluate`] with the outcome of [`tune`] given (`None` for a baseline
/// spec); its cap is taken from `spec` (the cap changes no soundness or
/// zero-knowledge term, so a sweep tunes once per shape and caps it).
pub(crate) fn evaluate_tuned(
    spec: &Spec,
    instance: &Instance,
    tuned: Option<Result<(BParams, IoppChoice), String>>,
) -> BRow {
    assert!(spec.prover.is_b(), "a prover-B spec");
    let se = spec.suite_ext;
    let ext = se.ext();
    let hash = se.hash();
    let mut row = BRow {
        spec: *spec,
        status: Status::Feasible,
        params: None,
        iopp: None,
        reports: Vec::new(),
        model: None,
        log_degree: instance.log_degree(),
        fold_rounds: folds_of(spec, instance),
        has_lookups: instance.logup.is_some(),
    };
    let (params, iopp) = match tuned {
        None => {
            row.status = Status::Baseline;
            baseline_of(spec, instance)
        }
        Some(Err(reason)) => {
            row.status = Status::Infeasible(reason);
            return row;
        }
        Some(Ok((params, iopp))) => (
            BParams {
                cap_height: spec.cap,
                ..params
            },
            iopp,
        ),
    };
    let assessed = match &iopp {
        IoppChoice::Fri(fri) => calc::assess_fri(instance, &params, fri, ext, &hash),
        IoppChoice::Stir(s) => calc_stir::assess_stir(instance, &params, s, ext, &hash),
        IoppChoice::Whir(w) => calc_whir::assess_whir(instance, &params, w, ext, &hash),
    };
    let reports = match assessed {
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
    row.model = match &iopp {
        IoppChoice::Fri(fri) => prover_b_size::size(instance, &params, fri, ext, &hash),
        IoppChoice::Stir(s) => prover_b_size::size_stir(instance, &params, s, ext, &hash),
        IoppChoice::Whir(w) => prover_b_size::size_whir(instance, &params, w, ext, &hash),
    }
    .ok();
    row.params = Some(params);
    row.iopp = Some(iopp);
    row.reports = reports;
    row
}

/// The main matrix's spec of `prover`'s candidate for `statement`,
/// `suite_ext`, `regime` at `log_blowup` (module documentation): FRI folds
/// by 2 to a constant without input coset leaves; STIR takes its main shape
/// ([`rows_stir::STIR_FIRST_MAIN`], [`rows_stir::STIR_MAIN`]), WHIR its own
/// ([`rows_whir::WHIR_FIRST_MAIN`], [`rows_whir::WHIR_MAIN`]), their input
/// leaves the first fold's cosets.
///
/// # Panics
///
/// If `prover` is not prover B.
pub fn main_spec(
    prover: Prover,
    statement: Statement,
    suite_ext: SuiteExt,
    regime: Regime,
    log_blowup: usize,
) -> Spec {
    let (log_first_folding, log_arity, log_final, coset_leaves) = match prover {
        Prover::BFri => (0, 1, 0, false),
        Prover::BStir => (
            rows_stir::STIR_FIRST_MAIN,
            rows_stir::STIR_MAIN.0,
            rows_stir::STIR_MAIN.1,
            true,
        ),
        Prover::BWhir => (
            rows_whir::WHIR_FIRST_MAIN,
            rows_whir::WHIR_MAIN.0,
            rows_whir::WHIR_MAIN.1,
            true,
        ),
        Prover::A | Prover::A2 | Prover::C => panic!("not a prover-B candidate"),
    };
    Spec {
        section: Section::Main,
        statement,
        suite_ext,
        regime: Some(regime),
        log_blowup,
        log_arity,
        log_final,
        cap: 0,
        query_pow: QUERY_POW,
        max_grinding: MAX_GRINDING,
        prover,
        batching: Batching::Independent,
        coset_leaves,
        log_first_folding,
    }
}

/// `prover`'s main matrix specs on `suites` (the run's selection,
/// [`SuiteExt::ALL`] by default), with the query proof of work `query_pow`
/// and at most `max_grinding` bits at every other site (the harness's
/// `--query-pow` and `--max-grinding`, as for prover A).
pub fn main_specs(
    prover: Prover,
    suites: &[SuiteExt],
    query_pow: usize,
    max_grinding: usize,
) -> Vec<Spec> {
    let mut specs = Vec::new();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for &suite_ext in suites {
            for regime in Regime::ALL {
                for log_blowup in LOG_BLOWUPS {
                    specs.push(Spec {
                        query_pow,
                        max_grinding,
                        ..main_spec(prover, statement, suite_ext, regime, log_blowup)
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

/// `prover`'s main matrix ([`main_specs`]) on `suites`, sized.
pub fn main_rows(
    instances: &BInstances,
    prover: Prover,
    suites: &[SuiteExt],
    query_pow: usize,
    max_grinding: usize,
) -> Vec<BRow> {
    evaluate_all(
        instances,
        &main_specs(prover, suites, query_pow, max_grinding),
    )
}

/// The feasible row of `rows` with the fewest expected bytes that `keep`
/// accepts.
pub fn smallest_by<R: MatrixRow>(rows: &[R], keep: impl Fn(&Spec) -> bool) -> Option<&R> {
    rows.iter()
        .filter(|r| *r.status() == Status::Feasible && keep(r.spec()))
        .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()))
}

/// The smallest feasible row of `statement` in `regime`.
pub fn smallest<R: MatrixRow>(rows: &[R], statement: Statement, regime: Regime) -> Option<&R> {
    smallest_by(rows, |s| {
        s.statement == statement && s.regime == Some(regime)
    })
}

/// PoQ's rows of `prover`'s candidate: per regime, the main matrix's
/// configuration on `suites` with the fewest expected PoQ bytes, in the
/// three roles.
pub fn poq_rows(instances: &BInstances, prover: Prover, suites: &[SuiteExt]) -> Vec<BRow> {
    poq_rows_of(&main_specs(prover, suites, QUERY_POW, MAX_GRINDING), |s| {
        evaluate(s, instances.get(s.suite_ext, s.statement))
    })
}

/// [`poq_rows`] from a main matrix's specs `main`, sized by `evaluate`.
pub fn poq_rows_of<R: MatrixRow>(main: &[Spec], evaluate: impl Fn(&Spec) -> R) -> Vec<R> {
    let mut rows = Vec::new();
    for regime in Regime::ALL {
        let candidates: Vec<R> = main
            .iter()
            .filter(|s| s.statement == Statement::Pol && s.regime == Some(regime))
            .map(|s| {
                evaluate(&Spec {
                    section: Section::Poq,
                    statement: Statement::PoqCore,
                    ..*s
                })
            })
            .collect();
        if let Some(best) = smallest_by(&candidates, |_| true) {
            for statement in Statement::POQ {
                rows.push(evaluate(&Spec {
                    statement,
                    ..*best.spec()
                }));
            }
        }
    }
    rows
}

/// The baseline rows of `prover`'s candidate: every statement, suite and
/// extension of `suites`, independent batching, no level claimed.
///
/// - FRI: A's baseline (`ZkParams::baseline`: `ρ = 1/8`, 38 queries, query
///   proof of work 16, binary folding to a constant, the root as the cap).
/// - STIR: `ρ = 1/8`, `t_0 = … = t_M` = A's 38 queries,
///   [`rows_stir::STIR_BASELINE_OOD_SAMPLES`] out-of-domain sample, STIR's
///   main shape, 16 bits at the commit and query sites (every query phase
///   ground, as A's one query phase is; `max_grinding` names the commit
///   site's), nothing elsewhere.
/// - WHIR: likewise, `t_0 = … = t_{M−1}` = 38,
///   [`rows_whir::WHIR_BASELINE_OOD_SAMPLES`] out-of-domain sample, WHIR's
///   main shape, 16 bits at the commit and query sites.
///
/// # Panics
///
/// If `prover` is not prover B.
pub fn baseline_rows(instances: &BInstances, prover: Prover, suites: &[SuiteExt]) -> Vec<BRow> {
    let mut specs = Vec::new();
    for statement in Statement::ALL {
        for &suite_ext in suites {
            let p = ZkParams::baseline(suite_ext.ext().degree);
            let main = main_spec(
                prover,
                statement,
                suite_ext,
                Regime::ProvenUdr,
                p.log_blowup,
            );
            let (log_arity, log_final, max_grinding) = match prover {
                Prover::BStir => (
                    main.log_arity,
                    main.log_final,
                    rows_stir::STIR_BASELINE_COMMIT_POW,
                ),
                Prover::BWhir => (
                    main.log_arity,
                    main.log_final,
                    rows_whir::WHIR_BASELINE_COMMIT_POW,
                ),
                _ => (p.max_log_arity, p.log_final_poly_len, 0),
            };
            specs.push(Spec {
                section: Section::Baseline,
                regime: None,
                log_arity,
                log_final,
                cap: p.cap_height,
                query_pow: p.query_pow_bits,
                max_grinding,
                ..main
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
    evaluate_all(instances, &grinding_specs(main))
}

/// The specs of [`grinding_rows`] on the main rows `main`.
pub fn grinding_specs<R: MatrixRow>(main: &[R]) -> Vec<Spec> {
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
    }) && !bases.iter().any(|b| b.spec() == kb5.spec())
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
                    ..*best.spec()
                });
            }
        }
    }
    specs
}

/// One cell of a shape sweep (B-FRI's, STIR's: [`crate::rows_stir`],
/// WHIR's: [`crate::rows_whir`], or, of its own rows, prover A2's:
/// [`crate::rows_a2`]).
#[derive(Clone, Debug)]
pub struct BFriCell<R = BRow> {
    /// The cell: its statement, suite and extension, regime (and, in the
    /// FRI shape sweep, the main row whose blowup it keeps).
    pub base: Spec,
    /// The shapes evaluated.
    pub evaluated: usize,
    /// The feasible ones, by expected bytes.
    pub ranked: Vec<R>,
    /// The largest blowup evaluated (as `log2`).
    pub max_log_blowup: usize,
    /// The largest final length evaluated (as `log2`).
    pub max_log_final: usize,
    /// The extended sweep's frontier within prover A's search range
    /// ([`frontier`]); empty in the FRI shape sweep.
    pub frontier: Vec<R>,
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
pub fn frontier<R: MatrixRow>(ranked: &[R]) -> Vec<R> {
    (1..=FRONTIER_LOG_MAX)
        .filter_map(|lb| {
            ranked
                .iter()
                .find(|r| r.spec().log_blowup == lb && r.spec().log_final <= FRONTIER_LOG_MAX)
                .cloned()
        })
        .collect()
}

/// Evaluates `spec` at every cap of [`CAPS`] with one tuning (the cap
/// changes no term), pushing the feasible rows to `ranked`; the count
/// evaluated.
pub(crate) fn every_cap(spec: Spec, instance: &Instance, ranked: &mut Vec<BRow>) -> usize {
    let tuned = tune(&Spec { cap: 0, ..spec }, instance);
    for cap in CAPS {
        let row = evaluate_tuned(&Spec { cap, ..spec }, instance, Some(tuned.clone()));
        if row.status == Status::Feasible {
            ranked.push(row);
        }
    }
    CAPS.len()
}

/// One shape of a sweep: `(log_first_folding, log_arity, log_final,
/// coset_leaves, batching)`, the spec's fields it sets (STIR's
/// `log_arity` is its later folds'; FRI's `log_first_folding` is 0).
pub type Shape = (usize, usize, usize, bool, Batching);

/// FRI's shapes of one FRI shape cell: arity × final length × input coset
/// leaves × batching ([`FRI_SHAPES`] with the caps).
pub fn fri_shapes() -> Vec<Shape> {
    let mut out = Vec::new();
    for log_arity in LOG_ARITIES {
        for log_final in LOG_FINALS {
            for coset_leaves in [false, true] {
                for batching in BATCHINGS {
                    out.push((0, log_arity, log_final, coset_leaves, batching));
                }
            }
        }
    }
    out
}

/// Where every prover's shape sweep sits, in words: the rule of
/// [`shape_cells_of`] and of prover A's `rows::fri_cells`.
pub const SHAPE_SWEEP_BLOWUP: &str = "at the blowup of each cell's smallest main row";

/// A shape sweep of section `section` over `shapes` × [`CAPS`]: for every
/// (ZKTransfer or PoL, suite and extension, regime) with a feasible row in
/// `main` (one candidate's main matrix; its suites, in table order), every
/// shape at the blowup of its smallest main row, re-tuned once per shape and
/// capped, the feasible ones ranked by expected bytes.
pub fn shape_cells(
    instances: &BInstances,
    main: &[BRow],
    section: Section,
    shapes: &[Shape],
) -> Vec<BFriCell> {
    shape_cells_of(main, section, shapes, |spec, ranked| {
        every_cap(spec, instances.get(spec.suite_ext, spec.statement), ranked)
    })
}

/// [`shape_cells`] with `every_cap` sizing a shape at every cap: it pushes
/// the feasible rows and returns the count evaluated.
pub fn shape_cells_of<R: MatrixRow>(
    main: &[R],
    section: Section,
    shapes: &[Shape],
    every_cap: impl Fn(Spec, &mut Vec<R>) -> usize,
) -> Vec<BFriCell<R>> {
    let mut cells = Vec::new();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for suite_ext in SuiteExt::known() {
            for regime in Regime::ALL {
                let Some(best) = smallest_by(main, |s| {
                    s.statement == statement && s.suite_ext == suite_ext && s.regime == Some(regime)
                }) else {
                    continue;
                };
                let base = *best.spec();
                let mut evaluated = 0;
                let mut ranked = Vec::new();
                for &(log_first_folding, log_arity, log_final, coset_leaves, batching) in shapes {
                    let spec = Spec {
                        section,
                        log_first_folding,
                        log_arity,
                        log_final,
                        coset_leaves,
                        batching,
                        ..base
                    };
                    evaluated += every_cap(spec, &mut ranked);
                }
                ranked.sort_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()));
                cells.push(BFriCell {
                    base,
                    evaluated,
                    ranked,
                    max_log_blowup: base.log_blowup,
                    max_log_final: shapes.iter().map(|s| s.2).max().unwrap_or(0),
                    frontier: Vec::new(),
                });
            }
        }
    }
    cells
}

/// The FRI shape sweep: for every (ZKTransfer or PoL, suite and extension,
/// regime) with a feasible main row, every arity, final length, cap, input
/// coset leaves and batching at the blowup of its smallest main row,
/// re-tuned, the feasible ones ranked by expected bytes.
pub fn fri_cells(instances: &BInstances, main: &[BRow]) -> Vec<BFriCell> {
    shape_cells(instances, main, Section::FriShape, &fri_shapes())
}

/// Where every prover's extended sweep runs, in words: the rule of
/// prover A's `rows::extended_suites` and, over the extensions every prover
/// takes, of [`extended_suites`].
pub const EXTENDED_SWEEP_SUITES: &str = "per statement and regime on the suite and extension with the fewest expected bytes and the best Goldilocks one";

/// The suites and extensions of the extended sweep for `statement` in
/// `regime`: the one with the fewest expected bytes over `rows`, the best
/// Goldilocks one if that is not already it, and then every suite over KB⁶
/// ([`SuiteExt::SEXTIC`]) with a feasible row in `rows`, so that each of them
/// is measured beyond the matrix's edge. Rows over KB⁶ are in no run but one
/// of `--suites kb6`: every other run sweeps the first two alone.
pub fn extended_suites<R: MatrixRow>(
    rows: &[&R],
    statement: Statement,
    regime: Regime,
) -> Vec<SuiteExt> {
    let best = |gl_only: bool| {
        rows.iter()
            .filter(|r| {
                let s = r.spec();
                *r.status() == Status::Feasible
                    && s.statement == statement
                    && s.regime == Some(regime)
                    && (!gl_only || s.suite_ext.ext().field == BaseField::Goldilocks)
            })
            .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()))
            .map(|r| r.spec().suite_ext)
    };
    let mut out: Vec<SuiteExt> = best(false).into_iter().collect();
    if let Some(gl) = best(true)
        && !out.contains(&gl)
    {
        out.push(gl);
    }
    for kb6 in SuiteExt::SEXTIC {
        let feasible = rows.iter().any(|r| {
            let s = r.spec();
            *r.status() == Status::Feasible
                && (s.statement, s.regime, s.suite_ext) == (statement, Some(regime), kb6)
        });
        if feasible && !out.contains(&kb6) {
            out.push(kb6);
        }
    }
    out
}

/// An extended sweep of `prover`'s candidate in section `section`: for
/// ZKTransfer and PoL in every regime, on [`extended_suites`] (from `main`
/// and the shape sweep's `cells`), every blowup of [`EXTENDED_LOG_BLOWUPS`]
/// × final length of [`EXTENDED_LOG_FINALS`] × fold of `folds`
/// (`(log_first_folding, log_arity, coset_leaves)`) × cap, independent
/// batching, re-tuned and ranked by expected bytes; then, while the
/// smallest shape sits at the largest blowup (or final length) evaluated,
/// one more blowup (final length), up to [`EXTENDED_LOG_BLOWUP_LIMIT`]
/// ([`EXTENDED_LOG_FINAL_LIMIT`]). Each cell also carries its [`frontier`]
/// within prover A's search range.
pub fn extended_cells(
    instances: &BInstances,
    main: &[BRow],
    cells: &[BFriCell],
    prover: Prover,
    section: Section,
    folds: &[(usize, usize, bool)],
) -> Vec<BFriCell> {
    extended_cells_of(
        main,
        cells,
        section,
        |statement, suite_ext, regime| main_spec(prover, statement, suite_ext, regime, 0),
        folds,
        |spec, ranked| every_cap(spec, instances.get(spec.suite_ext, spec.statement), ranked),
    )
}

/// [`extended_cells`] with `main_spec` giving the main matrix's spec of a
/// cell (its budgets, prover and batching) and `every_cap` sizing a shape at
/// every cap, as [`shape_cells_of`]'s.
pub fn extended_cells_of<R: MatrixRow>(
    main: &[R],
    cells: &[BFriCell<R>],
    section: Section,
    main_spec: impl Fn(Statement, SuiteExt, Regime) -> Spec,
    folds: &[(usize, usize, bool)],
    every_cap: impl Fn(Spec, &mut Vec<R>) -> usize,
) -> Vec<BFriCell<R>> {
    let pool: Vec<&R> = main
        .iter()
        .chain(cells.iter().flat_map(|c| &c.ranked))
        .collect();
    let mut out = Vec::new();
    for regime in Regime::ALL {
        for statement in [Statement::ZkTransfer, Statement::Pol] {
            for suite_ext in extended_suites(&pool, statement, regime) {
                let base = Spec {
                    section,
                    log_blowup: 0,
                    log_arity: 0,
                    log_final: 0,
                    cap: 0,
                    log_first_folding: 0,
                    ..main_spec(statement, suite_ext, regime)
                };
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
                            for &(log_first_folding, log_arity, coset_leaves) in folds {
                                let spec = Spec {
                                    log_blowup,
                                    log_first_folding,
                                    log_arity,
                                    log_final,
                                    coset_leaves,
                                    ..base
                                };
                                evaluated += every_cap(spec, &mut ranked);
                            }
                        }
                    }
                    ranked.sort_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()));
                    match ranked.first().map(|r: &R| *r.spec()) {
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

/// FRI's extended sweep ([`extended_cells`]): every arity of
/// [`LOG_ARITIES`] with and without input coset leaves.
pub fn fri_extended_cells(
    instances: &BInstances,
    main: &[BRow],
    cells: &[BFriCell],
) -> Vec<BFriCell> {
    extended_cells(
        instances,
        main,
        cells,
        Prover::BFri,
        Section::FriExtended,
        &fri_folds(),
    )
}

/// The folds of FRI's extended sweep, `(log_first_folding, log_arity,
/// coset_leaves)`.
pub fn fri_folds() -> Vec<(usize, usize, bool)> {
    let mut folds = Vec::new();
    for log_arity in LOG_ARITIES {
        for coset_leaves in [false, true] {
            folds.push((0, log_arity, coset_leaves));
        }
    }
    folds
}

/// `n` rows of `rows` spread evenly over them (all of them if fewer).
fn spread<'r, R>(rows: &[&'r R], n: usize) -> Vec<&'r R> {
    if rows.len() <= n {
        return rows.to_vec();
    }
    (0..n)
        .map(|i| rows[i * (rows.len() - 1) / (n - 1).max(1)])
        .collect()
}

/// A calibration's row keys, picked among the proven rows of `rows` (every
/// row a full run builds, its section in its spec): in the main matrix, for
/// each statement and field, the feasible row with the smallest blowup and
/// the one with the largest (8 rows); then, for each `(section, n)` of
/// `picks` in order, `n` rows spread evenly over the section's proven rows
/// not yet picked (fewer where a section has fewer). Both statements, both
/// fields and low and high blowups are among them
/// (`rows_stir::calibration_keys`, `rows_whir::calibration_keys`).
pub fn calibration_keys<R: MatrixRow>(rows: &[&R], picks: &[(Section, usize)]) -> Vec<String> {
    let proven = |section: Section| -> Vec<&R> {
        rows.iter()
            .copied()
            .filter(|r| r.spec().section == section && r.status().is_proven())
            .collect()
    };
    let mut out: Vec<&R> = Vec::new();
    let main = proven(Section::Main);
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for field in [
            pq_security::BaseField::Goldilocks,
            pq_security::BaseField::KoalaBear,
        ] {
            let of: Vec<&R> = main
                .iter()
                .copied()
                .filter(|r| {
                    *r.status() == Status::Feasible
                        && r.spec().statement == statement
                        && r.spec().suite_ext.ext().field == field
                })
                .collect();
            let low = of.iter().min_by_key(|r| r.spec().log_blowup);
            let high = of.iter().max_by_key(|r| r.spec().log_blowup);
            out.extend(low.into_iter().chain(high).copied());
        }
    }
    for &(section, n) in picks {
        let picked: Vec<&R> = proven(section)
            .into_iter()
            .filter(|r| !out.iter().any(|o| o.spec() == r.spec()))
            .collect();
        out.extend(spread(&picked, n));
    }
    let mut keys: Vec<String> = Vec::new();
    for r in out {
        let key = r.spec().key();
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    keys
}
