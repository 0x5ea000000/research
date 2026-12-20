//! Prover B's profile next to prover A: PoL and ZKTransfer on kb-p2 KB⁵
//! and gl-p2 GL³, log blowup 1 to 3, binary FRI to a constant, the root as
//! the cap, in each regime (proven-UDR, proven-JB, conjectured) at the
//! configuration each prover's calculator tunes (query proof of work 16,
//! every other site at most 16; B with the powers of one challenge). Each
//! cell is proven by both provers with both bulk generators (counter-mode
//! Poseidon2, ChaCha12) on three thread counts, each by a child process of
//! this binary pinned before rayon starts:
//!
//! - `16t`: the performance-core pool (`/sys/devices/cpu_core/cpus`, CPUs
//!   0–15 on the benchmark machine), `RAYON_NUM_THREADS=16`;
//! - `4t`: the wallet stand-in, CPUs 0, 2, 4, 6 (four physical performance
//!   cores), `RAYON_NUM_THREADS=4`;
//! - `1t`: `RAYON_NUM_THREADS=1`, pinned to the performance cores.
//!
//! A child makes a warm-up proof, then `--reps` proofs (7 by default),
//! verifies the first and reports every prove time; B's proofs also report
//! their time per phase (`pq_prover_b::profile`). One CSV row per cell,
//! prover, thread count and generator, appended as it is done (a run
//! resumes), with the medians.
//!
//! ```text
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --features profile-b \
//!     --bin profile_b -- [--reps 7] [--csv <path>] [--only <key substrings, comma-separated>] \
//!     [--progress <path>] [--threads 16t,4t,1t] [--provers B,A] [--phase <name>] \
//!     [--suites <suite>,…] [--dry-run]
//! ```
//!
//! Every row appends one line to `target/pq-bench/progress.log`
//! (`--progress` elsewhere), under the phase `b-profile` (`--phase`).
//! `--threads` and `--provers` measure a subset of the columns, `--only`
//! the cells whose key contains one of its comma-separated substrings.
//!
//! `--iopp stir` profiles B's STIR candidate next to B's FRI candidate
//! instead, both at their main shape with independent batching (query proof
//! of work 16, every other site at most 16): STIR folds by 2 first, then by
//! 16, down to a final polynomial of 64 coefficients (`k_0 = 2`, `k = 16`),
//! with the query counts `t_i` and the out-of-domain samples `s` that
//! `pq_security::prover_b_stir::tune_stir` gives; FRI folds by 2 down to a
//! constant. The cells are PoL and ZKTransfer on kb-p2 KB⁵, kb-rpo KB⁵ and
//! gl-p2 GL³, proven-UDR at log blowup 1 to 3, proven-JB and conjectured at
//! log blowup 5 to 7, the root as the cap; the provers are `B-STIR` and
//! `B-FRI`, the CSV `docs/benchmarks/2026-12-13-prover-b-stir-profile.csv`
//! and the progress phase `stir-profile` by default. Its ETA weighs each
//! remaining row by its blowup and thread count.
//!
//! `--iopp whir` profiles B's WHIR candidate next to B-STIR and B-FRI, each
//! at its main shape: WHIR folds 1 variable first, then 4, down to a final
//! polynomial of 64 coefficients (`k_0 = 1`, `k = 4`), with the query counts
//! and samples `pq_security::prover_b_whir::tune_whir` gives. The cells are
//! PoL and ZKTransfer on kb-p2 KB⁵, kb-rpo KB⁵ and gl-p2 GL³, proven-UDR at
//! log blowup 1 to 3 and conjectured at log blowup 5 to 7; the provers are
//! `B-WHIR`, `B-STIR` and `B-FRI`, the progress phase `whir-profile`. Its
//! figures are exploratory: the CSV goes to `target/pq-bench/` by default.
//!
//! `--suites <list>` profiles the named suites (`SuiteExt::select`'s names,
//! `all` for every one) instead of the run's, the mixed suites included, on
//! the profile's extensions (KB⁵, GL³); it needs a `--csv` of its own (not
//! named as a default CSV), the default CSVs holding the runs' own suites.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_bench::cpus::{cpus_string, parse_cpus, performance_cores, pin_to};
use pq_bench::progress::{hmm, utc};
use pq_bench::spec::{Section, Spec, Statement, SuiteExt, regime_name};
use pq_bench::table;
use pq_bench::{measure, rows};
use pq_circuit::statements::pol::pol_circuit;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover::{BulkRng, StatementId};
use pq_prover_b::field::{BExt, Gl3, Kb5};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::iopp::whir::WhirParams;
use pq_prover_b::profile::{self, Phase};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::{
    BPol, BTransfer, Batching, Fri, Iopp, Prepared, ProofShape, Stir, StirParams, Whir,
};
use pq_security::prover_b::{self as calc_b, BTuneTarget, BTuned, ZkShape};
use pq_security::prover_b_stir::{BStirTuneTarget, BTunedStir, tune_stir};
use pq_security::prover_b_whir::{BTunedWhir, BWhirTuneTarget, tune_whir};
use pq_security::{Regime, TuneTarget};
use pq_statements::vectors::{SEED, generate};
use serde::{Deserialize, Serialize};

const QUERY_POW: usize = 16;
const MAX_GRINDING: usize = 16;
const LOG_BLOWUPS: [usize; 3] = [1, 2, 3];
const WALLET_CPUS: [usize; 4] = [0, 2, 4, 6];
/// The STIR run's log blowups in the unique-decoding regime.
const STIR_LOG_BLOWUPS_UDR: [usize; 3] = [1, 2, 3];
/// The STIR run's log blowups in the list-decoding regimes (proven-JB,
/// conjectured).
const STIR_LOG_BLOWUPS_LIST: [usize; 3] = [5, 6, 7];
/// STIR's main shape: `log2 k_0`, `log2 k`, `log2` of the final length.
const STIR_LOG_FIRST_FOLDING: usize = 1;
const STIR_LOG_FOLDING: usize = 4;
const STIR_LOG_FINAL: usize = 6;
/// WHIR's main shape: `k_0`, `k` (variables per fold), `log2` of the final
/// length.
const WHIR_LOG_FIRST_FOLDING: usize = 1;
const WHIR_LOG_FOLDING: usize = 4;
const WHIR_LOG_FINAL: usize = 6;

/// What a run profiles (`--iopp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Run {
    /// B (FRI, the powers of one challenge) next to A.
    Fri,
    /// B with STIR next to B with FRI, both at their main shape.
    Stir,
    /// B with WHIR next to B with STIR and B with FRI, each at its main
    /// shape.
    Whir,
}

impl Run {
    fn provers(self) -> Vec<String> {
        let p: &[&str] = match self {
            Self::Fri => &["B", "A"],
            Self::Stir => &["B-STIR", "B-FRI"],
            Self::Whir => &["B-WHIR", "B-STIR", "B-FRI"],
        };
        p.iter().map(|s| (*s).to_string()).collect()
    }

    const fn csv(self) -> &'static str {
        match self {
            Self::Fri => "2026-12-11-prover-b-profile.csv",
            Self::Stir => "2026-12-13-prover-b-stir-profile.csv",
            Self::Whir => "prover-b-whir-profile.csv",
        }
    }

    const fn phase(self) -> &'static str {
        match self {
            Self::Fri => "b-profile",
            Self::Stir => "stir-profile",
            Self::Whir => "whir-profile",
        }
    }
}

/// Prover B's candidate and shape in a row (its `prover` column).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BKind {
    /// `B`: FRI, binary to a constant, the powers of one challenge.
    FriPowers,
    /// `B-FRI`: FRI at its main shape (binary to a constant, independent).
    FriMain,
    /// `B-STIR`: STIR at its main shape.
    StirMain,
    /// `B-WHIR`: WHIR at its main shape.
    WhirMain,
}

impl BKind {
    fn of(prover: &str) -> Option<Self> {
        match prover {
            "B" => Some(Self::FriPowers),
            "B-FRI" => Some(Self::FriMain),
            "B-STIR" => Some(Self::StirMain),
            "B-WHIR" => Some(Self::WhirMain),
            _ => None,
        }
    }
}

/// One cell of the profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cell {
    statement: Statement,
    suite_ext: SuiteExt,
    regime: Regime,
    log_blowup: usize,
}

/// The suites and extensions a profile can run: every suite on KB⁵ or GL³.
const PROFILED: [SuiteExt; 6] = [
    SuiteExt::KbP2Kb5,
    SuiteExt::KbRpoKb5,
    SuiteExt::GlP2Gl3,
    SuiteExt::GlRpoGl3,
    SuiteExt::KbRpoP2Kb5,
    SuiteExt::GlRpoP2Gl3,
];

impl Cell {
    /// The run's cells on its own suites, or on `suites` (`--suites`,
    /// restricted to [`PROFILED`]).
    fn grid(run: Run, suites: Option<&[SuiteExt]>) -> Vec<Self> {
        let own: &[SuiteExt] = match run {
            Run::Fri => &[SuiteExt::KbP2Kb5, SuiteExt::GlP2Gl3],
            Run::Stir | Run::Whir => &[SuiteExt::KbP2Kb5, SuiteExt::KbRpoKb5, SuiteExt::GlP2Gl3],
        };
        let suites: Vec<SuiteExt> = match suites {
            None => own.to_vec(),
            Some(s) => s.iter().copied().filter(|s| PROFILED.contains(s)).collect(),
        };
        let mut out = Vec::new();
        for statement in [Statement::Pol, Statement::ZkTransfer] {
            for &suite_ext in &suites {
                for regime in Regime::ALL {
                    let blowups = match (run, regime) {
                        (Run::Fri, _) => LOG_BLOWUPS,
                        (Run::Whir, Regime::ProvenJb) => continue,
                        (_, Regime::ProvenUdr) => STIR_LOG_BLOWUPS_UDR,
                        (_, _) => STIR_LOG_BLOWUPS_LIST,
                    };
                    for log_blowup in blowups {
                        out.push(Self {
                            statement,
                            suite_ext,
                            regime,
                            log_blowup,
                        });
                    }
                }
            }
        }
        out
    }

    /// Every run's cells on every profiled suite.
    fn all() -> Vec<Self> {
        let mut out = Self::grid(Run::Fri, Some(&PROFILED));
        for c in Self::grid(Run::Stir, Some(&PROFILED))
            .into_iter()
            .chain(Self::grid(Run::Whir, Some(&PROFILED)))
        {
            if !out.contains(&c) {
                out.push(c);
            }
        }
        out
    }

    fn key(&self) -> String {
        format!(
            "{}|{}|{}|{}|lb{}",
            self.statement.name(),
            self.suite_ext.suite(),
            self.suite_ext.ext_name(),
            regime_name(self.regime),
            self.log_blowup
        )
    }

    fn from_key(key: &str) -> Option<Self> {
        Self::all().into_iter().find(|c| c.key() == key)
    }

    /// Prover A's row of the main matrix with this configuration.
    fn a_spec(&self) -> Spec {
        Spec {
            section: Section::Main,
            statement: self.statement,
            suite_ext: self.suite_ext,
            regime: Some(self.regime),
            log_blowup: self.log_blowup,
            log_arity: 1,
            log_final: 0,
            cap: 0,
            query_pow: QUERY_POW,
            max_grinding: MAX_GRINDING,
            prover: pq_bench::spec::Prover::A,
            batching: Batching::Powers,
            coset_leaves: false,
            log_first_folding: 0,
        }
    }
}

/// B's IOPP parameters.
#[derive(Clone, Debug)]
enum BIopp {
    Fri(FriParams),
    Stir(StirParams),
    Whir(WhirParams),
}

/// B's configuration of a cell, by its calculator.
struct BConfigured {
    params: BParams,
    iopp: BIopp,
    composed_bits: f64,
}

fn b_fri() -> FriParams {
    FriParams {
        log_arity: 1,
        log_final_len: 0,
        input_coset_leaves: false,
    }
}

/// `pq_security::prover_b::tune_fri` (`pq_security::prover_b_stir::tune_stir`
/// for STIR) for `cell` at `kind`'s shape (B's shape read from the prover at
/// a baseline configuration).
fn tune_b<S, EF>(cell: &Cell, kind: BKind) -> Result<BConfigured, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let salt_elems = pq_prover_b::zk::salt_elems::<S::F>();
    let baseline = BParams {
        log_blowup: 1,
        num_queries: 1,
        pow: PowSites::default(),
        batching: Batching::Powers,
        cap_height: 0,
        salt_elems,
    };
    let (id, circuit) = match cell.statement {
        Statement::Pol => (StatementId::POL, pol_circuit::<S>()),
        _ => (
            StatementId::ZK_TRANSFER,
            pq_circuit::statements::transfer::transfer_circuit::<S>(),
        ),
    };
    let prepared = Prepared::<S, EF, Fri>::new(id, circuit, baseline, b_fri())
        .map_err(|e| format!("baseline configuration: {e}"))?;
    let instance = calc_b::Instance::from_shape(&ProofShape::of(&prepared));
    let se = cell.suite_ext;
    let base = |log_folding_factor: usize, log_final_poly_len: usize| TuneTarget {
        regime: cell.regime,
        log_blowup: cell.log_blowup,
        log_folding_factor,
        log_final_poly_len,
        cap_height: 0,
        query_pow: QUERY_POW,
        max_grinding: MAX_GRINDING,
    };
    if kind == BKind::WhirMain {
        let target = BWhirTuneTarget {
            base: base(WHIR_LOG_FOLDING, WHIR_LOG_FINAL),
            log_first_folding: WHIR_LOG_FIRST_FOLDING,
            batching: Batching::Independent,
        };
        return match tune_whir(
            &instance,
            &target,
            se.ext(),
            &se.hash(),
            &ZkShape { salt_elems },
        )
        .map_err(|e| format!("tune: {e:?}"))?
        {
            BTunedWhir::Feasible {
                params,
                whir,
                report,
            } => Ok(BConfigured {
                params,
                iopp: BIopp::Whir(whir),
                composed_bits: report.composed_bits,
            }),
            BTunedWhir::Infeasible { reason } => Err(format!("infeasible: {reason}")),
        };
    }
    if kind == BKind::StirMain {
        let target = BStirTuneTarget {
            base: base(STIR_LOG_FOLDING, STIR_LOG_FINAL),
            log_first_folding: STIR_LOG_FIRST_FOLDING,
            batching: Batching::Independent,
        };
        return match tune_stir(
            &instance,
            &target,
            se.ext(),
            &se.hash(),
            &ZkShape { salt_elems },
        )
        .map_err(|e| format!("tune: {e:?}"))?
        {
            BTunedStir::Feasible {
                params,
                stir,
                report,
            } => Ok(BConfigured {
                params,
                iopp: BIopp::Stir(stir),
                composed_bits: report.composed_bits,
            }),
            BTunedStir::Infeasible { reason } => Err(format!("infeasible: {reason}")),
        };
    }
    let target = BTuneTarget {
        base: base(1, 0),
        batching: if kind == BKind::FriPowers {
            Batching::Powers
        } else {
            Batching::Independent
        },
        coset_leaves: false,
    };
    match calc_b::tune_fri(
        &instance,
        &target,
        se.ext(),
        &se.hash(),
        &ZkShape { salt_elems },
    )
    .map_err(|e| format!("tune: {e:?}"))?
    {
        BTuned::Feasible {
            params,
            fri,
            report,
        } => Ok(BConfigured {
            params,
            iopp: BIopp::Fri(fri),
            composed_bits: report.composed_bits,
        }),
        BTuned::Infeasible { reason } => Err(format!("infeasible: {reason}")),
    }
}

fn b_configured(cell: &Cell, kind: BKind) -> Result<BConfigured, String> {
    match cell.suite_ext {
        SuiteExt::KbP2Kb5 => tune_b::<KbP2, Kb5>(cell, kind),
        SuiteExt::KbRpoKb5 => tune_b::<KbRpo, Kb5>(cell, kind),
        SuiteExt::GlP2Gl3 => tune_b::<GlP2, Gl3>(cell, kind),
        SuiteExt::GlRpoGl3 => tune_b::<GlRpo, Gl3>(cell, kind),
        SuiteExt::KbRpoP2Kb5 => tune_b::<KbRpoP2, Kb5>(cell, kind),
        SuiteExt::GlRpoP2Gl3 => tune_b::<GlRpoP2, Gl3>(cell, kind),
        other => Err(format!("{other:?} is not profiled")),
    }
}

/// B's configuration as `lb q g<lookup>/<ood>/<batch>/<commit>/<query>`,
/// then FRI's `a1 f0` (log arity, log final length) or STIR's
/// `t<t_1>-…-<t_M> s<s> k<k_0>/<k> f<log final length>`, then the cap and
/// the batching (`i` independent, `p` powers).
fn b_params_string(c: &BConfigured) -> String {
    let b = &c.params;
    let iopp = match &c.iopp {
        BIopp::Fri(f) => format!("a{} f{}", f.log_arity, f.log_final_len),
        BIopp::Stir(s) => format!(
            "t{} s{} k{}/{} f{}",
            s.round_queries
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("-"),
            s.ood_samples,
            1usize << s.log_first_folding,
            1usize << s.log_folding,
            s.log_final_len
        ),
        BIopp::Whir(w) => format!(
            "whir t{} s{} k{}/{} f{}",
            w.round_queries
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("-"),
            w.ood_samples,
            1usize << w.log_first_folding,
            1usize << w.log_folding,
            w.log_final_len
        ),
    };
    format!(
        "lb{} q{} g{}/{}/{}/{}/{} {iopp} c{} {}",
        b.log_blowup,
        b.num_queries,
        b.pow.lookup,
        b.pow.ood,
        b.pow.batch,
        b.pow.commit,
        b.pow.query,
        b.cap_height,
        match b.batching {
            Batching::Independent => "i",
            Batching::Powers => "p",
        }
    )
}

/// What a child reports.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
struct ChildOut {
    /// Each proof's prove time, ms.
    prove_ms: Vec<f64>,
    /// Each proof's time per phase ([`Phase::ALL`]'s order), ms (B only).
    phases_ms: Vec<Vec<f64>>,
    /// Each proof's bytes.
    bytes: Vec<usize>,
    /// The first proof's verification, ms.
    verify_ms: f64,
    /// The child's peak resident set, KiB.
    max_rss_kib: u64,
}

fn ms(d: std::time::Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

/// A warm-up proof, then `reps` proofs timed with their phases; the first
/// verified.
fn run_b(
    reps: usize,
    prove: &dyn Fn() -> Result<Vec<u8>, String>,
    verify: &dyn Fn(&[u8]) -> Result<(), String>,
) -> Result<ChildOut, String> {
    let mut out = ChildOut::default();
    prove()?;
    for rep in 0..reps {
        profile::reset();
        profile::switch(Phase::Witness);
        let t = Instant::now();
        let proof = prove()?;
        let wall = t.elapsed();
        let phases = profile::take();
        out.prove_ms.push(ms(wall));
        out.phases_ms.push(phases.iter().map(|&d| ms(d)).collect());
        out.bytes.push(proof.len());
        if rep == 0 {
            let t = Instant::now();
            verify(&proof)?;
            out.verify_ms = ms(t.elapsed());
        }
    }
    out.max_rss_kib = measure::max_rss_kib();
    Ok(out)
}

fn measure_b<S, EF>(
    cell: &Cell,
    kind: BKind,
    reps: usize,
    bulk: BulkRng,
) -> Result<ChildOut, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let c = tune_b::<S, EF>(cell, kind)?;
    match c.iopp {
        BIopp::Fri(fri) => measure_b_with::<S, EF, Fri>(cell, c.params, fri, reps, bulk),
        BIopp::Stir(stir) => measure_b_with::<S, EF, Stir>(cell, c.params, stir, reps, bulk),
        BIopp::Whir(whir) => measure_b_with::<S, EF, Whir>(cell, c.params, whir, reps, bulk),
    }
}

fn measure_b_with<S, EF, I>(
    cell: &Cell,
    params: BParams,
    iopp: I::Params,
    reps: usize,
    bulk: BulkRng,
) -> Result<ChildOut, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    let v = generate::<S>(SEED);
    match cell.statement {
        Statement::Pol => {
            let p = BPol::<S, EF, I>::new(params, iopp)
                .map_err(|e| format!("configuration: {e}"))?
                .with_bulk_rng(bulk);
            let x = &v.pol;
            run_b(
                reps,
                &|| {
                    p.prove(&x.public, &x.witness)
                        .map(|(proof, _)| proof)
                        .map_err(|e| format!("prove: {e}"))
                },
                &|proof| {
                    p.verify(&x.public, &x.outputs, proof)
                        .map_err(|e| format!("verify: {e}"))
                },
            )
        }
        _ => {
            let p = BTransfer::<S, EF, I>::new(params, iopp)
                .map_err(|e| format!("configuration: {e}"))?
                .with_bulk_rng(bulk);
            let x = &v.transfer;
            run_b(
                reps,
                &|| {
                    p.prove(&x.public, &x.witness)
                        .map(|(proof, _)| proof)
                        .map_err(|e| format!("prove: {e}"))
                },
                &|proof| {
                    p.verify(&x.public, &x.outputs, proof)
                        .map_err(|e| format!("verify: {e}"))
                },
            )
        }
    }
}

fn measure_a(cell: &Cell, reps: usize, bulk: BulkRng) -> Result<ChildOut, String> {
    let spec = cell.a_spec();
    let row = pq_bench::evaluate(&spec, &rows::instance_of(spec.suite_ext, spec.statement));
    let params = row
        .params()
        .ok_or_else(|| format!("A: {}", row.status.reason()))?;
    let m = measure::measure_params(&spec, params, reps, bulk)?;
    Ok(ChildOut {
        prove_ms: m.proofs.iter().map(|p| p.prove_ms).collect(),
        phases_ms: Vec::new(),
        bytes: m.proofs.iter().map(|p| p.bytes).collect(),
        verify_ms: m.verify_ms.first().copied().unwrap_or_default(),
        max_rss_kib: m.max_rss_kib,
    })
}

fn child(prover: &str, key: &str, reps: usize, bulk: BulkRng) {
    let result = match Cell::from_key(key) {
        None => Err(format!("no cell {key}")),
        Some(cell) => match (prover, BKind::of(prover)) {
            ("A", _) => measure_a(&cell, reps, bulk),
            (_, Some(kind)) => match cell.suite_ext {
                SuiteExt::KbP2Kb5 => measure_b::<KbP2, Kb5>(&cell, kind, reps, bulk),
                SuiteExt::KbRpoKb5 => measure_b::<KbRpo, Kb5>(&cell, kind, reps, bulk),
                SuiteExt::GlP2Gl3 => measure_b::<GlP2, Gl3>(&cell, kind, reps, bulk),
                SuiteExt::GlRpoGl3 => measure_b::<GlRpo, Gl3>(&cell, kind, reps, bulk),
                SuiteExt::KbRpoP2Kb5 => measure_b::<KbRpoP2, Kb5>(&cell, kind, reps, bulk),
                SuiteExt::GlRpoP2Gl3 => measure_b::<GlRpoP2, Gl3>(&cell, kind, reps, bulk),
                other => Err(format!("{other:?} is not profiled")),
            },
            (other, None) => Err(format!("no prover {other}")),
        },
    };
    println!(
        "{}",
        serde_json::to_string(&result).expect("serialize the measurement")
    );
}

// ---------------------------------------------------------------------------
// The run.

/// A thread configuration: label, `RAYON_NUM_THREADS`, pinned CPUs.
struct Threads {
    label: &'static str,
    rayon: usize,
    cpus: Vec<usize>,
}

fn thread_configs() -> Vec<Threads> {
    let p_cores = performance_cores().unwrap_or_else(|| (0..16).collect());
    vec![
        Threads {
            label: "16t",
            rayon: p_cores.len(),
            cpus: p_cores.clone(),
        },
        Threads {
            label: "4t",
            rayon: WALLET_CPUS.len(),
            cpus: WALLET_CPUS.to_vec(),
        },
        Threads {
            label: "1t",
            rayon: 1,
            cpus: p_cores,
        },
    ]
}

fn spawn(
    prover: &str,
    cell: &Cell,
    threads: &Threads,
    bulk: BulkRng,
    reps: usize,
) -> Result<ChildOut, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let out = Command::new(exe)
        .args([
            "--child",
            prover,
            &cell.key(),
            "--reps",
            &reps.to_string(),
            "--rng",
            bulk.name(),
            "--pin",
            &cpus_string(&threads.cpus),
        ])
        .env("RAYON_NUM_THREADS", threads.rayon.to_string())
        .output()
        .map_err(|e| e.to_string())?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = stdout.lines().last().unwrap_or_default();
    match serde_json::from_str::<Result<ChildOut, String>>(line) {
        Ok(result) => result,
        Err(_) => Err(format!(
            "the child exited with {} ({})",
            out.status,
            String::from_utf8_lossy(&out.stderr)
                .lines()
                .last()
                .unwrap_or_default()
        )),
    }
}

/// The median of `v` (`table::median`), NaN if empty.
fn median(v: &[f64]) -> f64 {
    table::median(v.to_vec()).unwrap_or(f64::NAN)
}

fn header() -> String {
    let mut h = vec![
        "key",
        "statement",
        "suite",
        "ext",
        "regime",
        "log_blowup",
        "prover",
        "threads",
        "rng",
        "params",
        "queries",
        "composed_bits",
        "status",
        "reps",
        "prove_ms",
        "prove_ms_min",
        "prove_ms_max",
        "bytes",
        "verify_ms",
        "rss_mib",
    ]
    .into_iter()
    .map(str::to_string)
    .collect::<Vec<_>>();
    h.extend(Phase::ALL.iter().map(|p| format!("ph_{}", p.name())));
    h.push("ph_unaccounted".into());
    h.join(",")
}

fn row_key(cell: &Cell, prover: &str, threads: &str, bulk: BulkRng) -> String {
    format!("{}|{prover}|{threads}|{}", cell.key(), bulk.name())
}

struct Log {
    file: Option<std::fs::File>,
}

impl Log {
    fn line(&mut self, s: &str) {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_secs());
        let line = format!("{} {s}", utc(now));
        println!("{line}");
        if let Some(f) = &mut self.file {
            let _ = writeln!(f, "{line}");
            let _ = f.flush();
        }
    }
}

/// One prover's configuration of a cell, as the run reports it.
struct Conf {
    feasible: bool,
    params: String,
    queries: String,
    bits: String,
}

fn conf_of(cell: &Cell, prover: &str) -> Conf {
    if let Some(kind) = BKind::of(prover) {
        return match b_configured(cell, kind) {
            Ok(c) => Conf {
                feasible: true,
                params: b_params_string(&c),
                queries: c.params.num_queries.to_string(),
                bits: format!("{:.2}", c.composed_bits),
            },
            Err(e) => Conf {
                feasible: false,
                params: e,
                queries: String::new(),
                bits: String::new(),
            },
        };
    }
    let spec = cell.a_spec();
    let a = pq_bench::evaluate(&spec, &rows::instance_of(spec.suite_ext, spec.statement));
    match a.params() {
        Some(p) => Conf {
            feasible: true,
            params: format!(
                "lb{} q{} g{}/{}/{}/{}/{} a1 f0 c0",
                p.log_blowup,
                p.num_queries,
                p.lookup_pow_bits,
                p.ood_pow_bits,
                p.batch_pow_bits,
                p.commit_pow_bits,
                p.query_pow_bits
            ),
            queries: p.num_queries.to_string(),
            bits: String::new(),
        },
        None => Conf {
            feasible: false,
            params: format!("A {}", a.status.reason()),
            queries: String::new(),
            bits: String::new(),
        },
    }
}

/// A row's expected cost relative to the others, for the ETA: the prove
/// time grows about linearly with the blowup past a fixed part, and one
/// thread takes about 3× and 16 threads 0.6× the time of 4.
fn weight(cell: &Cell, threads: &str) -> f64 {
    let t = match threads {
        "16t" => 0.6,
        "1t" => 3.0,
        _ => 1.0,
    };
    t * (1.0 + (1u64 << cell.log_blowup) as f64)
}

#[allow(clippy::too_many_lines)]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut reps = 7;
    let mut run = Run::Fri;
    let mut csv: Option<PathBuf> = None;
    let mut only: Option<String> = None;
    let mut threads_only: Option<Vec<String>> = None;
    let mut provers: Option<Vec<String>> = None;
    let mut phase: Option<String> = None;
    let mut dry_run = false;
    let mut progress =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/pq-bench/progress.log");
    let mut child_of: Option<(String, String)> = None;
    let mut bulk = BulkRng::ChaCha12;
    let mut pin: Option<Vec<usize>> = None;
    let mut suites: Option<Vec<SuiteExt>> = None;
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        let mut val = || it.next().unwrap_or_else(|| panic!("{a}: a value"));
        match a.as_str() {
            "--reps" => reps = val().parse().expect("--reps"),
            "--iopp" => {
                run = match val().as_str() {
                    "fri" => Run::Fri,
                    "stir" => Run::Stir,
                    "whir" => Run::Whir,
                    other => panic!("--iopp {other}: fri, stir or whir"),
                }
            }
            "--csv" => csv = Some(PathBuf::from(val())),
            "--only" => only = Some(val()),
            "--threads" => threads_only = Some(val().split(',').map(str::to_string).collect()),
            "--provers" => provers = Some(val().split(',').map(str::to_string).collect()),
            "--phase" => phase = Some(val()),
            "--dry-run" => dry_run = true,
            "--progress" => progress = PathBuf::from(val()),
            "--child" => {
                let prover = val();
                let key = it.next().expect("--child <prover> <key>");
                child_of = Some((prover, key));
            }
            "--rng" => bulk = BulkRng::from_name(&val()).expect("--rng"),
            "--pin" => pin = Some(parse_cpus(&val()).expect("--pin")),
            "--suites" => match SuiteExt::select(&val()) {
                Ok(s) if s.iter().any(|s| SuiteExt::SEXTIC.contains(s)) => {
                    eprintln!("error: --suites: KB⁶ is not profiled (KB⁵ and GL³ are)");
                    std::process::exit(2);
                }
                Ok(s) => suites = Some(s),
                Err(e) => {
                    eprintln!("error: {e}");
                    std::process::exit(2);
                }
            },
            other => panic!("unknown argument {other}"),
        }
    }
    if let Some((prover, key)) = child_of {
        if let Some(cpus) = pin {
            pin_to(&cpus).expect("pin");
        }
        child(&prover, &key, reps, bulk);
        return;
    }
    // The default CSVs hold the runs' own suites: `--suites` names a CSV of
    // its own.
    let default_csv = |p: &PathBuf| {
        [Run::Fri, Run::Stir, Run::Whir]
            .iter()
            .any(|r| p.file_name().is_some_and(|f| f == r.csv()))
    };
    if suites.is_some() && csv.as_ref().is_none_or(default_csv) {
        eprintln!(
            "error: --suites needs --csv <path> of its own (the default CSVs hold the runs' own suites)"
        );
        std::process::exit(2);
    }
    let csv = csv.unwrap_or_else(|| {
        // WHIR's figures are exploratory (PR descriptions only).
        let dir = if run == Run::Whir {
            "../../target/pq-bench"
        } else {
            "../../docs/benchmarks"
        };
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(dir)
            .join(run.csv())
    });
    if let Some(d) = csv.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    let provers = provers.unwrap_or_else(|| run.provers());
    let phase = phase.unwrap_or_else(|| run.phase().to_string());

    let cells: Vec<Cell> = Cell::grid(run, suites.as_deref())
        .into_iter()
        .filter(|c| {
            only.as_ref()
                .is_none_or(|o| o.split(',').any(|o| c.key().contains(o)))
        })
        .collect();
    let configs: Vec<Threads> = thread_configs()
        .into_iter()
        .filter(|t| {
            threads_only
                .as_ref()
                .is_none_or(|l| l.iter().any(|x| x == t.label))
        })
        .collect();
    // Every prover's configuration, printed first.
    let mut confs: Vec<Vec<Conf>> = Vec::new();
    for cell in &cells {
        let row: Vec<Conf> = provers.iter().map(|p| conf_of(cell, p)).collect();
        let line = provers
            .iter()
            .zip(&row)
            .map(|(p, c)| {
                if c.bits.is_empty() {
                    format!("{p} {}", c.params)
                } else {
                    format!("{p} {} ({} bits)", c.params, c.bits)
                }
            })
            .collect::<Vec<_>>()
            .join("  ");
        println!("{:<45} {line}", cell.key());
        confs.push(row);
    }
    if dry_run {
        return;
    }

    let done: BTreeSet<String> = std::fs::read_to_string(&csv)
        .map(|s| {
            s.lines()
                .skip(1)
                .filter_map(|l| l.split(',').next().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    let new_file = !csv.exists();
    let mut out = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&csv)
        .expect("open the CSV");
    if new_file {
        writeln!(out, "{}", header()).expect("write");
    }
    if let Some(d) = progress.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    let mut log = Log {
        file: std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&progress)
            .ok(),
    };
    let total = cells.len() * configs.len() * provers.len() * BulkRng::ALL.len();
    // The rows still to measure, weighted for the ETA.
    let mut left_weight = 0.0;
    for (ci, cell) in cells.iter().enumerate() {
        for threads in &configs {
            for (pi, prover) in provers.iter().enumerate() {
                for bulk in BulkRng::ALL {
                    if confs[ci][pi].feasible
                        && !done.contains(&row_key(cell, prover, threads.label, bulk))
                    {
                        left_weight += weight(cell, threads.label);
                    }
                }
            }
        }
    }
    log.line(&format!(
        "[{phase}] start: {total} rows ({} done)",
        done.len()
    ));
    let start = Instant::now();
    let mut n = 0usize;
    let (mut measured_weight, mut measured_secs) = (0f64, 0f64);
    for (ci, cell) in cells.iter().enumerate() {
        for threads in &configs {
            for (pi, prover) in provers.iter().map(String::as_str).enumerate() {
                // The generators alternate from cell to cell.
                let gens = if ci % 2 == 0 {
                    BulkRng::ALL
                } else {
                    [BulkRng::ALL[1], BulkRng::ALL[0]]
                };
                for bulk in gens {
                    n += 1;
                    let key = row_key(cell, prover, threads.label, bulk);
                    if done.contains(&key) {
                        continue;
                    }
                    let conf = &confs[ci][pi];
                    let t = Instant::now();
                    let result = if conf.feasible {
                        spawn(prover, cell, threads, bulk, reps)
                    } else {
                        Err("infeasible".into())
                    };
                    let secs = t.elapsed().as_secs_f64();
                    let mut fields = vec![
                        key.clone(),
                        cell.statement.name().into(),
                        cell.suite_ext.suite().into(),
                        cell.suite_ext.ext_name().into(),
                        regime_name(cell.regime).into(),
                        cell.log_blowup.to_string(),
                        prover.into(),
                        threads.label.into(),
                        bulk.name().into(),
                        conf.params.replace(',', ";"),
                        conf.queries.clone(),
                        conf.bits.clone(),
                    ];
                    let summary = match &result {
                        Ok(m) => {
                            let p = median(&m.prove_ms);
                            let min = m.prove_ms.iter().copied().fold(f64::INFINITY, f64::min);
                            let max = m.prove_ms.iter().copied().fold(0.0, f64::max);
                            let bytes =
                                median(&m.bytes.iter().map(|&b| b as f64).collect::<Vec<_>>());
                            fields.extend([
                                "ok".into(),
                                m.prove_ms.len().to_string(),
                                format!("{p:.1}"),
                                format!("{min:.1}"),
                                format!("{max:.1}"),
                                format!("{bytes:.0}"),
                                format!("{:.2}", m.verify_ms),
                                format!("{:.0}", m.max_rss_kib as f64 / 1024.0),
                            ]);
                            if m.phases_ms.is_empty() {
                                fields.extend((0..=Phase::ALL.len()).map(|_| String::new()));
                            } else {
                                for i in 0..Phase::ALL.len() {
                                    let v: Vec<f64> = m.phases_ms.iter().map(|ph| ph[i]).collect();
                                    fields.push(format!("{:.2}", median(&v)));
                                }
                                let un: Vec<f64> = m
                                    .phases_ms
                                    .iter()
                                    .zip(&m.prove_ms)
                                    .map(|(ph, w)| w - ph.iter().sum::<f64>())
                                    .collect();
                                fields.push(format!("{:.2}", median(&un)));
                            }
                            format!("→ {bytes:.0} B, prove {p:.0} ms (min {min:.0}, max {max:.0})")
                        }
                        Err(e) => {
                            fields.push(format!("error: {}", e.replace(',', ";")));
                            fields.extend((0..7 + Phase::ALL.len() + 1).map(|_| String::new()));
                            format!("→ {e}")
                        }
                    };
                    if conf.feasible {
                        let w = weight(cell, threads.label);
                        measured_weight += w;
                        measured_secs += secs;
                        left_weight -= w;
                    }
                    writeln!(out, "{}", fields.join(",")).expect("write");
                    out.flush().expect("flush");
                    let eta = if measured_weight == 0.0 {
                        "?".into()
                    } else {
                        hmm(measured_secs / measured_weight * left_weight.max(0.0))
                    };
                    log.line(&format!(
                        "[{phase}] {n}/{total} ({:.0}%) {} {} {} {} b={} {prover} {} {} q={} \
                         {summary} | elapsed {} ETA {eta}",
                        100.0 * n as f64 / total as f64,
                        cell.statement.name(),
                        cell.suite_ext.suite(),
                        cell.suite_ext.ext_name(),
                        regime_name(cell.regime),
                        1u64 << cell.log_blowup,
                        threads.label,
                        bulk.name(),
                        conf.queries,
                        hmm(start.elapsed().as_secs_f64()),
                    ));
                }
            }
        }
    }
    log.line(&format!(
        "[{phase}] done: {total} rows, {}",
        hmm(start.elapsed().as_secs_f64())
    ));
}
