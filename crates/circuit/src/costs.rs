//! The preliminary cost table of the statement AIRs: for each statement
//! (ZKTransfer, PoL, PoQ in each role) and suite, the circuit's shape (hash
//! calls, permutations, hash and gate rows, height, columns by class) and,
//! for the committed test vector (`pq_statements::vectors`, seed
//! [`SEED`]), the proof size with a breakdown of where its bytes go and the
//! witness, prove and verify times, with the suite proof hash
//! ([`suite_config`]). The binary `statement_costs` writes the table
//! (`docs/benchmarks/`); [`markdown`] states what it measures and what it
//! does not claim. The Keccak test configuration never appears here (it is
//! not a permitted proof hash).
//!
//! **Preliminary:** non-ZK proofs, the spec §1.5 proof-hash separation not
//! applied, the statement ID / suite / configuration not yet in the
//! transcript, no security claim (the calculator, `pq-security`, sizes the
//! parameters).

use std::time::Instant;

use p3_air::BaseAir;
use p3_field::{BasedVectorSpace, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_air::config::{
    GlChallenge, GlSuiteConfig, KbChallenge, KbSuiteConfig, LOG_BLOWUP, NUM_QUERIES,
    ProofHashSuite, QUERY_POW_BITS,
};
use pq_air::costs::{BENCH_RUSTFLAGS, PLONKY3_REV, proof_hash_packing};
use pq_air::{AirSuite, PermutationAir};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_statements::vectors::{SEED, Vectors, generate};
use serde::Serialize;

use crate::statements::encoding::{
    pol_public_values, pol_witness, poq_public_values, poq_witness, transfer_public_values,
    transfer_witness,
};
use crate::statements::pol::{PreparedPol, pol_circuit_wires};
use crate::statements::poq::{PreparedPoq, poq_circuit_wires};
use crate::statements::transfer::{PreparedTransfer, transfer_circuit_wires};
use crate::{Circuit, CircuitConfig, Prepared, Proof, suite_config};

/// The statements of the table, in order.
pub const STATEMENTS: [&str; 3] = ["ZKTransfer", "PoL", "PoQ"];

/// The measured cases, in order: one per statement, PoQ once per role.
pub const CASES: [&str; 5] = ["ZKTransfer", "PoL", "PoQ Core", "PoQ Leader", "PoQ Pow"];

/// The suites, in order: the four suites, then the mixed ones (their
/// statements, and so their circuits' shapes, are their RPO parent's; their
/// proofs hash with Poseidon2).
pub const SUITES: [&str; 6] = [
    "gl-p2",
    "gl-rpo",
    "kb-p2",
    "kb-rpo",
    "gl-rpo-p2",
    "kb-rpo-p2",
];

/// The smallest trace height (`Circuit::height`).
const MIN_HEIGHT: usize = 256;

/// The shape of one statement's circuit in one suite.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StatementShape {
    /// `ZKTransfer`, `PoL` or `PoQ` (one circuit for every role).
    pub statement: &'static str,
    /// The suite name.
    pub suite: &'static str,
    /// Hash calls (sponges and Jive compressions).
    pub hash_calls: usize,
    /// Of which Jive compressions (Merkle levels, output nonces).
    pub jive_calls: usize,
    /// Permutations.
    pub permutations: usize,
    /// Trace rows per permutation.
    pub rows_per_permutation: usize,
    /// Rows used by the hash part (`permutations × rows_per_permutation`).
    pub hash_rows: usize,
    /// Rows used by gates (range checks included).
    pub gate_rows: usize,
    /// Gate rows of the lottery (P0 / Q0 on `t0`, `t1`, the threshold, the
    /// ticket integer and its comparison with the threshold), if any.
    pub lottery_rows: Option<usize>,
    /// Gate rows of the PoW branch (Q0 on the difficulty, the PoW ticket
    /// integer and its comparison), if any.
    pub pow_rows: Option<usize>,
    /// Gate rows of the digest-order comparisons (the IMT low leaf: P4–P5,
    /// Q4's unspent part), if any.
    pub digest_order_rows: Option<usize>,
    /// The trace height: the next power of two of `max(gate rows, hash
    /// rows, 256)`.
    pub height: usize,
    /// The height the circuit would have without its lottery gate rows: equal
    /// to `height` when the lottery does not set it.
    pub height_without_lottery: usize,
    /// Main columns (committed, opened).
    pub main_columns: usize,
    /// Preprocessed columns (committed in the verifier key, opened).
    pub preprocessed_columns: usize,
    /// Periodic columns (evaluated by the verifier: not committed, not
    /// opened).
    pub periodic_columns: usize,
    /// Auxiliary (LogUp) columns over the challenge extension (committed,
    /// opened).
    pub aux_ext_columns: usize,
    /// The challenge extension degree (GL³: 3, KB⁵: 5).
    pub ext_degree: usize,
    /// Public values.
    pub publics: usize,
    /// Witness values.
    pub witness: usize,
    /// The maximum constraint degree.
    pub max_degree: usize,
    /// Plonky3's LogUp multiplicity weight ([`Circuit::logup_count_weight`]).
    pub logup_weight: u64,
    /// The field's order `p`.
    pub field_order: u64,
}

/// Where the bytes of one proof go (`postcard` bytes of each part).
/// Column classes are indexed by [`MAIN`], [`PREP`], [`AUX`], [`QUOTIENT`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Breakdown {
    /// The commitments (main, auxiliary, quotient roots).
    pub commitments: usize,
    /// Out-of-domain openings (at `ζ`, and `g·ζ` where read), per class.
    pub ood: [usize; 4],
    /// The opened rows of the committed matrices at the query positions,
    /// all queries, per class.
    pub query_values: [usize; 4],
    /// The Merkle multiproofs authenticating those rows (one pruned proof
    /// per commitment, shared by every query), per class.
    pub query_merkle: [usize; 4],
    /// FRI: the folding-layer commitments.
    pub fri_commits: usize,
    /// FRI: the opened sibling values and the multiproofs of every folding
    /// layer, all queries.
    pub fri_queries: usize,
    /// FRI: the final polynomial.
    pub fri_final: usize,
    /// The proof-of-work witnesses.
    pub pow: usize,
    /// The rest: the LogUp terminal, the degree, container lengths.
    pub other: usize,
    /// The query proof-of-work witness: the smallest passing candidate, so
    /// the number of candidates the prover tried (one scalar suite
    /// permutation each; `2^16` on average at 16 bits). It depends on the
    /// transcript, so it varies between proofs of one shape and explains
    /// most of their prove-time spread.
    pub query_pow_witness: u64,
    /// The whole proof.
    pub total: usize,
}

/// Index of the main trace in [`Breakdown`]'s per-class arrays.
pub const MAIN: usize = 0;
/// Index of the preprocessed trace.
pub const PREP: usize = 1;
/// Index of the auxiliary (LogUp) trace.
pub const AUX: usize = 2;
/// Index of the quotient chunks.
pub const QUOTIENT: usize = 3;

impl Breakdown {
    /// The bytes of one column class: OOD values, opened rows, Merkle
    /// proofs.
    pub fn class(&self, class: usize) -> usize {
        self.ood[class] + self.query_values[class] + self.query_merkle[class]
    }

    /// FRI's bytes: commitments, queries, final polynomial.
    pub fn fri(&self) -> usize {
        self.fri_commits + self.fri_queries + self.fri_final
    }
}

/// A proof whose parts can be measured: the suite configurations' proofs
/// (implemented for the six concrete configuration types: the parts are
/// fields of their concrete PCS proof).
pub trait ProofParts: Serialize {
    /// The breakdown of this proof of a circuit of shape `shape`. Panics if
    /// an opened batch does not have the width the shape implies.
    fn breakdown(&self, shape: &StatementShape) -> Breakdown;
}

fn bytes<T: Serialize + ?Sized>(x: &T) -> usize {
    postcard::to_allocvec(x).expect("serialization").len()
}

macro_rules! proof_parts {
    ($config:ty, $f:ty, $ef:ty) => {
        impl ProofParts for Proof<$config> {
            fn breakdown(&self, shape: &StatementShape) -> Breakdown {
                let ext = <$ef as BasedVectorSpace<$f>>::DIMENSION;
                assert_eq!(ext, shape.ext_degree, "extension degree");
                let total = bytes(self);
                let inst = &self.opened_values.instances[0];
                let base = &inst.base_opened_values;
                let mut b = Breakdown {
                    commitments: bytes(&self.commitments),
                    total,
                    ..Breakdown::default()
                };
                b.ood[MAIN] = bytes(&base.trace_local) + bytes(&base.trace_next);
                // Serialized by its parent as the two vectors.
                b.ood[PREP] = base
                    .preprocessed
                    .as_ref()
                    .map_or(0, |p| bytes(&p.local) + bytes(&p.next));
                b.ood[AUX] = bytes(&inst.permutation_local) + bytes(&inst.permutation_next);
                b.ood[QUOTIENT] = bytes(&base.quotient_chunks) + bytes(&base.random);
                let fri = &self.opening_proof;
                // The opening rounds, in Plonky3's batch-STARK order (non-ZK):
                // main, quotient, preprocessed (if any), auxiliary (if any).
                let mut classes = vec![MAIN, QUOTIENT];
                if shape.preprocessed_columns > 0 {
                    classes.push(PREP);
                }
                if shape.aux_ext_columns > 0 {
                    classes.push(AUX);
                }
                assert_eq!(fri.input_openings.len(), classes.len(), "opening rounds");
                for (opening, &class) in fri.input_openings.iter().zip(&classes) {
                    let width: usize = opening.opened_values[0].iter().map(Vec::len).sum();
                    let expected = match class {
                        MAIN => Some(shape.main_columns),
                        PREP => Some(shape.preprocessed_columns),
                        AUX => Some(shape.aux_ext_columns * ext),
                        _ => None,
                    };
                    if let Some(expected) = expected {
                        assert_eq!(width, expected, "opened width of class {class}");
                    }
                    assert_eq!(opening.opened_values.len(), NUM_QUERIES, "queries");
                    b.query_values[class] += bytes(&opening.opened_values);
                    b.query_merkle[class] += bytes(&opening.opening_proof);
                }
                b.fri_commits = bytes(&fri.commit_phase_commits);
                b.fri_queries = bytes(&fri.commit_phase_openings);
                b.fri_final = bytes(&fri.final_poly);
                b.query_pow_witness = fri.query_pow_witness.as_canonical_u64();
                b.pow = bytes(&fri.batch_pow_witness)
                    + bytes(&fri.commit_pow_witnesses)
                    + bytes(&fri.query_pow_witness)
                    + bytes(&self.lookup_pow_witness)
                    + bytes(&self.ood_pow_witness);
                let counted = b.commitments
                    + b.ood.iter().sum::<usize>()
                    + b.query_values.iter().sum::<usize>()
                    + b.query_merkle.iter().sum::<usize>()
                    + b.fri()
                    + b.pow;
                b.other = total.checked_sub(counted).expect("parts within the proof");
                b
            }
        }
    };
}

proof_parts!(GlSuiteConfig<GlP2>, Goldilocks, GlChallenge);
proof_parts!(GlSuiteConfig<GlRpo>, Goldilocks, GlChallenge);
proof_parts!(KbSuiteConfig<KbP2>, KoalaBear, KbChallenge);
proof_parts!(KbSuiteConfig<KbRpo>, KoalaBear, KbChallenge);
proof_parts!(GlSuiteConfig<GlRpoP2>, Goldilocks, GlChallenge);
proof_parts!(KbSuiteConfig<KbRpoP2>, KoalaBear, KbChallenge);

/// The thread pool a measurement runs in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Threads {
    /// One thread.
    One,
    /// Rayon's default pool (feature `parallel` only).
    Default,
}

/// The thread pools this build can measure in: one thread, and the default
/// pool with the `parallel` feature.
pub fn available_threads() -> Vec<Threads> {
    if cfg!(feature = "parallel") {
        vec![Threads::One, Threads::Default]
    } else {
        vec![Threads::One]
    }
}

/// One measured case (a statement, PoQ in one role) in one suite and pool.
#[derive(Clone, PartialEq, Debug)]
pub struct Measurement {
    /// The case ([`CASES`]).
    pub case: &'static str,
    /// The statement of the case ([`STATEMENTS`]).
    pub statement: &'static str,
    /// The suite name.
    pub suite: &'static str,
    /// The threads of the pool.
    pub threads: usize,
    /// The serialized proof size, `postcard::to_allocvec(&proof).len()`.
    pub proof_bytes: usize,
    /// Where the bytes go.
    pub breakdown: Breakdown,
    /// The median time of the trace generation and its constraint check
    /// (`Circuit::trace`, `Circuit::check`).
    pub witness_ms: f64,
    /// The median time of Plonky3's prover on that trace, with the prepared
    /// prover data (`Circuit::prove_trace`).
    pub prove_ms: f64,
    /// The median time of the statement's verifier with the prepared key
    /// (public-value encoding and Plonky3's verifier).
    pub verify_ms: f64,
}

/// The shapes of the three statements in `S`.
fn shapes_of<S: AirSuite>() -> Vec<StatementShape> {
    let t = transfer_circuit_wires::<S>();
    let p = pol_circuit_wires::<S>();
    let q = poq_circuit_wires::<S>();
    let pol_order = p.wires.unspent.p4_rows.len() + p.wires.unspent.p5_rows.len();
    vec![
        shape_of("ZKTransfer", &t.circuit, None, None, None),
        shape_of(
            "PoL",
            &p.circuit,
            Some(p.wires.lottery_rows.len()),
            None,
            Some(pol_order),
        ),
        shape_of(
            "PoQ",
            &q.circuit,
            Some(q.wires.lottery_rows.len()),
            Some(q.wires.pow_rows.len()),
            Some(q.wires.unspent.rows.len()),
        ),
    ]
}

fn shape_of<S: AirSuite>(
    statement: &'static str,
    c: &Circuit<S>,
    lottery_rows: Option<usize>,
    pow_rows: Option<usize>,
    digest_order_rows: Option<usize>,
) -> StatementShape {
    let schedule = c.hash_schedule();
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let height_of = |gates: usize| {
        gates
            .max(shape.used_hash_rows)
            .max(MIN_HEIGHT)
            .next_power_of_two()
    };
    assert_eq!(
        height_of(shape.used_gate_rows),
        shape.rows,
        "{statement}: height"
    );
    StatementShape {
        statement,
        suite: S::NAME,
        hash_calls: schedule.len(),
        jive_calls: schedule
            .iter()
            .filter(|s| matches!(s, pq_air::HashCallShape::Jive))
            .count(),
        permutations: schedule.iter().map(|s| s.permutations::<S>()).sum(),
        rows_per_permutation: rpp,
        hash_rows: shape.used_hash_rows,
        gate_rows: shape.used_gate_rows,
        lottery_rows,
        pow_rows,
        digest_order_rows,
        height: shape.rows,
        height_without_lottery: height_of(shape.used_gate_rows - lottery_rows.unwrap_or(0)),
        main_columns: shape.main,
        preprocessed_columns: shape.prep,
        periodic_columns: BaseAir::<S::F>::periodic_columns(c.air()).len(),
        aux_ext_columns: shape.aux_ext_cols,
        ext_degree: if S::WIDTH == 12 { 3 } else { 5 },
        publics: c.num_public(),
        witness: c.num_witness(),
        max_degree: c.max_constraint_degree(),
        logup_weight: c.logup_count_weight(),
        field_order: S::F::ORDER_U64,
    }
}

/// The shapes of every statement in every suite (suite-major, then
/// [`STATEMENTS`] order).
pub fn shapes() -> Vec<StatementShape> {
    [
        shapes_of::<GlP2>(),
        shapes_of::<GlRpo>(),
        shapes_of::<KbP2>(),
        shapes_of::<KbRpo>(),
        shapes_of::<GlRpoP2>(),
        shapes_of::<KbRpoP2>(),
    ]
    .concat()
}

/// Times `reps ≥ 1` runs of one case: the trace and its check, Plonky3's
/// prover, the verifier (which must accept: panics otherwise).
#[allow(clippy::too_many_arguments)]
fn time_case<S: AirSuite, SC: CircuitConfig<S>>(
    case: &'static str,
    shape: &StatementShape,
    prepared: &Prepared<S, SC>,
    publics: &[S::F],
    witness: &[S::F],
    verify: &dyn Fn(&Proof<SC>) -> Result<(), String>,
    reps: usize,
    threads: usize,
) -> Measurement
where
    Proof<SC>: ProofParts,
{
    let (mut witness_ms, mut prove_ms, mut verify_ms, mut last) =
        (Vec::new(), Vec::new(), Vec::new(), None);
    let c = prepared.circuit();
    for _ in 0..reps {
        let t = Instant::now();
        let trace = c.trace(publics, witness).expect("a witness of the circuit");
        c.check(&trace, publics).expect("a satisfied trace");
        witness_ms.push(ms(t));
        let t = Instant::now();
        let proof = c
            .prove_trace(prepared.config(), prepared.data(), publics, &trace)
            .expect("prover");
        prove_ms.push(ms(t));
        let t = Instant::now();
        verify(&proof).unwrap_or_else(|e| panic!("{case} {}: verifier: {e}", shape.suite));
        verify_ms.push(ms(t));
        last = Some(proof);
    }
    let proof = last.expect("at least one run");
    let breakdown = proof.breakdown(shape);
    Measurement {
        case,
        statement: shape.statement,
        suite: shape.suite,
        threads,
        proof_bytes: breakdown.total,
        breakdown,
        witness_ms: median(witness_ms),
        prove_ms: median(prove_ms),
        verify_ms: median(verify_ms),
    }
}

/// Measures the five cases of suite `S` in one pool, with the statements'
/// prepared circuits ([`PreparedTransfer`], [`PreparedPol`],
/// [`PreparedPoq`]: built once per pool, outside the timings).
fn measure_suite<S>(v: &Vectors<S::F>, shapes: &[StatementShape], reps: usize) -> Vec<Measurement>
where
    S: ProofHashSuite,
    S::Config: CircuitConfig<S>,
    Proof<S::Config>: ProofParts,
{
    let threads = current_threads();
    let shape = |s: &str| {
        shapes
            .iter()
            .find(|x| x.statement == s && x.suite == S::NAME)
            .expect("a shape per statement")
    };
    let mut rows = Vec::new();

    let transfer = PreparedTransfer::<S, _>::new(suite_config::<S>()).expect("setup");
    let case = &v.transfer;
    let (_, outputs) = transfer
        .prove(&case.public, &case.witness)
        .expect("the prepared ZKTransfer prover");
    assert_eq!(outputs, case.outputs, "{}: ZKTransfer outputs", S::NAME);
    let publics = transfer_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    rows.push(time_case(
        "ZKTransfer",
        shape("ZKTransfer"),
        transfer.prepared(),
        &publics,
        &transfer_witness::<S>(&case.witness),
        &|proof| {
            transfer
                .verify(&case.public, &case.outputs, proof)
                .map_err(|e| format!("{e:?}"))
        },
        reps,
        threads,
    ));

    let pol = PreparedPol::<S, _>::new(suite_config::<S>()).expect("setup");
    let case = &v.pol;
    let (_, outputs) = pol
        .prove(&case.public, &case.witness)
        .expect("the prepared PoL prover");
    assert_eq!(outputs, case.outputs, "{}: PoL outputs", S::NAME);
    let publics = pol_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    rows.push(time_case(
        "PoL",
        shape("PoL"),
        pol.prepared(),
        &publics,
        &pol_witness::<S>(&case.witness),
        &|proof| {
            pol.verify(&case.public, &case.outputs, proof)
                .map_err(|e| format!("{e:?}"))
        },
        reps,
        threads,
    ));

    let poq = PreparedPoq::<S, _>::new(suite_config::<S>()).expect("setup");
    for (case, name) in v.poq.iter().zip(&CASES[2..]) {
        let (_, key_nullifier) = poq
            .prove(&case.public, &case.witness)
            .expect("the prepared PoQ prover");
        assert_eq!(key_nullifier, case.outputs, "{}: {name} output", S::NAME);
        let publics = poq_public_values::<S>(&case.public, &case.outputs).expect("encodable");
        rows.push(time_case(
            name,
            shape("PoQ"),
            poq.prepared(),
            &publics,
            &poq_witness::<S>(&case.witness),
            &|proof| {
                poq.verify(&case.public, &case.outputs, proof)
                    .map_err(|e| format!("{e:?}"))
            },
            reps,
            threads,
        ));
    }
    rows
}

/// Proves and verifies the committed vector of every case in every suite,
/// in each pool of `threads`, `reps ≥ 1` times; returns the measurements
/// suite-major, then pool, then [`CASES`] order. Panics if a proof fails to
/// verify, or for [`Threads::Default`] without the `parallel` feature.
pub fn measure_all(
    shapes: &[StatementShape],
    reps: usize,
    threads: &[Threads],
) -> Vec<Measurement> {
    assert!(reps > 0, "at least one run");
    let mut rows = Vec::new();
    for suite in 0..6 {
        for &pool in threads {
            rows.extend(in_pool(pool, || match suite {
                0 => measure_suite::<GlP2>(&generate::<GlP2>(SEED), shapes, reps),
                1 => measure_suite::<GlRpo>(&generate::<GlRpo>(SEED), shapes, reps),
                2 => measure_suite::<KbP2>(&generate::<KbP2>(SEED), shapes, reps),
                3 => measure_suite::<KbRpo>(&generate::<KbRpo>(SEED), shapes, reps),
                4 => measure_suite::<GlRpoP2>(&generate::<GlRpoP2>(SEED), shapes, reps),
                _ => measure_suite::<KbRpoP2>(&generate::<KbRpoP2>(SEED), shapes, reps),
            }));
        }
    }
    rows
}

/// The current pool's thread count.
fn current_threads() -> usize {
    #[cfg(feature = "parallel")]
    {
        rayon::current_num_threads()
    }
    #[cfg(not(feature = "parallel"))]
    {
        1
    }
}

/// Runs `f` in the pool `pool`.
fn in_pool<R: Send>(pool: Threads, f: impl FnOnce() -> R + Send) -> R {
    #[cfg(feature = "parallel")]
    {
        match pool {
            Threads::One => rayon::ThreadPoolBuilder::new()
                .num_threads(1)
                .build()
                .expect("a one-thread pool")
                .install(f),
            Threads::Default => f(),
        }
    }
    #[cfg(not(feature = "parallel"))]
    {
        assert_eq!(
            pool,
            Threads::One,
            "the default pool needs the `parallel` feature"
        );
        f()
    }
}

/// The median of `xs` (non-empty).
fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(f64::total_cmp);
    xs[xs.len() / 2]
}

/// Milliseconds since `t`.
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn shape_for<'a>(shapes: &'a [StatementShape], m: &Measurement) -> &'a StatementShape {
    shapes
        .iter()
        .find(|s| s.statement == m.statement && s.suite == m.suite)
        .expect("a shape per measurement")
}

fn opt(x: Option<usize>) -> String {
    x.map_or(String::new(), |x| x.to_string())
}

fn dash(x: Option<usize>) -> String {
    x.map_or("—".to_string(), |x| x.to_string())
}

/// The CSV: one line per measurement with its statement's shape and the
/// breakdown, after a header line.
pub fn csv(shapes: &[StatementShape], rows: &[Measurement]) -> String {
    let mut out = String::from(
        "case,statement,suite,hash_calls,jive_calls,permutations,rows_per_permutation,hash_rows,\
         gate_rows,lottery_rows,pow_rows,digest_order_rows,height,height_without_lottery,\
         main_columns,preprocessed_columns,periodic_columns,aux_ext_columns,ext_degree,publics,\
         witness,max_degree,logup_weight,threads,proof_bytes,bytes_commitments,bytes_main,bytes_preprocessed,\
         bytes_aux,bytes_quotient,bytes_fri,bytes_pow,bytes_other,query_pow_witness,witness_ms,prove_ms,verify_ms\n",
    );
    for m in rows {
        let s = shape_for(shapes, m);
        let b = &m.breakdown;
        out += &format!(
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{:.1},{:.1},{:.2}\n",
            m.case,
            s.statement,
            s.suite,
            s.hash_calls,
            s.jive_calls,
            s.permutations,
            s.rows_per_permutation,
            s.hash_rows,
            s.gate_rows,
            opt(s.lottery_rows),
            opt(s.pow_rows),
            opt(s.digest_order_rows),
            s.height,
            s.height_without_lottery,
            s.main_columns,
            s.preprocessed_columns,
            s.periodic_columns,
            s.aux_ext_columns,
            s.ext_degree,
            s.publics,
            s.witness,
            s.max_degree,
            s.logup_weight,
            m.threads,
            m.proof_bytes,
            b.commitments,
            b.class(MAIN),
            b.class(PREP),
            b.class(AUX),
            b.class(QUOTIENT),
            b.fri(),
            b.pow,
            b.other,
            b.query_pow_witness,
            m.witness_ms,
            m.prove_ms,
            m.verify_ms,
        );
    }
    out
}

fn pct(part: usize, whole: usize) -> String {
    format!("{:.0} %", 100.0 * part as f64 / whole as f64)
}

fn kb(bytes: usize) -> String {
    format!("{:.1}", bytes as f64 / 1000.0)
}

/// The Markdown table: shapes, sizes and times, where the bytes go, the
/// lottery's cost, with the configuration, the method and the caveats;
/// `machine` describes where it ran.
pub fn markdown(shapes: &[StatementShape], rows: &[Measurement], machine: &str) -> String {
    let packing = proof_hash_packing();
    let mut out = format!(
        "# Statement AIR costs per suite (preliminary)\n\
         \n\
         > **Preliminary — non-ZK — no security claim.** The proofs are not \
         zero-knowledge (FRI without hiding, no trace randomization). The FRI \
         parameters below are the untuned baseline, not a sized \
         configuration: no security level is claimed; the calculator (`pq-security`) \
         sizes the parameters. The proof hash is the suite's proof permutation, \
         but the spec §1.5 separation wiring is **not applied** yet, and the \
         statement ID, suite and configuration are not yet absorbed into the \
         transcript. Numbers will move when ZK and §1.5 land.\n\
         \n\
         > **Prove ms measures the proof hash more than the AIR.** The proof \
         hash (Merkle trees, transcript, grinding) runs the suite's proof permutation \
         {packing} in this table's build (on scalars, as profiled on the hash AIR: ≈76–98 % of the prove time; RPO's \
         inverse S-box makes the RPO suites' proof hash much slower). The \
         prove times compare proof-hash implementations more than AIRs; proof \
         bytes do not depend on the permutation's speed.\n\
         \n\
         Generated by `{BENCH_RUSTFLAGS} cargo run --release -p pq-circuit --features \
         costs,parallel --bin statement_costs` (the target's SIMD packings; without the flag \
         the proof hash runs on scalars); the CSV next to this file holds the same rows \
         and the byte breakdown of every proof.\n\
         \n\
         ## Configuration\n\
         \n\
         - Plonky3 `p3-batch-stark` at rev `{PLONKY3_REV}`, one AIR instance \
         per proof (one LogUp bus, terminal zero), `TwoAdicFriPcs` (non-ZK), \
         configuration `pq_circuit::suite_config` (`pq_air::config`: the \
         suite's proof permutation in the Merkle trees and the duplex challenger).\n\
         - FRI: log blowup {LOG_BLOWUP} (`ρ = 1/8`), {NUM_QUERIES} queries, \
         query proof-of-work {QUERY_POW_BITS} bits, no commit / batch / lookup \
         / OOD proof-of-work, folding arity 2, final polynomial of length 1, \
         Merkle cap height 0 (one pruned multiproof per tree, shared by the \
         queries).\n\
         - Challenge field: Goldilocks cubic (GL³), KoalaBear quintic (KB⁵).\n\
         - Instances: the committed test vectors (`vectors/`, seed {SEED}: \
         ZKTransfer with 4 active inputs and 8 outputs, PoL, PoQ in each role), \
         regenerated in memory by `pq_statements::vectors::generate`.\n\
         \n\
         ## Measurement\n\
         \n\
         - Every circuit is prepared once per suite and pool \
         (`PreparedTransfer`, `PreparedPol`, `PreparedPoq`: the circuit build \
         and the preprocessed commitment, outside the timings); its prepared \
         prover first proves the vector and its outputs are checked against \
         the vector's.\n\
         - Witness ms: `Circuit::trace` and `Circuit::check` (the trace \
         generation and its full constraint and bus check), median. Prove ms: \
         Plonky3's prover on that trace with the prepared data \
         (`Circuit::prove_trace`), median. Verify ms: the statement's \
         verifier with the prepared key (`Prepared*::verify`: public-value \
         encoding, proof-shape check, Plonky3's verifier), median; every \
         proof is verified.\n\
         - Proof bytes: `postcard::to_allocvec(&proof).len()` (field elements \
         at a fixed width, 8 bytes Goldilocks, 4 bytes KoalaBear; lengths \
         varints). Deterministic for one instance, but it depends on the \
         transcript: the pruned Merkle multiproofs (one per tree, shared by \
         the queries) are smaller when query positions share paths, so \
         proofs of one shape differ by a few kB (the PoQ roles prove one \
         circuit).\n\
         - Query PoW candidates: the query proof-of-work witness, the \
         smallest passing candidate, i.e. the candidates the prover ground \
         through (one scalar suite permutation each, `2^16` on average). It \
         depends on the transcript, so proofs of one shape grind different \
         amounts: with the slow scalar RPO permutation this explains most of \
         the prove-time spread between cases of one suite.\n\
         - Release build. Threads 1: a one-thread rayon pool; more: rayon's \
         default pool.\n\
         - Machine: {machine}.\n\
         \n\
         ## Shape per statement and suite\n\
         \n\
         One circuit per statement and suite (PoQ: one for the three roles). \
         Gate rows run in parallel columns to the hash rows: the height is \
         the next power of two of the larger, at least 256. Column classes: \
         main and auxiliary (LogUp, over the challenge extension) are \
         committed by the prover and opened at every query; preprocessed are \
         committed in the verifier key and opened at every query; periodic \
         (round constants and selectors, port selectors) are evaluated by the \
         verifier and neither committed nor opened.\n\
         \n\
         | statement | suite | hash calls (Jive) | permutations | rows / perm | hash rows | gate rows | lottery rows | PoW rows | digest-order rows | height | main | preprocessed | periodic | aux (ext) | publics | witness | degree |\n\
         |---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n"
    );
    for s in shapes {
        out += &format!(
            "| {} | {} | {} ({}) | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            s.statement,
            s.suite,
            s.hash_calls,
            s.jive_calls,
            s.permutations,
            s.rows_per_permutation,
            s.hash_rows,
            s.gate_rows,
            dash(s.lottery_rows),
            dash(s.pow_rows),
            dash(s.digest_order_rows),
            s.height,
            s.main_columns,
            s.preprocessed_columns,
            s.periodic_columns,
            s.aux_ext_columns,
            s.publics,
            s.witness,
            s.max_degree,
        );
    }

    out += "\n## Proof size and times\n\n\
            | case | suite | height | threads | proof bytes | query PoW candidates | witness ms | prove ms | verify ms |\n\
            |---|---|---:|---:|---:|---:|---:|---:|---:|\n";
    for m in rows {
        let s = shape_for(shapes, m);
        out += &format!(
            "| {} | {} | {} | {} | {} | {} | {:.1} | {:.1} | {:.2} |\n",
            m.case,
            m.suite,
            s.height,
            m.threads,
            m.proof_bytes,
            m.breakdown.query_pow_witness,
            m.witness_ms,
            m.prove_ms,
            m.verify_ms
        );
    }

    let one_layout: Vec<String> = SUITES
        .iter()
        .map(|suite| {
            let of: Vec<&StatementShape> = shapes.iter().filter(|s| s.suite == *suite).collect();
            let key = |s: &StatementShape| {
                (
                    s.height,
                    s.main_columns,
                    s.preprocessed_columns,
                    s.aux_ext_columns,
                )
            };
            let same = of.iter().all(|s| key(s) == key(of[0]));
            let sizes: Vec<usize> = rows
                .iter()
                .filter(|m| m.suite == *suite && m.threads == 1)
                .map(|m| m.proof_bytes)
                .collect();
            let (lo, hi) = (
                sizes.iter().min().copied().unwrap_or(0),
                sizes.iter().max().copied().unwrap_or(0),
            );
            format!(
                "{suite}: {} layout, {}–{} kB",
                if same { "one" } else { "different" },
                kb(lo),
                kb(hi)
            )
        })
        .collect();
    out += &format!(
        "\nWithin a suite the three statements share the height and the main, \
         preprocessed and auxiliary column counts (the layout's columns are \
         per suite: hash part, gate, byte check, ports), so their proof sizes \
         differ only through the query positions — {}.\n",
        one_layout.join("; ")
    );

    out += "\n## Where the bytes go\n\n\
            Per proof (one thread's proof; the bytes do not depend on the pool), \
            each column class's bytes are its out-of-domain openings, its opened \
            rows at the queries and the Merkle multiproof of its commitment. \
            FRI: the folding-layer commitments, their query openings and \
            multiproofs, the final polynomial. Other: commitments of the \
            traces, proof-of-work witnesses, the LogUp terminal and container \
            lengths. Per query: the class's opened rows and multiproof divided \
            by the number of queries (the multiproofs are shared, so this is an \
            average).\n\n\
            | case | suite | proof bytes | main | preprocessed | aux | quotient | FRI | other |\n\
            |---|---|---:|---:|---:|---:|---:|---:|---:|\n";
    let one: Vec<&Measurement> = rows.iter().filter(|m| m.threads == 1).collect();
    for m in &one {
        let b = &m.breakdown;
        let other = b.commitments + b.pow + b.other;
        out += &format!(
            "| {} | {} | {} | {} ({}) | {} ({}) | {} ({}) | {} ({}) | {} ({}) | {} ({}) |\n",
            m.case,
            m.suite,
            b.total,
            b.class(MAIN),
            pct(b.class(MAIN), b.total),
            b.class(PREP),
            pct(b.class(PREP), b.total),
            b.class(AUX),
            pct(b.class(AUX), b.total),
            b.class(QUOTIENT),
            pct(b.class(QUOTIENT), b.total),
            b.fri(),
            pct(b.fri(), b.total),
            other,
            pct(other, b.total),
        );
    }
    out += "\nPoL per query (bytes; opened row values + Merkle multiproof share, \
            averaged over the queries):\n\n\
            | suite | main | preprocessed | aux | quotient | FRI layers |\n\
            |---|---:|---:|---:|---:|---:|\n";
    for m in one.iter().filter(|m| m.case == "PoL") {
        let b = &m.breakdown;
        let q = |c: usize| {
            format!(
                "{} + {}",
                b.query_values[c] / NUM_QUERIES,
                b.query_merkle[c] / NUM_QUERIES
            )
        };
        out += &format!(
            "| {} | {} | {} | {} | {} | {} |\n",
            m.suite,
            q(MAIN),
            q(PREP),
            q(AUX),
            q(QUOTIENT),
            b.fri_queries / NUM_QUERIES,
        );
    }

    out += "\n## The lottery's cost (`VRF_order = p^k`)\n\n\
            The lottery gadget (P0 / Q0 on `t0` and `t1`, the threshold \
            `v·(t0 + t1·v) = q·V + r` with `r < V`, the ticket integer on \
            canonical digits and its comparison with `r`; spec §2.6 O3) is \
            sized by `k` (`V = p^k`, `k` = 3 GL / 5 KB). Its gate rows run in \
            parallel to the hash rows, so it costs proof bytes only if it sets \
            the height; \"height without the lottery\" is the height the \
            circuit would have with no lottery gate row, and \"headroom\" the \
            gate rows that could be added before the height doubles.\n\n\
            | statement | suite | lottery rows | gate rows | hash rows | height | height without the lottery | headroom |\n\
            |---|---|---:|---:|---:|---:|---:|---:|\n";
    for s in shapes.iter().filter(|s| s.lottery_rows.is_some()) {
        out += &format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} |\n",
            s.statement,
            s.suite,
            dash(s.lottery_rows),
            s.gate_rows,
            s.hash_rows,
            s.height,
            s.height_without_lottery,
            s.height - s.gate_rows,
        );
    }
    let lottery_sets: Vec<String> = shapes
        .iter()
        .filter(|s| s.lottery_rows.is_some() && s.height_without_lottery != s.height)
        .map(|s| format!("{} {}", s.statement, s.suite))
        .collect();
    let gates_set: Vec<String> = shapes
        .iter()
        .filter(|s| s.gate_rows > s.hash_rows)
        .map(|s| format!("{} {}", s.statement, s.suite))
        .collect();
    out += &format!(
        "\nIn this table the lottery sets the height of {}; the gate part \
         (lottery included) exceeds the hash part in {}. At a fixed height \
         the column set is fixed, so the lottery's rows cost no proof byte: \
         `VRF_order = p^k` costs gate rows (filled in rows that would \
         otherwise be padding; their only other cost is the witness \
         generation).\n",
        if lottery_sets.is_empty() {
            "no circuit".to_string()
        } else {
            lottery_sets.join(", ")
        },
        if gates_set.is_empty() {
            "no circuit: the hash part sets every height".to_string()
        } else {
            gates_set.join(", ")
        },
    );

    out += "\n## LogUp multiplicity budget\n\n\
            Plonky3's LogUp needs `Σ count weight × height < p` (asserted by \
            `CircuitBuilder::build`); tight on KoalaBear (`p ≈ 2^31`). The \
            margin is `log2(p / (weight × height))` bits: what the height or \
            the weight may still grow by.\n\n\
            | statement | suite | count weight | height | weight × height | margin (bits) |\n\
            |---|---|---:|---:|---:|---:|\n";
    for s in shapes {
        let product = u128::from(s.logup_weight) * s.height as u128;
        out += &format!(
            "| {} | {} | {} | {} | {} | {:.1} |\n",
            s.statement,
            s.suite,
            s.logup_weight,
            s.height,
            product,
            (s.field_order as f64 / product as f64).log2(),
        );
    }

    let pol_gl_rpo = one
        .iter()
        .find(|m| m.case == "PoL" && m.suite == "gl-rpo")
        .map_or("—".to_string(), |m| format!("{} kB", kb(m.proof_bytes)));
    let pol = shapes
        .iter()
        .find(|s| s.statement == "PoL" && s.suite == "gl-rpo");
    out += &format!(
        "\n## Reference: the pre-private-UTXO PoL baseline (not like-for-like)\n\n\
         | proof | system | field, hash | statement | proof size |\n\
         |---|---|---|---|---:|\n\
         | baseline PoL, non-ZK | Winterfell STARK | Goldilocks, RPO AIR | older PoL (below) | ≈ 45 KB (as given) |\n\
         | baseline PoL, ZK (estimated) | Winterfell STARK | Goldilocks, RPO AIR | older PoL | ≈ 47 KB (as given) |\n\
         | this table's PoL, non-ZK | Plonky3 batch STARK | gl-rpo | spec §7 | {pol_gl_rpo} |\n\n\
         Source: the author's exploration written before the private-UTXO \
         transition (Notion, \"Exploration and Benchmarks\", section \"On \
         the ZK cost in Winterfell\"): ≈ 45 KB non-ZK; ≈ 47 KB with zero \
         knowledge, an estimate (Merkle salts ≈ 1.4 KB for 36 queries × 5 \
         committed trees, composition blinding ≈ 0.12 KB), not a measured \
         ZK proof. The page writes \"KB\" without defining it; this table \
         uses kB = 1000 bytes (if the page meant KiB, its figures are 2.4 % \
         larger: ≈ 46.1 / 48.1 kB). It is a reference, not a comparison:\n\n\
         - **Statement.** The baseline proves an older PoL, before the \
         private-UTXO transition. Its lottery holds the note value and the \
         threshold `v·(t0 + t1·v)` in **one Goldilocks element** (stake \
         counted in coarse units so that it fits) and reads the ticket as \
         **one element** — an order-1 lottery in effect at realistic stake \
         (in LEPTA the order-2 term floors to 0). This \
         table's PoL is spec §7: a 64-bit value in limbs, `VRF_order = p^k` \
         with a multi-limb threshold and residue (O3), the ticket on \
         canonical digits (O1), four Merkle paths of depth 40 (the note in \
         the aged commitment tree, the aged and the latest eligible sets, the \
         nullifier IMT low leaf), the IMT non-membership comparisons (P4–P5) \
         and the reward-note and entropy outputs{pol_shape}.\n\
         - **Parameters.** This table's FRI parameters (log blowup \
         {LOG_BLOWUP}, {NUM_QUERIES} queries, {QUERY_POW_BITS}-bit query \
         grinding, GL³ challenges, arity 2, final polynomial of length 1) are \
         the untuned baseline, sized for no security level; the \
         calculator (`pq-security`) sizes them (queries against blowup and grinding, folding \
         arity, final polynomial, cap). The baseline's estimate counts 36 \
         queries; its blowup, extension and grinding are not recorded here. \
         The proof systems differ too (Winterfell's single-trace AIR against \
         Plonky3's batch STARK with preprocessed, periodic and LogUp columns \
         and pruned multiproofs).\n",
        pol_shape = pol.map_or(String::new(), |s| format!(
            " ({} hash calls, {} of them Jive, {} permutations, height {} on gl-rpo)",
            s.hash_calls, s.jive_calls, s.permutations, s.height
        )),
    );

    out += &format!(
        "\nTotal proof bytes per suite, one thread (kB = 1000 bytes): {}.\n",
        SUITES
            .iter()
            .map(|suite| {
                let of = |case: &str| {
                    one.iter()
                        .find(|m| m.suite == *suite && m.case == case)
                        .map_or("—".to_string(), |m| kb(m.proof_bytes))
                };
                format!(
                    "{suite} ZKTransfer {} kB, PoL {} kB",
                    of("ZKTransfer"),
                    of("PoL")
                )
            })
            .collect::<Vec<_>>()
            .join("; ")
    );
    out
}
