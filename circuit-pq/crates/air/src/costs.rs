//! The preliminary per-suite cost table of the permutation AIR
//! ([`PermutationAir`]): its shape (columns, rows per permutation, constraint
//! degree) and the sponge / Jive AIR's ([`HashAir`]) columns, and, for `2^k`
//! permutations, the proof size and the prove and verify times with the
//! cost-table configuration ([`ProofHashSuite::proof_config`]). With the
//! feature `test-config` (the binary `hash_costs` requires it) each prove is
//! also timed with the Keccak test configuration, a reference that isolates
//! the AIR's cost from the proof hash's: Keccak is not a permitted proof
//! hash. The binary writes the table (`docs/benchmarks/`); [`markdown`]
//! states what it measures and what it does not claim.
//!
//! **Preliminary:** non-ZK proofs, the spec §1.5 proof-hash separation not
//! applied, no security claim (the calculator, `pq-security`, sizes the
//! parameters).

use std::time::Instant;

use p3_air::BaseAir;
use p3_air::symbolic::{AirLayout, get_max_constraint_degree};
use p3_field::{Field, PackedValue, PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use p3_matrix::Matrix;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use pq_primitives::{Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};

use crate::config::{LOG_BLOWUP, NUM_QUERIES, ProofHashSuite, QUERY_POW_BITS};
use crate::{AirSuite, HashAir, HashCallShape, PermutationAir};

/// The Plonky3 revision the measurements are made with: the workspace
/// manifest's pin (test `plonky3_rev_is_the_workspace_pin` reads the manifest
/// and fails when they differ, so a Plonky3 bump updates this constant and
/// the [`proof_bytes_before`] guard fires).
pub const PLONKY3_REV: &str = "0d803737b681774186cd283b1fd2d8e493655c82";

/// The parameters a historical measurement was made at: every parameter the
/// proof bytes depend on besides the AIR and the trace height.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MeasuredAt {
    /// The Plonky3 revision.
    pub plonky3_rev: &'static str,
    /// FRI `log_blowup`.
    pub log_blowup: usize,
    /// FRI queries.
    pub num_queries: usize,
    /// Query proof-of-work bits.
    pub query_pow_bits: usize,
}

/// The parameters of this build: [`PLONKY3_REV`] and the FRI parameters of
/// `crate::config`.
pub const CURRENT_PARAMETERS: MeasuredAt = MeasuredAt {
    plonky3_rev: PLONKY3_REV,
    log_blowup: LOG_BLOWUP,
    num_queries: NUM_QUERIES,
    query_pow_bits: QUERY_POW_BITS,
};

/// The parameters [`PROOF_BYTES_BEFORE`] was measured at (commit `b25dff9`).
pub const PROOF_BYTES_BEFORE_AT: MeasuredAt = MeasuredAt {
    plonky3_rev: "0d803737b681774186cd283b1fd2d8e493655c82",
    log_blowup: 3,
    num_queries: 38,
    query_pow_bits: 16,
};

/// The proof bytes of the permutation AIR before its round constants and
/// selectors were periodic: `(suite, k, bytes)` at `2^k` permutations,
/// measured at commit `b25dff9` with the parameters
/// [`PROOF_BYTES_BEFORE_AT`] (round constants and selectors preprocessed;
/// rows per permutation 31 / 15 / 32 / 18). Proof bytes are deterministic.
/// The table prints them next to the new size only while this build's
/// parameters are the same ([`proof_bytes_before`]).
pub const PROOF_BYTES_BEFORE: [(&str, usize, usize); 12] = [
    ("gl-p2", 8, 124_681),
    ("gl-p2", 10, 165_453),
    ("gl-p2", 12, 193_233),
    ("gl-rpo", 8, 112_871),
    ("gl-rpo", 10, 141_931),
    ("gl-rpo", 12, 189_712),
    ("kb-p2", 8, 129_273),
    ("kb-p2", 10, 164_653),
    ("kb-p2", 12, 216_017),
    ("kb-rpo", 8, 128_725),
    ("kb-rpo", 10, 166_481),
    ("kb-rpo", 12, 211_437),
];

/// The proof bytes of [`PROOF_BYTES_BEFORE`] for `suite` at `2^log_perms`
/// permutations, if measured, and only while this build's parameters
/// ([`CURRENT_PARAMETERS`]) are those it was measured at
/// ([`PROOF_BYTES_BEFORE_AT`]): with another Plonky3 revision or other FRI
/// parameters the column would compare different configurations, so it is
/// omitted.
pub fn proof_bytes_before(suite: &str, log_perms: usize) -> Option<usize> {
    if CURRENT_PARAMETERS != PROOF_BYTES_BEFORE_AT {
        return None;
    }
    PROOF_BYTES_BEFORE
        .iter()
        .find(|&&(s, k, _)| s == suite && k == log_perms)
        .map(|&(_, _, bytes)| bytes)
}

/// The shape of a suite's permutation AIR and of its proof hash.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Shape {
    /// The suite name (`gl-p2`, …).
    pub suite: &'static str,
    /// The field, `Goldilocks` or `KoalaBear`.
    pub field: &'static str,
    /// The permutation width `W`.
    pub width: usize,
    /// The digest length `D` (also the proof hash's capacity).
    pub digest: usize,
    /// Main trace columns of the standalone AIR measured here (on kb-rpo
    /// the state and the input block, `PermutationAir::standalone_input_width`).
    pub main_columns: usize,
    /// Preprocessed columns (none: the round constants and selectors are
    /// periodic).
    pub preprocessed_columns: usize,
    /// Periodic columns: evaluated by the verifier, never committed.
    pub periodic_columns: usize,
    /// Trace rows per permutation.
    pub rows_per_permutation: usize,
    /// The maximum constraint degree (Plonky3's symbolic evaluation).
    pub max_degree: usize,
    /// The sponge / Jive AIR's ([`HashAir`]) main columns.
    pub hash_main_columns: usize,
    /// The sponge / Jive AIR's preprocessed columns.
    pub hash_preprocessed_columns: usize,
    /// The sponge / Jive AIR's periodic columns (the permutation's).
    pub hash_periodic_columns: usize,
    /// The sponge / Jive AIR's maximum constraint degree, on a schedule of
    /// one Jive call and one two-permutation sponge call.
    pub hash_max_degree: usize,
}

/// The thread pool a measurement runs in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Threads {
    /// One thread.
    One,
    /// Rayon's default pool (feature `parallel` only).
    Default,
}

/// The thread pools this build can measure in: one thread, and the default
/// pool with the `parallel` feature (without it Plonky3 runs on one thread).
pub fn available_threads() -> Vec<Threads> {
    if cfg!(feature = "parallel") {
        vec![Threads::One, Threads::Default]
    } else {
        vec![Threads::One]
    }
}

/// One proof size and the prove and verify times of one suite at `2^k`
/// permutations in one thread pool.
#[derive(Clone, PartialEq, Debug)]
pub struct Measurement {
    /// The suite name.
    pub suite: &'static str,
    /// `k`: `2^k` permutations.
    pub log_perms: usize,
    /// The trace height: the permutations' rows padded to a power of two.
    pub trace_rows: usize,
    /// The threads of the pool.
    pub threads: usize,
    /// The serialized proof size, `postcard::to_allocvec(&proof).len()`.
    pub proof_bytes: usize,
    /// The median wall-clock time of `prove_with_preprocessed`.
    pub prove_ms: f64,
    /// The median wall-clock time of `verify_with_preprocessed`.
    pub verify_ms: f64,
    /// The median wall-clock time of `prove_with_preprocessed` on the same
    /// AIR and trace with the Keccak test configuration (feature
    /// `test-config`; `None` without it): a reference isolating the AIR's
    /// cost, not a permitted configuration.
    pub keccak_prove_ms: Option<f64>,
}

/// The shape of every suite, in the order gl-p2, gl-rpo, kb-p2, kb-rpo,
/// gl-rpo-p2, kb-rpo-p2 (a mixed suite's AIR is its statement suite's; its
/// proofs hash with Poseidon2).
pub fn shapes() -> Vec<Shape> {
    vec![
        shape::<GlP2>("Goldilocks"),
        shape::<GlRpo>("Goldilocks"),
        shape::<KbP2>("KoalaBear"),
        shape::<KbRpo>("KoalaBear"),
        shape::<GlRpoP2>("Goldilocks"),
        shape::<KbRpoP2>("KoalaBear"),
    ]
}

fn shape<S: AirSuite>(field: &'static str) -> Shape {
    let air = PermutationAir::<S>::new(1);
    let hash = HashAir::<S>::new(vec![
        HashCallShape::Jive,
        HashCallShape::Sponge {
            dst: Dst::Kdf,
            len: S::WIDTH,
        },
    ]);
    Shape {
        suite: S::NAME,
        field,
        width: S::WIDTH,
        digest: S::DIGEST_LEN,
        // The measured standalone AIR's width: the permutation's columns
        // and, folded (kb-rpo), its input block.
        main_columns: BaseAir::<S::F>::width(&air),
        preprocessed_columns: PermutationAir::<S>::prep_width(),
        periodic_columns: PermutationAir::<S>::periodic_width(),
        rows_per_permutation: PermutationAir::<S>::rows_per_permutation(),
        max_degree: get_max_constraint_degree::<S::F, _>(
            &air,
            AirLayout::from_air(&air),
            air.height(),
        ),
        hash_main_columns: HashAir::<S>::main_width(),
        hash_preprocessed_columns: hash.prep_width(),
        hash_periodic_columns: HashAir::<S>::periodic_width(),
        hash_max_degree: get_max_constraint_degree::<S::F, _>(
            &hash,
            AirLayout::from_air(&hash),
            hash.height(),
        ),
    }
}

/// Proves and verifies `2^log_perms` permutations of suite `S`, `reps`
/// times, with its cost-table configuration and (feature `test-config`) with
/// the Keccak test configuration `$keccak`. A macro: the configuration types
/// are concrete per suite.
macro_rules! measure {
    ($suite:ty, $log_perms:expr, $reps:expr, $keccak:expr) => {{
        type S = $suite;
        let (log_perms, reps): (usize, usize) = ($log_perms, $reps);
        {
            let n = 1usize << log_perms;
            let air = PermutationAir::<S>::new(n);
            let config = <S as ProofHashSuite>::proof_config();
            // The degree and the verifier key come from the AIR alone (its
            // height and periodic columns), never from the prover's trace;
            // there is no preprocessed trace to commit.
            let degree_bits = air.height().trailing_zeros() as usize;
            assert!(
                setup_preprocessed(&config, &air, degree_bits)
                    .expect("preprocessing")
                    .is_none(),
                "no preprocessed column"
            );
            let inputs: Vec<Vec<<S as Suite>::F>> = (0..n)
                .map(|p| {
                    (0..S::WIDTH)
                        .map(|i| <S as Suite>::F::from_usize(p * S::WIDTH + i + 1))
                        .collect()
                })
                .collect();
            let trace = air.generate_trace(&inputs);
            assert_eq!(trace.height(), air.height(), "{}", S::NAME);
            let (mut prove_ms, mut verify_ms, mut proof_bytes) = (Vec::new(), Vec::new(), 0);
            for _ in 0..reps {
                let trace = trace.clone();
                let t = Instant::now();
                let proof =
                    prove_with_preprocessed(&config, &air, trace, &[], None).expect("prover");
                prove_ms.push(ms(t));
                let t = Instant::now();
                verify_with_preprocessed(&config, &air, &proof, &[], None)
                    .unwrap_or_else(|e| panic!("{}: verifier: {e:?}", S::NAME));
                verify_ms.push(ms(t));
                proof_bytes = postcard::to_allocvec(&proof)
                    .expect("proof serialization")
                    .len();
            }
            #[cfg(feature = "test-config")]
            let keccak_prove_ms = Some({
                let config = $keccak;
                let mut times = Vec::new();
                for _ in 0..reps {
                    let trace = trace.clone();
                    let t = Instant::now();
                    let proof = prove_with_preprocessed(&config, &air, trace, &[], None)
                        .expect("Keccak prover");
                    times.push(ms(t));
                    verify_with_preprocessed(&config, &air, &proof, &[], None)
                        .unwrap_or_else(|e| panic!("{}: Keccak verifier: {e:?}", S::NAME));
                }
                median(times)
            });
            #[cfg(not(feature = "test-config"))]
            let keccak_prove_ms = None;
            Measurement {
                suite: S::NAME,
                log_perms,
                trace_rows: air.height(),
                threads: 1,
                proof_bytes,
                prove_ms: median(prove_ms),
                verify_ms: median(verify_ms),
                keccak_prove_ms,
            }
        }
    }};
}

/// Proves and verifies `2^log_perms` permutations of each suite in each
/// thread pool of `threads`, `reps ≥ 1` times, and returns the proof size
/// and median times (suite-major, then size, then pool), with the Keccak
/// reference times under the feature `test-config`. Panics if a proof fails
/// to verify, or for [`Threads::Default`] without the `parallel` feature.
pub fn measure_all(log_perms: &[usize], reps: usize, threads: &[Threads]) -> Vec<Measurement> {
    assert!(reps > 0, "at least one run");
    let mut rows = Vec::new();
    for suite in 0..6 {
        for &k in log_perms {
            for &pool in threads {
                let (threads, run) = in_pool(pool, || match suite {
                    0 => measure!(GlP2, k, reps, crate::config::test_config_gl()),
                    1 => measure!(GlRpo, k, reps, crate::config::test_config_gl()),
                    2 => measure!(KbP2, k, reps, crate::config::test_config_kb()),
                    3 => measure!(KbRpo, k, reps, crate::config::test_config_kb()),
                    4 => measure!(GlRpoP2, k, reps, crate::config::test_config_gl()),
                    _ => measure!(KbRpoP2, k, reps, crate::config::test_config_kb()),
                });
                rows.push(Measurement { threads, ..run });
            }
        }
    }
    rows
}

/// Runs `f` in the pool `pool`, with the pool's thread count.
fn in_pool<R: Send>(pool: Threads, f: impl FnOnce() -> R + Send) -> (usize, R) {
    #[cfg(feature = "parallel")]
    {
        match pool {
            Threads::One => {
                let one = rayon::ThreadPoolBuilder::new()
                    .num_threads(1)
                    .build()
                    .expect("a one-thread pool");
                one.install(|| (rayon::current_num_threads(), f()))
            }
            Threads::Default => (rayon::current_num_threads(), f()),
        }
    }
    #[cfg(not(feature = "parallel"))]
    {
        assert_eq!(
            pool,
            Threads::One,
            "the default pool needs the `parallel` feature"
        );
        (1, f())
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

/// The CSV of the measurements, one line per measurement with its suite's
/// shape, after a header line.
pub fn csv(shapes: &[Shape], rows: &[Measurement]) -> String {
    let mut out = String::from(
        "suite,field,width,digest,main_columns,preprocessed_columns,periodic_columns,\
         rows_per_permutation,max_degree,log_perms,permutations,trace_rows,threads,proof_bytes,\
         proof_bytes_before,prove_ms,verify_ms,prove_ms_keccak_reference\n",
    );
    for m in rows {
        let s = shape_of(shapes, m.suite);
        out += &format!(
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{:.1},{:.2},{}\n",
            s.suite,
            s.field,
            s.width,
            s.digest,
            s.main_columns,
            s.preprocessed_columns,
            s.periodic_columns,
            s.rows_per_permutation,
            s.max_degree,
            m.log_perms,
            1usize << m.log_perms,
            m.trace_rows,
            m.threads,
            m.proof_bytes,
            proof_bytes_before(m.suite, m.log_perms).map_or(String::new(), |b| b.to_string()),
            m.prove_ms,
            m.verify_ms,
            m.keccak_prove_ms
                .map_or(String::new(), |t| format!("{t:.1}")),
        );
    }
    out
}

fn shape_of<'a>(shapes: &'a [Shape], suite: &str) -> &'a Shape {
    shapes
        .iter()
        .find(|s| s.suite == suite)
        .expect("a shape per measured suite")
}

/// The proof hash's share of the prove time, `1 − Keccak / suite`, as the
/// lowest and highest over the rows with a Keccak reference on one thread
/// (`one_thread`) or on more, in percent.
fn proof_hash_share(rows: &[Measurement], one_thread: bool) -> Option<(f64, f64)> {
    rows.iter()
        .filter(|m| (m.threads == 1) == one_thread)
        .filter_map(|m| m.keccak_prove_ms.map(|k| 100.0 * (1.0 - k / m.prove_ms)))
        .fold(None, |range, x| match range {
            None => Some((x, x)),
            Some((lo, hi)) => Some((f64::min(lo, x), f64::max(hi, x))),
        })
}

/// The build flags of the benchmarks and cost tables: the target's vector
/// features, so that Plonky3's packed fields (AVX2 / AVX-512 on x86_64, NEON
/// on aarch64) and the packed suite permutations are used.
pub const BENCH_RUSTFLAGS: &str = "RUSTFLAGS=\"-C target-cpu=native\"";

/// The packing widths Plonky3 gives Goldilocks and KoalaBear for this
/// target's vector features, `(Goldilocks, KoalaBear)`: what
/// `<F as Field>::Packing::WIDTH` must be (the packed tests check it). On
/// x86_64 width 1 without SIMD target features (the default build); on
/// aarch64 NEON is a baseline feature, so the default build packs 2 / 4.
pub const fn target_packing_widths() -> (usize, usize) {
    if cfg!(all(target_arch = "x86_64", target_feature = "avx512f")) {
        (8, 16)
    } else if cfg!(all(target_arch = "x86_64", target_feature = "avx2")) {
        (4, 8)
    } else if cfg!(all(target_arch = "aarch64", target_feature = "neon")) {
        (2, 4)
    } else if cfg!(all(target_arch = "wasm32", target_feature = "simd128")) {
        (2, 1)
    } else {
        (1, 1)
    }
}

/// [`target_packing_widths`] for the field `F`, picked by its order.
///
/// # Panics
///
/// For a field other than Goldilocks and KoalaBear.
pub fn target_packing_width<F: PrimeField64>() -> usize {
    let (gl, kb) = target_packing_widths();
    match F::ORDER_U64 {
        Goldilocks::ORDER_U64 => gl,
        KoalaBear::ORDER_U64 => kb,
        p => panic!("no packing width for p = {p:#x}"),
    }
}

/// How this build runs the proof hash's permutation: packed at the widths of
/// the fields' packings (SIMD target features), or on scalars.
pub fn proof_hash_packing() -> String {
    let gl = <<Goldilocks as Field>::Packing as PackedValue>::WIDTH;
    let kb = <<KoalaBear as Field>::Packing as PackedValue>::WIDTH;
    if gl == 1 && kb == 1 {
        String::from("on scalars, unvectorized (a build without SIMD target features)")
    } else {
        format!("packed, {gl} Goldilocks / {kb} KoalaBear lanes per vector")
    }
}

/// The Markdown table of the shapes and measurements, with the
/// configuration, the measurement method and the caveats; `machine`
/// describes where it ran.
pub fn markdown(shapes: &[Shape], rows: &[Measurement], machine: &str) -> String {
    let packing = proof_hash_packing();
    let this_run = match (proof_hash_share(rows, true), proof_hash_share(rows, false)) {
        (None, _) => String::from(" This table was generated without the Keccak reference."),
        (Some((lo, hi)), more) => {
            let more = more.map_or(String::new(), |(lo, hi)| {
                format!(
                    "; in the multi-thread pool {lo:.0}–{hi:.0}% (the proof \
                     hash and the AIR work parallelize differently)"
                )
            });
            format!(
                " In this table's runs, `1 − Keccak ms / prove ms` is \
                 {lo:.0}–{hi:.0}% on one thread{more}."
            )
        }
    };
    let mut out = format!(
        "# Hash permutation AIR costs per suite (preliminary)\n\
         \n\
         > **Preliminary — non-ZK — no security claim.** The proofs are not \
         zero-knowledge (FRI without hiding, no trace randomization). The FRI \
         parameters below are a like-for-like baseline, not a sized \
         configuration: no security level is claimed here; the calculator (`pq-security`) \
         sizes the parameters. The proof hash is the suite's proof permutation, \
         but the spec §1.5 separation wiring (reserved tags `PROOF_LEAF_V1` / \
         `PROOF_TRANSCRIPT_V1`, lane `W − 1 = 1`, lane `2D = 1`) is **not \
         applied** yet. Numbers will move when ZK and §1.5 land.\n\
         \n\
         > **Prove ms measures the proof hash more than the AIR.** The proof \
         hash (Merkle trees, Fiat–Shamir transcript, grinding) runs the \
         suite's proof permutation {packing} in this table's build. On scalars it \
         takes ≈76–98% of the prove time (as profiled on the hash AIR: one thread, 2^8 permutations, \
         Keccak-hash run vs suite-hash run: gl-p2 193 vs 958 ms, gl-rpo 115 vs \
         1974, kb-p2 199 vs 816, kb-rpo 219 vs 9553).{this_run} The prove ms \
         column therefore compares proof-hash implementations more than AIRs: \
         gl-rpo's AIR alone proves faster than gl-p2's. The column \
         \"prove ms (Keccak proof hash, reference only)\" proves the same AIR \
         and trace with Keccak Merkle trees and transcript to isolate the \
         AIR's cost: Keccak is **not a permitted proof hash** (only the \
         suite's proof permutation is, spec §1.5); that column is a reference, \
         never a configuration.\n\
         \n\
         Generated by `{BENCH_RUSTFLAGS} cargo run --release -p pq-air --features \
         parallel,test-config --bin hash_costs` (the target's SIMD packings; \
         without the flag the proof hash runs on scalars); the CSV next to \
         this file holds the same rows.\n\
         \n\
         ## Configuration\n\
         \n\
         - Plonky3 uni-stark at rev `{PLONKY3_REV}`, `TwoAdicFriPcs` (non-ZK).\n\
         - FRI: log blowup {LOG_BLOWUP} (`ρ = 1/8`), {NUM_QUERIES} queries, query \
         proof-of-work {QUERY_POW_BITS} bits, no commit / batch proof-of-work, \
         folding arity 2, final polynomial of length 1, Merkle cap height 0.\n\
         - Challenge field: Goldilocks cubic (GL³), KoalaBear quintic (KB⁵).\n\
         - Proof hash (Merkle trees and Fiat–Shamir): the suite's own \
         permutation (`pq_primitives::Suite::permute`, the permutation the AIR \
         proves), Goldilocks width 12 with digest 4 / capacity 4 (rate 8), \
         KoalaBear width 24 with digest 9 / capacity 9 (rate 15). Plonky3's \
         stock overwrite sponge for leaves (`PaddingFreeSponge`), truncated \
         permutation for nodes (`TruncatedPermutation`, `P(l ‖ r ‖ 0)[0..D]`), \
         duplex challenger (`DuplexChallenger`). The permutation runs on \
         scalars (packed values one lane at a time): no SIMD in the proof \
         hash.\n\
         - AIR: `PermutationAir`, independent permutations, one row per round \
         (RPO: per half-round), rows per permutation a power of two (idle \
         rows, identity transitions, before the output row: gl-p2 30 rounds \
         in 32 rows, gl-rpo 14 in 16); kb-rpo one round per row at degree \
         4, its input on an input block of row 0 (folded into the sponge \
         and Jive AIR's input constraints there) and the concluding step \
         folded into the output (8 rows); round constants and selectors \
         **periodic** \
         (one period per \
         permutation, evaluated by the verifier, not committed): no \
         preprocessed column. Padding: permutations of the zero state. The \
         sponge / Jive AIR (`HashAir`) adds `W + D` main columns and \
         `D + 5` preprocessed ones and a column per sponge block length \
         (schedule data; shape below); it is \
         not measured here.\n\
         \n\
         ## Measurement\n\
         \n\
         - Proof bytes: `postcard::to_allocvec(&proof).len()` — Plonky3 \
         serializes field elements at a fixed width in binary formats (8 bytes \
         Goldilocks, 4 bytes KoalaBear); lengths are varints. Deterministic.\n\
         - Prove ms: wall-clock time of `prove_with_preprocessed` alone (not \
         the trace generation), median of the runs; the permutation AIR has \
         no preprocessed trace, so no preprocessed data is passed. Verify ms: \
         `verify_with_preprocessed` alone, median.\n\
         - The verifier derives everything from the AIR alone: the degree \
         (`log2(air.height())`) and the periodic columns it evaluates itself \
         (`setup_preprocessed` returns no preprocessed data, asserted); every \
         proof is verified.\n\
         - Release build. Threads 1: a one-thread rayon pool; more: rayon's \
         default pool.\n\
         - Prove times include the proof hash (Merkle leaves and nodes, the \
         transcript, grinding) through the scalar native permutation, so they \
         track the permutation's native speed as much as the AIR: RPO's \
         inverse S-box (`x^(1/α)`) makes the RPO suites' proof hash, hence \
         their prove times, much slower than Poseidon2's at similar trace \
         sizes. Proof bytes do not depend on the permutation's speed.\n\
         - Prove ms (Keccak proof hash, reference only): the same prove of the \
         same AIR and trace with the Keccak test configuration (Keccak Merkle \
         trees and transcript, same FRI parameters and challenge field; feature \
         `test-config`), median of the runs, each proof verified. It isolates \
         the AIR's share of the prove time; Keccak is not a permitted proof \
         hash and this is not a configuration of these statements.\n\
         - Machine: {machine}.\n\
         \n\
         ## Shape per suite\n\
         \n\
         | suite | field | W | D | main columns | preprocessed columns | periodic columns | rows per permutation | max constraint degree |\n\
         |---|---|---:|---:|---:|---:|---:|---:|---:|\n"
    );
    for s in shapes {
        out += &format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            s.suite,
            s.field,
            s.width,
            s.digest,
            s.main_columns,
            s.preprocessed_columns,
            s.periodic_columns,
            s.rows_per_permutation,
            s.max_degree
        );
    }
    out += "\n## Sponge / Jive AIR shape per suite\n\n\
            `HashAir`: the permutation AIR's columns, then the absorbed cells \
            (`W`, held on every row of a permutation) and the digest (`D`, \
            held on the window ending at a call's output row); \
            preprocessed, the mask's selectors (Jive, and one per sponge \
            block length of the schedule: two for the schedule measured \
            here), the initial capacity (`D`) and four mode selectors \
            (`First`, `Absorb`, `SpongeDigest`, `DigestWindow`); periodic, \
            the permutation's, `Hold` and the output-row selector. Same \
            rows per permutation as above.\n\n\
            | suite | main columns | preprocessed columns | periodic columns | max constraint degree |\n\
            |---|---:|---:|---:|---:|\n";
    for s in shapes {
        out += &format!(
            "| {} | {} | {} | {} | {} |\n",
            s.suite,
            s.hash_main_columns,
            s.hash_preprocessed_columns,
            s.hash_periodic_columns,
            s.hash_max_degree
        );
    }
    out += "\n## Proof size and times\n\n\
            \"Proof bytes before (preprocessed constants)\": the same \
            measurement at commit `b25dff9`, round constants and selectors \
            preprocessed (rows per permutation 31 / 15 / 32 / 18), same \
            configuration and FRI parameters (`PROOF_BYTES_BEFORE`; proof \
            bytes are deterministic). The column is empty (—) when this \
            build's Plonky3 revision or FRI parameters differ from those it \
            was measured at (`PROOF_BYTES_BEFORE_AT`).\n\n\
            **Prove times at 2^8 since the periodic columns (historical \
            records, not this run's).** The numbers below are fixed records \
            of commits `b25dff9` (preprocessed constants) and `081a9af`, and \
            of two later re-runs of 2^8 (same machine, median \
            of 3 each); regenerating this table does not re-measure them. At \
            2^10 and 2^12 the prove times of `081a9af` are within ±5 % of \
            `b25dff9`'s; at 2^8 some rose:\n\n\
            | suite | threads | prove ms at `b25dff9` | at `081a9af` | re-run 1 | re-run 2 |\n\
            |---|---:|---:|---:|---:|---:|\n\
            | gl-p2 | 1 | 847.4 | 829.2 | 762.2 | 787.3 |\n\
            | gl-p2 | 32 | 62.5 | 72.2 | 69.5 | 70.2 |\n\
            | gl-rpo | 1 | 1708.8 | 1945.6 | 1877.2 | 1872.7 |\n\
            | gl-rpo | 32 | 135.0 | 158.8 | 151.4 | 151.0 |\n\
            | kb-p2 | 1 | 721.4 | 819.2 | 795.8 | 822.8 |\n\
            | kb-p2 | 32 | 61.7 | 70.2 | 74.2 | 75.2 |\n\n\
            One thread: gl-rpo +10–14 %, kb-p2 +10–14 %, gl-p2 −2–10 %; the \
            pool: +11–22 %. The re-runs are not independent samples: the \
            prover is deterministic and replays one transcript. **The query \
            proof-of-work grinding is a major contributor.** Its witness is \
            the smallest passing candidate, so it counts the candidates \
            tried, one scalar suite permutation each; it depends on the \
            transcript, which changed with the AIR. At 2^8 it went from \
            30 914 to 3 497 on gl-p2, from 18 235 to 79 506 on gl-rpo and \
            from 74 151 to 214 849 on kb-p2 (`b25dff9` against the later \
            re-runs, the same instances, one proof each). That matches the \
            direction of every one-thread change, but not the gl-p2 pool \
            rise (+11–15 % while its grinding fell 9×); the residual cause \
            is unconfirmed. The Keccak reference times at 2^8 did not rise (gl-rpo 98.4 → \
            78.7–81.5 ms, kb-p2 173.4 → 155.2–160.9 ms, one thread). kb-rpo \
            is not comparable (18 → 16 rows per permutation, height 8192 → \
            4096). Between these commits the round constants and selectors \
            moved from preprocessed to periodic columns (fewer committed \
            columns: the proof-byte change below); the main columns and the \
            height did not change on gl-p2, gl-rpo and kb-p2.\n\n\
            | suite | permutations | trace rows | threads | proof bytes | proof bytes before \
            (preprocessed constants) | prove ms | verify ms | \
            prove ms (Keccak proof hash, reference only) |\n\
            |---|---:|---:|---:|---:|---:|---:|---:|---:|\n";
    for m in rows {
        let keccak = m
            .keccak_prove_ms
            .map_or("—".to_string(), |t| format!("{t:.1}"));
        let before =
            proof_bytes_before(m.suite, m.log_perms).map_or("—".to_string(), |b| b.to_string());
        out += &format!(
            "| {} | 2^{} | {} | {} | {} | {} | {:.1} | {:.2} | {} |\n",
            m.suite,
            m.log_perms,
            m.trace_rows,
            m.threads,
            m.proof_bytes,
            before,
            m.prove_ms,
            m.verify_ms,
            keccak
        );
    }
    out
}
