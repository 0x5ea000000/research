//! The benchmark matrix of prover A in zero knowledge, with `--prover a2`
//! that of prover A2, with `--prover b-fri` (`--prover b-stir`,
//! `--prover b-whir`) that of prover B with FRI (with STIR, with WHIR), and
//! with `--prover c` that of prover C:
//! sizes every row with `pq-security`, proves and measures the feasible ones
//! with both bulk generators, and appends each to `<out>/<csv>.csv` as it is
//! done (a run resumes: rows already in the CSV are skipped). The CSV is
//! `2026-12-10-prover-a-fast` (A2: `pq_bench::rows_a2::A2_CSV_STEM`; B-FRI:
//! `pq_bench::rows_b::CSV_STEM`; B-STIR: `pq_bench::rows_stir::STIR_CSV_STEM`;
//! B-WHIR: `pq_bench::rows_whir::WHIR_CSV_STEM`; C:
//! `pq_bench::rows_c::C_CSV_STEM`) unless `--csv` names another; the dated
//! earlier CSVs are never written.
//!
//! ```text
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- \
//!     [--prover a|a2|b-fri|b-stir|b-whir|c] [--query-pow 16] [--max-grinding 16] [--reps 3] [--out docs/benchmarks] [--csv <stem>] \
//!     [--sections main,poq,baseline,grinding,fri-shape,model-check,fri-extended,air-opt,stir-shape,stir-extended,whir-shape,whir-extended,c-extended] \
//!     [--suites gl-p2,gl-rpo,kb-p2,kb-rpo,gl-rpo-p2,kb-rpo-p2,kb6|all] \
//!     [--keys <row key>,… [--phase <name>]] [--pool-cpus 0-15|all] [--one-cpus 0-15|all] [--pool-only] \
//!     [--child-timeout 1800] [--dry-run]
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- \
//!     [--prover a|a2|b-fri|b-stir|b-whir|c] --wallet [--pool-cpus 0,2,4,6] [--skip-over-budget] [--csv <stem>] [--reps 3] \
//!     [--suites <suite>,…]
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- \
//!     --repin <csv> [--dry-run]
//! cargo run --release -p pq-bench --bin matrix -- [--prover a|a2|b-fri|b-stir|b-whir|c] --markdown [--csv <stem>] \
//!     [--before <csv>] [--fri-recheck <csv>] [--stir-recheck <csv>] [--out docs/benchmarks] \
//!     [--peers a=<stem>,a2=<stem>,b-fri=<stem>,b-stir=<stem>,b-whir=<stem>] [--siblings <stem>]
//! ```
//!
//! - Every proven row is measured with each bulk generator of prover A
//!   (`BulkRng`: counter-mode Poseidon2 and ChaCha12), each by two child
//!   processes of this binary (its peak memory is the child's `getrusage`
//!   maximum resident set):
//!   - one with `RAYON_NUM_THREADS=1` making one proof ("1 thr"), pinned
//!     to the same performance cores (`--one-cpus` to set them,
//!     `--one-cpus all` to leave it unpinned, as the 2026-12-09 matrices
//!     were);
//!   - one on the pool making a warm-up proof then `--reps` proofs: the
//!     whole child process pinned (`sched_setaffinity`, before rayon
//!     starts) to the pool CPUs with `RAYON_NUM_THREADS` their count. The
//!     pool CPUs are the performance cores the kernel lists in
//!     `/sys/devices/cpu_core/cpus` (on the benchmark machine, an
//!     i9-13980HX, CPUs 0–15: 8 P-cores with their hyper-threads; the
//!     16 E-cores, CPUs 16–31, are left out), `--pool-cpus` to set them,
//!     `--pool-cpus all` for rayon's default pool unpinned (also the
//!     fallback on a machine without hybrid cores).
//!
//!   A child that runs longer than `--child-timeout` seconds (1 800 by
//!   default) is killed: its row is recorded unbuildable (`timeout`) and a
//!   `timeout` line goes to the progress log. A CPU list that is not online
//!   aborts the run before the first row.
//!
//!   The children of the two generators alternate from row to row. The
//!   row's prove times are the generator faster in the pool (column
//!   `fast_rng`), and each generator's own times are recorded
//!   (`prove_ms_1t_ctr`, `prove_ms_pool_ctr`, `prove_ms_1t_chacha`,
//!   `prove_ms_pool_chacha`). The grinding trade-off is measured in the pool
//!   only.
//! - `--pool-only` measures the pool children alone (both generators, the
//!   faster kept), as the grinding trade-off always is. Use it with
//!   `--keys` or `--csv`: alone it would append rows without one-thread
//!   times to the run's CSV, which a resumed run then takes as done.
//! - `--wallet` is the wallet pass: every row of the CSV measured by the
//!   run itself (not copied, not infeasible) and without four-thread figures
//!   yet (every such row of a fresh run; after a re-pin, the rows measured
//!   again) is measured again by the pool child alone, pinned to `--pool-cpus` (by default
//!   `table::WALLET_CPUS`, CPUs 0, 2, 4, 6: four physical performance cores,
//!   no hyper-thread siblings) with `RAYON_NUM_THREADS` their count, both
//!   generators, the faster kept, as the phase `wallet-4t` (`--phase` to
//!   rename it) into `target/pq-bench/<phase>.csv` (resumable). With `--csv`
//!   that file is the CSV's own, `<phase>-<stem>-<directory>.csv`, where
//!   `<directory>` is a hash of the path of the CSV's directory, so that no
//!   row measured for another CSV is resumed into this one (without `--csv`
//!   it is the same whatever `--out`). It prints its time estimate first. Then
//!   the pass is merged into the CSV by key (`table::merge_wallet`):
//!   `prove_ms_4t`, `prove_ms_4t_ctr`,
//!   `prove_ms_4t_chacha`, `fast_rng_4t` and `within_budget` (PoL < 3 s,
//!   ZKTransfer < 15 s; copies take their source's); no other column is
//!   measured again or changed. `--skip-over-budget` leaves out the rows
//!   whose one-thread time over 4.5 is over twice their budget, recorded
//!   `skipped: over budget estimate`.
//! - Every section runs on the current AIR: the main matrix, PoQ, the
//!   baseline, the grinding trade-off, the FRI shape sweep and its top
//!   ranks, the model check, the extended sweep, and the AIR
//!   optimization's configurations (`rows::air_opt_rows`, picked from the
//!   AIR-version-1 matrix CSV `2026-12-09-prover-a-matrix.csv`). `--keys`
//!   measures the named rows alone, as the phase `--phase` (`keys` by
//!   default; `calibration` for a calibration run), into
//!   `target/pq-bench/<phase>.csv` unless `--csv` names a CSV, so that a
//!   calibration never lands in the run's CSV.
//! - `--query-pow` and `--max-grinding` are the main matrix's budgets, passed
//!   to `pq_security::tune` (the query proof of work; the cap on every other
//!   site, also capped by the field's proof-of-work limit), for prover A's
//!   main matrix and prover B's (`--prover b-fri`) alike. The PoQ, FRI
//!   shape and grinding sections keep 16 / 16 (security review §4.8).
//! - A row whose configuration (statement, suite, extension, parameters) is
//!   already measured under another key copies that measurement.
//! - `--repin <csv>` re-pins the CSV on the current calculator
//!   (`pq_bench::repin`): every row sized again, a row whose re-tuned
//!   configuration (queries, grinding per site) is the recorded one keeps
//!   its measurement, the others have it cleared; the rows the run no longer
//!   builds (the FRI shape sweeps' top ranks move with the calculator) are
//!   dropped. It prints per section the rows unchanged, re-tuned, dropped
//!   and new, and the estimated time to measure them (from their earlier
//!   measurements) and of the wallet pass over them; `--dry-run` writes
//!   nothing. A run then measures the cleared and new rows: a record not
//!   done (`table::is_done`: cleared, or of another configuration) is
//!   measured again and replaced in place.
//! - `--markdown` prints the tables of the document of `--csv`: by default
//!   the 2026-12-10 document's (the wallet budget table; with `--before
//!   <csv>`, the CSV before the re-pin, the re-pin's rows per section and
//!   finding and its before/after table, `pq_bench::fast_report`). With
//!   `--csv 2026-12-09-prover-a-matrix`, the AIR-version-1 document's tables
//!   from its CSVs (`2026-12-09-prover-a-matrix.csv`,
//!   `2026-12-09-prover-a-air-opt.csv`): the matrix, the AIR optimization's
//!   table, the zero-knowledge accounting (D4's convention, the salt margins
//!   and the abort term, by the calculator) and the figures of the
//!   Winterfell comparison (the current winners); the tables the calculator
//!   computes there (the landscapes, the extended scan) are the current
//!   calculator's, while that document's were calculator v1's.
//! - `--prover b-fri` runs prover B's sections (`pq_bench::rows_b`: main,
//!   PoQ, baseline, grinding, FRI shape, extended and the extended sweep's
//!   frontier, `rows_b::frontier`; no model check or AIR optimization) into its own CSV, each phase tagged `b-fri <section>` in
//!   the progress log; its children prove with `pq_bench::measure_b`. With
//!   `--keys` or `--wallet` its pass CSV is `target/pq-bench/b-fri-<phase>.csv`,
//!   and `--markdown` prints its document's tables (`pq_bench::report_b`),
//!   next to prover A's committed CSV. `--repin` is prover A's only (status 2
//!   with another).
//! - `--prover b-stir` runs prover B's sections with STIR
//!   (`pq_bench::spec::Section::STIR`: main, PoQ, baseline and grinding by
//!   `pq_bench::rows_b` at STIR's main shape; the STIR shape sweep, the model
//!   check, the extended sweep and its frontier by `pq_bench::rows_stir`)
//!   into its own CSV, each phase tagged `b-stir <section>`; with `--keys`
//!   or `--wallet` its pass CSV is `target/pq-bench/b-stir-<phase>.csv`.
//!   `--dry-run` prints the rows per section and the calibration's row keys
//!   (`rows_stir::calibration_keys`), for `--keys <those> --phase
//!   calibration`. `--markdown` prints its document's tables
//!   (`pq_bench::report_stir`) next to prover A's and B-FRI's committed CSVs,
//!   and the first-fold table, sized again from the size model
//!   (`rows_stir::first_fold_cells`, nothing proven);
//!   `--fri-recheck <csv>` (a re-measurement of some of B-FRI's rows by
//!   `--prover b-fri --keys …`) gives B-FRI's prove times for those rows,
//!   and the document says so.
//! - `--prover b-whir` runs prover B's sections with WHIR
//!   (`pq_bench::spec::Section::WHIR`: main, PoQ, baseline and grinding by
//!   `pq_bench::rows_b` at WHIR's main shape; the WHIR shape sweep, the model
//!   check, the extended sweep and its frontier by `pq_bench::rows_whir`)
//!   into its own CSV, each phase tagged `b-whir <section>`; with `--keys`
//!   or `--wallet` its pass CSV is `target/pq-bench/b-whir-<phase>.csv`.
//!   `--dry-run` prints the rows per section and the calibration's row keys
//!   (`rows_whir::calibration_keys`). `--markdown` prints its document's
//!   tables (`pq_bench::report_whir`) next to prover A's, B-FRI's and
//!   B-STIR's committed CSVs, and the first-fold table
//!   (`rows_whir::first_fold_cells`, nothing proven); `--fri-recheck <csv>`
//!   and `--stir-recheck <csv>` (re-measurements of some of B-FRI's and
//!   B-STIR's rows by `--prover b-fri --keys …`, `--prover b-stir --keys …`)
//!   give their prove times for those rows, and the document says so.
//! - `--prover a2` runs prover A2's sections (`pq_bench::spec::Section::ALL`,
//!   built by `pq_bench::rows_a2`: prover A's main, PoQ, baseline, grinding,
//!   FRI shape and model check, and B-FRI's extended sweep with its frontier)
//!   into its own CSV, each phase tagged `a2 <section>`; its children prove
//!   with `pq_bench::measure_a2`; with `--keys` or `--wallet` its pass CSV is
//!   `target/pq-bench/a2-<phase>.csv`. `--dry-run` prints the rows per
//!   section and the calibration's row keys (`rows_a2::calibration_keys`).
//!   `--markdown` prints its document's tables (`pq_bench::report_a2`): next
//!   to each other prover's committed CSV, or, for a CSV of the mixed suites,
//!   the CSVs `--peers` names, over the sections, suites and extensions both
//!   CSVs hold. A CSV that is missing or not named is said to be missing
//!   there, and no ratio is printed.
//! - `--prover c` runs prover C's sections (`pq_bench::spec::Section::C`,
//!   built by `pq_bench::rows_c`: the main matrix, ZKTransfer and PoL at
//!   blowups 2 to 32, PoQ's three roles at the main matrix's configuration
//!   with the fewest expected PoQ bytes per regime, and `c-extended`,
//!   ZKTransfer and PoL at 64 and 128, on every suite of the run) into its
//!   own CSV, each phase tagged
//!   `c <section>`; its children prove with `pq_bench::measure_c`, which
//!   times the whole verification and, apart, after it, the reading of the
//!   constraint system (the rest is then an estimate, the difference), and
//!   proves no row whose lengths in C's configuration are not the
//!   calculator's; with `--keys` or `--wallet` its pass CSV is
//!   `target/pq-bench/c-<phase>.csv`. Its tuner grinds the queries at 16
//!   bits and every other site at most 16: other `--query-pow` or
//!   `--max-grinding` values exit with status 2. C's calculator is not
//!   reviewed yet: its rows are provisional. No row of C below 128.00
//!   composed bits is proven, written as feasible or printed
//!   (`pq_bench::rows_c::check_level`): neither C's prover nor its verifier
//!   checks the level. `--markdown` prints its tables
//!   (`pq_bench::report_c`) next to the other candidates' committed CSVs,
//!   or, for a CSV of the mixed suites or of KB⁶, the CSVs `--peers` names
//!   (any of the five, restricted to its suites and extensions; one not
//!   named is said to be missing and its columns read “—”, provers A and A2
//!   on a CSV of KB⁶ alone are said not to take KB⁶); `--siblings` is
//!   refused.
//! - `--markdown` refuses (status 2) `--before`, `--fri-recheck` and
//!   `--stir-recheck` with a prover whose tables do not use them: the first is
//!   prover A's, on a CSV of the four suites other than
//!   `2026-12-09-prover-a-matrix`, the second B-STIR's and B-WHIR's, the third
//!   B-WHIR's.
//! - `--dry-run` (every prover) also prints, per phase, the rows the run
//!   builds: proven (feasible or baseline) and not.
//! - A `--sections` value the chosen prover's run does not build
//!   (`pq_bench::spec::Section::of`) is an error naming its sections: the
//!   binary exits with status 2 before sizing any row.
//! - `--suites <list>` (`pq_bench::spec::SuiteExt::select`: suite names,
//!   both extensions of each, or `all`) builds every section of every
//!   prover on those suites: the main matrix, PoQ, the baseline and the
//!   model check (one suite per field, the first selected) on them, the
//!   grinding trade-off, the shape sweeps, the extended sweeps and their
//!   frontier on their main rows, the AIR optimization's rows if their suite
//!   is selected. Without it a run builds the four suites
//!   (`SuiteExt::ALL`): exactly the rows of the committed CSVs. A selection
//!   with a suite outside them (a mixed suite, `gl-rpo-p2` or `kb-rpo-p2`)
//!   needs a `--csv` of its own (not a committed CSV's stem), so that the
//!   committed CSVs keep the four suites' rows: the run, the wallet pass and
//!   `--markdown` exit with status 2 otherwise, as for an unknown suite name
//!   (the error lists the valid ones). The wallet pass measures the selected
//!   suites' rows of its CSV only, every row without `--suites`; `--repin`
//!   refuses it (status 2), as it does a CSV that holds another suite's rows,
//!   which it would drop; `--keys` ignores it (the keys name their
//!   suites), and a key of a mixed suite with `--csv` a committed CSV's
//!   stem exits with status 2 as well.
//! - `--suites kb6` selects the KoalaBear suites over KB⁶
//!   (`SuiteExt::SEXTIC`), alone or joined with suite names; no other name,
//!   `all` included, selects them. The extended sweep and its frontier run on
//!   each of the three (`rows_b::extended_suites`). They follow the mixed
//!   suites' rule of a `--csv` of their own, selected or named by `--keys`. KB⁶ is provers B's
//!   and C's alone: with `--prover a` or `a2`, a selection, a key or a CSV
//!   (`--markdown`) of it exits with status 2.
//! - `--markdown` on a CSV that holds rows of a mixed suite
//!   (`pq_bench::report_mixed`) prints the prover's tables with every
//!   comparator (prover A's for B-FRI; A's and B-FRI's for B-STIR; A's,
//!   B-FRI's and B-STIR's for B-WHIR) restricted to the CSV's suites and
//!   extensions, and read from the other provers' CSVs of those suites that
//!   `--peers <prover>=<stem>,…` names (in `--out`), not from the committed
//!   CSVs of the four suites; a comparator `--peers` does not name, or a
//!   stem whose CSV does not exist, exits with status 2 before anything is
//!   printed, as does `--peers` on a CSV of the four suites. The first-fold
//!   tables are sized on `--suites`, by default the CSV's suites. With
//!   `a2=<stem>` among the peers of prover A or B, it adds the prover next to
//!   A2 (`pq_bench::report_a2::against`). It then
//!   adds each mixed suite next to its parents (`gl-rpo-p2`: `gl-rpo` and
//!   `gl-p2`; `kb-rpo-p2`: `kb-rpo` and `kb-p2`) on the same prover, from
//!   the prover's committed CSV: per statement, mixed suite and extension,
//!   regime and parent the smallest proof within the wallet budget of each,
//!   over the sections both suites hold, and per row of the CSV the parents'
//!   rows at the same parameters (bytes, four- and 16-thread prove times,
//!   one-thread verification). `--fri-recheck` and `--stir-recheck` apply to
//!   their rows of the CSV's suites; a CSV that re-measures none of the
//!   comparator's rows exits with status 2, as does `--before`. Prover A's
//!   tables of a mixed CSV are its wallet table and that section. A CSV of
//!   the four suites prints as before.
//! - `--markdown` on a CSV that holds KB⁶ rows prints the prover's tables as
//!   for the mixed suites. On a CSV of KB⁶ alone the comparators are the other
//!   candidates' CSVs of KB⁶ (B-FRI's for B-STIR; B-FRI's and B-STIR's for
//!   B-WHIR): provers A and A2 have none, naming them in `--peers` exits with
//!   status 2, and prover A's columns read "—". It then adds each suite over
//!   KB⁶ next to itself over KB⁵ and KB⁸ on the same prover
//!   (`pq_bench::report_mixed::siblings`), by the two tables of the mixed
//!   suites' parents. The rows over KB⁵ and KB⁸ are read from the CSV itself,
//!   from the CSV `--siblings <stem>` names (in `--out`) and from the prover's
//!   committed CSV, which holds none of `kb-rpo-p2`; a key that several hold
//!   is read from the first of them. The section names the files, with the
//!   rows read from each and those not used, and the suites and extensions
//!   that are in none of them. `--siblings` exits with status 2 on a CSV
//!   without a row over KB⁶, or naming a CSV with another prover's rows or
//!   without a row of the KB⁶ suites over KB⁵ or KB⁸.
//! - A CSV holds one prover's rows: a run, `--keys`, `--wallet` and `--repin`
//!   exit with status 2, writing nothing, on a CSV that holds a row of
//!   another prover than `--prover` (or no row of the matrix), and so does
//!   `--markdown` for its own CSV, for those of `--fri-recheck` (B-FRI's) and
//!   `--stir-recheck` (B-STIR's), and, on a CSV of the mixed suites or of KB⁶,
//!   for each peer's and for a needed peer that holds none of the CSV's suites
//!   and extensions (prover A2's tables say that a peer holds none).
//! - Every finished row appends one line to `target/pq-bench/progress.log`
//!   (`--progress <path>` elsewhere; `tail -f` to follow a run): phase,
//!   count, row, bytes, prove times (both generators), elapsed time, the
//!   phase's ETA and the whole run's.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

use pq_bench::cpus::{cpus_string, parse_cpus, performance_cores, pin_to};
use pq_bench::fast_report;
use pq_bench::progress::{Done, Progress, phase_label};
use pq_bench::report_a2::{self, Peer};
use pq_bench::rows::{self, MAX_GRINDING, QUERY_POW, TOP};
use pq_bench::rows_a2::{self, A2Row, A2Shapes};
use pq_bench::rows_b::{self, BInstances, BRow};
use pq_bench::rows_c::{self, CCircuits, CRow};
use pq_bench::spec::{Prover, SuiteExt};
use pq_bench::table::{self, Csv, GeneratorRun, Record};
use pq_bench::{Instances, MatrixRow, Measured, Row, Section, Spec, measure};
use pq_bench::{rows_stir, rows_whir};
use pq_prover::BulkRng;

/// The AIR-version-1 matrix: the markdown's source and the AIR
/// optimization's row picker; never written.
const MATRIX_STEM: &str = "2026-12-09-prover-a-matrix";
const AIR_OPT_STEM: &str = "2026-12-09-prover-a-air-opt";
/// The CSV a run writes by default.
const FAST_STEM: &str = fast_report::CSV_STEM;

struct Args {
    /// `--prover`: A (default), A2 (`a2`), B with FRI (`b-fri`), B with STIR
    /// (`b-stir`), B with WHIR (`b-whir`) or C (`c`).
    prover: Prover,
    out: PathBuf,
    csv: String,
    /// Whether `--csv` was given.
    csv_set: bool,
    child_timeout: u64,
    query_pow: usize,
    max_grinding: usize,
    reps: usize,
    sections: BTreeSet<Section>,
    /// Whether `--sections` was given.
    sections_set: bool,
    /// `--suites`: the suites and extensions selected (`SuiteExt::select`);
    /// `None`: the row sets' default, `SuiteExt::ALL`, and every row of the
    /// CSV for the wallet pass.
    suites: Option<Vec<SuiteExt>>,
    keys: Vec<String>,
    phase: String,
    pool_cpus: Option<Vec<usize>>,
    /// Whether `--pool-cpus` was given.
    pool_cpus_set: bool,
    one_cpus: Option<Vec<usize>>,
    pool_only: bool,
    wallet: bool,
    skip_over_budget: bool,
    dry_run: bool,
    markdown: bool,
    /// `--repin <csv>`: the CSV to re-pin on the current calculator.
    repin: Option<PathBuf>,
    /// `--before <csv>`: the CSV before the re-pin, for `--markdown`.
    before: Option<PathBuf>,
    /// `--fri-recheck <csv>`: B-FRI's headline rows measured again, for
    /// B-STIR's `--markdown`.
    fri_recheck: Option<PathBuf>,
    /// `--stir-recheck`: a re-measurement of some of B-STIR's rows (B-WHIR's
    /// `--markdown`).
    stir_recheck: Option<PathBuf>,
    /// `--peers <prover>=<stem>,…`: the comparators' CSVs (in `--out`) of
    /// `--markdown` on a CSV of the mixed suites.
    peers: Vec<(Prover, String)>,
    /// `--siblings <stem>`: a CSV of the prover's (in `--out`) with rows over
    /// KB⁵ and KB⁸, for `--markdown` on a CSV of KB⁶.
    siblings: Option<String>,
    child: Option<String>,
    rng: BulkRng,
    pin: Option<Vec<usize>>,
    progress: PathBuf,
}

fn args() -> Args {
    let mut a = Args {
        prover: Prover::A,
        out: PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks"),
        csv: FAST_STEM.to_string(),
        csv_set: false,
        child_timeout: 1800,
        query_pow: QUERY_POW,
        max_grinding: MAX_GRINDING,
        reps: 3,
        sections: Section::A.into_iter().collect(),
        sections_set: false,
        suites: None,
        keys: Vec::new(),
        phase: "keys".to_string(),
        pool_cpus: performance_cores(),
        pool_cpus_set: false,
        one_cpus: performance_cores(),
        pool_only: false,
        wallet: false,
        skip_over_budget: false,
        dry_run: false,
        markdown: false,
        repin: None,
        before: None,
        fri_recheck: None,
        stir_recheck: None,
        peers: Vec::new(),
        siblings: None,
        child: None,
        rng: BulkRng::CounterPoseidon2,
        pin: None,
        progress: PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/pq-bench/progress.log"),
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().unwrap_or_else(|| panic!("{flag}: missing value"));
        match flag.as_str() {
            "--prover" => {
                let v = value();
                a.prover = Prover::from_name(&v).unwrap_or_else(|| panic!("--prover: {v}"));
            }
            "--out" => a.out = PathBuf::from(value()),
            "--csv" => {
                a.csv = value();
                a.csv_set = true;
            }
            "--child-timeout" => {
                a.child_timeout = value().parse().expect("--child-timeout: seconds");
            }
            "--query-pow" => a.query_pow = value().parse().expect("--query-pow: bits"),
            "--max-grinding" => a.max_grinding = value().parse().expect("--max-grinding: bits"),
            "--reps" => a.reps = value().parse().expect("--reps: a count"),
            "--sections" => {
                a.sections_set = true;
                a.sections = value()
                    .split(',')
                    .map(|s| Section::from_name(s).unwrap_or_else(|| panic!("section {s}")))
                    .collect();
            }
            "--suites" => match SuiteExt::select(&value()) {
                Ok(suites) => a.suites = Some(suites),
                Err(e) => {
                    eprintln!("error: {e}");
                    std::process::exit(2);
                }
            },
            "--keys" => a.keys = value().split(',').map(str::to_string).collect(),
            "--phase" => a.phase = value(),
            "--pool-cpus" => {
                let v = value();
                a.pool_cpus_set = true;
                a.pool_cpus = if v == "all" {
                    None
                } else {
                    Some(parse_cpus(&v).unwrap_or_else(|| panic!("--pool-cpus: {v}")))
                };
            }
            "--one-cpus" => {
                let v = value();
                a.one_cpus = if v == "all" {
                    None
                } else {
                    Some(parse_cpus(&v).unwrap_or_else(|| panic!("--one-cpus: {v}")))
                };
            }
            "--pool-only" => a.pool_only = true,
            "--wallet" => a.wallet = true,
            "--skip-over-budget" => a.skip_over_budget = true,
            "--dry-run" => a.dry_run = true,
            "--markdown" => a.markdown = true,
            "--repin" => a.repin = Some(PathBuf::from(value())),
            "--before" => a.before = Some(PathBuf::from(value())),
            "--fri-recheck" => a.fri_recheck = Some(PathBuf::from(value())),
            "--stir-recheck" => a.stir_recheck = Some(PathBuf::from(value())),
            "--peers" => match parse_peers(&value()) {
                Ok(peers) => a.peers = peers,
                Err(e) => {
                    eprintln!("error: {e}");
                    std::process::exit(2);
                }
            },
            "--siblings" => a.siblings = Some(value()),
            "--child" => a.child = Some(value()),
            "--rng" => {
                let v = value();
                a.rng = BulkRng::from_name(&v).unwrap_or_else(|| panic!("--rng: {v}"));
            }
            "--pin" => {
                let v = value();
                a.pin = Some(parse_cpus(&v).unwrap_or_else(|| panic!("--pin: {v}")));
            }
            "--progress" => a.progress = PathBuf::from(value()),
            _ => panic!(
                "unknown flag {flag} (--prover, --out, --csv, --query-pow, --max-grinding, --reps, \
                 --sections, --suites, --keys, --phase, --pool-cpus, --one-cpus, --pool-only, --wallet, \
                 --skip-over-budget, --child-timeout, --dry-run, --markdown, --before, \
                 --fri-recheck, --stir-recheck, --peers, --siblings, --repin, --progress)"
            ),
        }
    }
    match a.prover {
        Prover::A2 => {
            if !a.csv_set {
                a.csv = rows_a2::A2_CSV_STEM.to_string();
            }
            if !a.sections_set {
                a.sections = Section::of(Prover::A2).iter().copied().collect();
            }
        }
        Prover::BFri => {
            if !a.csv_set {
                a.csv = rows_b::CSV_STEM.to_string();
            }
            if !a.sections_set {
                a.sections = Section::FRI.into_iter().collect();
            }
        }
        Prover::BStir => {
            if !a.csv_set {
                a.csv = rows_stir::STIR_CSV_STEM.to_string();
            }
            if !a.sections_set {
                a.sections = Section::STIR.into_iter().collect();
            }
        }
        Prover::BWhir => {
            if !a.csv_set {
                a.csv = rows_whir::WHIR_CSV_STEM.to_string();
            }
            if !a.sections_set {
                a.sections = Section::WHIR.into_iter().collect();
            }
        }
        Prover::C => {
            if !a.csv_set {
                a.csv = rows_c::C_CSV_STEM.to_string();
            }
            if !a.sections_set {
                a.sections = Section::C.into_iter().collect();
            }
            // C's tuner has its own budgets, which no flag changes.
            use pq_security::prover_c::{TUNE_MAX_GRINDING, TUNE_QUERY_POW};
            if (a.query_pow, a.max_grinding) != (TUNE_QUERY_POW, TUNE_MAX_GRINDING) {
                eprintln!(
                    "error: --query-pow, --max-grinding: prover C's tuner grinds the queries at {TUNE_QUERY_POW} bits and every other site at most {TUNE_MAX_GRINDING}"
                );
                std::process::exit(2);
            }
        }
        Prover::A => {}
    }
    // A section the prover's run does not build is an error, not ignored.
    if let Err(e) = Section::check_for(a.prover, a.sections.iter().copied()) {
        eprintln!("error: {e}");
        std::process::exit(2);
    }
    // KB⁶ is provers B's and C's alone, whichever of the run and the key names A or A2.
    let of_keys = a.keys.iter().filter_map(|k| Spec::from_key(k));
    let refused = a
        .suites
        .iter()
        .flatten()
        .map(|s| (a.prover, *s))
        .chain(of_keys.flat_map(|s| [(a.prover, s.suite_ext), (s.prover, s.suite_ext)]))
        .find_map(|(prover, s)| prover.check_takes(s).err());
    if let Some(e) = refused {
        eprintln!("error: {e}");
        std::process::exit(2);
    }
    // The committed CSVs hold the four suites' rows: a run on another suite
    // names a CSV of its own.
    if let Some(suites) = &a.suites
        && (!a.csv_set || is_committed(&a.csv))
        && a.keys.is_empty()
        && let Some(other) = suites.iter().find(|s| !SuiteExt::ALL.contains(s))
    {
        eprintln!(
            "error: --suites: {} needs --csv <stem> of its own (the committed CSV {} holds the rows of {} over GL³, GL⁵, KB⁵ and KB⁸)",
            suite_outside(*other),
            a.csv,
            SuiteExt::ALL
                .iter()
                .map(|s| s.suite())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect::<Vec<_>>()
                .join(", ")
        );
        std::process::exit(2);
    }
    // `--keys` names its rows' suites: a key of another suite never lands
    // in a committed CSV either.
    if a.csv_set
        && is_committed(&a.csv)
        && let Some(key) = a
            .keys
            .iter()
            .find(|k| Spec::from_key(k).is_some_and(|s| !SuiteExt::ALL.contains(&s.suite_ext)))
    {
        eprintln!(
            "error: --keys: {key} is a row of {}, which needs --csv <stem> of its own (the committed CSV {} holds the rows of the four suites over GL³, GL⁵, KB⁵ and KB⁸)",
            Spec::from_key(key).map_or("?".into(), |s| suite_outside(s.suite_ext)),
            a.csv
        );
        std::process::exit(2);
    }
    // A flag the prover's tables do not use is an error, not ignored.
    if a.markdown {
        for (flag, given, used_by) in [
            ("--before", a.before.is_some(), &[Prover::A][..]),
            (
                "--fri-recheck",
                a.fri_recheck.is_some(),
                &[Prover::BStir, Prover::BWhir],
            ),
            ("--stir-recheck", a.stir_recheck.is_some(), &[Prover::BWhir]),
        ] {
            if given && !used_by.contains(&a.prover) {
                eprintln!(
                    "error: {flag}: not used by the tables of {} (only by those of {})",
                    a.prover.name(),
                    used_by
                        .iter()
                        .map(|p| p.name())
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                std::process::exit(2);
            }
        }
        if a.before.is_some() && a.csv == MATRIX_STEM {
            eprintln!("error: --before: not used by the tables of {MATRIX_STEM}");
            std::process::exit(2);
        }
    }
    // A re-pin drops the rows the run no longer builds: on a selection, the
    // other suites' rows.
    if a.repin.is_some() && a.suites.is_some() {
        eprintln!("error: --repin re-pins the whole CSV: --suites is refused");
        std::process::exit(2);
    }
    if a.repin.is_some() && a.prover != Prover::A {
        eprintln!(
            "error: --repin re-pins prover A's CSV only, not {}'s",
            a.prover.name()
        );
        std::process::exit(2);
    }
    a
}

/// The name of a suite the committed CSVs do not hold: a mixed suite's, or,
/// over KB⁶, the suite's with its extension.
fn suite_outside(s: SuiteExt) -> String {
    if SuiteExt::SEXTIC.contains(&s) {
        s.label()
    } else {
        s.suite().to_string()
    }
}

/// The CSVs of the four suites (in `docs/benchmarks`), the committed ones
/// and prover C's, which its run writes there: a run on another suite never
/// writes to them. `tests/suites.rs` checks the list against the CSVs git
/// tracks there (the cost tables and the profiles hold no row of the
/// matrix: [`refuse_other_rows`] refuses them).
const COMMITTED_STEMS: [&str; 11] = [
    FAST_STEM,
    rows_a2::A2_CSV_STEM,
    rows_b::CSV_STEM,
    rows_stir::STIR_CSV_STEM,
    rows_whir::WHIR_CSV_STEM,
    rows_c::C_CSV_STEM,
    MATRIX_STEM,
    AIR_OPT_STEM,
    "2026-12-13-prover-b-fri-recheck",
    "2026-12-15-prover-b-fri-recheck",
    "2026-12-15-prover-b-stir-recheck",
];

/// Whether the file `--csv <csv>` names, whatever its directory, is one of
/// [`COMMITTED_STEMS`].
fn is_committed(csv: &str) -> bool {
    let name = std::path::Path::new(csv).file_name();
    COMMITTED_STEMS
        .iter()
        .any(|stem| name == Some(stem.as_ref()))
}

/// Exits with status 2 if `records`, those of the CSV `what` names, hold a
/// row that is not `prover`'s: another prover's, or no row of the matrix.
fn refuse_other_rows(what: &str, records: &[Record], prover: Prover) {
    let other = records
        .iter()
        .map(|r| r.get("key"))
        .find(|key| Spec::from_key(key).is_none_or(|s| s.prover != prover));
    if let Some(key) = other {
        eprintln!(
            "error: {what} holds a row that is not {}'s: {key:?}",
            prover.name()
        );
        std::process::exit(2);
    }
}

impl Args {
    /// The suites and extensions the row sets are built on: `--suites`, or
    /// `SuiteExt::ALL`.
    fn suites(&self) -> &[SuiteExt] {
        self.suites.as_deref().unwrap_or(&SuiteExt::ALL)
    }
}

fn main() {
    let mut a = args();
    if let Some(key) = &a.child {
        if let Some(cpus) = &a.pin {
            // Before anything starts a thread: rayon's workers inherit it.
            if let Err(e) = pin_to(cpus) {
                let result: Result<Measured, String> = Err(format!("{PIN_ERROR}{e}"));
                println!("{}", serde_json::to_string(&result).expect("serialize"));
                return;
            }
        }
        child(key, a.reps, a.rng);
        return;
    }
    if cfg!(debug_assertions) {
        eprintln!("warning: debug build; the matrix expects --release");
    }
    if a.markdown {
        markdown(&a);
        return;
    }
    if a.wallet {
        if !a.pool_cpus_set {
            a.pool_cpus = Some(table::WALLET_CPUS.to_vec());
        }
        if a.phase == "keys" {
            a.phase = "wallet-4t".to_string();
        }
        a.pool_only = true;
    }
    if !a.dry_run {
        for (what, cpus) in [("--pool-cpus", &a.pool_cpus), ("--one-cpus", &a.one_cpus)] {
            if let Some(cpus) = cpus {
                check_cpus(cpus).unwrap_or_else(|e| panic!("{what}: {e}"));
            }
        }
    }
    let csv = if a.wallet || (!a.keys.is_empty() && !a.csv_set) {
        pass_csv(&a)
    } else {
        a.out.join(format!("{}.csv", a.csv))
    };
    // Every CSV the run appends to or rewrites holds this prover's rows only:
    // another's have other columns, and a re-pin would drop them.
    let mut written = vec![csv.clone()];
    if a.wallet {
        written.push(a.out.join(format!("{}.csv", a.csv)));
    }
    written.extend(a.repin.clone());
    for path in &written {
        let records = table::read(path).expect("read the CSV");
        refuse_other_rows(&path.display().to_string(), &records, a.prover);
        // Nor does it build a row of a suite outside its selection: it would
        // drop it as one the run no longer builds.
        if a.repin.as_ref() == Some(path)
            && let Some(other) = pq_bench::report_mixed::suite_exts(&records)
                .into_iter()
                .find(|s| !a.suites().contains(s))
        {
            eprintln!(
                "error: --repin: {} holds rows of {}, which a re-pin does not build and would drop",
                path.display(),
                other.label()
            );
            std::process::exit(2);
        }
    }
    let mut run = Runner {
        csv,
        child_timeout: std::time::Duration::from_secs(a.child_timeout),
        reps: a.reps,
        dry_run: a.dry_run,
        pool_cpus: a.pool_cpus.clone(),
        one_cpus: a.one_cpus.clone(),
        pool_only: a.pool_only,
        records: Vec::new(),
        progress: Progress::open((!a.dry_run).then_some(a.progress.as_path())),
        flip: false,
    };
    run.reload();
    if !a.dry_run {
        eprintln!("progress: {}", a.progress.display());
    }
    match &run.pool_cpus {
        Some(cpus) => eprintln!(
            "pool: {} threads pinned to CPUs {}",
            cpus.len(),
            cpus_string(cpus)
        ),
        None => eprintln!("pool: rayon's default pool, unpinned"),
    }
    match &run.one_cpus {
        _ if run.pool_only => eprintln!("one thread: not measured (pool only)"),
        Some(cpus) => eprintln!("one thread: pinned to CPUs {}", cpus_string(cpus)),
        None => eprintln!("one thread: unpinned"),
    }
    if run.pool_only {
        run.progress.pool_label = Some(
            run.pool_cpus
                .as_ref()
                .map_or("pool".to_string(), |c| format!("{}t", c.len())),
        );
    }
    if a.prover == Prover::A2 {
        let shapes = A2Shapes::build();
        run_candidate(
            &a,
            &mut run,
            &|spec| rows_a2::evaluate(spec, shapes.get(spec.suite_ext, spec.statement)),
            || row_sets_a2(&a, &shapes),
            Some(rows_a2::calibration_keys),
        );
        return;
    }
    if a.prover == Prover::C {
        let circuits = CCircuits::new();
        run_candidate(
            &a,
            &mut run,
            &|spec| rows_c::evaluate(spec, circuits.get(spec.suite_ext, spec.statement)),
            || row_sets_c(&a, &circuits),
            None,
        );
        return;
    }
    if a.prover.is_b() {
        let instances = BInstances::build();
        run_candidate(
            &a,
            &mut run,
            &|spec| rows_b::evaluate(spec, instances.get(spec.suite_ext, spec.statement)),
            || row_sets_b(&a, &instances),
            match a.prover {
                Prover::BStir => Some(rows_stir::calibration_keys),
                Prover::BWhir => Some(rows_whir::calibration_keys),
                _ => None,
            },
        );
        return;
    }
    let instances = Instances::build();
    let eval = |spec: &Spec| -> Row {
        assert_eq!(spec.prover, Prover::A, "{}: not a prover-A key", spec.key());
        pq_bench::evaluate(spec, instances.get(spec.suite_ext, spec.statement))
    };
    if a.wallet {
        wallet(&a, &mut run, &eval);
        return;
    }
    if !a.keys.is_empty() {
        keys(&a, &mut run, &eval);
        return;
    }
    let sets = row_sets(&a, &instances);
    if let Some(path) = &a.repin {
        repin(&a, path, &instances, &sets, run.reps);
        return;
    }
    run_sets(&mut run, sets);
}

/// The CSV of a pass, in `target/pq-bench`: `<phase>.csv`, with prover A2's
/// and B's name before the phase. The wallet pass over a CSV that `--csv`
/// names has one of its own, `<phase>-<stem>-<directory>.csv`, where
/// `<directory>` is a hash of the CSV's directory ([`directory_hash`]): the
/// figures of a row measured for one CSV are never resumed into another.
fn pass_csv(a: &Args) -> PathBuf {
    let mut name = phase_label(a.prover, &a.phase).replace(' ', "-");
    if a.wallet && a.csv_set {
        let csv = a.out.join(format!("{}.csv", a.csv));
        let stem = csv.file_stem().unwrap_or_default().to_string_lossy();
        name += &format!("-{stem}-{:016x}", directory_hash(&csv));
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../target/pq-bench/{name}.csv"))
}

/// The 64-bit FNV-1a hash of the directory `file` is in, as an absolute path
/// without symbolic links or `..` (as written if there is no such
/// directory): the same for every way to name it, from run to run.
fn directory_hash(file: &std::path::Path) -> u64 {
    let directory = file.parent().unwrap_or(file);
    let directory = directory
        .canonicalize()
        .unwrap_or_else(|_| directory.to_path_buf());
    let bytes = directory.as_os_str().as_encoded_bytes();
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The calibration's row keys among the rows a run builds.
type CalibrationKeys<R> = fn(&[&R]) -> Vec<String>;

/// A run of prover A2 or of a prover-B candidate: the wallet pass, the rows
/// of `--keys`, or the phases of `sets`, rows sized by `evaluate`; a dry run
/// of the phases first prints the calibration's row keys, picked by
/// `calibration` among the rows the run builds.
fn run_candidate<R: MatrixRow>(
    a: &Args,
    run: &mut Runner,
    evaluate: &dyn Fn(&Spec) -> R,
    sets: impl FnOnce() -> Vec<(String, Set<R>)>,
    calibration: Option<CalibrationKeys<R>>,
) {
    let eval = |spec: &Spec| -> R {
        assert_eq!(
            spec.prover,
            a.prover,
            "{}: not a key of {}",
            spec.key(),
            a.prover.name()
        );
        evaluate(spec)
    };
    if a.wallet {
        wallet(a, run, &eval);
        return;
    }
    if !a.keys.is_empty() {
        keys(a, run, &eval);
        return;
    }
    let sets = sets();
    if run.dry_run
        && let Some(calibration) = calibration
    {
        let built: Vec<&R> = sets
            .iter()
            .flat_map(|(_, set)| built_rows(set, &run.records))
            .collect();
        let keys = calibration(&built);
        println!(
            "calibration ({} rows): --keys {} --phase calibration",
            keys.len(),
            keys.join(",")
        );
    }
    run_sets(run, sets);
}

/// `--keys` (module documentation): the named rows, as the phase `--phase`.
fn keys<R: MatrixRow>(a: &Args, run: &mut Runner, eval: &dyn Fn(&Spec) -> R) {
    let rows: Vec<R> = a
        .keys
        .iter()
        .map(|key| eval(&Spec::from_key(key).unwrap_or_else(|| panic!("a row key: {key}"))))
        .collect();
    run.progress.run_total(rows.len());
    run.all(&phase_label(a.prover, &a.phase), &rows);
    eprintln!("done: {}", run.csv.display());
}

/// Every phase of `sets`, in order; a dry run first prints each phase's
/// rows (those the run builds: the proven ones, feasible or baseline, and
/// the others).
fn run_sets<R: MatrixRow>(run: &mut Runner, sets: Vec<(String, Set<R>)>) {
    if run.dry_run {
        println!("| phase | rows | proven | not proven |");
        println!("|---|---:|---:|---:|");
        let mut total = [0; 3];
        for (phase, set) in &sets {
            let rows = built_rows(set, &run.records);
            let proven = rows.iter().filter(|r| r.status().is_proven()).count();
            let counts = [rows.len(), proven, rows.len() - proven];
            println!(
                "| {phase} | {} | {} | {} |",
                counts[0], counts[1], counts[2]
            );
            for (t, c) in total.iter_mut().zip(counts) {
                *t += c;
            }
        }
        println!("| total | {} | {} | {} |", total[0], total[1], total[2]);
    }
    let total = sets.iter().map(|(_, set)| set.len()).sum();
    run.progress.run_total(total);
    let pending: usize = sets
        .iter()
        .map(|(_, set)| pending_rows(set, &run.records))
        .sum();
    run.progress.run_pending(pending);
    for (phase, set) in &sets {
        match set {
            Set::All(rows) => run.all(phase, rows),
            Set::Top(cells) => run.top(phase, cells),
        }
    }
    eprintln!("done: {}", run.csv.display());
}

/// Prover A2's phases, in order, for the sections of `a` (`rows_a2`), each
/// tagged `a2 <section>`.
fn row_sets_a2(a: &Args, shapes: &A2Shapes) -> Vec<(String, Set<A2Row>)> {
    let suites = a.suites();
    let main = rows_a2::main_rows(shapes, suites, a.query_pow, a.max_grinding);
    // The other sections are built on the main table's budgets, as A's.
    let main16 = if (a.query_pow, a.max_grinding) == (QUERY_POW, MAX_GRINDING) {
        main.clone()
    } else {
        rows_a2::main_rows(shapes, suites, QUERY_POW, MAX_GRINDING)
    };
    let has = |s: Section| a.sections.contains(&s);
    let cells = if has(Section::FriShape) || has(Section::FriExtended) {
        rows_a2::fri_cells(shapes, &main16)
    } else {
        Vec::new()
    };
    let ranked = |cells: &[rows_b::BFriCell<A2Row>]| {
        Set::Top(cells.iter().map(|c| c.ranked.clone()).collect())
    };
    let mut sets = Vec::new();
    for &section in Section::of(Prover::A2).iter().filter(|s| has(**s)) {
        let mut push = |name: &str, set| sets.push((phase_label(Prover::A2, name), set));
        match section {
            Section::Main => push("main", Set::All(main.clone())),
            Section::Poq => push("poq", Set::All(rows_a2::poq_rows(shapes, suites))),
            Section::Baseline => {
                push("baseline", Set::All(rows_a2::baseline_rows(shapes, suites)));
            }
            Section::Grinding => {
                push(
                    "grinding",
                    Set::All(rows_a2::grinding_rows(shapes, &main16)),
                );
            }
            Section::FriShape => push("fri-shape", ranked(&cells)),
            Section::ModelCheck => push(
                "model-check",
                Set::All(rows_a2::model_check_rows(shapes, suites)),
            ),
            Section::FriExtended => {
                let extended = rows_a2::fri_extended_cells(shapes, &main16, &cells);
                push("fri-extended", ranked(&extended));
                // The frontier within A's search range (rows of the extended
                // section; a shape already among a cell's top ones is
                // resumed).
                let frontier = extended.iter().flat_map(|c| c.frontier.clone()).collect();
                push("frontier", Set::All(frontier));
            }
            _ => unreachable!("not a section of prover A2"),
        }
    }
    sets
}

/// Prover B's phases, in order, for the candidate and the sections of `a`
/// (`rows_b`, and STIR's and WHIR's own sweeps `rows_stir`, `rows_whir`),
/// each tagged by the candidate (`b-fri main`, `b-stir main`, `b-whir
/// main`).
fn row_sets_b(a: &Args, instances: &BInstances) -> Vec<(String, Set<BRow>)> {
    let prover = a.prover;
    let has = |s: Section| a.sections.contains(&s);
    let suites = a.suites();
    let main = rows_b::main_rows(instances, prover, suites, a.query_pow, a.max_grinding);
    // The other sections are built on the main table's budgets, as A's.
    let main16 = if (a.query_pow, a.max_grinding) == (QUERY_POW, MAX_GRINDING) {
        main.clone()
    } else {
        rows_b::main_rows(instances, prover, suites, QUERY_POW, MAX_GRINDING)
    };
    let tag = |s: Section| phase_label(prover, s.name());
    let ranked = |cells: &[rows_b::BFriCell]| -> Vec<Vec<BRow>> {
        cells.iter().map(|c| c.ranked.clone()).collect()
    };
    let mut sets = Vec::new();
    if has(Section::Main) {
        sets.push((tag(Section::Main), Set::All(main.clone())));
    }
    if has(Section::Poq) {
        sets.push((
            tag(Section::Poq),
            Set::All(rows_b::poq_rows(instances, prover, suites)),
        ));
    }
    if has(Section::Baseline) {
        sets.push((
            tag(Section::Baseline),
            Set::All(rows_b::baseline_rows(instances, prover, suites)),
        ));
    }
    if has(Section::Grinding) {
        sets.push((
            tag(Section::Grinding),
            Set::All(rows_b::grinding_rows(instances, &main16)),
        ));
    }
    if prover == Prover::BWhir {
        let cells = if has(Section::WhirShape) || has(Section::WhirExtended) {
            rows_whir::whir_cells(instances, &main16)
        } else {
            Vec::new()
        };
        if has(Section::WhirShape) {
            sets.push((tag(Section::WhirShape), Set::Top(ranked(&cells))));
        }
        if has(Section::ModelCheck) {
            sets.push((
                tag(Section::ModelCheck),
                Set::All(rows_whir::model_check_rows(instances, suites)),
            ));
        }
        if has(Section::WhirExtended) {
            let extended = rows_whir::whir_extended_cells(instances, &main16, &cells);
            sets.push((tag(Section::WhirExtended), Set::Top(ranked(&extended))));
            // The frontier within A's search range (rows of the extended
            // section; a shape already among a cell's top ones is resumed).
            let frontier: Vec<BRow> = extended.iter().flat_map(|c| c.frontier.clone()).collect();
            sets.push((phase_label(prover, "frontier"), Set::All(frontier)));
        }
        return sets;
    }
    if prover == Prover::BStir {
        let cells = if has(Section::StirShape) || has(Section::StirExtended) {
            rows_stir::stir_cells(instances, &main16)
        } else {
            Vec::new()
        };
        if has(Section::StirShape) {
            sets.push((tag(Section::StirShape), Set::Top(ranked(&cells))));
        }
        if has(Section::ModelCheck) {
            sets.push((
                tag(Section::ModelCheck),
                Set::All(rows_stir::model_check_rows(instances, suites)),
            ));
        }
        if has(Section::StirExtended) {
            let extended = rows_stir::stir_extended_cells(instances, &main16, &cells);
            sets.push((tag(Section::StirExtended), Set::Top(ranked(&extended))));
            // The frontier within A's search range (rows of the extended
            // section; a shape already among a cell's top ones is resumed).
            let frontier: Vec<BRow> = extended.iter().flat_map(|c| c.frontier.clone()).collect();
            sets.push((phase_label(prover, "frontier"), Set::All(frontier)));
        }
        return sets;
    }
    let cells = if has(Section::FriShape) || has(Section::FriExtended) {
        rows_b::fri_cells(instances, &main16)
    } else {
        Vec::new()
    };
    if has(Section::FriShape) {
        sets.push((tag(Section::FriShape), Set::Top(ranked(&cells))));
    }
    if has(Section::FriExtended) {
        let extended = rows_b::fri_extended_cells(instances, &main16, &cells);
        sets.push((tag(Section::FriExtended), Set::Top(ranked(&extended))));
        // The frontier within A's search range (rows of the extended
        // section; a shape already among a cell's top ones is resumed).
        let frontier: Vec<BRow> = extended.iter().flat_map(|c| c.frontier.clone()).collect();
        sets.push((phase_label(prover, "frontier"), Set::All(frontier)));
    }
    sets
}

/// Prover C's phases, in order, for the sections of `a` (`rows_c`), each
/// tagged `c <section>`.
fn row_sets_c(a: &Args, circuits: &CCircuits) -> Vec<(String, Set<CRow>)> {
    let suites = a.suites();
    let mut sets = Vec::new();
    for &section in Section::of(Prover::C)
        .iter()
        .filter(|s| a.sections.contains(s))
    {
        let rows = match section {
            Section::Main => rows_c::main_rows(circuits, suites),
            Section::Poq => rows_c::poq_rows(circuits, suites),
            Section::CExtended => rows_c::extended_rows(circuits, suites),
            _ => unreachable!("not a section of prover C"),
        };
        sets.push((phase_label(Prover::C, section.name()), Set::All(rows)));
    }
    sets
}

/// One phase's rows: every row, or the top [`TOP`] buildable shapes of
/// every cell (each cell's ranked rows).
#[derive(Clone)]
enum Set<R> {
    All(Vec<R>),
    Top(Vec<Vec<R>>),
}

impl<R: MatrixRow> Set<R> {
    /// The rows the run announces.
    fn len(&self) -> usize {
        match self {
            Self::All(rows) => rows.len(),
            Self::Top(cells) => cells.iter().map(|c| c.len().min(TOP)).sum(),
        }
    }
}

/// The ranked rows of A's FRI shape cells.
fn ranked(cells: Vec<rows::FriCell>) -> Vec<Vec<Row>> {
    cells.into_iter().map(|c| c.ranked).collect()
}

/// The run's phases, in order, for the sections of `a` (module
/// documentation).
fn row_sets(a: &Args, instances: &Instances) -> Vec<(String, Set<Row>)> {
    let has = |s: Section| a.sections.contains(&s);
    let suites = a.suites();
    let main = rows::main_rows(instances, suites, a.query_pow, a.max_grinding);
    // The other sections are built on the main table's budgets.
    let main16 = if (a.query_pow, a.max_grinding) == (QUERY_POW, MAX_GRINDING) {
        main.clone()
    } else {
        rows::main_rows(instances, suites, QUERY_POW, MAX_GRINDING)
    };
    let cells = if has(Section::FriShape) || has(Section::FriExtended) {
        rows::fri_cells(instances, &main16)
    } else {
        Vec::new()
    };
    let mut sets = Vec::new();
    if has(Section::Main) {
        sets.push(("main".into(), Set::All(main.clone())));
    }
    if has(Section::Poq) {
        sets.push(("poq".into(), Set::All(rows::poq_rows(instances, suites))));
    }
    if has(Section::Baseline) {
        sets.push((
            "baseline".into(),
            Set::All(rows::baseline_rows(instances, suites)),
        ));
    }
    if has(Section::Grinding) {
        sets.push((
            "grinding".into(),
            Set::All(rows::grinding_rows(instances, &main16)),
        ));
    }
    if has(Section::FriShape) {
        sets.push(("fri-shape".into(), Set::Top(ranked(cells.clone()))));
    }
    if has(Section::ModelCheck) {
        sets.push((
            "model-check".into(),
            Set::All(rows::model_check_rows(instances, suites)),
        ));
    }
    if has(Section::FriExtended) {
        let extended = rows::fri_extended_cells(instances, &main16, &cells);
        sets.push(("fri-extended".into(), Set::Top(ranked(extended))));
    }
    if has(Section::AirOpt) {
        let v1 = table::read(&a.out.join(format!("{MATRIX_STEM}.csv")))
            .expect("read the AIR-version-1 matrix CSV");
        // Its configurations are picked among the four suites' (kb-rpo,
        // gl-rpo): kept if selected.
        let mut rows = rows::air_opt_rows(instances, &v1);
        rows.retain(|r| suites.contains(&r.spec.suite_ext));
        sets.push(("air-opt".into(), Set::All(rows)));
    }
    sets
}

/// The rows of `set` a run over `records` (the CSV) proves or records: every
/// row, or per cell the ranked shapes up to the [`TOP`]-th one not
/// recorded unbuildable (a row not yet recorded counts as buildable).
fn built_rows<'s, R: MatrixRow>(set: &'s Set<R>, records: &[Record]) -> Vec<&'s R> {
    match set {
        Set::All(rows) => rows.iter().collect(),
        Set::Top(cells) => {
            let mut out = Vec::new();
            for cell in cells {
                let mut buildable = 0;
                for row in cell {
                    if buildable == TOP {
                        break;
                    }
                    out.push(row);
                    let key = row.spec().key();
                    let unbuildable = records
                        .iter()
                        .any(|r| r.get("key") == key && r.get("status") == "unbuildable");
                    if !unbuildable {
                        buildable += 1;
                    }
                }
            }
            out
        }
    }
}

/// The record of `key` in `records`.
fn find<'r>(records: &'r [Record], key: &str) -> Option<&'r Record> {
    records.iter().find(|r| r.get("key") == key)
}

/// The rows of `set` left to do against `records` ([`table::is_done`]).
fn pending_rows<R: MatrixRow>(set: &Set<R>, records: &[Record]) -> usize {
    built_rows(set, records)
        .into_iter()
        .filter(|row| !find(records, &row.spec().key()).is_some_and(|r| table::is_done(r, *row)))
        .count()
}

/// Each generator's children's milliseconds for a row measured as `r`
/// (its one-thread children unless `pool_only`, then its pool children: a
/// warm-up and `reps` proofs), with the setup and 0.7 s per child.
fn measure_ms(r: &Record, reps: usize, pool_only: bool) -> Option<f64> {
    let mut ms = 0.0;
    for g in ["ctr", "chacha"] {
        let one = r.num(&format!("prove_ms_1t_{g}")).or(r.num("prove_ms_1t"));
        let pool = r
            .num(&format!("prove_ms_pool_{g}"))
            .or(r.num("prove_ms_pool"))?;
        let setup = r.num("setup_ms").unwrap_or_default() + 700.0;
        if !pool_only {
            ms += one? + setup;
        }
        ms += (reps + 1) as f64 * pool + setup;
    }
    Some(ms)
}

/// `--repin <csv>` (module documentation): re-pins the CSV on the current
/// calculator, keeps the rows the run builds, and prints per section what
/// changed and the estimated time to measure the rows left, then of the
/// wallet pass over them; with `--dry-run`, writes nothing.
fn repin(
    a: &Args,
    path: &std::path::Path,
    instances: &Instances,
    sets: &[(String, Set<Row>)],
    reps: usize,
) {
    let original = table::read(path).expect("read the CSV to re-pin");
    let plan = pq_bench::repin::repin(&original, instances);
    let all = plan.records(&original, |_| true);
    let built: Vec<&Row> = sets
        .iter()
        .flat_map(|(_, set)| built_rows(set, &all))
        .collect();
    let built_keys: BTreeSet<String> = built.iter().map(|r| r.spec.key()).collect();
    let section_of = |key: &str| Spec::from_key(key).map(|s| s.section);
    // The rows the run no longer builds are dropped (in the sections run).
    let kept = plan.records(&original, |k| {
        built_keys.contains(k) || !section_of(k).is_some_and(|s| a.sections.contains(&s))
    });
    let changed: BTreeSet<String> = plan.changed.iter().map(|(r, _)| r.get("key")).collect();
    // The rows left: re-tuned and proven, or new; a row whose configuration
    // is measured under another key (or left before it) is copied.
    let mut configs: BTreeSet<[String; 4]> = kept
        .iter()
        .filter(|r| !r.get("bytes_mean").is_empty())
        .map(|r| ["statement", "suite", "ext", "params"].map(|c| r.get(c)))
        .collect();
    let similar = |row: &Row| -> Option<f64> {
        let s = row.spec;
        let near: Vec<f64> = original
            .iter()
            .filter(|r| {
                Spec::from_key(&r.get("key")).is_some_and(|o| {
                    (o.statement, o.suite_ext, o.log_blowup)
                        == (s.statement, s.suite_ext, s.log_blowup)
                })
            })
            .filter_map(|r| measure_ms(r, reps, s.section == Section::Grinding))
            .collect();
        (!near.is_empty()).then(|| near.iter().sum::<f64>() / near.len() as f64)
    };
    #[derive(Default)]
    struct Count {
        before: usize,
        after: usize,
        unchanged: usize,
        retuned: usize,
        not_proven: usize,
        dropped: usize,
        new: usize,
        to_measure: usize,
        copies: usize,
        ms: f64,
        wallet_rows: usize,
        wallet_ms: f64,
    }
    let mut counts = std::collections::BTreeMap::<String, Count>::new();
    for r in &original {
        let c = counts.entry(r.get("section")).or_default();
        c.before += 1;
        if !kept.iter().any(|k| k.get("key") == r.get("key")) {
            c.dropped += 1;
        }
    }
    for r in &kept {
        let c = counts.entry(r.get("section")).or_default();
        c.after += 1;
        if changed.contains(&r.get("key")) {
            if r.get("status") == "infeasible" {
                c.not_proven += 1;
            } else {
                c.retuned += 1;
            }
        } else {
            c.unchanged += 1;
        }
    }
    for row in &built {
        let key = row.spec.key();
        let rec = find(&kept, &key);
        if rec.is_some_and(|r| table::is_done(r, *row)) || !row.status.is_proven() {
            if rec.is_none() {
                counts
                    .entry(row.spec.section.name().to_string())
                    .or_default()
                    .new += 1;
            }
            continue;
        }
        let c = counts
            .entry(row.spec.section.name().to_string())
            .or_default();
        if rec.is_none() {
            c.new += 1;
        }
        let fresh = table::record(row, None, None);
        if !configs.insert(["statement", "suite", "ext", "params"].map(|col| fresh.get(col))) {
            c.copies += 1;
            continue;
        }
        c.to_measure += 1;
        let pool_only = row.spec.section == Section::Grinding;
        let old = find(&original, &key);
        let ms = old
            .and_then(|o| measure_ms(o, reps, pool_only))
            .or_else(|| similar(row))
            .unwrap_or(60_000.0);
        c.ms += ms;
        // The wallet pass: the pool children alone on four threads, unless
        // skipped as over twice the budget (`--skip-over-budget`).
        let mut est = old.cloned().unwrap_or_default();
        est.set("statement", fresh.get("statement"));
        if !table::over_budget_estimate(&est) {
            let four = old
                .and_then(|o| o.num("prove_ms_4t"))
                .or_else(|| old.and_then(|o| o.num("prove_ms_1t")).map(|t| t / 3.6))
                .or_else(|| old.and_then(|o| o.num("prove_ms_pool")).map(|t| t * 4.0))
                .unwrap_or(ms / 20.0);
            c.wallet_rows += 1;
            c.wallet_ms += 2.0
                * ((reps + 1) as f64 * four
                    + old.and_then(|o| o.num("setup_ms")).unwrap_or(0.0)
                    + 700.0);
        }
    }
    println!(
        "| section | rows before | rows after | unchanged | re-tuned, to measure | re-tuned, not proven | dropped | new | measured | copies | ETA h | wallet rows | wallet ETA h |"
    );
    println!("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
    let mut total = Count::default();
    for (section, c) in &counts {
        println!(
            "| {section} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {:.2} | {} | {:.2} |",
            c.before,
            c.after,
            c.unchanged,
            c.retuned,
            c.not_proven,
            c.dropped,
            c.new,
            c.to_measure,
            c.copies,
            c.ms / 3.6e6,
            c.wallet_rows,
            c.wallet_ms / 3.6e6
        );
        total.before += c.before;
        total.after += c.after;
        total.unchanged += c.unchanged;
        total.retuned += c.retuned;
        total.not_proven += c.not_proven;
        total.dropped += c.dropped;
        total.new += c.new;
        total.to_measure += c.to_measure;
        total.copies += c.copies;
        total.ms += c.ms;
        total.wallet_rows += c.wallet_rows;
        total.wallet_ms += c.wallet_ms;
    }
    println!(
        "| total | {} | {} | {} | {} | {} | {} | {} | {} | {} | {:.2} | {} | {:.2} |",
        total.before,
        total.after,
        total.unchanged,
        total.retuned,
        total.not_proven,
        total.dropped,
        total.new,
        total.to_measure,
        total.copies,
        total.ms / 3.6e6,
        total.wallet_rows,
        total.wallet_ms / 3.6e6
    );
    if a.dry_run {
        eprintln!("dry run: {} not written", path.display());
        return;
    }
    table::write(path, &kept).expect("rewrite the CSV");
    eprintln!("re-pinned: {} ({} rows)", path.display(), kept.len());
}

/// The wallet pass (module documentation): measures the CSV's own measured
/// rows by the pool child alone into the runner's CSV, then merges them into
/// the CSV.
fn wallet<R: MatrixRow>(a: &Args, run: &mut Runner, eval: &dyn Fn(&Spec) -> R) {
    let main_csv = a.out.join(format!("{}.csv", a.csv));
    let mut records = table::read(&main_csv).expect("read the CSV");
    // The rows the run measured itself that have no four-thread figures
    // yet (all of them on a fresh CSV; after a re-pin, those measured
    // again), of the suites of `--suites` if given.
    let selected = |r: &Record| {
        a.suites.as_ref().is_none_or(|suites| {
            Spec::from_key(&r.get("key")).is_some_and(|s| suites.contains(&s.suite_ext))
        })
    };
    let measured: Vec<&Record> = records
        .iter()
        .filter(|r| {
            !r.get("bytes_mean").is_empty()
                && r.get("measured_as").is_empty()
                && r.get("prove_ms_4t").is_empty()
                && r.get("within_budget").is_empty()
                && selected(r)
        })
        .collect();
    let (skipped, kept): (Vec<&Record>, Vec<&Record>) = measured
        .into_iter()
        .partition(|r| a.skip_over_budget && table::over_budget_estimate(r));
    // Each generator's pool child makes a warm-up and `reps` proofs. The
    // estimate takes four threads at one thread's time over 3.6 (a
    // six-row calibration measured 3.4 to 4.1; the pool's time scaled by
    // the threads for the grinding trade-off's rows, which have none), plus
    // the setup and 0.7 s per child.
    let threads = run.pool_cpus.as_ref().map_or(16, Vec::len) as f64;
    let estimate: f64 = kept
        .iter()
        .map(|r| {
            let four = r
                .num("prove_ms_1t")
                .map(|t| t / 3.6_f64.min(threads))
                .or_else(|| r.num("prove_ms_pool").map(|t| t * 16.0 / threads))
                .unwrap_or_default();
            2.0 * ((a.reps + 1) as f64 * four + r.num("setup_ms").unwrap_or_default() + 700.0)
        })
        .sum();
    eprintln!(
        "wallet pass: {} rows to measure ({} skipped as over twice the budget), \
         estimated {:.1} h; into {}",
        kept.len(),
        skipped.len(),
        estimate / 3.6e6,
        run.csv.display()
    );
    let rows: Vec<R> = kept
        .iter()
        .map(|r| {
            let key = r.get("key");
            eval(&Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}")))
        })
        .collect();
    if run.dry_run {
        return;
    }
    run.progress.run_total(rows.len());
    run.progress
        .run_pending(pending_rows(&Set::All(rows.clone()), &run.records));
    run.all(&phase_label(a.prover, &a.phase), &rows);
    let pass = table::read(&run.csv).expect("read the pass's CSV");
    let merged = table::merge_wallet(&mut records, &pass, a.skip_over_budget);
    table::write(&main_csv, &records).expect("rewrite the CSV");
    eprintln!(
        "merged: {merged} records with four-thread times into {}",
        main_csv.display()
    );
}

/// The tables of the document of `--csv` (module documentation): the
/// 2026-12-10 document's by default, the AIR-version-1 document's with
/// `--csv 2026-12-09-prover-a-matrix`, B-FRI's, B-STIR's and B-WHIR's with
/// their `--prover`.
fn markdown(a: &Args) {
    let records = table::read(&a.out.join(format!("{}.csv", a.csv))).expect("read the CSV");
    let held = pq_bench::report_mixed::suite_exts(&records);
    if let Some(e) = held.iter().find_map(|s| a.prover.check_takes(*s).err()) {
        eprintln!("error: --markdown: {e}, whose rows {} holds", a.csv);
        std::process::exit(2);
    }
    refuse_other_rows(&format!("--csv: `{}.csv`", a.csv), &records, a.prover);
    for (flag, path, prover) in [
        ("--fri-recheck", &a.fri_recheck, Prover::BFri),
        ("--stir-recheck", &a.stir_recheck, Prover::BStir),
    ] {
        if let Some(path) = path {
            let rows = table::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            refuse_other_rows(&format!("{flag}: {}", path.display()), &rows, prover);
        }
    }
    if a.siblings.is_some() && !held.iter().any(|s| SuiteExt::SEXTIC.contains(s)) {
        eprintln!("error: --siblings: {} holds no row over KB⁶", a.csv);
        std::process::exit(2);
    }
    if a.prover == Prover::C {
        markdown_c(a, &records);
        return;
    }
    if pq_bench::report_mixed::is_mixed(&records) {
        markdown_mixed(a, &records);
        return;
    }
    if !a.peers.is_empty() {
        eprintln!(
            "error: --peers: {} holds no mixed suite's row, nor one over KB⁶; its comparators are the committed CSVs",
            a.csv
        );
        std::process::exit(2);
    }
    if a.prover == Prover::A2 {
        let peers = peers_of_a2(|prover| Csv::read(&committed_path(prover)));
        print!("{}", report_a2::markdown(&own_csv(a), &peers));
        return;
    }
    if a.prover == Prover::BWhir {
        let records = table::read(&a.out.join(format!("{}.csv", a.csv))).expect("read the CSV");
        // Prover A's, B-FRI's and B-STIR's committed CSVs, whatever `--out`
        // is.
        let read = |p: &Option<PathBuf>, what: &str| {
            p.as_ref()
                .map(|p| table::read(p).unwrap_or_else(|e| panic!("read the {what}: {e}")))
        };
        let fri_recheck = read(&a.fri_recheck, "B-FRI re-measurement");
        let stir_recheck = read(&a.stir_recheck, "B-STIR re-measurement");
        // The first-fold table: the size model's ranking of every shape of
        // WHIR's shape and extended cells, sized again here (nothing proven).
        let (shape, extended) = rows_whir::first_fold_cells(&BInstances::build(), a.suites());
        print!(
            "{}",
            pq_bench::report_whir::markdown_with(
                &records,
                Some(&committed(Prover::A)),
                &committed(Prover::BFri),
                &committed(Prover::BStir),
                fri_recheck.as_deref(),
                stir_recheck.as_deref(),
                Some((&shape, &extended)),
            )
        );
        return;
    }
    if a.prover == Prover::BStir {
        let records = table::read(&a.out.join(format!("{}.csv", a.csv))).expect("read the CSV");
        // Prover A's and B-FRI's committed CSVs, whatever `--out` is.
        let recheck = a
            .fri_recheck
            .as_ref()
            .map(|p| table::read(p).expect("read the B-FRI re-measurement"));
        // The first-fold table: the size model's ranking of every shape of
        // STIR's shape and extended cells, sized again here (nothing proven).
        let (shape, extended) = rows_stir::first_fold_cells(&BInstances::build(), a.suites());
        print!(
            "{}",
            pq_bench::report_stir::markdown_with(
                &records,
                Some(&committed(Prover::A)),
                &committed(Prover::BFri),
                recheck.as_deref(),
                Some((&shape, &extended)),
            )
        );
        return;
    }
    if a.prover == Prover::BFri {
        let records = table::read(&a.out.join(format!("{}.csv", a.csv))).expect("read the CSV");
        // Prover A's committed CSV, whatever `--out` is.
        print!(
            "{}",
            pq_bench::report_b::markdown(&records, &committed(Prover::A).records)
        );
        return;
    }
    if a.csv == MATRIX_STEM {
        markdown_v1(a);
        return;
    }
    let records = table::read(&a.out.join(format!("{}.csv", a.csv))).expect("read the CSV");
    println!(
        "## Wallet budget: the smallest proof that proves in time
"
    );
    print!("{}", fast_report::wallet_table(&records));
    if let Some(before) = &a.before {
        let before = table::read(before).expect("read the CSV before the re-pin");
        println!(
            "
## Calculator v2: rows re-tuned per section
"
        );
        print!("{}", fast_report::repin_counts(&before, &records));
        println!(
            "
## Calculator v2: before and after
"
        );
        print!(
            "{}",
            fast_report::before_after(&before, &records, &Instances::build())
        );
    }
}

/// The path of `prover`'s committed CSV of the four suites (in
/// `docs/benchmarks`, whatever `--out` is).
fn committed_path(prover: Prover) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../docs/benchmarks/{}.csv", prover.csv_stem()))
}

/// `prover`'s committed CSV ([`committed_path`]).
fn committed(prover: Prover) -> Csv {
    Csv::read(&committed_path(prover)).unwrap_or_else(|e| panic!("{e}"))
}

/// The CSV of `--csv`; without it, exits with status 2.
fn own_csv(a: &Args) -> Csv {
    Csv::read(&a.out.join(format!("{}.csv", a.csv))).unwrap_or_else(|e| {
        eprintln!("error: --markdown: {e}");
        std::process::exit(2);
    })
}

/// The provers A2's tables compare with, each with its CSV by `read`.
fn peers_of_a2(read: impl Fn(Prover) -> Result<Csv, String>) -> Vec<Peer> {
    Prover::ALL
        .into_iter()
        .filter(|p| *p != Prover::A2)
        .map(|prover| Peer {
            prover,
            csv: read(prover),
        })
        .collect()
}

/// `--peers <prover>=<stem>,…` (`a=…`, `a2=…`, `b-fri=…`, …): each prover
/// once, each stem non-empty.
fn parse_peers(list: &str) -> Result<Vec<(Prover, String)>, String> {
    let mut peers: Vec<(Prover, String)> = Vec::new();
    for item in list.split(',') {
        let Some((name, stem)) = item.split_once('=') else {
            return Err(format!("--peers: {item:?} is not <prover>=<stem>"));
        };
        let Some(prover) = Prover::ALL.into_iter().find(|p| p.name() == name.trim()) else {
            return Err(format!(
                "--peers: unknown prover {name:?} (valid: {})",
                Prover::ALL.map(Prover::name).join(", ")
            ));
        };
        let stem = stem.trim();
        if stem.is_empty() || peers.iter().any(|(p, _)| *p == prover) {
            return Err(format!("--peers: {item:?}: one non-empty stem per prover"));
        }
        peers.push((prover, stem.to_string()));
    }
    Ok(peers)
}

/// `--markdown` on a CSV of the mixed suites or of KB⁶ (module
/// documentation): the prover's tables with every comparator restricted to
/// the CSV's suites and extensions and read from the CSVs `--peers` names,
/// then each mixed suite next to its parents
/// (`pq_bench::report_mixed::parents`) from the prover's committed CSV, and
/// each suite over KB⁶ next to its siblings
/// (`pq_bench::report_mixed::siblings`). On a CSV of KB⁶ alone prover A is no
/// comparator. A missing or unknown peer, one without a row of the CSV's
/// suites and extensions, and a CSV with another prover's rows exit with
/// status 2 before anything is printed. Prover A2's tables take any of the others as
/// peers and say which they lack; A2 is an optional peer of the others.
fn markdown_mixed(a: &Args, records: &[Record]) {
    use pq_bench::report_mixed::{Source, of_suites, parents, siblings, suite_exts};
    if a.prover == Prover::A2 {
        markdown_mixed_a2(a);
        return;
    }
    let held = suite_exts(records);
    let kb6_only = held.iter().all(|s| SuiteExt::SEXTIC.contains(s));
    let needed: &[Prover] = match a.prover {
        Prover::C => unreachable!("markdown_c"),
        Prover::A | Prover::A2 => &[],
        Prover::BFri => &[Prover::A],
        Prover::BStir => &[Prover::A, Prover::BFri],
        Prover::BWhir => &[Prover::A, Prover::BFri, Prover::BStir],
    };
    // Prover A has no row of KB⁶ to compare.
    let needed: Vec<Prover> = needed
        .iter()
        .copied()
        .filter(|p| !(kb6_only && *p == Prover::A))
        .collect();
    if kb6_only
        && let Some(e) = a
            .peers
            .iter()
            .find_map(|(p, _)| p.check_takes(held[0]).err())
    {
        eprintln!("error: --peers: {e}, the one extension of {}", a.csv);
        std::process::exit(2);
    }
    let is_peer = |p: Prover| needed.contains(&p) || p == Prover::A2;
    if let Some((p, _)) = a.peers.iter().find(|(p, _)| !is_peer(*p)) {
        eprintln!(
            "error: --peers: {} is not a comparator of {}'s tables",
            p.name(),
            a.prover.name()
        );
        std::process::exit(2);
    }
    if a.before.is_some() {
        eprintln!(
            "error: --before: {} holds rows of a mixed suite; the tables of a re-pin are of the four suites",
            a.csv
        );
        std::process::exit(2);
    }
    // Each comparator from its peer CSV, restricted to this CSV's suites.
    let peer = |p: Prover| -> Csv {
        let Some((_, stem)) = a.peers.iter().find(|(q, _)| *q == p) else {
            eprintln!(
                "error: --markdown: {} holds rows of {}: --peers needs {}=<stem>, {}'s CSV of the same suites (in --out)",
                a.csv,
                if held.iter().any(|s| SuiteExt::MIXED.contains(s)) {
                    "a mixed suite"
                } else {
                    "KB⁶"
                },
                p.name(),
                p.name()
            );
            std::process::exit(2);
        };
        let csv = read_peer(a, p, stem);
        let of_held = of_suites(&csv.records, records);
        if of_held.is_empty() {
            let names: Vec<String> = held.iter().map(|s| s.label()).collect();
            eprintln!(
                "error: --peers {}: `{}` holds no row of {}, the suites and extensions of {}",
                p.name(),
                csv.file,
                names.join(", "),
                a.csv
            );
            std::process::exit(2);
        }
        Csv {
            records: of_held,
            ..csv
        }
    };
    let comparators: Vec<(Prover, Csv)> = needed.iter().map(|&p| (p, peer(p))).collect();
    let find = |p: Prover| comparators.iter().find(|(q, _)| *q == p).map(|(_, c)| c);
    let of = |p: Prover| find(p).expect("a needed comparator");
    // A re-measurement of some of a comparator's rows, restricted likewise.
    let recheck = |flag: &str, path: &Option<PathBuf>, p: Prover| -> Option<Vec<Record>> {
        let path = path.as_ref()?;
        let rows = table::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        let rows = of_suites(&rows, records);
        let keys: BTreeSet<String> = of(p).records.iter().map(|r| r.get("key")).collect();
        if !rows.iter().any(|r| keys.contains(&r.get("key"))) {
            eprintln!(
                "error: {flag}: {} re-measures no row of {}'s `{}` on the suites of {}",
                path.display(),
                p.name(),
                of(p).file,
                a.csv
            );
            std::process::exit(2);
        }
        Some(rows)
    };
    let fri_recheck = recheck("--fri-recheck", &a.fri_recheck, Prover::BFri);
    let stir_recheck = recheck("--stir-recheck", &a.stir_recheck, Prover::BStir);
    let a2 = a.peers.iter().find(|(p, _)| *p == Prover::A2);
    let a2 = a2.map(|(_, stem)| Peer {
        prover: Prover::A2,
        csv: Ok(read_peer(a, Prover::A2, stem)),
    });
    // The rows of this CSV's KB⁶ suites over KB⁵ and KB⁸: its own, and those
    // of the CSV `--siblings` names.
    let wanted: Vec<SuiteExt> = held
        .iter()
        .flat_map(|s| s.siblings().into_iter().flatten())
        .collect();
    let named_siblings = a.siblings.as_ref().map(|stem| {
        let csv = read_csv(a, "--siblings", stem);
        refuse_other_rows(
            &format!("--siblings: `{}`", csv.file),
            &csv.records,
            a.prover,
        );
        if !suite_exts(&csv.records).iter().any(|s| wanted.contains(s)) {
            let names: Vec<String> = wanted.iter().map(|s| s.label()).collect();
            eprintln!(
                "error: --siblings: {} holds no row of {}",
                csv.file,
                names.join(", ")
            );
            std::process::exit(2);
        }
        csv
    });
    let suites = a.suites.clone().unwrap_or_else(|| held.clone());
    if !needed.is_empty() {
        println!(
            "Every comparator restricted to this CSV's suites and extensions ({}), from {}.\n",
            held.iter()
                .map(|s| s.label())
                .collect::<Vec<_>>()
                .join(", "),
            a.peers
                .iter()
                .map(|(p, stem)| format!("{}: `{stem}.csv`", p.name()))
                .collect::<Vec<_>>()
                .join(", ")
        );
        if !kb6_only && held.iter().any(|s| SuiteExt::SEXTIC.contains(s)) {
            println!("Prover A does not take KB⁶: it has no figure on the suites over KB⁶.\n");
        }
    } else if kb6_only {
        println!("Prover A does not take KB⁶: its columns read “—”.\n");
    }
    let of_a = find(Prover::A);
    match a.prover {
        Prover::A2 => unreachable!("markdown_mixed_a2"),
        Prover::C => unreachable!("markdown_c"),
        Prover::A => {
            println!("## Wallet budget: the smallest proof that proves in time\n");
            print!("{}", fast_report::wallet_table(records));
        }
        Prover::BFri => print!(
            "{}",
            pq_bench::report_b::markdown(records, of_a.map_or(&[], |csv| &csv.records))
        ),
        Prover::BStir => {
            let (shape, extended) = rows_stir::first_fold_cells(&BInstances::build(), &suites);
            print!(
                "{}",
                pq_bench::report_stir::markdown_with(
                    records,
                    of_a,
                    of(Prover::BFri),
                    fri_recheck.as_deref(),
                    Some((&shape, &extended)),
                )
            );
        }
        Prover::BWhir => {
            let (shape, extended) = rows_whir::first_fold_cells(&BInstances::build(), &suites);
            print!(
                "{}",
                pq_bench::report_whir::markdown_with(
                    records,
                    of_a,
                    of(Prover::BFri),
                    of(Prover::BStir),
                    fri_recheck.as_deref(),
                    stir_recheck.as_deref(),
                    Some((&shape, &extended)),
                )
            );
        }
    }
    println!();
    if let Some(a2) = &a2 {
        println!("## Next to prover A2\n");
        print!("{}", report_a2::against(a.prover, &own_csv(a), a2));
    }
    let four = committed(a.prover);
    let mut sections = Vec::new();
    if held.iter().any(|s| s.parents().is_some()) {
        sections.push(parents(records, &four));
    }
    if !wanted.is_empty() {
        let own = own_csv(a);
        let source = |csv, what, named| Source { csv, what, named };
        let mut sources = Vec::new();
        if held.iter().any(|s| wanted.contains(s)) {
            sources.push(source(&own, "this CSV", false));
        }
        if let Some(csv) = &named_siblings {
            sources.push(source(csv, "`--siblings`", true));
        }
        sources.push(source(&four, "the CSV of the four suites", false));
        sections.push(siblings(records, &sources));
    }
    print!("{}", sections.join("\n"));
}

/// Prover C's `--markdown` (module documentation): its tables next to the
/// other candidates' committed CSVs, or, for a CSV of the mixed suites or of
/// KB⁶, next to the CSVs `--peers` names, restricted to its suites and
/// extensions; prover A or A2, which takes none of a CSV of KB⁶ alone, is
/// said not to take it. A peer CSV with another prover's rows or none of the
/// CSV's suites, prover A or A2 named on a CSV of KB⁶ alone, `--peers` on a
/// CSV of the four suites, `--siblings`, and a feasible row of C below
/// 128.00 bits exit with status 2 before anything is printed.
fn markdown_c(a: &Args, records: &[Record]) {
    use pq_bench::report_mixed::{is_mixed, of_suites, suite_exts};
    if a.siblings.is_some() {
        eprintln!("error: --siblings: not used by the tables of c");
        std::process::exit(2);
    }
    let held = suite_exts(records);
    let peers: Vec<Peer> = if is_mixed(records) {
        if held.iter().all(|s| SuiteExt::SEXTIC.contains(s))
            && let Some(e) = a
                .peers
                .iter()
                .find_map(|(p, _)| p.check_takes(held[0]).err())
        {
            eprintln!("error: --peers: {e}, the one extension of {}", a.csv);
            std::process::exit(2);
        }
        Prover::ALL
            .into_iter()
            .map(|prover| {
                if let Some(e) = prover.takes_none(&held) {
                    return Peer { prover, csv: Err(e) };
                }
                let Some((_, stem)) = a.peers.iter().find(|(p, _)| *p == prover) else {
                    return Peer {
                        prover,
                        csv: Err(format!(
                            "no CSV of the same suites named, `--peers {}=<stem>`",
                            prover.name()
                        )),
                    };
                };
                let csv = read_peer(a, prover, stem);
                let of_held = of_suites(&csv.records, records);
                if of_held.is_empty() {
                    let names: Vec<String> = held.iter().map(|s| s.label()).collect();
                    eprintln!(
                        "error: --peers {}: `{}` holds no row of {}, the suites and extensions of {}",
                        prover.name(),
                        csv.file,
                        names.join(", "),
                        a.csv
                    );
                    std::process::exit(2);
                }
                Peer {
                    prover,
                    csv: Ok(Csv {
                        records: of_held,
                        ..csv
                    }),
                }
            })
            .collect()
    } else {
        if !a.peers.is_empty() {
            eprintln!(
                "error: --peers: {} holds no mixed suite's row, nor one over KB⁶; its comparators are the committed CSVs",
                a.csv
            );
            std::process::exit(2);
        }
        Prover::ALL
            .into_iter()
            .map(|prover| Peer {
                prover,
                csv: Csv::read(&committed_path(prover)),
            })
            .collect()
    };
    match pq_bench::report_c::markdown(&own_csv(a), &peers) {
        Ok(tables) => print!("{tables}"),
        Err(e) => {
            eprintln!("error: --markdown: {e}");
            std::process::exit(2);
        }
    }
}

/// The CSV `<stem>.csv` (in `--out`) that `flag` names; one that cannot be
/// read exits with status 2.
fn read_csv(a: &Args, flag: &str, stem: &str) -> Csv {
    Csv::read(&a.out.join(format!("{stem}.csv"))).unwrap_or_else(|e| {
        eprintln!("error: {flag}: {e}");
        std::process::exit(2);
    })
}

/// The CSV of `--peers <prover>=<stem>` ([`read_csv`]), `prover`'s rows only
/// ([`refuse_other_peer`]).
fn read_peer(a: &Args, prover: Prover, stem: &str) -> Csv {
    let csv = read_csv(a, "--peers", stem);
    refuse_other_peer(&csv, prover);
    csv
}

/// [`refuse_other_rows`] for `csv`, that of `--peers <prover>=<stem>`.
fn refuse_other_peer(csv: &Csv, prover: Prover) {
    let what = format!("--peers {}: `{}`", prover.name(), csv.file);
    refuse_other_rows(&what, &csv.records, prover);
}

/// A2's `--markdown` on a CSV of the mixed suites: its tables next to the
/// CSVs `--peers` names (in `--out`), then its rows next to their parents'
/// from its CSV of the four suites; what is missing is said, not compared.
fn markdown_mixed_a2(a: &Args) {
    if a.peers.iter().any(|(p, _)| *p == Prover::A2) {
        eprintln!("error: --peers: a2 is not a comparator of a2's tables");
        std::process::exit(2);
    }
    let peers = peers_of_a2(|prover| {
        let Some((_, stem)) = a.peers.iter().find(|(p, _)| *p == prover) else {
            return Err(format!(
                "no CSV of the same suites named, `--peers {}=<stem>`",
                prover.name()
            ));
        };
        let csv = Csv::read(&a.out.join(format!("{stem}.csv")))?;
        refuse_other_peer(&csv, prover);
        Ok(csv)
    });
    let csv = own_csv(a);
    println!("{}", report_a2::markdown(&csv, &peers));
    let four = Csv::read(&committed_path(Prover::A2));
    print!("{}", report_a2::parents(&csv.records, &four));
}

/// The AIR-version-1 document's tables (module documentation).
fn markdown_v1(a: &Args) {
    let csv = a.out.join(format!("{MATRIX_STEM}.csv"));
    let records = table::read(&csv).expect("read the CSV");
    print!("{}", pq_bench::report::markdown(&records, &a.out));
    // The committed matrix describes AIR version 1.
    let instances = Instances::air_v1();
    let main = rows::main_rows(&instances, &SuiteExt::ALL, QUERY_POW, MAX_GRINDING);
    println!("\n## FRI shape landscape (expected bytes, cap 0)\n");
    print!("{}", pq_bench::report::landscape(&instances, &main));
    println!("\n## Blowup landscape (expected bytes (queries), cap 0)\n");
    print!("{}", pq_bench::report::blowup_landscape(&instances, &main));
    let cells = rows::fri_cells(&instances, &main);
    let extended = rows::fri_extended_cells(&instances, &main, &cells);
    println!("\n## Extended scan (expected bytes, cap 0)\n");
    print!("{}", pq_bench::report::extended_scan(&instances, &extended));
    let air_opt = a.out.join(format!("{AIR_OPT_STEM}.csv"));
    let after = if air_opt.exists() {
        let after = table::read(&air_opt).expect("read the AIR optimization CSV");
        println!("\n## AIR optimization\n");
        print!("{}", pq_bench::report::air_optimization(&records, &after));
        after
    } else {
        Vec::new()
    };
    println!("\n## Zero-knowledge accounting\n");
    print!("{}", pq_bench::report::zk_accounting(&records, &after));
    println!("\n## Comparison with the earlier Winterfell exploration\n");
    print!(
        "{}",
        pq_bench::report::winterfell_comparison(&records, &after)
    );
}

struct Runner {
    csv: PathBuf,
    reps: usize,
    dry_run: bool,
    /// The pool children's CPUs (`None`: rayon's default pool, unpinned).
    pool_cpus: Option<Vec<usize>>,
    /// The one-thread children's CPUs (`None`: unpinned).
    one_cpus: Option<Vec<usize>>,
    /// Whether every row is measured by the pool children alone.
    pool_only: bool,
    /// The longest a child may run.
    child_timeout: std::time::Duration,
    records: Vec<Record>,
    progress: Progress,
    /// Whether the next measured row runs ChaCha12's children first.
    flip: bool,
}

impl Runner {
    fn reload(&mut self) {
        self.records = table::read(&self.csv).expect("read the CSV");
    }

    /// The top [`TOP`] buildable shapes of every cell, by expected bytes:
    /// an unbuildable one is recorded and the next one taken.
    fn top<R: MatrixRow>(&mut self, phase: &str, cells: &[Vec<R>]) {
        let total = cells.iter().map(|c| c.len().min(TOP)).sum();
        self.progress.phase(phase, total);
        let pending = pending_rows(&Set::Top(cells.to_vec()), &self.records);
        self.progress.pending(pending);
        for cell in cells {
            let mut buildable = 0;
            for row in cell {
                if buildable == TOP {
                    break;
                }
                let rec = self.row(row);
                if rec.is_some_and(|r| r.get("status") == "feasible") || self.dry_run {
                    buildable += 1;
                }
            }
        }
    }

    fn all<R: MatrixRow>(&mut self, phase: &str, rows: &[R]) {
        self.progress.phase(phase, rows.len());
        let pending = pending_rows(&Set::All(rows.to_vec()), &self.records);
        self.progress.pending(pending);
        for row in rows {
            self.row(row);
        }
    }

    /// Records `row` unless the CSV holds it done ([`table::is_done`]); its
    /// record. A record that is not done (cleared by a re-pin, or of another
    /// configuration) is replaced in place.
    fn row<R: MatrixRow>(&mut self, row: &R) -> Option<Record> {
        let key = row.spec().key();
        let existing = self.records.iter().position(|r| r.get("key") == key);
        if let Some(i) = existing
            && table::is_done(&self.records[i], row)
        {
            let r = self.records[i].clone();
            self.progress.row(&r, Done::Resumed);
            return Some(r);
        }
        let mut rec = row.record(None, None);
        if self.dry_run {
            eprintln!(
                "{key}: {} {} ({:.0} B expected)",
                row.status().name(),
                row.status().reason(),
                row.model_bytes()
            );
            return None;
        }
        let mut done = Done::Skipped;
        if row.status().is_proven() {
            let params = row.params_string();
            let same = self.records.iter().find(|r| {
                r.get("params") == params
                    && r.get("statement") == rec.get("statement")
                    && r.get("suite") == rec.get("suite")
                    && r.get("ext") == rec.get("ext")
                    && !r.get("bytes_mean").is_empty()
            });
            if let Some(same) = same {
                let same = same.clone();
                table::copy_measurement(&mut rec, &same);
                done = Done::Copied;
                eprintln!("{key}: as {}", same.get("key"));
            } else {
                let t = std::time::Instant::now();
                let pool_only = self.pool_only || row.spec().section == Section::Grinding;
                match self.measure_generators(&key, pool_only) {
                    Ok(runs) => {
                        rec = table::record_generators(row, &runs);
                        done = Done::Measured(t.elapsed().as_secs_f64());
                        eprintln!(
                            "{key}: {} B (model {} B, {} %), {:.0} s",
                            rec.get("bytes_mean"),
                            rec.get("model_bytes"),
                            rec.get("model_err_pct"),
                            t.elapsed().as_secs_f64()
                        );
                    }
                    Err(e) => {
                        assert!(
                            !e.starts_with(PIN_ERROR),
                            "{key}: {e} (aborting: no row can be measured)"
                        );
                        if e.starts_with(TIMEOUT) {
                            self.progress.note(&format!("{key}: {e}"));
                        }
                        let failed = row.with_status(pq_bench::Status::Unbuildable(e.clone()));
                        rec = failed.record(None, None);
                        done = Done::Measured(t.elapsed().as_secs_f64());
                        eprintln!("{key}: unbuildable: {e}");
                    }
                }
            }
        } else {
            eprintln!("{key}: {} ({})", row.status().name(), row.status().reason());
        }
        match existing {
            Some(i) => {
                self.records[i] = rec.clone();
                table::write(&self.csv, &self.records).expect("rewrite the CSV");
            }
            None => {
                table::append(&self.csv, &rec).expect("append to the CSV");
                self.records.push(rec.clone());
            }
        }
        self.progress.row(&rec, done);
        Some(rec)
    }
}

impl Runner {
    /// The children of row `key` for each bulk generator, alternating which
    /// goes first from row to row: one thread (unless `pool_only`), then the
    /// pool, each generator in turn.
    fn measure_generators(
        &mut self,
        key: &str,
        pool_only: bool,
    ) -> Result<Vec<GeneratorRun>, String> {
        let mut order = BulkRng::ALL;
        if self.flip {
            order.reverse();
        }
        self.flip = !self.flip;
        let mut ones = Vec::new();
        for bulk in order {
            ones.push(if pool_only {
                None
            } else {
                Some(spawn(
                    key,
                    1,
                    Threads::One(self.one_cpus.as_deref()),
                    bulk,
                    self.child_timeout,
                )?)
            });
        }
        let mut runs = Vec::new();
        for (bulk, one) in order.into_iter().zip(ones) {
            let pool = spawn(
                key,
                self.reps,
                Threads::Pool(self.pool_cpus.as_deref()),
                bulk,
                self.child_timeout,
            )?;
            runs.push(GeneratorRun { bulk, one, pool });
        }
        Ok(runs)
    }
}

/// The threads of a child.
#[derive(Clone, Copy)]
enum Threads<'a> {
    /// One thread, pinned to the CPUs if any.
    One(Option<&'a [usize]>),
    /// The pool: as many threads as the CPUs, pinned to them; rayon's
    /// default pool, unpinned, without.
    Pool(Option<&'a [usize]>),
}

/// The prefix of a child's error when it could not pin itself.
const PIN_ERROR: &str = "pin: ";
/// The prefix of the error of a child killed after the timeout.
const TIMEOUT: &str = "timeout";

/// Checks that every CPU of `cpus` is online
/// (`/sys/devices/system/cpu/online`) and that a thread can be pinned to
/// them.
fn check_cpus(cpus: &[usize]) -> Result<(), String> {
    if let Ok(list) = std::fs::read_to_string("/sys/devices/system/cpu/online") {
        let online = parse_cpus(&list).ok_or_else(|| format!("online CPUs: {list:?}"))?;
        if let Some(cpu) = cpus.iter().find(|c| !online.contains(c)) {
            return Err(format!("CPU {cpu} is not online ({})", list.trim()));
        }
    }
    let cpus = cpus.to_vec();
    std::thread::spawn(move || pin_to(&cpus))
        .join()
        .map_err(|_| "the pinning test panicked".to_string())?
}

/// Runs this binary as a child measuring `key` with the bulk generator
/// `bulk` (`reps` proofs) on `threads`; killed after `timeout`.
fn spawn(
    key: &str,
    reps: usize,
    threads: Threads,
    bulk: BulkRng,
    timeout: std::time::Duration,
) -> Result<Measured, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut cmd = Command::new(exe);
    cmd.args([
        "--child",
        key,
        "--reps",
        &reps.to_string(),
        "--rng",
        bulk.name(),
    ]);
    match threads {
        Threads::One(cpus) => {
            cmd.env("RAYON_NUM_THREADS", "1");
            if let Some(cpus) = cpus {
                cmd.args(["--pin", &cpus_string(cpus)]);
            }
        }
        Threads::Pool(Some(cpus)) => {
            cmd.env("RAYON_NUM_THREADS", cpus.len().to_string());
            cmd.args(["--pin", &cpus_string(cpus)]);
        }
        Threads::Pool(None) => {
            cmd.env_remove("RAYON_NUM_THREADS");
        }
    }
    let out = output_within(cmd, timeout)?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = stdout.lines().last().unwrap_or_default();
    match serde_json::from_str::<Result<Measured, String>>(line) {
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

/// The output of `cmd`, or an `Err` starting with [`TIMEOUT`] once it has
/// run for `timeout` (the child is then killed).
fn output_within(
    mut cmd: Command,
    timeout: std::time::Duration,
) -> Result<std::process::Output, String> {
    use std::io::Read;
    use std::process::Stdio;
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let read = |mut pipe: Box<dyn Read + Send>| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = pipe.read_to_end(&mut buf);
            buf
        })
    };
    let stdout = read(Box::new(child.stdout.take().expect("piped stdout")));
    let stderr = read(Box::new(child.stderr.take().expect("piped stderr")));
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            break status;
        }
        if start.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "{TIMEOUT} after {} s (child killed)",
                timeout.as_secs()
            ));
        }
        std::thread::sleep(std::time::Duration::from_millis(100));
    };
    Ok(std::process::Output {
        status,
        stdout: stdout.join().unwrap_or_default(),
        stderr: stderr.join().unwrap_or_default(),
    })
}

/// The child: sizes the row of `key` again and measures it with the bulk
/// generator `bulk`; prints the result as one JSON line.
fn child(key: &str, reps: usize, bulk: BulkRng) {
    let spec = Spec::from_key(key).unwrap_or_else(|| panic!("a row key: {key}"));
    let result = match spec.prover {
        Prover::A => {
            let row = pq_bench::evaluate(&spec, &instance(&spec));
            proven(&row, || measure(&row, reps, bulk))
        }
        Prover::A2 => {
            let shape = rows_a2::shape_of(spec.suite_ext, spec.statement);
            let row = rows_a2::evaluate(&spec, &shape);
            proven(&row, || pq_bench::measure_a2::measure(&row, reps, bulk))
        }
        Prover::BFri | Prover::BStir | Prover::BWhir => {
            let instance = rows_b::instance_of(spec.suite_ext, spec.statement);
            let row = rows_b::evaluate(&spec, &instance);
            proven(&row, || pq_bench::measure_b::measure(&row, reps, bulk))
        }
        Prover::C => {
            let circuit = rows_c::circuit_in(spec.suite_ext, spec.statement);
            let row = rows_c::evaluate(&spec, circuit);
            proven(&row, || pq_bench::measure_c::measure(&row, reps, bulk))
        }
    };
    println!(
        "{}",
        serde_json::to_string(&result).expect("serialize the measurement")
    );
}

/// `measure`'s result for `row`, or the reason it is not proven.
fn proven<R: MatrixRow>(
    row: &R,
    measure: impl FnOnce() -> Result<Measured, String>,
) -> Result<Measured, String> {
    if row.status().is_proven() {
        measure()
    } else {
        Err(format!("not proven: {}", row.status().reason()))
    }
}

/// The instance of `spec`'s statement (only its circuit built).
fn instance(spec: &Spec) -> pq_security::Instance {
    pq_bench::rows::instance_of(spec.suite_ext, spec.statement)
}
