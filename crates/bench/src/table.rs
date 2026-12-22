//! The matrix's CSV: one record per row, appended as each row is done, so a
//! run resumes where it stopped ([`keys`]).
//!
//! Every figure of a record is the calculator's ([`record`]: the
//! [`crate::Figures`] of the row's `assess` reports) or measured
//! ([`Measured`]); none is typed in.

use std::collections::BTreeSet;
use std::fs::OpenOptions;
use std::io::{self, Write};
use std::path::Path;

use pq_prover::BulkRng;
use pq_security::{JbBound, Regime};

use crate::measure::{Breakdown, MAIN, Measured, PERM, PREP, QUOTIENT, RANDOM};
use crate::rows::{Row, report_of};
use crate::spec::regime_name;

/// The columns, in order.
pub const COLUMNS: &[&str] = &[
    "key",
    "section",
    "statement",
    "suite",
    "ext",
    "regime",
    "log_blowup",
    "log_arity",
    "log_final",
    "cap",
    "query_pow_budget",
    "max_grinding",
    "status",
    "reason",
    "params",
    "queries",
    "g_lookup",
    "g_ood",
    "g_batch",
    "g_commit",
    "g_query",
    "fold_rounds",
    "expected_hashes",
    "udr_bits",
    "udr_binding",
    "jb_bits",
    "jb_binding",
    "jb_m",
    "conj_bits",
    "conj_binding",
    "udr_quantum",
    "jb_quantum",
    "conj_quantum",
    "zk_total",
    "salt_bits",
    "log2_leaves",
    "salts_ok",
    "budget_ok",
    "model_bytes",
    "model_digests",
    // Calculator v2 (absent from the CSVs of calculator v1, [`Record::calculator`]):
    // the row's target regime's algebraic and composed levels (the
    // `<regime>_bits` columns above are composed too), the proven-JB bound,
    // the BCIKS20 level next to a KoalaBear proven-JB figure, and the LogUp
    // zero-denominator term of the zero-knowledge total.
    "calculator",
    "algebraic_bits",
    "composed_bits",
    "jb_bound",
    "bciks20_bits",
    "zk_logup_bits",
    // The measurement, from here on.
    "proofs",
    "bytes_mean",
    "bytes_min",
    "bytes_max",
    "model_err_pct",
    "prove_ms_1t",
    "prove_ms_pool",
    // The bulk generator of the two prove columns above (the faster in the
    // pool), then each generator's own prove times.
    "fast_rng",
    "prove_ms_1t_ctr",
    "prove_ms_pool_ctr",
    "prove_ms_1t_chacha",
    "prove_ms_pool_chacha",
    // The wallet pass (`matrix --wallet`): the pool child alone on the
    // wallet's CPUs ([`WALLET_CPUS`]), both generators, the faster kept;
    // merged into the record by key ([`merge_wallet`]).
    "prove_ms_4t",
    "prove_ms_4t_ctr",
    "prove_ms_4t_chacha",
    "fast_rng_4t",
    "within_budget",
    "verify_ms_1t",
    "verify_ms_pool",
    "setup_ms",
    "rss_1t_mib",
    "rss_pool_mib",
    "retries",
    "fresh_key_ok",
    "measured_as",
    "b_commitments",
    "b_ood_main",
    "b_ood_prep",
    "b_ood_perm",
    "b_ood_quotient",
    "b_ood_random",
    "b_q_main",
    "b_q_prep",
    "b_q_perm",
    "b_q_quotient",
    "b_q_random",
    "b_input_salts",
    "b_input_merkle",
    "b_input_digests",
    "b_fri_commits",
    "b_fri_siblings",
    "b_fri_salts",
    "b_fri_merkle",
    "b_fri_digests",
    "b_final_poly",
    "b_pow",
    "b_other",
];

/// Prover B's columns: [`COLUMNS`] with the batching and the input coset
/// leaves after the budgets (`max_grinding`). Its byte breakdown fills A's
/// `b_*` columns part for part: B has no out-of-domain opening of the
/// randomizer (`b_ood_random` 0), its randomizer's opened columns are
/// `b_q_random`, and `b_other` holds the multi-openings' LEB128 counts.
pub static B_COLUMNS: std::sync::LazyLock<Vec<&'static str>> = std::sync::LazyLock::new(|| {
    let mut cols = COLUMNS.to_vec();
    let at = cols
        .iter()
        .position(|c| *c == "max_grinding")
        .expect("max_grinding")
        + 1;
    cols.splice(at..at, ["batching", "coset_leaves"]);
    cols
});

/// The byte-breakdown parts of an IOPP: prover A's and B-FRI's CSVs name
/// them `b_fri_<part>`, B-STIR's `b_iopp_<part>`; [`Record::get`] reads a
/// `b_iopp_<part>` absent from a record as its `b_fri_<part>`, so B-FRI's
/// CSV is read by the new names and never rewritten.
pub const IOPP_PARTS: [&str; 5] = ["commits", "siblings", "salts", "merkle", "digests"];

/// Prover B's columns with STIR: [`B_COLUMNS`] with STIR's first fold after
/// `log_arity` (STIR's later folds), its out-of-domain samples `s`, its
/// query counts `t_1/…/t_M` (`queries` is `t_0`) and its proven-JB round
/// multiplicities `m_1/…/m_M` after `queries`, the IOPP's breakdown columns
/// named `b_iopp_<part>` ([`IOPP_PARTS`]), and the out-of-domain replies'
/// bytes (`b_iopp_ood`). B-WHIR's records take the same columns: `queries`
/// is `t_0`, `round_queries` `t_1/…/t_{M−1}`, `round_m` proven-JB's `m_i`,
/// and `b_iopp_ood` counts WHIR's out-of-domain replies with its sumcheck
/// values.
pub static STIR_COLUMNS: std::sync::LazyLock<Vec<&'static str>> = std::sync::LazyLock::new(|| {
    let mut cols: Vec<&'static str> = B_COLUMNS
        .iter()
        .map(|c| match *c {
            "b_fri_commits" => "b_iopp_commits",
            "b_fri_siblings" => "b_iopp_siblings",
            "b_fri_salts" => "b_iopp_salts",
            "b_fri_merkle" => "b_iopp_merkle",
            "b_fri_digests" => "b_iopp_digests",
            c => c,
        })
        .collect();
    let after =
        |cols: &Vec<&str>, c: &str| cols.iter().position(|x| *x == c).expect("a column") + 1;
    let at = after(&cols, "log_arity");
    cols.insert(at, "log_first_folding");
    let at = after(&cols, "queries");
    cols.splice(at..at, ["ood_samples", "round_queries", "round_m"]);
    let at = after(&cols, "b_iopp_digests");
    cols.insert(at, "b_iopp_ood");
    cols
});

/// Prover B's columns with WHIR: [`STIR_COLUMNS`] with the proven-JB level
/// with BCHKS25 (ePrint 2025/2055, Theorem 4.6) in place of BCGM26 for
/// WHIR's folds (`bchks25_bits`, "preprint, proof sketched") after
/// `bciks20_bits`.
pub static WHIR_COLUMNS: std::sync::LazyLock<Vec<&'static str>> = std::sync::LazyLock::new(|| {
    let mut cols = STIR_COLUMNS.clone();
    let at = cols
        .iter()
        .position(|c| *c == "bciks20_bits")
        .expect("bciks20_bits")
        + 1;
    cols.insert(at, "bchks25_bits");
    cols
});

/// Prover C's columns (`crate::rows_c::record`): the axes it has, its
/// constraint system (witness variables, `log_witness`, constraints, public
/// values), its configuration (stages, foldings `k_1/…/k_n`, queries
/// `t_1/…/t_n`, `log2 m_i`, the grinding of its five sites, the cap), its
/// calculator's levels, with `passes_128` (the 128-bit refusal) and
/// BCHKS25's proven-JB level next to BCGM26's, the zero-knowledge terms and
/// the size model; then the measurement as the other provers', and the
/// bytes by the size model's parts (`b_*`, the LEB128 counts in
/// `b_other`). The verification (`crate::measure_c`), medians on one
/// thread (`_1t`) and on the pool (`_pool`), ms:
///
/// - `verify_ms_*`: the whole verification, as the other provers'
///   `verify_ms_*` (the verifier's configuration already built);
/// - `verify_read_ms_*`: the verifier's reading of the whole constraint
///   system (the row-weighted transpose of spec §14.6), timed apart, after
///   the verification, on a separate copy of the same constraint system;
///   `verify_ms_* − verify_read_ms_*` is an estimate of the rest, not a
///   measured split;
/// - `verify_config_ms_*`: the verifier's configuration built from the
///   circuit (the rank-1 form, its digest, the lengths), not in
///   `verify_ms_*`, as the other provers' key setup is not.
pub const C_COLUMNS: &[&str] = &[
    "key",
    "section",
    "statement",
    "suite",
    "ext",
    "regime",
    "log_blowup",
    "query_pow_budget",
    "max_grinding",
    "status",
    "reason",
    "params",
    "num_witness",
    "log_witness",
    "num_constraints",
    "num_public",
    "stages",
    "foldings",
    "queries",
    "log_domains",
    "g_zero",
    "g_ood",
    "g_batch",
    "g_query",
    "g_fold",
    "cap",
    "udr_bits",
    "udr_binding",
    "jb_bits",
    "jb_binding",
    "jb_m",
    "conj_bits",
    "conj_binding",
    "bchks25_bits",
    "algebraic_bits",
    "composed_bits",
    "passes_128",
    "zk_total",
    "salt_bits",
    "log2_leaves",
    "salts_ok",
    "model_bytes",
    "model_digests",
    // The measurement, from here on.
    "proofs",
    "bytes_mean",
    "bytes_min",
    "bytes_max",
    "model_err_pct",
    "prove_ms_1t",
    "prove_ms_pool",
    "fast_rng",
    "prove_ms_1t_ctr",
    "prove_ms_pool_ctr",
    "prove_ms_1t_chacha",
    "prove_ms_pool_chacha",
    "prove_ms_4t",
    "prove_ms_4t_ctr",
    "prove_ms_4t_chacha",
    "fast_rng_4t",
    "within_budget",
    "verify_ms_1t",
    "verify_read_ms_1t",
    "verify_config_ms_1t",
    "verify_ms_pool",
    "verify_read_ms_pool",
    "verify_config_ms_pool",
    "setup_ms",
    "rss_1t_mib",
    "rss_pool_mib",
    "retries",
    "fresh_key_ok",
    "measured_as",
    "b_caps",
    "b_pow",
    "b_reduction",
    "b_stage_messages",
    "b_disclosure",
    "b_values",
    "b_salts",
    "b_merkle",
    "b_merkle_digests",
    "b_other",
];

/// The columns of a record of `key`: [`B_COLUMNS`] for B-FRI's keys,
/// [`STIR_COLUMNS`] for B-STIR's, [`WHIR_COLUMNS`] for B-WHIR's,
/// [`C_COLUMNS`] for prover C's, [`COLUMNS`] otherwise.
pub fn columns_for(key: &str) -> &'static [&'static str] {
    if key.starts_with("c|") {
        C_COLUMNS
    } else if key.starts_with("b-fri|") {
        &B_COLUMNS
    } else if key.starts_with("b-whir|") {
        &WHIR_COLUMNS
    } else if key.starts_with("b-stir|") {
        &STIR_COLUMNS
    } else {
        COLUMNS
    }
}

/// The columns of a CSV of `records` (its first record's, [`columns_for`]).
pub fn columns_of(records: &[Record]) -> &'static [&'static str] {
    records
        .first()
        .map_or(COLUMNS, |r| columns_for(&r.get("key")))
}

/// The first measurement column: from there on, the columns are copied as a
/// whole when a row's configuration was already measured under another key.
pub const FIRST_MEASURED: &str = "proofs";

/// The calculator version of the records [`record`] writes (column
/// `calculator`).
pub const CALCULATOR: &str = "v2";

/// The calculator version of a CSV without a `calculator` column.
pub const CALCULATOR_V1: &str = "v1";

/// The name of a proven-JB proximity bound in the CSV (column `jb_bound`).
pub fn jb_bound_name(bound: JbBound) -> &'static str {
    match bound {
        JbBound::Bciks20Curves => "BCIKS20",
        JbBound::Dkt26CurveExtension => "DKT26",
    }
}

/// One CSV record, by column.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Record(Vec<(String, String)>);

impl Record {
    /// The value of `column` (empty if absent). A `b_iopp_<part>` column
    /// absent from the record is read as its `b_fri_<part>` ([`IOPP_PARTS`]).
    pub fn get(&self, column: &str) -> String {
        let find = |column: &str| {
            self.0
                .iter()
                .find(|(c, _)| c == column)
                .map(|(_, v)| v.clone())
        };
        find(column)
            .or_else(|| {
                let part = column.strip_prefix("b_iopp_")?;
                IOPP_PARTS
                    .contains(&part)
                    .then(|| find(&format!("b_fri_{part}")))
                    .flatten()
            })
            .unwrap_or_default()
    }

    /// The value of `column` as a number, if it is one.
    pub fn num(&self, column: &str) -> Option<f64> {
        self.get(column).parse().ok()
    }

    /// Sets `column`.
    pub fn set(&mut self, column: &str, value: impl Into<String>) {
        let value = clean(&value.into());
        match self.0.iter_mut().find(|(c, _)| c == column) {
            Some(entry) => entry.1 = value,
            None => self.0.push((column.to_string(), value)),
        }
    }

    /// The calculator version that sized the record: its `calculator`
    /// column, [`CALCULATOR_V1`] when the CSV has none (the CSVs written
    /// before calculator v2).
    pub fn calculator(&self) -> String {
        match self.get("calculator") {
            v if v.is_empty() => CALCULATOR_V1.to_string(),
            v => v,
        }
    }

    /// The values in the order of its key's columns ([`columns_for`]).
    pub fn line(&self) -> String {
        columns_for(&self.get("key"))
            .iter()
            .map(|c| self.get(c))
            .collect::<Vec<_>>()
            .join(",")
    }
}

/// A value without the CSV's separators (`,` → `;`, `"` → `'`, no newline).
fn clean(v: &str) -> String {
    v.replace(',', ";").replace('"', "'").replace('\n', " ")
}

fn f2(x: f64) -> String {
    format!("{x:.2}")
}

/// The median of `v`.
pub fn median(mut v: Vec<f64>) -> Option<f64> {
    if v.is_empty() {
        return None;
    }
    v.sort_by(f64::total_cmp);
    let n = v.len();
    Some(if n % 2 == 1 {
        v[n / 2]
    } else {
        (v[n / 2 - 1] + v[n / 2]) / 2.0
    })
}

/// The compact form of a row's parameters (the measurement-sharing key).
pub fn params_string(row: &Row) -> String {
    row.params().map_or(String::new(), |p| {
        format!(
            "lb{} q{} g{}/{}/{}/{}/{} r{} a{} f{} c{}",
            p.log_blowup,
            p.num_queries,
            p.lookup_pow_bits,
            p.ood_pow_bits,
            p.batch_pow_bits,
            p.commit_pow_bits,
            p.query_pow_bits,
            p.num_random_codewords,
            p.max_log_arity,
            p.log_final_poly_len,
            p.cap_height
        )
    })
}

/// What a record reads of a row, prover A's or B's ([`record_of`]).
pub struct RowView<'a> {
    /// The row's spec.
    pub spec: &'a crate::spec::Spec,
    /// Its status.
    pub status: &'a crate::rows::Status,
    /// Its parameters, compactly (the measurement-sharing key).
    pub params: String,
    /// Its figures, if the calculator gave a configuration.
    pub figures: Option<crate::rows::Figures>,
    /// The calculator's three reports.
    pub reports: &'a [pq_security::Report],
    /// The size model's expected bytes and sibling digests.
    pub model: Option<(f64, f64)>,
    /// The IOPP's own calculator columns (STIR's `ood_samples`,
    /// `round_queries`, `round_m`), by name; empty for A and FRI.
    pub iopp: Vec<(&'static str, String)>,
}

/// The record of `row`, measured by a one-thread child (`one`) and a
/// default-pool child (`pool`), if any.
pub fn record(row: &Row, one: Option<&Measured>, pool: Option<&Measured>) -> Record {
    record_of(
        &RowView {
            spec: &row.spec,
            status: &row.status,
            params: params_string(row),
            figures: row.figures(),
            reports: &row.reports,
            model: row.model.map(|m| (m.total(), m.merkle_digests)),
            iopp: Vec::new(),
        },
        one,
        pool,
    )
}

/// The record of a row read through `v` ([`record`]); prover B's rows also
/// get their batching and input coset leaves, STIR's its first fold and its
/// own columns ([`RowView::iopp`]).
pub fn record_of(v: &RowView<'_>, one: Option<&Measured>, pool: Option<&Measured>) -> Record {
    let s = v.spec;
    let mut r = Record::default();
    r.set("key", s.key());
    r.set("section", s.section.name());
    r.set("statement", s.statement.name());
    r.set("suite", s.suite_ext.suite());
    r.set("ext", s.suite_ext.ext_name());
    r.set("regime", s.regime.map_or("baseline", regime_name));
    r.set("log_blowup", s.log_blowup.to_string());
    r.set("log_arity", s.log_arity.to_string());
    r.set("log_final", s.log_final.to_string());
    r.set("cap", s.cap.to_string());
    r.set("query_pow_budget", s.query_pow.to_string());
    r.set("max_grinding", s.max_grinding.to_string());
    if s.prover.is_b() {
        r.set("batching", crate::spec::batching_name(s.batching));
        r.set("coset_leaves", s.coset_leaves.to_string());
    }
    if s.prover.has_rounds() {
        r.set("log_first_folding", s.log_first_folding.to_string());
    }
    r.set("status", v.status.name());
    r.set("reason", v.status.reason());
    r.set("params", v.params.clone());
    if let Some(f) = &v.figures {
        let g = f.grinding;
        r.set("queries", f.queries.to_string());
        r.set("g_lookup", g.lookup.to_string());
        r.set("g_ood", g.ood.to_string());
        r.set("g_batch", g.batch.to_string());
        r.set("g_commit", g.commit_per_round.to_string());
        r.set("g_query", g.query.to_string());
        r.set("fold_rounds", f.fold_rounds.to_string());
        r.set("expected_hashes", format!("{:.0}", f.expected_hashes));
        for (i, name) in ["udr", "jb", "conj"].iter().enumerate() {
            r.set(&format!("{name}_bits"), f2(f.bits[i]));
            r.set(&format!("{name}_binding"), f.binding[i]);
            r.set(&format!("{name}_quantum"), f2(f.quantum[i]));
        }
        r.set("jb_m", f.jb_m.map_or(String::new(), |m| m.to_string()));
        r.set("zk_total", f2(f.zk_total));
        r.set("salt_bits", f2(f.salt_bits));
        r.set("log2_leaves", f2(f.log2_leaves));
        r.set("salts_ok", f.salts_ok.to_string());
        r.set("budget_ok", f.budget_ok.to_string());
    }
    for (c, value) in &v.iopp {
        r.set(c, value.clone());
    }
    r.set("calculator", CALCULATOR);
    if v.reports.len() == 3 {
        // The target regime's levels, one pair of columns per row; none for
        // a baseline row, which claims no level.
        if let Some(regime) = s.regime {
            let report = report_of(v.reports, regime);
            r.set("algebraic_bits", f2(report.algebraic_bits));
            r.set("composed_bits", f2(report.composed_bits));
        }
        let jb = report_of(v.reports, Regime::ProvenJb);
        r.set("jb_bound", jb.jb_bound.map_or("", jb_bound_name));
        r.set("bciks20_bits", jb.bciks20_bits.map_or(String::new(), f2));
        if s.prover == crate::spec::Prover::BWhir {
            r.set("bchks25_bits", jb.bchks25_bits.map_or(String::new(), f2));
        }
        let logup = jb.zk.logup_zero_denominator;
        r.set(
            "zk_logup_bits",
            if logup.is_finite() {
                f2(logup)
            } else {
                String::new()
            },
        );
    }
    if let Some((total, digests)) = v.model {
        r.set("model_bytes", format!("{total:.0}"));
        r.set("model_digests", format!("{digests:.1}"));
    }
    let measured: Vec<&Measured> = [one, pool].into_iter().flatten().collect();
    if !measured.is_empty() {
        let proofs: Vec<_> = measured.iter().flat_map(|m| &m.proofs).collect();
        let bytes: Vec<f64> = proofs.iter().map(|p| p.bytes as f64).collect();
        let mean = bytes.iter().sum::<f64>() / bytes.len().max(1) as f64;
        r.set("proofs", proofs.len().to_string());
        r.set("bytes_mean", format!("{mean:.0}"));
        r.set(
            "bytes_min",
            format!("{:.0}", bytes.iter().copied().fold(f64::INFINITY, f64::min)),
        );
        r.set(
            "bytes_max",
            format!("{:.0}", bytes.iter().copied().fold(0.0, f64::max)),
        );
        if let Some((total, _)) = v.model {
            r.set("model_err_pct", f2(100.0 * (total - mean) / mean));
        }
        let prove = |m: Option<&Measured>| {
            m.and_then(|m| median(m.proofs.iter().map(|p| p.prove_ms).collect()))
                .map_or(String::new(), |x| format!("{x:.0}"))
        };
        let verify = |m: Option<&Measured>| {
            m.and_then(|m| median(m.verify_ms.clone()))
                .map_or(String::new(), |x| format!("{x:.1}"))
        };
        let rss = |m: Option<&Measured>| {
            m.map_or(String::new(), |m| {
                format!("{:.0}", m.max_rss_kib as f64 / 1024.0)
            })
        };
        r.set("prove_ms_1t", prove(one));
        r.set("prove_ms_pool", prove(pool));
        r.set("verify_ms_1t", verify(one));
        r.set("verify_ms_pool", verify(pool));
        r.set(
            "setup_ms",
            format!(
                "{:.0}",
                measured
                    .iter()
                    .map(|m| m.setup_ms)
                    .fold(f64::INFINITY, f64::min)
            ),
        );
        r.set("rss_1t_mib", rss(one));
        r.set("rss_pool_mib", rss(pool));
        // Prover B's restarts are not visible from its public prove path.
        r.set(
            "retries",
            if s.prover.is_b() {
                String::new()
            } else {
                proofs
                    .iter()
                    .map(|p| p.attempts.saturating_sub(1))
                    .sum::<usize>()
                    .to_string()
            },
        );
        r.set(
            "fresh_key_ok",
            measured.iter().all(|m| m.fresh_key_ok).to_string(),
        );
        let b = Breakdown::mean(&proofs.iter().map(|p| p.breakdown).collect::<Vec<_>>());
        set_breakdown(&mut r, &b, s.prover.has_rounds());
    }
    r
}

/// One bulk generator's measurement of a row: the one-thread child (none in
/// the grinding trade-off) and the pool child.
#[derive(Clone, Debug)]
pub struct GeneratorRun {
    /// The bulk generator the children proved with.
    pub bulk: BulkRng,
    /// The one-thread child.
    pub one: Option<Measured>,
    /// The pool child.
    pub pool: Measured,
}

/// The suffix of a generator's own prove-time columns.
pub fn generator_suffix(bulk: BulkRng) -> &'static str {
    match bulk {
        BulkRng::CounterPoseidon2 => "ctr",
        BulkRng::ChaCha12 => "chacha",
    }
}

/// The median prove time of `m`, ms.
fn prove_median(m: &Measured) -> Option<f64> {
    median(m.proofs.iter().map(|p| p.prove_ms).collect())
}

/// The record of `row` measured with each bulk generator of `runs`: the
/// row's measurement is the run with the fastest pool median
/// ([`record`] of its children; `fast_rng` names it), and every run's
/// one-thread and pool medians fill its own `prove_ms_1t_<g>` and
/// `prove_ms_pool_<g>` columns. `runs` must not be empty.
pub fn record_generators<R: crate::MatrixRow>(row: &R, runs: &[GeneratorRun]) -> Record {
    let fast = runs
        .iter()
        .min_by(|a, b| {
            let t = |r: &GeneratorRun| prove_median(&r.pool).unwrap_or(f64::INFINITY);
            t(a).total_cmp(&t(b))
        })
        .expect("at least one generator's run");
    let mut r = row.record(fast.one.as_ref(), Some(&fast.pool));
    r.set("fast_rng", fast.bulk.name());
    for run in runs {
        let g = generator_suffix(run.bulk);
        let ms = |m: Option<&Measured>| {
            m.and_then(prove_median)
                .map_or(String::new(), |x| format!("{x:.0}"))
        };
        r.set(&format!("prove_ms_1t_{g}"), ms(run.one.as_ref()));
        r.set(&format!("prove_ms_pool_{g}"), ms(Some(&run.pool)));
    }
    r
}

/// Sets the breakdown columns of `b`; the IOPP's as `b_iopp_<part>` with the
/// out-of-domain replies when `stir` (STIR or WHIR, whose sumcheck values
/// are counted with them), as `b_fri_<part>` otherwise.
fn set_breakdown(r: &mut Record, b: &Breakdown, stir: bool) {
    let f0 = |x: f64| format!("{x:.0}");
    r.set("b_commitments", f0(b.commitments));
    for (i, name) in [
        (MAIN, "main"),
        (PREP, "prep"),
        (PERM, "perm"),
        (QUOTIENT, "quotient"),
        (RANDOM, "random"),
    ] {
        r.set(&format!("b_ood_{name}"), f0(b.ood[i]));
        r.set(&format!("b_q_{name}"), f0(b.query_values[i]));
    }
    r.set("b_input_salts", f0(b.input_salts));
    r.set("b_input_merkle", f0(b.input_merkle));
    r.set("b_input_digests", format!("{:.1}", b.input_digests));
    let iopp = if stir { "b_iopp" } else { "b_fri" };
    r.set(&format!("{iopp}_commits"), f0(b.fri_commits));
    r.set(&format!("{iopp}_siblings"), f0(b.fri_siblings));
    r.set(&format!("{iopp}_salts"), f0(b.fri_salts));
    r.set(&format!("{iopp}_merkle"), f0(b.fri_merkle));
    r.set(&format!("{iopp}_digests"), format!("{:.1}", b.fri_digests));
    if stir {
        r.set("b_iopp_ood", f0(b.iopp_ood));
    }
    r.set("b_final_poly", f0(b.final_poly));
    r.set("b_pow", f0(b.pow));
    r.set("b_other", f0(b.other));
}

/// The wallet pass's CPUs: four distinct physical performance cores, no
/// two hyper-threads of one core (CPUs 0, 2, 4, 6 of the benchmark machine,
/// `lscpu -e`), with `RAYON_NUM_THREADS=4`.
pub const WALLET_CPUS: [usize; 4] = [0, 2, 4, 6];

/// The `within_budget` value of a row the wallet pass skipped: its prove time
/// estimated from the one-thread column is over twice the budget.
pub const SKIPPED_OVER_BUDGET: &str = "skipped: over budget estimate";

/// The wallet's prove-time budget of `statement` on four threads, ms: PoL
/// 3 s, ZKTransfer 15 s; none for the other statements (reported only).
pub fn wallet_budget_ms(statement: &str) -> Option<f64> {
    match statement {
        "PoL" => Some(3000.0),
        "ZKTransfer" => Some(15000.0),
        _ => None,
    }
}

/// An optimistic estimate of the four-thread prove time of a measured
/// record, ms: the one-thread time over 4.5 (the wallet pass measured
/// ratios of 2.7 to 4.5; the skip's factor 2 covers the rest), or (without
/// one, the grinding trade-off) the pool time, which four threads cannot
/// beat.
pub fn wallet_estimate_ms(rec: &Record) -> Option<f64> {
    rec.num("prove_ms_1t")
        .map(|t| t / 4.5)
        .or_else(|| rec.num("prove_ms_pool"))
}

/// Whether the wallet pass may skip a measured record: even its optimistic
/// estimate ([`wallet_estimate_ms`]) is over twice its budget.
pub fn over_budget_estimate(rec: &Record) -> bool {
    match (
        wallet_budget_ms(&rec.get("statement")),
        wallet_estimate_ms(rec),
    ) {
        (Some(budget), Some(est)) => est > 2.0 * budget,
        _ => false,
    }
}

/// Merges the wallet pass's records (`pass`, keyed by `key`; each pass
/// record's `prove_ms_pool*` and `fast_rng` are its four-thread figures)
/// into `records`: a record measured in the pass at its own configuration
/// (the same `params`), or copied from one that was (`measured_as`), gets `prove_ms_4t`, `prove_ms_4t_ctr`,
/// `prove_ms_4t_chacha`, `fast_rng_4t` and `within_budget` (`true` /
/// `false` against [`wallet_budget_ms`], empty without a budget). With
/// `skip_over_budget`, a measured record without a pass record, without
/// four-thread figures and [`over_budget_estimate`] gets
/// [`SKIPPED_OVER_BUDGET`]. No other column
/// changes. The number of records given four-thread figures.
pub fn merge_wallet(records: &mut [Record], pass: &[Record], skip_over_budget: bool) -> usize {
    let mut merged = 0;
    for rec in records.iter_mut() {
        if rec.get("bytes_mean").is_empty() {
            continue;
        }
        let source = match rec.get("measured_as") {
            s if s.is_empty() => rec.get("key"),
            s => s,
        };
        // At the record's own configuration only: a pass record of another
        // (from before a re-pin) is stale.
        let measured = pass
            .iter()
            .find(|p| {
                (p.get("key") == source || p.get("key") == rec.get("key"))
                    && p.get("params") == rec.get("params")
            })
            .filter(|p| !p.get("prove_ms_pool").is_empty());
        if let Some(p) = measured {
            rec.set("prove_ms_4t", p.get("prove_ms_pool"));
            rec.set("prove_ms_4t_ctr", p.get("prove_ms_pool_ctr"));
            rec.set("prove_ms_4t_chacha", p.get("prove_ms_pool_chacha"));
            rec.set("fast_rng_4t", p.get("fast_rng"));
            let within = match (
                wallet_budget_ms(&rec.get("statement")),
                p.num("prove_ms_pool"),
            ) {
                (Some(budget), Some(ms)) => (ms < budget).to_string(),
                _ => String::new(),
            };
            rec.set("within_budget", within);
            merged += 1;
        } else if skip_over_budget && rec.get("prove_ms_4t").is_empty() && over_budget_estimate(rec)
        {
            for c in [
                "prove_ms_4t",
                "prove_ms_4t_ctr",
                "prove_ms_4t_chacha",
                "fast_rng_4t",
            ] {
                rec.set(c, "");
            }
            rec.set("within_budget", SKIPPED_OVER_BUDGET);
        }
    }
    merged
}

/// Rewrites the CSV at `path` with `records`, in [`COLUMNS`] order (through
/// a temporary file renamed over it).
pub fn write(path: &Path, records: &[Record]) -> io::Result<()> {
    let tmp = path.with_extension("csv.tmp");
    {
        let mut f = std::fs::File::create(&tmp)?;
        writeln!(f, "{}", columns_of(records).join(","))?;
        for r in records {
            writeln!(f, "{}", r.line())?;
        }
        f.flush()?;
    }
    std::fs::rename(&tmp, path)
}

/// A CSV as read: the file's name and its records.
#[derive(Clone, Debug)]
pub struct Csv {
    /// The file's name (`<stem>.csv`).
    pub file: String,
    /// Its records.
    pub records: Vec<Record>,
}

impl Csv {
    /// The CSV at `path`.
    ///
    /// # Errors
    ///
    /// Why there is none: the file does not exist or cannot be read.
    pub fn read(path: &Path) -> Result<Self, String> {
        let file = path
            .file_name()
            .map_or_else(String::new, |f| f.to_string_lossy().into_owned());
        if !path.exists() {
            return Err(format!("`{file}` does not exist"));
        }
        let records = read(path).map_err(|e| format!("`{file}` cannot be read: {e}"))?;
        Ok(Self { file, records })
    }
}

/// Appends `record` to the CSV at `path`, with the header if the file is new.
pub fn append(path: &Path, record: &Record) -> io::Result<()> {
    let new = !path.exists() || std::fs::metadata(path)?.len() == 0;
    let mut f = OpenOptions::new().create(true).append(true).open(path)?;
    if new {
        writeln!(f, "{}", columns_for(&record.get("key")).join(","))?;
    }
    writeln!(f, "{}", record.line())?;
    f.flush()
}

/// The records of the CSV at `path` (none if it does not exist).
pub fn read(path: &Path) -> io::Result<Vec<Record>> {
    if !path.exists() {
        return Ok(Vec::new());
    }
    let text = std::fs::read_to_string(path)?;
    let mut lines = text.lines();
    let Some(header) = lines.next() else {
        return Ok(Vec::new());
    };
    let header: Vec<&str> = header.split(',').collect();
    Ok(lines
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            Record(
                header
                    .iter()
                    .zip(l.split(','))
                    .map(|(c, v)| ((*c).to_string(), v.to_string()))
                    .collect(),
            )
        })
        .collect())
}

/// Whether `rec`, the CSV's record of `row`'s key, is done: recorded at the
/// row's configuration (`params`) and either measured or not proven
/// (infeasible, unbuildable). A record whose measurement a re-pin cleared
/// ([`crate::repin`]), or of another configuration, is not: a run measures
/// it again and replaces it.
pub fn is_done<R: crate::MatrixRow>(rec: &Record, row: &R) -> bool {
    rec.get("params") == row.params_string()
        && (!rec.get("bytes_mean").is_empty()
            || matches!(rec.get("status").as_str(), "infeasible" | "unbuildable"))
}

/// The keys of `records`: the rows already done.
pub fn keys(records: &[Record]) -> BTreeSet<String> {
    records.iter().map(|r| r.get("key")).collect()
}

/// Copies the measurement of `from` (the same statement, suite, extension
/// and parameters, measured under another key) into `to`.
pub fn copy_measurement(to: &mut Record, from: &Record) {
    let columns = columns_for(&to.get("key"));
    let first = columns
        .iter()
        .position(|c| *c == FIRST_MEASURED)
        .expect("a measurement column");
    for c in &columns[first..] {
        to.set(c, from.get(c));
    }
    if let (Some(model), Some(mean)) = (to.num("model_bytes"), to.num("bytes_mean")) {
        to.set("model_err_pct", f2(100.0 * (model - mean) / mean));
    }
    to.set("measured_as", from.get("key"));
}
