//! Prover B's document tables (`matrix --prover b-fri --markdown`), from its
//! CSV and prover A's committed one (`2026-12-10-prover-a-fast.csv`, read,
//! never re-run).
//!
//! "Smallest" ranks by the measured bytes (`bytes_mean`) over every section
//! of a CSV, feasible and measured rows only, as prover A's wallet table
//! ([`crate::fast_report::wallet_table`]).

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::fast_report::{configuration, smallest, times};
use crate::report::{ext_label, group};
use crate::table::{self, Record};

const REGIMES: [&str; 3] = ["proven-UDR", "proven-JB", "conjectured"];
const STATEMENTS: [&str; 2] = ["ZKTransfer", "PoL"];

/// The suites and extensions (names in the CSV) that `records` hold, in
/// table order (`SuiteExt::known`): a document's per-cell rows. A CSV of
/// the four suites gives their eight; one of the mixed suites or of KB⁶,
/// theirs.
pub fn suites_of(records: &[Record]) -> Vec<(&'static str, &'static str)> {
    crate::spec::SuiteExt::known()
        .map(|s| (s.suite(), s.ext_name()))
        .filter(|(suite, ext)| {
            records
                .iter()
                .any(|r| r.get("suite") == *suite && r.get("ext") == *ext)
        })
        .collect()
}

pub(crate) fn measured(r: &Record) -> bool {
    r.get("status") == "feasible" && !r.get("bytes_mean").is_empty()
}

pub(crate) fn bytes(r: &Record) -> f64 {
    r.num("bytes_mean").unwrap_or(f64::NAN)
}

pub(crate) fn pow2(r: &Record, c: &str) -> String {
    r.get(c)
        .parse::<u32>()
        .map_or("?".into(), |x| (1u64 << x).to_string())
}

/// A Markdown table; the columns of `numeric` right-aligned.
pub(crate) fn md(head: &[&str], numeric: &[usize], rows: &[Vec<String>]) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "| {} |", head.join(" | "));
    let _ = writeln!(
        s,
        "|{}|",
        (0..head.len())
            .map(|i| if numeric.contains(&i) { "---:" } else { "---" })
            .collect::<Vec<_>>()
            .join("|")
    );
    for r in rows {
        let _ = writeln!(s, "| {} |", r.join(" | "));
    }
    s
}

/// Prover B's configuration in words: A's ([`configuration`]), with the
/// input coset leaves and the batching when they are not the main
/// matrix's (no coset leaves, independent challenges).
pub fn b_configuration(r: &Record) -> String {
    let mut s = configuration(r);
    if r.get("coset_leaves") == "true" {
        s += "; input coset leaves";
    }
    if r.get("batching") == "powers" {
        s += "; powers batching";
    }
    s
}

/// A headline's configuration cell for a prover without a proof in the cell:
/// "none" found among its `records`, "—" when it has no record at all (on a
/// CSV of KB⁶, prover A).
pub(crate) fn no_proof(records: &[Record]) -> String {
    if records.is_empty() { "—" } else { "none" }.into()
}

/// A compact configuration: `ρ`, arity, final, cap, queries.
fn short(r: &Record) -> String {
    format!(
        "ρ 1/{}, a{} f{} c{}, q{}{}",
        pow2(r, "log_blowup"),
        pow2(r, "log_arity"),
        pow2(r, "log_final"),
        r.get("cap"),
        r.get("queries"),
        if r.get("coset_leaves") == "true" {
            ", coset"
        } else {
            ""
        }
    )
}

/// `b / a` as a ratio with two decimals.
pub(crate) fn ratio(b: f64, a: f64) -> String {
    if b.is_finite() && a.is_finite() && a > 0.0 {
        format!("{:.2}", b / a)
    } else {
        "—".into()
    }
}

pub(crate) fn within(r: &Record) -> bool {
    r.get("within_budget") == "true"
}

pub(crate) fn any(_: &Record) -> bool {
    true
}

/// Within prover A's search range: blowup and final length at most 128
/// (A's extended sweep's edge).
pub(crate) fn in_a_range(r: &Record) -> bool {
    r.num("log_blowup").is_some_and(|x| x <= 7.0) && r.num("log_final").is_some_and(|x| x <= 7.0)
}

/// A titled filter of records, the header of its ratio column, and whether
/// the table adds a like-for-like ratio (B's smallest that also lies within
/// A's search range, against the same A cell) and marks a B choice beyond
/// that range.
type Keep = (&'static str, fn(&Record) -> bool, &'static str, bool);

/// The headline: per statement and regime, B's smallest proof within A's
/// search range (like for like: A's search never left it), within the
/// wallet budget (with the like-for-like ratio next to it), and overall
/// (B's extended sweep widened to 1024), next to A's same cells (dashes
/// without any record of A's, as on a CSV of KB⁶).
pub fn headline(b: &[Record], a: &[Record]) -> String {
    let mut out = String::new();
    let keeps: [Keep; 3] = [
        (
            "Smallest within prover A's search range (blowup and final length at most 128): like for like",
            in_a_range,
            "B / A bytes",
            false,
        ),
        (
            "Smallest within the wallet budget",
            within,
            "B / A bytes",
            true,
        ),
        (
            "Smallest overall: B searched up to blowup and final length 1024, A up to 128",
            any,
            "B / A bytes, not like for like",
            false,
        ),
    ];
    for (title, keep, ratio_head, like_for_like) in keeps {
        let _ = writeln!(out, "**{title}.**\n");
        let mut rows = Vec::new();
        for statement in STATEMENTS {
            for regime in REGIMES {
                let rb = smallest(b, statement, regime, keep);
                let ra = smallest(a, statement, regime, keep);
                let cell = |r: Option<&Record>, b_side: bool| -> [String; 3] {
                    match r {
                        Some(r) => [
                            if b_side {
                                let mut c = b_configuration(r);
                                if like_for_like && !in_a_range(r) {
                                    c += " (beyond A's range)";
                                }
                                c
                            } else {
                                configuration(r)
                            },
                            format!("**{}**", group(bytes(r))),
                            times(r),
                        ],
                        None => [no_proof(if b_side { b } else { a }), "—".into(), "—".into()],
                    }
                };
                let mut row = vec![statement.to_string(), regime.to_string()];
                row.extend(cell(rb, true));
                row.extend(cell(ra, false));
                let a_bytes = ra.map_or(f64::NAN, bytes);
                row.push(ratio(rb.map_or(f64::NAN, bytes), a_bytes));
                if like_for_like {
                    let rbr = smallest(b, statement, regime, |r| keep(r) && in_a_range(r));
                    row.push(ratio(rbr.map_or(f64::NAN, bytes), a_bytes));
                }
                rows.push(row);
            }
        }
        let mut head = vec![
            "statement",
            "regime",
            "prover B",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "prover A",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            ratio_head,
        ];
        let mut numeric = vec![3, 4, 6, 7, 8];
        if like_for_like {
            head.push("B / A, B within A's range");
            numeric.push(9);
        }
        out += &md(&head, &numeric, &rows);
        out.push('\n');
    }
    out
}

/// Per statement, suite and extension of B's CSV ([`suites_of`]), and
/// regime: B's smallest proof next to A's, overall and within the budget.
pub fn per_cell(b: &[Record], a: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for (suite, ext) in suites_of(b) {
            for regime in REGIMES {
                let of = |r: &Record| r.get("suite") == suite && r.get("ext") == ext;
                let rb = smallest(b, statement, regime, of);
                let ra = smallest(a, statement, regime, of);
                let rbr = smallest(b, statement, regime, |r| of(r) && in_a_range(r));
                let rbw = smallest(b, statement, regime, |r| of(r) && within(r));
                let raw = smallest(a, statement, regime, |r| of(r) && within(r));
                let v = |r: Option<&Record>| r.map_or(f64::NAN, bytes);
                rows.push(vec![
                    statement.to_string(),
                    format!("{suite} {}", ext_label(ext)),
                    regime.to_string(),
                    rb.map_or("—".into(), short),
                    group(v(rb)),
                    group(v(rbr)),
                    group(v(ra)),
                    ratio(v(rbr), v(ra)),
                    group(v(rbw)),
                    group(v(raw)),
                    ratio(v(rbw), v(raw)),
                ]);
            }
        }
    }
    md(
        &[
            "statement",
            "suite",
            "regime",
            "B's smallest",
            "B bytes",
            "B bytes, blowup and final ≤ 128",
            "A bytes",
            "B / A, ≤ 128",
            "B within budget",
            "A within budget",
            "B / A",
        ],
        &[4, 5, 6, 7, 8, 9, 10],
        &rows,
    )
}

/// The records of `section`.
pub(crate) fn section<'a>(records: &'a [Record], name: &str) -> Vec<&'a Record> {
    records
        .iter()
        .filter(|r| r.get("section") == name)
        .collect()
}

pub(crate) fn ms(r: &Record, c: &str) -> String {
    r.num(c).map_or("—".into(), group)
}

pub(crate) fn grinding(r: &Record) -> String {
    format!(
        "{}/{}/{}/{}/{}",
        r.get("g_lookup"),
        r.get("g_ood"),
        r.get("g_batch"),
        r.get("g_commit"),
        r.get("g_query")
    )
}

pub(crate) fn budget(r: &Record) -> String {
    match r.get("within_budget").as_str() {
        "true" => "yes".into(),
        "false" => "no".into(),
        table::SKIPPED_OVER_BUDGET => "skipped".into(),
        _ => "—".into(),
    }
}

/// A column a full table adds after the blowup: its head and a record's cell.
pub(crate) type ShapeColumn = (&'static str, fn(&Record) -> String);

/// One row of a full table, with the columns `shape` after the blowup.
fn full_row(r: &Record, shape: &[ShapeColumn]) -> Vec<String> {
    let mut row = vec![
        r.get("statement"),
        format!("{} {}", r.get("suite"), ext_label(&r.get("ext"))),
        r.get("regime"),
        pow2(r, "log_blowup"),
    ];
    row.extend(shape.iter().map(|(_, cell)| cell(r)));
    if r.get("status") != "feasible" && r.get("status") != "baseline" {
        row.push(format!("{}: {}", r.get("status"), r.get("reason")));
        row.extend((0..7).map(|_| "—".to_string()));
        return row;
    }
    row.extend([
        format!("q{} g{}", r.get("queries"), grinding(r)),
        if r.get("composed_bits").is_empty() {
            "—".into()
        } else {
            r.get("composed_bits")
        },
        group(r.num("model_bytes").unwrap_or(f64::NAN)),
        group(bytes(r)),
        ms(r, "prove_ms_4t"),
        ms(r, "prove_ms_pool"),
        ms(r, "prove_ms_1t"),
        budget(r),
    ]);
    row
}

/// The heads of a full table, before and after its shape columns.
const FULL_HEAD: ([&str; 4], [&str; 8]) = (
    ["statement", "suite", "regime", "blowup"],
    [
        "queries, grinding l/o/b/c/q",
        "bits",
        "model B",
        "bytes",
        "4 thr ms",
        "16 thr ms",
        "1 thr ms",
        "within budget",
    ],
);

/// Every record of section `name`, one row each.
pub fn full_table(records: &[Record], name: &str) -> String {
    full_table_of(&section(records, name), &[])
}

/// [`full_table`] of `records`, with the columns `shape` after the blowup.
pub(crate) fn full_table_of(records: &[&Record], shape: &[ShapeColumn]) -> String {
    let rows: Vec<Vec<String>> = records.iter().map(|r| full_row(r, shape)).collect();
    let (before, after) = FULL_HEAD;
    let head: Vec<&str> = before
        .into_iter()
        .chain(shape.iter().map(|(head, _)| *head))
        .chain(after)
        .collect();
    let n = shape.len();
    // The blowup and the shape columns, then the sizes and the times.
    let numeric: Vec<usize> = (3..=3 + n).chain(6 + n..=10 + n).collect();
    md(&head, &numeric, &rows)
}

/// The byte-breakdown columns, grouped into the parts of the table.
const PARTS: [(&str, &[&str]); 12] = [
    ("input caps", &["b_commitments"]),
    (
        "openings at ζ, ζ·g",
        &[
            "b_ood_main",
            "b_ood_prep",
            "b_ood_perm",
            "b_ood_quotient",
            "b_ood_random",
        ],
    ),
    ("main leaves", &["b_q_main"]),
    ("preprocessed leaves", &["b_q_prep"]),
    ("LogUp leaves", &["b_q_perm"]),
    ("quotient leaves", &["b_q_quotient"]),
    ("randomizer leaves", &["b_q_random"]),
    ("input salts", &["b_input_salts"]),
    ("input siblings", &["b_input_merkle"]),
    (
        "FRI caps, leaves, salts",
        &["b_fri_commits", "b_fri_siblings", "b_fri_salts"],
    ),
    ("FRI siblings", &["b_fri_merkle"]),
    ("final, PoW, lengths", &["b_final_poly", "b_pow", "b_other"]),
];

/// Where the bytes go: the breakdown of the smallest proof per statement and
/// regime, in bytes and share of the proof.
pub fn where_bytes_go(b: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for regime in REGIMES {
            let Some(r) = smallest(b, statement, regime, any) else {
                continue;
            };
            let part = |cs: &[&str]| cs.iter().map(|c| r.num(c).unwrap_or(0.0)).sum::<f64>();
            let total: f64 = PARTS.iter().map(|(_, cs)| part(cs)).sum();
            let mut row = vec![statement.to_string(), regime.to_string(), short(r)];
            for (_, cs) in &PARTS {
                let v = part(cs);
                row.push(if total > 0.0 {
                    format!("{} ({:.0} %)", group(v), 100.0 * v / total)
                } else {
                    "—".into()
                });
            }
            row.push(group(total));
            rows.push(row);
        }
    }
    let mut head = vec!["statement", "regime", "configuration"];
    head.extend(PARTS.iter().map(|(n, _)| *n));
    head.push("total");
    md(&head, &(3..head.len()).collect::<Vec<_>>(), &rows)
}

/// The grinding trade-off: per base row, the queries, the measured bytes
/// and the 16-thread prove time at each query proof of work × cap on the
/// other sites.
pub fn grinding_tables(b: &[Record]) -> String {
    let mut bases: BTreeMap<String, Vec<&Record>> = BTreeMap::new();
    for r in section(b, "grinding") {
        let base = format!(
            "{} {} {} {}, ρ = 1/{}",
            r.get("statement"),
            r.get("suite"),
            ext_label(&r.get("ext")),
            r.get("regime"),
            pow2(r, "log_blowup")
        );
        bases.entry(base).or_default().push(r);
    }
    let budgets = ["0", "8", "12", "16", "20", "24"];
    let mut out = String::new();
    for (base, recs) in bases {
        let _ = writeln!(
            out,
            "**{base}**: queries · bytes · 16-thread ms; rows: query proof of work, columns: cap on the other sites.\n"
        );
        let mut rows = Vec::new();
        for qp in budgets {
            let mut row = vec![qp.to_string()];
            for mg in budgets {
                let r = recs
                    .iter()
                    .find(|r| r.get("query_pow_budget") == qp && r.get("max_grinding") == mg);
                row.push(match r {
                    Some(r) if measured(r) => format!(
                        "{} · {} · {}",
                        r.get("queries"),
                        group(bytes(r)),
                        ms(r, "prove_ms_pool")
                    ),
                    Some(r) if r.get("status") == "unbuildable" => "unbuildable".into(),
                    _ => "infeasible".into(),
                });
            }
            rows.push(row);
        }
        let mut head = vec!["qp \\ cap"];
        head.extend(budgets);
        out += &md(&head, &[1, 2, 3, 4, 5, 6], &rows);
        out.push('\n');
    }
    out
}

/// A FRI shape sweep's measured rows (section `name`), by cell.
pub fn shape_table(b: &[Record], name: &str) -> String {
    let rows: Vec<Vec<String>> = section(b, name)
        .into_iter()
        .filter(|r| measured(r))
        .map(|r| {
            vec![
                r.get("statement"),
                format!("{} {}", r.get("suite"), ext_label(&r.get("ext"))),
                r.get("regime"),
                pow2(r, "log_blowup"),
                pow2(r, "log_arity"),
                pow2(r, "log_final"),
                r.get("cap"),
                if r.get("coset_leaves") == "true" {
                    "yes".into()
                } else {
                    "no".into()
                },
                r.get("batching"),
                format!("q{} g{}", r.get("queries"), grinding(r)),
                group(r.num("model_bytes").unwrap_or(f64::NAN)),
                group(bytes(r)),
                ms(r, "prove_ms_4t"),
                ms(r, "prove_ms_pool"),
                ms(r, "prove_ms_1t"),
                budget(r),
            ]
        })
        .collect();
    md(
        &[
            "statement",
            "suite",
            "regime",
            "blowup",
            "arity",
            "final",
            "cap",
            "coset leaves",
            "batching",
            "queries, grinding l/o/b/c/q",
            "model B",
            "bytes",
            "4 thr ms",
            "16 thr ms",
            "1 thr ms",
            "within budget",
        ],
        &[3, 4, 5, 6, 10, 11, 12, 13, 14],
        &rows,
    )
}

/// The size model against the measured bytes: per section and over all,
/// the rows measured by the run itself (copies excluded), their mean signed
/// and absolute error (`model_err_pct`: the model's expected bytes against
/// the mean of the row's proofs) and the worst.
pub fn model_accuracy(b: &[Record]) -> String {
    let mut by: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    for r in b
        .iter()
        .filter(|r| !r.get("bytes_mean").is_empty() && r.get("measured_as").is_empty())
    {
        let Some(e) = r.num("model_err_pct") else {
            continue;
        };
        by.entry(r.get("section")).or_default().push(e);
        by.entry("all".into()).or_default().push(e);
    }
    let rows: Vec<Vec<String>> = by
        .iter()
        .map(|(s, errs)| {
            let n = errs.len() as f64;
            let mean = errs.iter().sum::<f64>() / n;
            let mean_abs = errs.iter().map(|e| e.abs()).sum::<f64>() / n;
            let worst = errs
                .iter()
                .copied()
                .max_by(|a, b| a.abs().total_cmp(&b.abs()))
                .unwrap_or(f64::NAN);
            let within1 = errs.iter().filter(|e| e.abs() < 1.0).count();
            vec![
                s.clone(),
                errs.len().to_string(),
                format!("{mean:+.2} %"),
                format!("{mean_abs:.2} %"),
                format!("{worst:+.2} %"),
                within1.to_string(),
            ]
        })
        .collect();
    md(
        &[
            "section",
            "measured rows",
            "mean error",
            "mean |error|",
            "worst error",
            "rows within ±1 %",
        ],
        &[1, 2, 3, 4, 5],
        &rows,
    )
}

/// The `n` largest model errors, with their rows.
pub fn worst_model_errors(b: &[Record], n: usize) -> String {
    let mut errs: Vec<&Record> = b
        .iter()
        .filter(|r| r.get("measured_as").is_empty() && r.num("model_err_pct").is_some())
        .collect();
    let e = |r: &Record| r.num("model_err_pct").unwrap_or(0.0).abs();
    errs.sort_by(|x, y| e(y).total_cmp(&e(x)));
    let rows: Vec<Vec<String>> = errs
        .into_iter()
        .take(n)
        .map(|r| {
            vec![
                r.get("section"),
                r.get("statement"),
                format!("{} {}", r.get("suite"), ext_label(&r.get("ext"))),
                r.get("regime"),
                short(r),
                r.get("proofs"),
                group(r.num("model_bytes").unwrap_or(f64::NAN)),
                group(bytes(r)),
                format!(
                    "{} – {}",
                    group(r.num("bytes_min").unwrap_or(f64::NAN)),
                    group(r.num("bytes_max").unwrap_or(f64::NAN))
                ),
                format!("{} %", r.get("model_err_pct")),
            ]
        })
        .collect();
    md(
        &[
            "section",
            "statement",
            "suite",
            "regime",
            "configuration",
            "proofs",
            "model B",
            "mean B",
            "min – max B",
            "error",
        ],
        &[5, 6, 7, 8, 9],
        &rows,
    )
}

/// The generators, the threads and the budget, in counts and medians.
pub fn summary(b: &[Record]) -> String {
    let own: Vec<&Record> = b
        .iter()
        .filter(|r| measured(r) && r.get("measured_as").is_empty())
        .collect();
    let mut s = String::new();
    let count = |col: &str, v: &str| own.iter().filter(|r| r.get(col) == v).count();
    let baseline: Vec<&Record> = b.iter().filter(|r| r.get("status") == "baseline").collect();
    let _ = writeln!(
        s,
        "- Rows: {} measured by the run, {} copies of a configuration measured under another key, {} infeasible, {} unbuildable, and {} baseline rows ({} measured, {} copies).",
        own.len(),
        b.iter()
            .filter(|r| measured(r) && !r.get("measured_as").is_empty())
            .count(),
        b.iter().filter(|r| r.get("status") == "infeasible").count(),
        b.iter()
            .filter(|r| r.get("status") == "unbuildable")
            .count(),
        baseline.len(),
        baseline
            .iter()
            .filter(|r| r.get("measured_as").is_empty())
            .count(),
        baseline
            .iter()
            .filter(|r| !r.get("measured_as").is_empty())
            .count(),
    );
    let _ = writeln!(
        s,
        "- Faster generator: on 16 threads ChaCha12 in {} rows, counter-mode Poseidon2 in {}; on four threads ChaCha12 in {}, counter mode in {}.",
        count("fast_rng", "chacha12"),
        count("fast_rng", "ctr-p2"),
        count("fast_rng_4t", "chacha12"),
        count("fast_rng_4t", "ctr-p2"),
    );
    // The median of `v` times `scale`, or a dash without any value.
    let median = |v: &[f64], scale: f64, decimals: usize| {
        table::median(v.to_vec()).map_or("—".to_string(), |m| format!("{:.decimals$}", scale * m))
    };
    let gap: Vec<f64> = own
        .iter()
        .filter_map(|r| {
            let c = r.num("prove_ms_pool_ctr")?;
            let h = r.num("prove_ms_pool_chacha")?;
            Some((c - h).abs() / c.max(h))
        })
        .collect();
    let one_four: Vec<f64> = own
        .iter()
        .filter_map(|r| Some(r.num("prove_ms_1t")? / r.num("prove_ms_4t")?))
        .collect();
    let four_pool: Vec<f64> = own
        .iter()
        .filter_map(|r| Some(r.num("prove_ms_4t")? / r.num("prove_ms_pool")?))
        .collect();
    let _ = writeln!(
        s,
        "- Median gap between the generators on 16 threads, relative to the slower: {} % ({} rows).",
        median(&gap, 100.0, 1),
        gap.len()
    );
    let _ = writeln!(
        s,
        "- One thread over four: median {}× ({} rows); four threads over 16: median {}× ({} rows).",
        median(&one_four, 1.0, 2),
        one_four.len(),
        median(&four_pool, 1.0, 2),
        four_pool.len()
    );
    for statement in ["PoL", "ZKTransfer"] {
        let rows: Vec<&&Record> = own
            .iter()
            .filter(|r| r.get("statement") == statement)
            .collect();
        let n = |v: &str| rows.iter().filter(|r| r.get("within_budget") == v).count();
        let _ = writeln!(
            s,
            "- {statement}: {} rows within the budget, {} over it, {} skipped as far over it (of {} measured).",
            n("true"),
            n("false"),
            n(table::SKIPPED_OVER_BUDGET),
            rows.len()
        );
    }
    s
}

/// Every table of prover B's document.
pub fn markdown(b: &[Record], a: &[Record]) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "## Headline: prover B against prover A\n");
    s += &headline(b, a);
    let _ = writeln!(s, "### Per suite and extension\n");
    s += &per_cell(b, a);
    let _ = writeln!(s, "\n## Summary\n");
    s += &summary(b);
    let _ = writeln!(s, "\n## Where the bytes go\n");
    s += &where_bytes_go(b);
    let _ = writeln!(s, "\n## Grinding trade-off\n");
    s += &grinding_tables(b);
    let _ = writeln!(s, "## FRI shape sweep\n");
    s += &shape_table(b, "fri-shape");
    let _ = writeln!(s, "\n## Extended sweep\n");
    s += &shape_table(b, "fri-extended");
    let _ = writeln!(s, "\n## Model accuracy\n");
    s += &model_accuracy(b);
    s.push('\n');
    s += &worst_model_errors(b, 10);
    let _ = writeln!(s, "\n## Main matrix\n");
    s += &full_table(b, "main");
    let _ = writeln!(s, "\n## PoQ\n");
    s += &full_table(b, "poq");
    let _ = writeln!(s, "\n## Baseline\n");
    s += &full_table(b, "baseline");
    s
}
