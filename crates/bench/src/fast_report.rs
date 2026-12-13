//! The 2026-12-10 document's tables (`matrix --markdown`), from the fast
//! prover's CSV: the smallest proof within the wallet budget
//! ([`wallet_table`]), and the re-pin on calculator v2 against the CSV before
//! it ([`repin_counts`], [`before_after`]).
//!
//! "Smallest" here ranks by the measured bytes (`bytes_mean`) over every
//! section of the CSV, feasible and measured rows only.

use std::collections::BTreeMap;
use std::fmt::Write;

use pq_security::{FriShape, Grinding, Regime, Report, assess};

use crate::report::{ext_label, group};
use crate::rows::{Instances, zk_shape};
use crate::spec::Spec;
use crate::table::{self, Record};

/// The CSV of prover A's 2026-12-10 run (in `docs/benchmarks`), the matrix
/// binary's default and the CSV the prover-B documents compare against.
pub const CSV_STEM: &str = "2026-12-10-prover-a-fast";

const REGIMES: [&str; 3] = ["proven-UDR", "proven-JB", "conjectured"];
const STATEMENTS: [&str; 2] = ["ZKTransfer", "PoL"];

fn pow2(r: &Record, c: &str) -> String {
    r.get(c)
        .parse::<u32>()
        .map_or("?".into(), |x| (1u64 << x).to_string())
}

fn measured(r: &Record) -> bool {
    r.get("status") == "feasible" && !r.get("bytes_mean").is_empty()
}

/// The smallest measured feasible record of `statement` in `regime` that
/// `keep` accepts, by measured bytes.
pub fn smallest<'a>(
    records: &'a [Record],
    statement: &str,
    regime: &str,
    keep: impl Fn(&Record) -> bool,
) -> Option<&'a Record> {
    records
        .iter()
        .filter(|r| {
            measured(r) && r.get("statement") == statement && r.get("regime") == regime && keep(r)
        })
        .min_by(|a, b| {
            let m = |r: &Record| r.num("bytes_mean").unwrap_or(f64::INFINITY);
            m(a).total_cmp(&m(b))
        })
}

/// The grinding of `r` other than the query proof of work, by site, and
/// the query proof of work if it is not 16.
pub fn grinding_words(r: &Record) -> String {
    let sites: Vec<(&str, String)> = [
        ("lookup", "g_lookup"),
        ("ood", "g_ood"),
        ("batch", "g_batch"),
        ("commit", "g_commit"),
    ]
    .into_iter()
    .map(|(name, c)| (name, r.get(c)))
    .filter(|(_, g)| !g.is_empty() && g != "0")
    .collect();
    let mut out = match sites.as_slice() {
        [] => String::new(),
        [(name, g)] if *name != "commit" => format!("; {name} grinding {g}"),
        _ => format!(
            "; grinding {}",
            sites
                .iter()
                .map(|(name, g)| {
                    if *name == "commit" {
                        format!("commit {g} per round")
                    } else {
                        format!("{name} {g}")
                    }
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
    };
    let q = r.get("g_query");
    if q != "16" {
        let _ = write!(out, "; query proof of work {q}");
    }
    out
}

/// The configuration of `r` in words: suite and extension, FRI shape,
/// queries, grinding; with the BCIKS20 level next to a KoalaBear proven-JB
/// row.
pub fn configuration(r: &Record) -> String {
    let mut s = format!(
        "{} {}, ρ = 1/{}, arity {}, final {}, cap {}, {} queries{}",
        r.get("suite"),
        ext_label(&r.get("ext")),
        pow2(r, "log_blowup"),
        pow2(r, "log_arity"),
        pow2(r, "log_final"),
        r.get("cap"),
        r.get("queries"),
        grinding_words(r)
    );
    if !r.get("bciks20_bits").is_empty() && r.get("regime") == "proven-JB" {
        let _ = write!(s, " (BCIKS20: {} bits)", r.get("bciks20_bits"));
    }
    s
}

/// A time in ms, grouped, or `—`.
fn ms(r: &Record, c: &str) -> String {
    r.num(c).map_or("—".into(), group)
}

/// `4 thr / 16 thr / 1 thr` prove times of `r`: the four-thread time marked
/// `(over)` when over the budget, `skipped` when the wallet pass skipped it.
pub fn times(r: &Record) -> String {
    let four = match r.get("within_budget").as_str() {
        table::SKIPPED_OVER_BUDGET => "skipped".to_string(),
        "false" => format!("{} (over)", ms(r, "prove_ms_4t")),
        _ => ms(r, "prove_ms_4t"),
    };
    format!(
        "{four} / {} / {}",
        ms(r, "prove_ms_pool"),
        ms(r, "prove_ms_1t")
    )
}

/// A Markdown table; the columns of `numeric` right-aligned.
fn markdown_table(head: &[&str], numeric: &[usize], rows: &[Vec<String>]) -> String {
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

/// The wallet table: per statement and regime, the smallest proof within
/// the wallet budget (`within_budget`), and the smallest overall.
pub fn wallet_table(records: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for regime in REGIMES {
            let within = smallest(records, statement, regime, |r| {
                r.get("within_budget") == "true"
            });
            let overall = smallest(records, statement, regime, |_| true);
            let mut row = vec![statement.to_string(), regime.to_string()];
            match within {
                Some(w) => row.extend([
                    configuration(w),
                    format!("**{}**", group(w.num("bytes_mean").unwrap_or(f64::NAN))),
                    times(w),
                ]),
                None => row.extend(["none".into(), "—".into(), "—".into()]),
            }
            match overall {
                Some(o) if within.is_some_and(|w| w.get("key") == o.get("key")) => row.extend([
                    "the same".into(),
                    group(o.num("bytes_mean").unwrap_or(f64::NAN)),
                    times(o),
                ]),
                Some(o) => row.extend([
                    configuration(o),
                    group(o.num("bytes_mean").unwrap_or(f64::NAN)),
                    times(o),
                ]),
                None => row.extend(["none".into(), "—".into(), "—".into()]),
            }
            rows.push(row);
        }
    }
    markdown_table(
        &[
            "statement",
            "regime",
            "smallest within the wallet budget",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "smallest overall",
            "bytes",
            "ms, 4 / 16 / 1 thr",
        ],
        &[3, 4, 6, 7],
        &rows,
    )
}

/// The configuration columns a re-pin compares: queries and grinding per
/// site.
const CONFIGURATION: [&str; 6] = [
    "queries", "g_lookup", "g_ood", "g_batch", "g_commit", "g_query",
];

/// The hash term added to the algebraic level ([`findings`]).
pub const HASH_TERM: &str = "hash term added";
/// BCIKS20's Johnson curve bound on Goldilocks ([`findings`]).
pub const BCIKS20_GL: &str = "BCIKS20 on GL";
/// DEEP charged `L²` ([`findings`]).
pub const DEEP_L2: &str = "DEEP L²";
/// The tight LogUp count ([`findings`]).
pub const TIGHT_LOGUP: &str = "tight LogUp";
/// The exact grinding credit ([`findings`]).
pub const GRINDING_CREDIT: &str = "exact grinding credit";
/// The changes in their table order.
const CHANGES: [&str; 5] = [HASH_TERM, BCIKS20_GL, DEEP_L2, TIGHT_LOGUP, GRINDING_CREDIT];

/// The calculator-v2 changes a re-tuned row moved by, from its field,
/// regime and the columns that moved (`before` → `after`, the same key):
///
/// - [`HASH_TERM`], the hash term added to the algebraic level: on
///   Goldilocks the composed target is 129 algebraic bits, so proven-UDR,
///   conjectured and GL⁵ proven-JB take more queries;
/// - [`BCIKS20_GL`], BCIKS20's Johnson curve bound on Goldilocks: GL³
///   proven-JB takes more queries or batch and commit grinding;
/// - [`DEEP_L2`], DEEP charged `L²`: KoalaBear proven-JB takes
///   out-of-domain grinding;
/// - [`TIGHT_LOGUP`], the tight LogUp count: KoalaBear proven-JB drops its
///   lookup grinding;
/// - [`GRINDING_CREDIT`], the exact grinding credit: any other move.
pub fn findings(before: &Record, after: &Record) -> Vec<&'static str> {
    let moved = |c: &str| before.get(c) != after.get(c);
    let gl = after.get("ext").starts_with("GL");
    let jb = after.get("regime") == "proven-JB";
    let mut out = Vec::new();
    if gl && (!jb || after.get("ext") == "GL5") && moved("queries") {
        out.push(HASH_TERM);
    }
    if gl && jb && after.get("ext") == "GL3" {
        out.push(BCIKS20_GL);
    }
    if !gl && jb && moved("g_ood") {
        out.push(DEEP_L2);
    }
    if !gl && jb && moved("g_lookup") {
        out.push(TIGHT_LOGUP);
    }
    if out.is_empty() {
        out.push(GRINDING_CREDIT);
    }
    out
}

/// The re-pin per section: rows before and after, unchanged (the same
/// configuration, measurement kept), re-tuned (measured again) by finding
/// ([`findings`]), dropped (no longer built: the FRI shape sweep's top
/// ranks moved) and new; and the rows whose zero-knowledge total moved (the
/// LogUp zero-denominator term, a calculator column only).
pub fn repin_counts(before: &[Record], after: &[Record]) -> String {
    #[derive(Default)]
    struct Count {
        before: usize,
        after: usize,
        unchanged: usize,
        retuned: usize,
        by: BTreeMap<&'static str, usize>,
        dropped: usize,
        new: usize,
        zk: usize,
    }
    let mut counts = BTreeMap::<String, Count>::new();
    let find = |rs: &'_ [Record], key: &str| rs.iter().position(|r| r.get("key") == key);
    for b in before {
        let c = counts.entry(b.get("section")).or_default();
        c.before += 1;
        if find(after, &b.get("key")).is_none() {
            c.dropped += 1;
        }
    }
    for a in after {
        let c = counts.entry(a.get("section")).or_default();
        c.after += 1;
        let Some(i) = find(before, &a.get("key")) else {
            c.new += 1;
            continue;
        };
        let b = &before[i];
        if b.get("zk_total") != a.get("zk_total") {
            c.zk += 1;
        }
        if CONFIGURATION.iter().all(|col| b.get(col) == a.get(col))
            && (b.get("status") == "infeasible") == (a.get("status") == "infeasible")
        {
            c.unchanged += 1;
        } else {
            c.retuned += 1;
            for f in findings(b, a) {
                *c.by.entry(f).or_default() += 1;
            }
        }
    }
    let names = CHANGES;
    let mut rows = Vec::new();
    let mut total = vec![0usize; 7 + names.len()];
    for (section, c) in &counts {
        let mut v = vec![c.before, c.after, c.unchanged, c.retuned];
        v.extend(names.iter().map(|n| c.by.get(n).copied().unwrap_or(0)));
        v.extend([c.dropped, c.new, c.zk]);
        for (t, x) in total.iter_mut().zip(&v) {
            *t += x;
        }
        let mut row = vec![section.clone()];
        row.extend(v.iter().map(ToString::to_string));
        rows.push(row);
    }
    let mut row = vec!["total".to_string()];
    row.extend(total.iter().map(ToString::to_string));
    rows.push(row);
    markdown_table(
        &[
            "section",
            "rows before",
            "rows after",
            "unchanged",
            "re-tuned",
            HASH_TERM,
            BCIKS20_GL,
            DEEP_L2,
            TIGHT_LOGUP,
            GRINDING_CREDIT,
            "dropped",
            "new",
            "zk total moved",
        ],
        &(1..13).collect::<Vec<_>>(),
        &rows,
    )
}

/// The calculator-v2 reports of the configuration `r` records (its key's
/// statement, suite and FRI shape, its queries and grinding), on
/// `instances`: what calculator v2 says of a calculator-v1 row as it was
/// measured.
pub fn assess_record(r: &Record, instances: &Instances) -> Option<Vec<Report>> {
    let spec = Spec::from_key(&r.get("key"))?;
    let num = |c: &str| r.get(c).parse::<usize>().ok();
    let fri = FriShape {
        log_blowup: spec.log_blowup,
        num_queries: num("queries")?,
        log_folding_factor: spec.log_arity,
        log_final_poly_len: spec.log_final,
        cap_height: spec.cap,
        grinding: Grinding {
            lookup: num("g_lookup")?,
            ood: num("g_ood")?,
            batch: num("g_batch")?,
            commit_per_round: num("g_commit")?,
            query: num("g_query")?,
        },
    };
    let se = spec.suite_ext;
    assess(
        instances.get(se, spec.statement),
        &fri,
        se.ext(),
        &se.hash(),
        &zk_shape(se),
    )
    .ok()
}

/// The composed / algebraic levels of `r` in its regime: its own columns
/// for a calculator-v2 record; for a calculator-v1 record, its v1 level and
/// calculator v2's levels of the same configuration.
fn levels(r: &Record, instances: &Instances) -> String {
    let regime = r.get("regime");
    if r.calculator() == table::CALCULATOR {
        return format!("{} / {}", r.get("composed_bits"), r.get("algebraic_bits"));
    }
    let col = match regime.as_str() {
        "proven-UDR" => "udr_bits",
        "proven-JB" => "jb_bits",
        _ => "conj_bits",
    };
    let v2 = assess_record(r, instances).and_then(|reports| {
        let i = REGIMES.iter().position(|g| *g == regime)?;
        let rep = reports.get(i)?;
        debug_assert_eq!(rep.regime, Regime::ALL[i]);
        Some(format!(
            "{:.2} / {:.2}{}{}",
            rep.composed_bits,
            rep.algebraic_bits,
            if rep.passes_128 { "" } else { " (fails)" },
            rep.bciks20_bits
                .map_or(String::new(), |b| format!("; BCIKS20 {b:.2}"))
        ))
    });
    format!("v1 {}; v2 {}", r.get(col), v2.unwrap_or_else(|| "—".into()))
}

/// Before and after the re-pin: per statement and regime, the smallest row
/// of `before` (calculator v1) and of `after` (calculator v2), overall and
/// within the wallet budget: configuration, bytes, queries, grinding
/// (lookup/ood/batch/commit/query), composed / algebraic bits (a v1 row: its
/// v1 level, then calculator v2's of the same configuration, on
/// `instances`), and prove ms on 4 / 16 / 1 threads.
pub fn before_after(before: &[Record], after: &[Record], instances: &Instances) -> String {
    let mut out = String::new();
    for (title, within) in [
        ("Smallest overall", false),
        ("Smallest within the wallet budget", true),
    ] {
        let keep = |r: &Record| !within || r.get("within_budget") == "true";
        let mut rows = Vec::new();
        for statement in STATEMENTS {
            for regime in REGIMES {
                for (calc, records) in [("v1", before), ("v2", after)] {
                    let Some(r) = smallest(records, statement, regime, keep) else {
                        continue;
                    };
                    rows.push(vec![
                        statement.to_string(),
                        regime.to_string(),
                        calc.to_string(),
                        configuration(r),
                        group(r.num("bytes_mean").unwrap_or(f64::NAN)),
                        r.get("queries"),
                        format!(
                            "{}/{}/{}/{}/{}",
                            r.get("g_lookup"),
                            r.get("g_ood"),
                            r.get("g_batch"),
                            r.get("g_commit"),
                            r.get("g_query")
                        ),
                        levels(r, instances),
                        times(r),
                    ]);
                }
            }
        }
        let _ = writeln!(out, "**{title}.**\n");
        out += &markdown_table(
            &[
                "statement",
                "regime",
                "calculator",
                "configuration",
                "bytes",
                "queries",
                "grinding l/o/b/c/q",
                "bits, composed / algebraic",
                "ms, 4 / 16 / 1 thr",
            ],
            &[4, 5, 8],
            &rows,
        );
        out.push('\n');
    }
    out
}
