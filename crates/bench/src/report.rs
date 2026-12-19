//! The document's Markdown tables, from the CSV ([`markdown`]).
//!
//! "Smallest" ranks by the calculator's expected bytes (`model_bytes`), as
//! the row sets do; the measured bytes are the mean of the row's proofs.

use std::fmt::Write;
use std::path::Path;

use crate::table::{self, Record};

/// The extension's name with its degree as a superscript.
pub fn ext_label(ext: &str) -> &'static str {
    match ext {
        "GL3" => "GL³",
        "GL5" => "GL⁵",
        "KB5" => "KB⁵",
        "KB6" => "KB⁶",
        "KB8" => "KB⁸",
        _ => "?",
    }
}

const REGIMES: [&str; 3] = ["proven-UDR", "proven-JB", "conjectured"];
const STATEMENTS: [&str; 2] = ["ZKTransfer", "PoL"];

/// `n` with a space every three digits.
pub fn group(n: f64) -> String {
    if !n.is_finite() {
        return "—".into();
    }
    let s = format!("{:.0}", n.abs());
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i).is_multiple_of(3) {
            out.push(' ');
        }
        out.push(c);
    }
    if n < 0.0 { format!("−{out}") } else { out }
}

fn num(r: &Record, c: &str) -> f64 {
    r.num(c).unwrap_or(f64::NAN)
}

fn cell(r: &Record, c: &str) -> String {
    let v = r.get(c);
    if v.is_empty() { "—".into() } else { v }
}

fn bytes(r: &Record, c: &str) -> String {
    r.num(c).map_or("—".into(), group)
}

fn table(head: &[&str], rows: &[Vec<String>]) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "| {} |", head.join(" | "));
    let _ = writeln!(
        s,
        "|{}|",
        head.iter()
            .enumerate()
            .map(|(i, _)| if i < 4 { "---" } else { "---:" })
            .collect::<Vec<_>>()
            .join("|")
    );
    for r in rows {
        let _ = writeln!(s, "| {} |", r.join(" | "));
    }
    s
}

fn blowup(r: &Record) -> String {
    pow2(r, "log_blowup")
}

fn pow2(r: &Record, c: &str) -> String {
    r.get(c)
        .parse::<u32>()
        .map_or("?".into(), |x| (1u64 << x).to_string())
}

/// Grinding per site: lookup / ood / batch / commit (per round) / query.
fn grinding(r: &Record) -> String {
    if r.get("queries").is_empty() {
        return "—".into();
    }
    format!(
        "{}/{}/{}/{}/{}",
        r.get("g_lookup"),
        r.get("g_ood"),
        r.get("g_batch"),
        r.get("g_commit"),
        r.get("g_query")
    )
}

fn target_quantum(r: &Record) -> String {
    match r.get("regime").as_str() {
        "proven-UDR" => cell(r, "udr_quantum"),
        "proven-JB" => cell(r, "jb_quantum"),
        _ => cell(r, "conj_quantum"),
    }
}

fn jb(r: &Record) -> String {
    if r.get("jb_bits").is_empty() {
        return "—".into();
    }
    format!("{} (m = {})", r.get("jb_bits"), cell(r, "jb_m"))
}

fn salts(r: &Record) -> String {
    match (r.num("salt_bits"), r.num("log2_leaves")) {
        (Some(s), Some(l)) => format!("{s:.0} − {l:.2}"),
        _ => "—".into(),
    }
}

fn err(r: &Record) -> String {
    r.num("model_err_pct")
        .map_or("—".into(), |e| format!("{e:+.2} %"))
}

fn measured(r: &Record) -> bool {
    !r.get("bytes_mean").is_empty()
}

/// The records of section `name`. Every section but the baseline and the
/// grinding trade-off keeps only the main table's budgets (query proof of
/// work 16, every other site at most 16): a run with other `--query-pow` or
/// `--max-grinding` appends its rows to the same CSV under other keys, and
/// they are not mixed into these tables.
fn section<'a>(records: &'a [Record], name: &str) -> Vec<&'a Record> {
    let default_budgets = |r: &Record| {
        r.get("query_pow_budget") == crate::rows::QUERY_POW.to_string()
            && r.get("max_grinding") == crate::rows::MAX_GRINDING.to_string()
    };
    records
        .iter()
        .filter(|r| r.get("section") == name)
        .filter(|r| matches!(name, "baseline" | "grinding") || default_budgets(r))
        .collect()
}

/// The feasible measured record with the fewest expected bytes.
fn smallest<'a>(rows: impl IntoIterator<Item = &'a Record>) -> Option<&'a Record> {
    rows.into_iter()
        .filter(|r| r.get("status") == "feasible" && measured(r))
        .min_by(|a, b| num(a, "model_bytes").total_cmp(&num(b, "model_bytes")))
}

/// The smallest record per (regime, statement) of `rows`.
fn smallest_each<'a>(rows: &[&'a Record]) -> Vec<&'a Record> {
    let mut pick = Vec::new();
    for regime in REGIMES {
        for st in STATEMENTS {
            if let Some(r) = smallest(
                rows.iter()
                    .copied()
                    .filter(|r| r.get("regime") == regime && r.get("statement") == st),
            ) {
                pick.push(r);
            }
        }
    }
    pick
}

/// The columns of a full row.
const ROW_HEAD: [&str; 20] = [
    "statement",
    "suite",
    "ext",
    "regime",
    "blowup",
    "queries",
    "grinding l/o/b/c/q",
    "proven-UDR",
    "proven-JB",
    "conjectured",
    "quantum",
    "salts s − log2 L",
    "bytes",
    "model error",
    "prove 1 thr ms",
    "prove pool ms",
    "verify ms",
    "peak MiB 1 thr / pool",
    "retries / proofs",
    "status",
];

fn row_cells(r: &Record) -> Vec<String> {
    let status = match r.get("status").as_str() {
        "feasible" | "baseline" => "ok".to_string(),
        s => format!("{s}: {}", r.get("reason")),
    };
    vec![
        r.get("statement"),
        r.get("suite"),
        ext_label(&r.get("ext")).into(),
        r.get("regime"),
        blowup(r),
        cell(r, "queries"),
        grinding(r),
        cell(r, "udr_bits"),
        jb(r),
        cell(r, "conj_bits"),
        target_quantum(r),
        salts(r),
        bytes(r, "bytes_mean"),
        err(r),
        bytes(r, "prove_ms_1t"),
        bytes(r, "prove_ms_pool"),
        cell(r, "verify_ms_pool"),
        format!("{} / {}", cell(r, "rss_1t_mib"), cell(r, "rss_pool_mib")),
        format!("{}/{}", cell(r, "retries"), cell(r, "proofs")),
        status,
    ]
}

/// The headline: the smallest ZKTransfer and PoL per regime in `rows`.
fn headline(rows: &[&Record]) -> String {
    let mut out = Vec::new();
    for r in smallest_each(rows) {
        let mut c = row_cells(r);
        c.truncate(19);
        c.insert(
            5,
            format!(
                "{}/{}/{}",
                pow2(r, "log_arity"),
                pow2(r, "log_final"),
                r.get("cap")
            ),
        );
        c.insert(14, bytes(r, "model_bytes"));
        out.push(c);
    }
    let mut head: Vec<&str> = ROW_HEAD[..19].to_vec();
    head.insert(5, "arity / final / cap");
    head.insert(14, "expected bytes");
    table(&head, &out)
}

/// The per-part breakdown of `rows` (columns), with each part's share.
fn where_bytes_go(rows: &[&Record]) -> String {
    let parts: [(&str, &str); 20] = [
        (
            "commitments (main, permutation, quotient, randomizer caps)",
            "b_commitments",
        ),
        ("OOD values: main", "b_ood_main"),
        ("OOD values: preprocessed", "b_ood_prep"),
        ("OOD values: permutation (LogUp)", "b_ood_perm"),
        ("OOD values: quotient", "b_ood_quotient"),
        (
            "OOD values: random (randomizer, random codewords)",
            "b_ood_random",
        ),
        ("opened rows: main", "b_q_main"),
        ("opened rows: preprocessed", "b_q_prep"),
        ("opened rows: permutation (LogUp)", "b_q_perm"),
        ("opened rows: quotient", "b_q_quotient"),
        (
            "opened rows: random (randomizer rows, random-codeword columns)",
            "b_q_random",
        ),
        ("salts: input trees", "b_input_salts"),
        ("Merkle paths: input trees", "b_input_merkle"),
        ("FRI commit phase: layer commitments", "b_fri_commits"),
        ("FRI commit phase: sibling values", "b_fri_siblings"),
        ("FRI commit phase: salts", "b_fri_salts"),
        ("FRI commit phase: Merkle paths", "b_fri_merkle"),
        ("final polynomial", "b_final_poly"),
        ("proof-of-work witnesses", "b_pow"),
        ("lengths, LogUp terminal, degree bits", "b_other"),
    ];
    let mut head = vec!["part".to_string()];
    for r in rows {
        head.push(format!(
            "{} {} {} {} b={} a/f/c={}/{}/{}",
            r.get("statement"),
            r.get("regime"),
            r.get("suite"),
            ext_label(&r.get("ext")),
            blowup(r),
            pow2(r, "log_arity"),
            pow2(r, "log_final"),
            r.get("cap")
        ));
    }
    let share = |r: &Record, col: &str| {
        let v = num(r, col);
        let t = num(r, "bytes_mean");
        format!("{} ({:.1} %)", group(v), 100.0 * v / t)
    };
    let mut lines: Vec<Vec<String>> = parts
        .iter()
        .map(|(name, col)| {
            let mut l = vec![(*name).to_string()];
            l.extend(rows.iter().map(|r| share(r, col)));
            l
        })
        .collect();
    let mut l = vec!["**total (mean of the proofs)**".to_string()];
    l.extend(
        rows.iter()
            .map(|r| format!("**{}**", bytes(r, "bytes_mean"))),
    );
    lines.push(l);
    let mut l = vec!["Merkle digests sent: input / FRI".to_string()];
    l.extend(
        rows.iter()
            .map(|r| format!("{} / {}", r.get("b_input_digests"), r.get("b_fri_digests"))),
    );
    lines.push(l);
    let head: Vec<&str> = head.iter().map(String::as_str).collect();
    table(&head, &lines)
}

/// The grinding trade-off: one table per (regime, statement), one line per
/// distinct configuration.
fn grinding_tables(rows: &[&Record]) -> String {
    let mut s = String::new();
    // One table per swept row, in the order of the CSV.
    let id = |r: &Record| {
        (
            r.get("regime"),
            r.get("statement"),
            r.get("suite"),
            r.get("ext"),
        )
    };
    let mut ids = Vec::new();
    for r in rows {
        if !ids.contains(&id(r)) {
            ids.push(id(r));
        }
    }
    for this in ids {
        let (regime, st) = (this.0.clone(), this.1.clone());
        let mine: Vec<&Record> = rows.iter().copied().filter(|r| id(r) == this).collect();
        let Some(first) = mine.first() else { continue };
        let _ = writeln!(
            s,
            "\n**{st}, {regime}** ({} {}, blowup {}):\n",
            first.get("suite"),
            ext_label(&first.get("ext")),
            blowup(first)
        );
        let mut lines = Vec::new();
        for qp in [0, 8, 12, 16, 20, 24] {
            // Budgets giving the same configuration share a line.
            let mut seen: Vec<(String, Vec<String>, &Record)> = Vec::new();
            for r in mine
                .iter()
                .copied()
                .filter(|r| r.get("query_pow_budget") == qp.to_string())
            {
                let key = if r.get("status") == "feasible" {
                    r.get("params")
                } else {
                    format!("{}: {}", r.get("status"), r.get("reason"))
                };
                match seen.iter_mut().find(|(k, _, _)| *k == key) {
                    Some(e) => e.1.push(r.get("max_grinding")),
                    None => seen.push((key, vec![r.get("max_grinding")], r)),
                }
            }
            for (_, mgs, r) in seen {
                let ok = r.get("status") == "feasible";
                let or = |v: String| if ok { v } else { "—".into() };
                lines.push(vec![
                    qp.to_string(),
                    mgs.join(", "),
                    or(cell(r, "queries")),
                    or(grinding(r)),
                    or(match num(r, "expected_hashes") {
                        h if h > 0.0 => format!("2^{:.1}", h.log2()),
                        _ => "0".into(),
                    }),
                    or(bytes(r, "bytes_mean")),
                    or(bytes(r, "model_bytes")),
                    or(err(r)),
                    or(bytes(r, "prove_ms_pool")),
                    or(cell(r, "verify_ms_pool")),
                    if ok {
                        "ok".into()
                    } else {
                        format!("{}: {}", r.get("status"), r.get("reason"))
                    },
                ]);
            }
        }
        s += &table(
            &[
                "query PoW",
                "cap on other sites",
                "queries",
                "grinding l/o/b/c/q",
                "expected PoW hashes",
                "bytes",
                "expected bytes",
                "model error",
                "prove pool ms",
                "verify ms",
                "status",
            ],
            &lines,
        );
    }
    s
}

fn fri_table(rows: &[&Record]) -> String {
    let mut sorted: Vec<&Record> = rows.to_vec();
    sorted.sort_by(|a, b| {
        (
            a.get("statement"),
            a.get("suite"),
            a.get("ext"),
            a.get("regime"),
        )
            .cmp(&(
                b.get("statement"),
                b.get("suite"),
                b.get("ext"),
                b.get("regime"),
            ))
            .then(num(a, "model_bytes").total_cmp(&num(b, "model_bytes")))
    });
    let lines: Vec<Vec<String>> = sorted
        .iter()
        .map(|r| {
            vec![
                r.get("statement"),
                r.get("suite"),
                ext_label(&r.get("ext")).into(),
                r.get("regime"),
                blowup(r),
                pow2(r, "log_arity"),
                pow2(r, "log_final"),
                r.get("cap"),
                cell(r, "queries"),
                grinding(r),
                bytes(r, "model_bytes"),
                bytes(r, "bytes_mean"),
                err(r),
                bytes(r, "prove_ms_1t"),
                bytes(r, "prove_ms_pool"),
                cell(r, "verify_ms_pool"),
                match r.get("status").as_str() {
                    "feasible" => "ok".into(),
                    s => format!("{s}: {}", r.get("reason")),
                },
            ]
        })
        .collect();
    table(
        &[
            "statement",
            "suite",
            "ext",
            "regime",
            "blowup",
            "arity",
            "final",
            "cap",
            "queries",
            "grinding l/o/b/c/q",
            "expected bytes",
            "bytes",
            "model error",
            "prove 1 thr ms",
            "prove pool ms",
            "verify ms",
            "status",
        ],
        &lines,
    )
}

/// The pool prove time a winner may take, as a multiple of the main
/// matrix's winner's, before it is flagged.
pub const PROVE_TIME_FLAG: f64 = 4.0;

/// The extended sweep's rows, with their pool prove time against the main
/// matrix's smallest row of the same statement and regime (flagged beyond
/// [`PROVE_TIME_FLAG`]×).
/// The cell "pool vs main winner": the ratio, flagged above
/// [`PROVE_TIME_FLAG`]; with no main-matrix winner for the row's statement
/// and regime (no ratio), a flagged dash, never `NaN×`.
fn prove_ratio(ratio: Option<f64>) -> String {
    match ratio {
        None => "**— (no main winner)**".into(),
        Some(r) if !r.is_finite() => "**— (no prove time)**".into(),
        Some(r) if r > PROVE_TIME_FLAG => format!("**{r:.1}× (over {PROVE_TIME_FLAG:.0}×)**"),
        Some(r) => format!("{r:.1}×"),
    }
}

fn extended_table(rows: &[&Record], main: &[&Record]) -> String {
    let mut sorted: Vec<&Record> = rows.to_vec();
    sorted.sort_by(|a, b| {
        (
            a.get("statement"),
            a.get("regime"),
            a.get("suite"),
            a.get("ext"),
        )
            .cmp(&(
                b.get("statement"),
                b.get("regime"),
                b.get("suite"),
                b.get("ext"),
            ))
            .then(num(a, "model_bytes").total_cmp(&num(b, "model_bytes")))
    });
    let lines: Vec<Vec<String>> = sorted
        .iter()
        .map(|r| {
            let winner = smallest(main.iter().copied().filter(|m| {
                m.get("regime") == r.get("regime") && m.get("statement") == r.get("statement")
            }));
            let ratio = winner.map(|w| num(r, "prove_ms_pool") / num(w, "prove_ms_pool"));
            vec![
                r.get("statement"),
                r.get("suite"),
                ext_label(&r.get("ext")).into(),
                r.get("regime"),
                blowup(r),
                pow2(r, "log_arity"),
                pow2(r, "log_final"),
                r.get("cap"),
                cell(r, "queries"),
                grinding(r),
                bytes(r, "model_bytes"),
                bytes(r, "bytes_mean"),
                err(r),
                bytes(r, "prove_ms_1t"),
                bytes(r, "prove_ms_pool"),
                prove_ratio(ratio),
                cell(r, "verify_ms_pool"),
                format!("{} / {}", cell(r, "rss_1t_mib"), cell(r, "rss_pool_mib")),
                match r.get("status").as_str() {
                    "feasible" => "ok".into(),
                    s => format!("{s}: {}", r.get("reason")),
                },
            ]
        })
        .collect();
    table(
        &[
            "statement",
            "suite",
            "ext",
            "regime",
            "blowup",
            "arity",
            "final",
            "cap",
            "queries",
            "grinding l/o/b/c/q",
            "expected bytes",
            "bytes",
            "model error",
            "prove 1 thr ms",
            "prove pool ms",
            "pool vs main winner",
            "verify ms",
            "peak MiB 1 thr / pool",
            "status",
        ],
        &lines,
    )
}

/// The calculator's scan beyond the extended sweep (nothing proven): for
/// PoL on every suite and extension of the extended sweep, the fewest
/// expected bytes over arity 8 and 16 at cap 0, per blowup (8 to 256) and
/// final length (32 to 256). ZKTransfer has the same layout per suite, so
/// the same figures.
pub fn extended_scan(instances: &crate::Instances, cells: &[crate::rows::FriCell]) -> String {
    use crate::rows::{EXTENDED_LOG_ARITIES, Status};
    use crate::spec::{Spec, Statement, regime_name};
    let finals = [5usize, 6, 7, 8];
    let mut s = String::new();
    for cell in cells.iter().filter(|c| c.base.statement == Statement::Pol) {
        let regime = cell.base.regime.expect("a regime");
        let _ = writeln!(
            s,
            "\n**PoL, {}** ({} {}), expected bytes (queries, arity):\n",
            regime_name(regime),
            cell.base.suite_ext.suite(),
            ext_label(cell.base.suite_ext.ext_name()),
        );
        let instance = instances.get(cell.base.suite_ext, Statement::Pol);
        let mut lines = Vec::new();
        // Per blowup, the change of the best bytes from final 128 to 256.
        let mut last_step: Vec<(usize, f64)> = Vec::new();
        for log_blowup in 3..=8 {
            let mut l = vec![(1usize << log_blowup).to_string()];
            let mut by_final = [None; 4];
            for (slot, log_final) in finals.into_iter().enumerate() {
                let evaluated: Vec<crate::Row> = EXTENDED_LOG_ARITIES
                    .iter()
                    .map(|&log_arity| {
                        crate::evaluate(
                            &Spec {
                                log_blowup,
                                log_arity,
                                log_final,
                                cap: 0,
                                ..cell.base
                            },
                            instance,
                        )
                    })
                    .collect();
                let best = evaluated
                    .iter()
                    .filter(|r| r.status == Status::Feasible)
                    .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()));
                by_final[slot] = best.map(|r| r.model_bytes());
                let why = evaluated[0].status.reason().replace(',', ";");
                l.push(best.map_or(format!("— ({why})"), |r| {
                    format!(
                        "{} ({}, {})",
                        group(r.model_bytes()),
                        r.fri.map_or(0, |f| f.num_queries),
                        1usize << r.spec.log_arity
                    )
                }));
            }
            lines.push(l);
            if let [.., Some(b128), Some(b256)] = by_final {
                last_step.push((1 << log_blowup, 100.0 * (b256 - b128) / b128));
            }
        }
        s += &table(&["blowup \\ final", "32", "64", "128", "256"], &lines);
        s += &final_256_line(&last_step);
    }
    s
}

/// The generated summary under an extended-scan table: the change of the
/// expected bytes from final polynomial 128 to 256 at each blowup where
/// both are feasible, and its largest increase.
fn final_256_line(steps: &[(usize, f64)]) -> String {
    if steps.is_empty() {
        return String::new();
    }
    let cells: Vec<String> = steps
        .iter()
        .map(|(blowup, pct)| format!("{blowup}: {pct:+.2} %"))
        .collect();
    let worst = steps.iter().map(|s| s.1).fold(f64::NEG_INFINITY, f64::max);
    let verdict = if worst > 0.0 {
        format!("largest increase {worst:+.2} %")
    } else {
        "256 smaller at every blowup".to_string()
    };
    format!(
        "\nFinal 256 against 128, per blowup: {}; {verdict}.\n",
        cells.join(", ")
    )
}

/// The model's error over the measured rows of `records` (each
/// configuration once).
fn model_errors(records: &[Record]) -> String {
    let mut lines = Vec::new();
    for name in [
        "main",
        "poq",
        "baseline",
        "grinding",
        "fri-shape",
        "model-check",
        "fri-extended",
    ] {
        let errs: Vec<(f64, &Record)> = section(records, name)
            .into_iter()
            .filter(|r| r.get("measured_as").is_empty())
            .filter_map(|r| r.num("model_err_pct").map(|e| (e, r)))
            .collect();
        if errs.is_empty() {
            continue;
        }
        let n = errs.len() as f64;
        let mean = errs.iter().map(|e| e.0).sum::<f64>() / n;
        let mean_abs = errs.iter().map(|e| e.0.abs()).sum::<f64>() / n;
        let worst = errs
            .iter()
            .max_by(|a, b| a.0.abs().total_cmp(&b.0.abs()))
            .expect("one");
        let over = errs.iter().filter(|e| e.0.abs() > 5.0).count();
        lines.push(vec![
            name.to_string(),
            errs.len().to_string(),
            format!("{mean:+.2} %"),
            format!("{mean_abs:.2} %"),
            format!("{:+.2} %", worst.0),
            worst.1.get("key").replace('|', " "),
            over.to_string(),
        ]);
    }
    table(
        &[
            "section",
            "rows measured",
            "mean error",
            "mean abs. error",
            "worst",
            "worst row",
            "rows beyond ±5 %",
        ],
        &lines,
    )
}

/// The non-ZK baseline proofs (`2026-12-08-statement-air-costs.csv` in
/// `out`) against the baseline rows in zero knowledge.
fn cost_of_zk(records: &[Record], out: &Path) -> String {
    let non_zk = table::read(&out.join("2026-12-08-statement-air-costs.csv")).unwrap_or_default();
    let mut lines = Vec::new();
    for b in section(records, "baseline") {
        let ext = b.get("ext");
        if ext != "GL3" && ext != "KB5" {
            continue;
        }
        let case = b.get("statement");
        // The non-ZK one-thread row, and its default-pool row whatever the
        // machine's thread count.
        let find = |one: bool| {
            non_zk.iter().find(|r| {
                r.get("case") == case
                    && r.get("suite") == b.get("suite")
                    && (r.get("threads") == "1") == one
            })
        };
        let (Some(one), Some(pool)) = (find(true), find(false)) else {
            continue;
        };
        let ratio = |zk: f64, plain: f64| format!("{:.2}×", zk / plain);
        lines.push(vec![
            case,
            b.get("suite"),
            ext_label(&ext).into(),
            bytes(one, "proof_bytes"),
            bytes(b, "bytes_mean"),
            ratio(num(b, "bytes_mean"), num(one, "proof_bytes")),
            bytes(one, "prove_ms"),
            bytes(b, "prove_ms_1t"),
            ratio(num(b, "prove_ms_1t"), num(one, "prove_ms")),
            bytes(pool, "prove_ms"),
            bytes(b, "prove_ms_pool"),
            cell(one, "verify_ms"),
            cell(b, "verify_ms_1t"),
        ]);
    }
    table(
        &[
            "statement",
            "suite",
            "ext",
            "non-ZK bytes",
            "ZK bytes",
            "bytes ×",
            "non-ZK prove 1 thr ms",
            "ZK prove 1 thr ms",
            "prove ×",
            "non-ZK prove pool ms",
            "ZK prove pool ms",
            "non-ZK verify 1 thr ms",
            "ZK verify 1 thr ms",
        ],
        &lines,
    )
}

/// Every table of the matrix document, from `records`; `out` holds the
/// non-ZK baseline's CSV.
pub fn markdown(records: &[Record], out: &Path) -> String {
    let mut s = String::new();
    let main = section(records, "main");
    let fri = section(records, "fri-shape");
    let extended = section(records, "fri-extended");
    let rows_of = |name: &str| -> Vec<Vec<String>> {
        section(records, name)
            .iter()
            .map(|r| row_cells(r))
            .collect()
    };
    let _ = writeln!(
        s,
        "## Headline: main matrix (binary folding, final 1, cap 0)\n"
    );
    s += &headline(&main);
    if !fri.is_empty() {
        let mut both = main.clone();
        both.extend(fri.iter().copied());
        let _ = writeln!(s, "\n## Headline: with the FRI shape sweep\n");
        s += &headline(&both);
        if !extended.is_empty() {
            both.extend(extended.iter().copied());
            let _ = writeln!(s, "\n## Headline: with the extended FRI shape sweep\n");
            s += &headline(&both);
        }
    }
    for regime in REGIMES {
        let _ = writeln!(s, "\n## Main matrix: {regime}\n");
        let rows: Vec<Vec<String>> = main
            .iter()
            .filter(|r| r.get("regime") == regime)
            .map(|r| row_cells(r))
            .collect();
        s += &table(&ROW_HEAD, &rows);
    }
    let _ = writeln!(s, "\n## PoQ\n");
    s += &table(&ROW_HEAD, &rows_of("poq"));
    let _ = writeln!(s, "\n## Baseline (ρ = 1/8, 38 queries, query PoW 16)\n");
    s += &table(&ROW_HEAD, &rows_of("baseline"));
    let _ = writeln!(
        s,
        "\n## Cost of zero knowledge (non-ZK baseline vs baseline ZK)\n"
    );
    s += &cost_of_zk(records, out);
    let _ = writeln!(s, "\n## Where the bytes go: smallest main rows\n");
    s += &where_bytes_go(&smallest_each(&main));
    if !fri.is_empty() {
        let _ = writeln!(s, "\n## Where the bytes go: smallest FRI-shape rows\n");
        s += &where_bytes_go(&smallest_each(&fri));
    }
    if !extended.is_empty() {
        let mut all = fri.clone();
        all.extend(extended.iter().copied());
        let _ = writeln!(
            s,
            "\n## Where the bytes go: smallest rows with the extended sweep\n"
        );
        s += &where_bytes_go(&smallest_each(&all));
    }
    let _ = writeln!(s, "\n## Grinding trade-off\n");
    s += &grinding_tables(&section(records, "grinding"));
    if !fri.is_empty() {
        let _ = writeln!(
            s,
            "\n## FRI shape sweep (top {} per cell)\n",
            crate::rows::TOP
        );
        s += &fri_table(&fri);
    }
    if !extended.is_empty() {
        let _ = writeln!(
            s,
            "\n## Extended FRI shape sweep (top {} per cell)\n",
            crate::rows::TOP
        );
        s += &extended_table(&extended, &main);
    }
    let check = section(records, "model-check");
    if !check.is_empty() {
        let _ = writeln!(s, "\n## Model check shapes\n");
        s += &fri_table(&check);
    }
    let _ = writeln!(s, "\n## Model error\n");
    s += &model_errors(records);
    s
}

/// The expected bytes (the calculator only, nothing proven) of the smallest
/// main ZKTransfer and PoL configuration per regime over every folding arity
/// and final length at cap 0, the final length also beyond the sweep's
/// `2^5` up to `2^8`: where the FRI shape's optimum lies.
pub fn landscape(instances: &crate::Instances, main: &[crate::Row]) -> String {
    use crate::rows::{self, LOG_ARITIES, Status};
    use crate::spec::{Section, Spec, Statement, regime_name};
    let finals: Vec<usize> = (0..=8).collect();
    let mut s = String::new();
    for regime in pq_security::Regime::ALL {
        for st in [Statement::ZkTransfer, Statement::Pol] {
            let Some(best) = rows::smallest(main, st, regime) else {
                continue;
            };
            let _ = writeln!(
                s,
                "\n**{}, {}** ({} {}, blowup {}), expected bytes (queries):\n",
                st.name(),
                regime_name(regime),
                best.spec.suite_ext.suite(),
                ext_label(best.spec.suite_ext.ext_name()),
                1usize << best.spec.log_blowup
            );
            let instance = instances.get(best.spec.suite_ext, st);
            let mut lines = Vec::new();
            for log_arity in LOG_ARITIES {
                let mut l = vec![(1usize << log_arity).to_string()];
                for &log_final in &finals {
                    let row = crate::evaluate(
                        &Spec {
                            section: Section::FriShape,
                            log_arity,
                            log_final,
                            cap: 0,
                            ..best.spec
                        },
                        instance,
                    );
                    l.push(if row.status == Status::Feasible {
                        format!(
                            "{} ({})",
                            group(row.model_bytes()),
                            row.fri.map_or(0, |f| f.num_queries)
                        )
                    } else {
                        "—".into()
                    });
                }
                lines.push(l);
            }
            let head: Vec<String> = std::iter::once("arity \\ final".to_string())
                .chain(finals.iter().map(|f| {
                    if *f <= 5 {
                        format!("{}", 1usize << f)
                    } else {
                        format!("{} (beyond)", 1usize << f)
                    }
                }))
                .collect();
            let head: Vec<&str> = head.iter().map(String::as_str).collect();
            s += &table(&head, &lines);
        }
    }
    s
}

/// The expected bytes (the calculator only) of the smallest main ZKTransfer
/// and PoL configuration per regime at every blowup from 2 to 128 (beyond
/// the matrix's 32), with binary folding to a constant and with arity 8 and
/// a final polynomial of 32, both at cap 0.
pub fn blowup_landscape(instances: &crate::Instances, main: &[crate::Row]) -> String {
    use crate::rows::{self, Status};
    use crate::spec::{Section, Spec, Statement, regime_name};
    let mut lines = Vec::new();
    for regime in pq_security::Regime::ALL {
        for st in [Statement::ZkTransfer, Statement::Pol] {
            let Some(best) = rows::smallest(main, st, regime) else {
                continue;
            };
            let instance = instances.get(best.spec.suite_ext, st);
            for (log_arity, log_final) in [(1, 0), (3, 5)] {
                let mut l = vec![
                    st.name().to_string(),
                    regime_name(regime).to_string(),
                    format!(
                        "{} {}",
                        best.spec.suite_ext.suite(),
                        ext_label(best.spec.suite_ext.ext_name())
                    ),
                    format!("{}/{}", 1usize << log_arity, 1usize << log_final),
                ];
                for log_blowup in 1..=7 {
                    let row = crate::evaluate(
                        &Spec {
                            section: Section::FriShape,
                            log_blowup,
                            log_arity,
                            log_final,
                            cap: 0,
                            ..best.spec
                        },
                        instance,
                    );
                    l.push(if row.status == Status::Feasible {
                        format!(
                            "{} ({})",
                            group(row.model_bytes()),
                            row.fri.map_or(0, |f| f.num_queries)
                        )
                    } else {
                        format!("— ({})", row.status.reason())
                    });
                }
                lines.push(l);
            }
        }
    }
    table(
        &[
            "statement",
            "regime",
            "suite",
            "arity / final",
            "2",
            "4",
            "8",
            "16",
            "32",
            "64 (beyond)",
            "128 (beyond)",
        ],
        &lines,
    )
}

/// The AIR optimization's table: each row of `after` (the AIR optimization
/// CSV, the current AIR) against the matrix record `before` of the same
/// configuration (statement, suite, extension, regime, FRI shape, budgets;
/// AIR version 1), bytes and prove times, with the model error of every
/// measured row. A configuration the matrix found infeasible shows its
/// reason.
pub fn air_optimization(before: &[Record], after: &[Record]) -> String {
    let same = |a: &Record, b: &Record| {
        [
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
        ]
        .iter()
        .all(|c| a.get(c) == b.get(c))
    };
    let shape = |r: &Record| {
        format!(
            "ρ = 1/{}, {}/{}/{}",
            blowup(r),
            pow2(r, "log_arity"),
            pow2(r, "log_final"),
            r.get("cap")
        )
    };
    let delta = |b: &Record, a: &Record, c: &str| match (b.num(c), a.num(c)) {
        (Some(x), Some(y)) => {
            let pct = 100.0 * (y / x - 1.0);
            let sign = if pct < 0.0 { "−" } else { "+" };
            format!("{} → {} ({sign}{:.1} %)", group(x), group(y), pct.abs())
        }
        (None, Some(y)) => format!("— → {}", group(y)),
        _ => "—".into(),
    };
    let mut rows = Vec::new();
    for a in after {
        let b = before
            .iter()
            .filter(|b| same(a, b))
            .find(|b| measured(b))
            .or_else(|| before.iter().find(|b| same(a, b)));
        let (bytes_cell, one, pool, queries) = match b {
            Some(b) if measured(b) => (
                delta(b, a, "bytes_mean"),
                delta(b, a, "prove_ms_1t"),
                delta(b, a, "prove_ms_pool"),
                format!("{} → {}", cell(b, "queries"), cell(a, "queries")),
            ),
            Some(b) => (
                format!(
                    "{} ({}) → {}",
                    b.get("status"),
                    b.get("reason"),
                    bytes(a, "bytes_mean")
                ),
                format!("— → {}", bytes(a, "prove_ms_1t")),
                format!("— → {}", bytes(a, "prove_ms_pool")),
                format!("— → {}", cell(a, "queries")),
            ),
            None => (
                format!("— → {}", bytes(a, "bytes_mean")),
                format!("— → {}", bytes(a, "prove_ms_1t")),
                format!("— → {}", bytes(a, "prove_ms_pool")),
                format!("— → {}", cell(a, "queries")),
            ),
        };
        rows.push(vec![
            a.get("statement"),
            format!("{} {}", a.get("suite"), ext_label(&a.get("ext"))),
            a.get("regime"),
            shape(a),
            queries,
            grinding(a),
            bytes_cell,
            bytes(a, "model_bytes"),
            err(a),
            one,
            pool,
            cell(a, "verify_ms_pool"),
            cell(a, "status"),
        ]);
    }
    table(
        &[
            "statement",
            "suite",
            "regime",
            "FRI shape (arity/final/cap)",
            "queries",
            "grinding l/o/b/c/q",
            "bytes (mean)",
            "expected bytes",
            "model error",
            "prove ms, 1 thread",
            "prove ms, pool",
            "verify ms",
            "status",
        ],
        &rows,
    )
}

/// The earlier Winterfell exploration's PoL proof size estimated in zero
/// knowledge (≈47 kB; Goldilocks, RPO, pre-private-UTXO statement): the
/// reference of the comparison, a figure of that exploration, not of this
/// repository.
pub const WINTERFELL_ZK_POL_BYTES: f64 = 47_000.0;

/// The smallest PoL record of `regime` among `rows` (feasible, measured,
/// by expected bytes), optionally only on another suite than `not_suite`.
fn smallest_pol<'a>(
    rows: &[&'a Record],
    regime: &str,
    not_suite: Option<&str>,
) -> Option<&'a Record> {
    smallest(rows.iter().copied().filter(|r| {
        r.get("statement") == "PoL"
            && r.get("regime") == regime
            && not_suite.is_none_or(|s| r.get("suite") != s)
    }))
}

/// The figures of the comparison with the earlier Winterfell exploration,
/// from the current winners: the smallest PoL proofs in the conjectured and
/// proven-JB regimes after the AIR optimization (`after`, the AIR
/// optimization CSV), the best other suite, the figures at the matrix's own
/// bounds before it (`records`: the main matrix and the FRI shape sweep),
/// and the gap to [`WINTERFELL_ZK_POL_BYTES`]. Empty without a winner.
pub fn winterfell_comparison(records: &[Record], after: &[Record]) -> String {
    let after: Vec<&Record> = after.iter().collect();
    let mut bounded = section(records, "main");
    bounded.extend(section(records, "fri-shape"));
    let describe = |r: &Record| {
        format!(
            "{} {}, ρ = 1/{}",
            r.get("suite"),
            ext_label(&r.get("ext")),
            blowup(r)
        )
    };
    let (Some(conj), Some(jb)) = (
        smallest_pol(&after, "conjectured", None),
        smallest_pol(&after, "proven-JB", None),
    ) else {
        return String::new();
    };
    let other = |winner: &Record, regime: &str| {
        smallest_pol(&after, regime, Some(&winner.get("suite"))).map_or(String::new(), |r| {
            format!(
                "; {} {} gives {} B",
                r.get("suite"),
                ext_label(&r.get("ext")),
                bytes(r, "bytes_mean")
            )
        })
    };
    let mut s = String::new();
    let _ = write!(
        s,
        "The smallest PoL proofs here, after the AIR optimization, are **{} B** in the \
         conjectured regime ({}{}) and **{} B** in proven-JB ({}{}).",
        bytes(conj, "bytes_mean"),
        describe(conj),
        other(conj, "conjectured"),
        bytes(jb, "bytes_mean"),
        describe(jb),
        other(jb, "proven-JB"),
    );
    if let (Some(c), Some(j)) = (
        smallest_pol(&bounded, "conjectured", None),
        smallest_pol(&bounded, "proven-JB", None),
    ) {
        let _ = write!(
            s,
            " Before the AIR optimization, at the matrix's own bounds (blowup up to 32, final \
             polynomial up to 32), they were {} B and {} B.",
            bytes(c, "bytes_mean"),
            bytes(j, "bytes_mean")
        );
    }
    let ratio = |r: &Record| num(r, "bytes_mean") / WINTERFELL_ZK_POL_BYTES;
    let _ = writeln!(
        s,
        "\n\nThe gap to the exploration's ≈{:.0} kB is {:.2}× in the conjectured regime ({} B) \
         and {:.2}× in proven-JB ({} B).",
        WINTERFELL_ZK_POL_BYTES / 1000.0,
        ratio(conj),
        bytes(conj, "bytes_mean"),
        ratio(jb),
        bytes(jb, "bytes_mean"),
    );
    s
}

/// The zero-knowledge accounting of every measured configuration with a
/// claimed level (`before`: the matrix CSV, sized on AIR version 1;
/// `after`: the AIR optimization CSV, on the current AIR), each sized again
/// by the calculator ([`crate::rows::evaluate`]): D4's convention, then per
/// field the salt bits `s`, the largest `log2 L`, the margin
/// `s − log2 L − 128` left for `Q_P·q`, and the retry loop's abort term
/// (`Pr[bad]^MAX_ATTEMPTS`, `pq_security::ZkTerms::abort`).
pub fn zk_accounting(before: &[Record], after: &[Record]) -> String {
    use crate::rows::{Instances, Status, evaluate};
    use crate::spec::Spec;
    use pq_security::BaseField;
    let v1 = Instances::air_v1();
    let current = Instances::build();
    let mut rows = Vec::new();
    for (records, instances) in [(before, &v1), (after, &current)] {
        for r in records.iter().filter(|r| measured(r)) {
            let Some(spec) = Spec::from_key(&r.get("key")) else {
                continue;
            };
            if spec.regime.is_none() {
                continue;
            }
            let row = evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
            if row.status == Status::Feasible {
                rows.push(row);
            }
        }
    }
    let mut lines = Vec::new();
    for (field, name) in [
        (BaseField::Goldilocks, "Goldilocks"),
        (BaseField::KoalaBear, "KoalaBear"),
    ] {
        let zk: Vec<_> = rows
            .iter()
            .filter(|r| r.spec.suite_ext.ext().field == field)
            .map(|r| &r.reports[0].zk)
            .collect();
        let Some(first) = zk.first() else { continue };
        let fold = |f: fn(&pq_security::ZkTerms) -> f64, max: bool| {
            zk.iter().map(|z| f(z)).fold(
                if max {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                },
                if max { f64::max } else { f64::min },
            )
        };
        let largest_l = fold(|z| z.log2_leaves, true);
        let margin = fold(|z| z.salts, false);
        let abort = fold(|z| z.abort, false);
        lines.push(vec![
            name.to_string(),
            zk.len().to_string(),
            format!("{:.0}", first.salt_bits),
            format!("{largest_l:.2}"),
            format!("{:.2}", margin - pq_security::TARGET_BITS),
            format!("2^-{abort:.1}"),
        ]);
    }
    let mut s = String::new();
    let _ = writeln!(
        s,
        "D4 is checked **per proof and per random-oracle query**: \
         `Q_P·(ε_HVZK + q·L/2^s) ≤ 2^-128` at `Q_P = 1` proof and `q = 1` query of the \
         distinguisher to the random oracle (the proof hash; not the FRI queries), i.e. the salt \
         rule `s ≥ 128 + log2 L`, the project's binding rule. Over `Q_P` proofs and `q` queries \
         the bound degrades by the factor `Q_P·q`, which the salt margin `s − log2 L − 128` \
         absorbs: `log2(Q_P·q)` may reach the margin below before the salt term exceeds \
         `2^-128`.\n"
    );
    let _ = writeln!(
        s,
        "The retry loop rejects `α` in a proper subfield and `ζ` in the trace domain or the LDE \
         coset by rejection sampling: a released proof's `α` and `ζ` are \
         random-oracle outputs conditioned on the good set, the distribution a simulator samples \
         and programs, and the attempt count is not in the proof. These events cost no \
         statistical distance. The one residual is the abort after {} rejected attempts \
         (`Pr[bad]^{}`), which the statistical total includes. ChaCha12 in the hiding PCS is a \
         computational assumption (spec §1.5), outside the statistical total.\n",
        pq_prover::retry::MAX_ATTEMPTS,
        pq_prover::retry::MAX_ATTEMPTS,
    );
    let _ = writeln!(
        s,
        "Over every measured row with a claimed level (both CSVs), sized again by the \
         calculator:\n"
    );
    s += &table(
        &[
            "field",
            "measured rows",
            "salt bits s",
            "largest log2 L",
            "margin for log2(Q_P·q), bits",
            "abort, at most",
        ],
        &lines,
    );
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    /// No main winner: a flagged dash, never `NaN×`.
    #[test]
    fn prove_ratio_without_winner_is_flagged() {
        assert_eq!(prove_ratio(None), "**— (no main winner)**");
        assert_eq!(prove_ratio(Some(f64::NAN)), "**— (no prove time)**");
        assert_eq!(prove_ratio(Some(1.5)), "1.5×");
        assert_eq!(prove_ratio(Some(6.04)), "**6.0× (over 4×)**");
        assert!(!prove_ratio(Some(f64::NAN)).contains("NaN"));
    }

    #[test]
    fn final_256_line_names_the_largest_increase() {
        let line = final_256_line(&[(8, 0.54), (256, 2.03)]);
        assert!(line.contains("8: +0.54 %, 256: +2.03 %; largest increase +2.03 %"));
        let line = final_256_line(&[(8, -0.8), (16, -0.6)]);
        assert!(line.contains("256 smaller at every blowup"));
        assert_eq!(final_256_line(&[]), "");
    }
}
