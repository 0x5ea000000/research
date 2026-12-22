//! Prover C's document tables (`matrix --prover c --markdown`), from its CSV
//! and the other candidates' CSVs, read, never re-run: the committed CSVs
//! for a CSV of the four suites, those `--peers` names for a CSV of the
//! mixed suites or of KB⁶ (restricted to its suites and extensions).
//!
//! - **Provisional.** C's parameters and expected bytes come from its
//!   calculator, which is not reviewed yet; the tables say so.
//! - **The 128-bit refusal** ([`refuse_below_128`]): a CSV holding a
//!   feasible row of C whose composed level is below 128.00 bits (or not
//!   recorded as passing) is refused, nothing printed: neither C's prover
//!   nor its verifier checks the level (spec §14.6, *Security level*).
//! - **Next to the other candidates** ([`next_to`]): per statement, suite,
//!   extension and regime, C's smallest measured proof and each other
//!   candidate's smallest in the same cell, with its rate, over every section
//!   of each CSV but at the tuned rows' grinding ([`at_tuned_grinding`]:
//!   queries at 16 bits, every other site at most 16, so no row of a
//!   grinding trade-off's larger budgets); a cell a CSV does not hold, or a
//!   CSV that is missing, prints "—". The lead says that C's rows stop at
//!   blowup 128 while the other candidates' CSVs may reach 1024.
//!
//! "Smallest" ranks by the measured bytes (`bytes_mean`), feasible and
//! measured rows only, as the other documents. The tables state figures;
//! none ranks the candidates.

use std::fmt::Write;

use crate::fast_report::{smallest, times};
use crate::report::{ext_label, group};
use crate::report_a2::Peer;
use crate::report_b::{bytes, md, measured, ms, pow2, suites_of};
use crate::spec::{Prover, Statement};
use crate::table::{Csv, Record};

const REGIMES: [&str; 3] = ["proven-UDR", "proven-JB", "conjectured"];

/// What the tables say of C's figures.
pub const PROVISIONAL: &str = "Prover C's parameters and expected bytes come from its calculator \
     (`pq_security::prover_c`, `pq_security::prover_c_size`), which is not reviewed yet: every \
     figure of C here is provisional.";

/// `Ok` if no feasible row of `records` (a CSV of C) is below 128.00
/// composed bits: each has `passes_128` `true` and `composed_bits` at least
/// 128.00.
///
/// # Errors
///
/// The first such row, by key, with its level.
pub fn refuse_below_128(records: &[Record]) -> Result<(), String> {
    let below = records.iter().find(|r| {
        r.get("status") == "feasible"
            && (r.get("passes_128") != "true"
                || r.num("composed_bits").is_none_or(|bits| bits < 128.0))
    });
    match below {
        None => Ok(()),
        Some(r) => Err(format!(
            "{} is feasible below 128.00 bits (composed {:?}, passes_128 {:?}): a row of C is \
             published at 128.00 bits or more only",
            r.get("key"),
            r.get("composed_bits"),
            r.get("passes_128")
        )),
    }
}

/// C's configuration in words: blowup, stages, foldings, queries, the
/// grinding of the five sites, the cap.
pub fn c_configuration(r: &Record) -> String {
    let folds: Vec<String> = r
        .get("foldings")
        .split('/')
        .map(|k| {
            k.parse::<u32>()
                .map_or("?".into(), |k| (1u64 << k).to_string())
        })
        .collect();
    format!(
        "ρ = 1/{}, {} stages, folds {}, queries {}, grinding {}/{}/{}/{}/{}, cap {}",
        pow2(r, "log_blowup"),
        r.get("stages"),
        folds.join("/"),
        r.get("queries"),
        r.get("g_zero"),
        r.get("g_ood"),
        r.get("g_batch"),
        r.get("g_query"),
        r.get("g_fold"),
        r.get("cap"),
    )
}

/// The suite and extension of `r`, as the tables print them.
fn suite_label(r: &Record) -> String {
    format!("{} {}", r.get("suite"), ext_label(&r.get("ext")))
}

/// The measured bytes of `r` with its rate, or "—".
fn bytes_or_dash(r: Option<&Record>) -> String {
    r.map_or("—".into(), |r| {
        format!("{} (ρ 1/{})", group(bytes(r)), pow2(r, "log_blowup"))
    })
}

/// The grinding rule of tuned rows: queries ground at 16 bits, every other
/// site at most 16.
pub const TUNED_GRINDING: f64 = 16.0;

/// Whether `r` is a row at [`TUNED_GRINDING`] (`query_pow_budget` 16,
/// `max_grinding` at most 16): not a row of the grinding trade-off's other
/// budgets.
pub fn at_tuned_grinding(r: &Record) -> bool {
    r.num("query_pow_budget") == Some(TUNED_GRINDING)
        && r.num("max_grinding").is_some_and(|g| g <= TUNED_GRINDING)
}

/// Every feasible row of `records`: its configuration, constraint system,
/// level, expected and measured bytes, prove times, verification split and
/// peak memory.
pub fn rows_table(records: &[Record]) -> String {
    let rows: Vec<Vec<String>> = records
        .iter()
        .filter(|r| r.get("status") == "feasible")
        .map(|r| {
            vec![
                r.get("statement"),
                suite_label(r),
                r.get("regime"),
                r.get("section"),
                c_configuration(r),
                format!(
                    "{} (2^{})",
                    group(r.num("num_witness").unwrap_or(f64::NAN)),
                    r.get("log_witness")
                ),
                ms(r, "num_constraints"),
                r.get("composed_bits"),
                ms(r, "model_bytes"),
                if measured(r) {
                    group(bytes(r))
                } else {
                    "—".into()
                },
                if measured(r) { times(r) } else { "—".into() },
                if measured(r) {
                    format!(
                        "{} / {} / {}",
                        r.get("verify_read_ms_1t"),
                        r.get("verify_ms_1t"),
                        r.get("verify_config_ms_1t")
                    )
                } else {
                    "—".into()
                },
                format!("{} / {}", ms(r, "rss_1t_mib"), ms(r, "rss_pool_mib")),
            ]
        })
        .collect();
    md(
        &[
            "Statement",
            "Suite",
            "Regime",
            "Section",
            "Configuration",
            "Witness",
            "Constraints",
            "Bits",
            "Model B",
            "Proof B",
            "Prove ms (4 / 16 / 1 thr)",
            "Verify ms, 1 thr (read / whole / configuration)",
            "Peak MiB (1 thr / pool)",
        ],
        &[5, 6, 7, 8, 9],
        &rows,
    )
}

/// The rows of `records` that are not proven, with the reason.
pub fn infeasible_table(records: &[Record]) -> String {
    let rows: Vec<Vec<String>> = records
        .iter()
        .filter(|r| r.get("status") != "feasible")
        .map(|r| {
            vec![
                r.get("statement"),
                suite_label(r),
                r.get("regime"),
                format!("1/{}", pow2(r, "log_blowup")),
                r.get("status"),
                r.get("reason"),
            ]
        })
        .collect();
    md(
        &["Statement", "Suite", "Regime", "ρ", "Status", "Reason"],
        &[],
        &rows,
    )
}

/// Where the bytes of every measured row go, by the size model's parts, and
/// the model's error.
pub fn bytes_table(records: &[Record]) -> String {
    let parts = [
        "b_caps",
        "b_pow",
        "b_reduction",
        "b_stage_messages",
        "b_disclosure",
        "b_values",
        "b_salts",
        "b_merkle",
        "b_other",
    ];
    let rows: Vec<Vec<String>> = records
        .iter()
        .filter(|r| measured(r))
        .map(|r| {
            let mut row = vec![
                r.get("statement"),
                suite_label(r),
                r.get("regime"),
                format!("1/{}", pow2(r, "log_blowup")),
            ];
            row.extend(parts.iter().map(|c| ms(r, c)));
            row.push(group(bytes(r)));
            row.push(r.get("model_err_pct"));
            row
        })
        .collect();
    md(
        &[
            "Statement",
            "Suite",
            "Regime",
            "ρ",
            "Caps",
            "PoW",
            "Reduction",
            "Stage messages",
            "Disclosure",
            "Opened values",
            "Salts",
            "Merkle",
            "Other",
            "Proof B",
            "Model − proof (%)",
        ],
        &(4..15).collect::<Vec<_>>(),
        &rows,
    )
}

/// C's smallest measured proof per statement, suite, extension and regime
/// that `records` hold, next to each peer's smallest in the same cell, both
/// at the tuned rows' grinding ([`at_tuned_grinding`]), each with its rate
/// (module documentation): "—" where a CSV holds no such measured row of
/// the cell, or is missing.
pub fn next_to(records: &[Record], peers: &[Peer]) -> String {
    let mut rows = Vec::new();
    for statement in Statement::ALL.map(Statement::name) {
        for (suite, ext) in suites_of(records) {
            for regime in REGIMES {
                let held = records.iter().any(|r| {
                    r.get("statement") == statement
                        && r.get("suite") == suite
                        && r.get("ext") == ext
                        && r.get("regime") == regime
                });
                if !held {
                    continue;
                }
                let in_cell = |r: &Record| {
                    r.get("suite") == suite && r.get("ext") == ext && at_tuned_grinding(r)
                };
                let mut row = vec![
                    statement.to_string(),
                    format!("{suite} {}", ext_label(ext)),
                    regime.to_string(),
                ];
                row.push(bytes_or_dash(smallest(records, statement, regime, in_cell)));
                for peer in peers {
                    let of = peer
                        .csv
                        .as_ref()
                        .ok()
                        .and_then(|csv| smallest(&csv.records, statement, regime, in_cell));
                    row.push(bytes_or_dash(of));
                }
                rows.push(row);
            }
        }
    }
    let mut head = vec![
        "Statement".to_string(),
        "Suite".to_string(),
        "Regime".to_string(),
        "C".to_string(),
    ];
    head.extend(peers.iter().map(|p| p.prover.label().to_string()));
    let head: Vec<&str> = head.iter().map(String::as_str).collect();
    md(&head, &(3..head.len()).collect::<Vec<_>>(), &rows)
}

/// The sources: C's CSV and each peer's, or why it is missing; a peer that
/// takes none of the CSV's suites and extensions (prover A or A2 on a CSV
/// of KB⁶ alone) is said not to take them.
pub fn header(csv: &Csv, peers: &[Peer]) -> String {
    let held = crate::report_mixed::suite_exts(&csv.records);
    let mut s = format!("{PROVISIONAL}\n\nSources: C, `{}`", csv.file);
    for p in peers {
        match (&p.csv, p.prover.takes_none(&held)) {
            (Ok(c), _) => {
                let _ = write!(s, "; {}, `{}`", p.prover.label(), c.file);
            }
            (Err(_), Some(refusal)) => {
                let _ = write!(s, "; {refusal}");
            }
            (Err(e), None) => {
                let _ = write!(s, "; {}, missing ({e})", p.prover.label());
            }
        }
    }
    s.push_str(".\n");
    s
}

/// The document's tables (module documentation).
///
/// # Errors
///
/// A feasible row of C below 128.00 bits ([`refuse_below_128`]): nothing is
/// printed.
pub fn markdown(csv: &Csv, peers: &[Peer]) -> Result<String, String> {
    refuse_below_128(&csv.records)?;
    debug_assert!(peers.iter().all(|p| p.prover != Prover::C));
    let records = &csv.records;
    let mut s = header(csv, peers);
    s.push_str("\n## Next to the other candidates\n\n");
    s.push_str(
        "The smallest measured proof (bytes, and its rate) per statement, suite, extension and \
         regime, over every section of each CSV at 16 bits of query proof of work and at most 16 \
         at every other site; “—”: no such measured row of the cell in that CSV. C's rows stop at \
         blowup 128, while the other candidates' CSVs may reach 1024 (prover B's committed CSVs \
         do), so each figure prints its rate.\n\n",
    );
    s.push_str(&next_to(records, peers));
    s.push_str("\n## Every feasible row\n\n");
    s.push_str(&rows_table(records));
    s.push_str("\n## Where the bytes go\n\n");
    s.push_str(&bytes_table(records));
    s.push_str("\n## Rows not proven\n\n");
    s.push_str(&infeasible_table(records));
    Ok(s)
}
