//! Prover B's WHIR document tables (`matrix --prover b-whir --markdown`),
//! from its CSV and the committed CSVs of prover A
//! ([`crate::fast_report::CSV_STEM`]), of prover B with FRI
//! ([`crate::rows_b::CSV_STEM`]) and of prover B with STIR
//! ([`crate::rows_stir::STIR_CSV_STEM`]), read, never re-run; and the
//! first-fold table ([`first_fold_table`]), the one table not read from a
//! CSV: the size model's ranking of every shape of WHIR's shape and extended
//! cells (`rows_whir::first_fold_cells`), nothing proven.
//!
//! "Smallest" ranks by the measured bytes (`bytes_mean`) over every section
//! of a CSV, feasible and measured rows only, as the FRI and STIR documents
//! do ([`crate::report_b`], [`crate::report_stir`]). Every headline row shows
//! the four provers' cells side by side, A | B-FRI | B-STIR | B-WHIR, with
//! WHIR's bytes over A's, B-FRI's and B-STIR's. A WHIR configuration is
//! written with its folds as arities (`2^{k_0}`, then `2^k`), as STIR's are.
//! The tables state figures; none ranks the candidates.

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::fast_report::{configuration, smallest, times};
use crate::report::{ext_label, group};
use crate::report_b::{
    any, b_configuration, bytes, in_a_range, md, measured, ratio, section, suites_of, within,
};
use crate::report_stir::{
    FULL_HEAD, REGIMES, STATEMENTS, apply_fri_recheck, full_row, headline_keeps, range,
    recheck_words, same_cell, short, stir_configuration,
};
use crate::rows_b::BFriCell;
use crate::rows_whir::WHIR_LOG_FIRST_FOLDINGS;
use crate::spec::regime_name;
use crate::table::Record;

/// A WHIR configuration in words, as a STIR one ([`stir_configuration`]:
/// the folds as arities, the query counts `t_0/…/t_{M−1}`, the
/// out-of-domain samples, grinding per fold), with the BCHKS25 level next to
/// a proven-JB row when the record carries it.
pub fn whir_configuration(r: &Record) -> String {
    let mut s = stir_configuration(r);
    if !r.get("bchks25_bits").is_empty() && r.get("regime") == "proven-JB" {
        let _ = write!(
            s,
            " (BCHKS25, preprint, proof sketched: {} bits)",
            r.get("bchks25_bits")
        );
    }
    s
}

/// The re-measurements a document takes prove times from: B-FRI's and
/// B-STIR's, each with the count of rows it overrides and which, in words.
#[derive(Clone, Debug, Default)]
pub struct Rechecks {
    /// B-FRI's: `(rows, which)`.
    pub fri: Option<(usize, String)>,
    /// B-STIR's: `(rows, which)`.
    pub stir: Option<(usize, String)>,
}

/// The header: the zero-knowledge basis, the soundness accounting, the
/// conjectured regime's derivation, the machine, the budget and the sources
/// of A's, B-FRI's and B-STIR's figures, with the re-measurements `rechecked`
/// in words.
pub fn header(rechecked: &Rechecks) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "- **Zero knowledge.** Every proof is a zero-knowledge proof of prover B with WHIR (ePrint 2024/1586) as its low-degree test on an unconstrained Reed–Solomon code: plain WHIR with HAK's masking (ePrint 2024/1037, Lemma 2, Remark 3) and Aurora's masking codeword (ePrint 2018/828), not CFW26's masked WHIR (ePrint 2026/391, Construction 11.1, Theorem 10.2), whose zero knowledge is proven only with a front end that is zero knowledge in its framework, which the DEEP polynomial is not. WHIR's whole transcript is a function of the tested codeword, so HAK's argument carries over as for STIR: our own combination, proof owed. Every leaf of every private tree is salted, WHIR's round trees included."
    );
    let _ = writeln!(
        s,
        "- **Soundness.** Every row is sized to 128 classical bits by prover B's calculator: calculator v2's composed levels (the algebraic terms with the additive hash term, capped at 128, never rounded up), WHIR's terms round by round (ePrint 2024/1586, Theorem 5.2: fold, out-of-domain, shift and final), each proof-of-work site credited exactly. Proven-UDR rests on Corollary 4.11, proven-JB on BCGM26's mutual correlated agreement up to the Johnson bound (ePrint 2025/2051, Theorem 9.2); next to each proven-JB figure the level with BCHKS25 (ePrint 2025/2055, Theorem 4.6) is shown, labelled \"preprint, proof sketched\". The conjectured regime is not a proven bound."
    );
    let _ = writeln!(
        s,
        "- **Conjectured regime.** A random-words analogue of Theorem 5.2, derived by us as STIR's is: the list size is 1, so the out-of-domain term vanishes; the fold terms take the unique-decoding counts; and each query, shift or final, takes the random-words error ρ′ + ρ′·log2(e/ρ′)/log2|F| (Diamond and Gruen, ePrint 2025/2010, §1.5), ρ′ the rate of the code it queries. It is a heuristic, not a proof; no attack is known."
    );
    let _ = writeln!(
        s,
        "- **Machine.** One i9-13980HX: 16 threads on its eight performance cores and their hyper-threads (CPUs 0–15, pinned), four threads on CPUs 0, 2, 4, 6 (four distinct physical performance cores), one thread pinned to the performance cores. Every proven row is measured with both bulk generators (counter-mode Poseidon2 and ChaCha12), the faster kept and both recorded."
    );
    let _ = writeln!(
        s,
        "- **Budget.** A proof fits a wallet if it proves in under 3 s (PoL) or 15 s (ZKTransfer) on four threads (CPUs 0, 2, 4, 6, `RAYON_NUM_THREADS=4`). PoQ has no budget and is reported only."
    );
    let recheck = |name: &str, r: &Option<(usize, String)>| match r {
        Some((n, which)) => format!(
            " For {n} of {name}'s rows, re-measured in this run ({which}), its prove times (and, where it has four-thread times, its budget verdicts) are those of the re-measurement; its bytes and every other {name} figure are its committed CSV's."
        ),
        None => String::new(),
    };
    let _ = writeln!(
        s,
        "- **Sources.** Prover A's figures are those of its committed CSV (`{}.csv`), B-FRI's of its own (`{}.csv`) and B-STIR's of its own (`{}.csv`), each from its own run on the same machine and setting, not from this run.{}{}",
        crate::fast_report::CSV_STEM,
        crate::rows_b::CSV_STEM,
        crate::rows_stir::STIR_CSV_STEM,
        recheck("B-FRI", &rechecked.fri),
        recheck("B-STIR", &rechecked.stir),
    );
    s
}

/// The three headline tables: per statement and regime, the smallest proof
/// of each prover within A's search range (like for like), within the
/// wallet budget (with the like-for-like ratios), and overall, each row
/// A | B-FRI | B-STIR | B-WHIR with WHIR / A, WHIR / FRI and WHIR / STIR.
pub fn headline(whir: &[Record], stir: &[Record], fri: &[Record], a: &[Record]) -> String {
    let mut out = String::new();
    for (title, keep, like_for_like) in headline_keeps() {
        let _ = writeln!(out, "**{title}.**\n");
        let mut rows = Vec::new();
        for statement in STATEMENTS {
            for regime in REGIMES {
                let rw = smallest(whir, statement, regime, keep);
                let rs = smallest(stir, statement, regime, keep);
                let rf = smallest(fri, statement, regime, keep);
                let ra = smallest(a, statement, regime, keep);
                let cell = |r: Option<&Record>, describe: fn(&Record) -> String| -> [String; 3] {
                    match r {
                        Some(r) => [describe(r), format!("**{}**", group(bytes(r))), times(r)],
                        None => ["none".into(), "—".into(), "—".into()],
                    }
                };
                let mut row = vec![statement.to_string(), regime.to_string()];
                let mut w_cell = cell(rw, whir_configuration);
                if like_for_like && rw.is_some_and(|r| !in_a_range(r)) {
                    w_cell[0] += " (beyond A's range)";
                }
                row.extend(cell(ra, configuration));
                row.extend(cell(rf, b_configuration));
                row.extend(cell(rs, stir_configuration));
                row.extend(w_cell);
                let v = |r: Option<&Record>| r.map_or(f64::NAN, bytes);
                for other in [ra, rf, rs] {
                    row.push(ratio(v(rw), v(other)));
                }
                if like_for_like {
                    let rwr = smallest(whir, statement, regime, |r| keep(r) && in_a_range(r));
                    for other in [ra, rf, rs] {
                        row.push(ratio(v(rwr), v(other)));
                    }
                }
                rows.push(row);
            }
        }
        let mut head = vec![
            "statement",
            "regime",
            "prover A",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "B-FRI",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "B-STIR",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "B-WHIR",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "WHIR / A",
            "WHIR / FRI",
            "WHIR / STIR",
        ];
        if like_for_like {
            head.push("WHIR / A, WHIR within A's range");
            head.push("WHIR / FRI, WHIR within A's range");
            head.push("WHIR / STIR, WHIR within A's range");
        }
        let numeric: Vec<usize> = [3, 4, 6, 7, 9, 10, 12, 13]
            .into_iter()
            .chain(14..head.len())
            .collect();
        out += &md(&head, &numeric, &rows);
        out.push('\n');
    }
    out
}

/// Per statement, suite and extension of WHIR's CSV
/// (`report_b::suites_of`), and regime: WHIR's smallest proof, overall and
/// within A's search range, next to B-STIR's, B-FRI's and A's within that
/// range, and the four within the budget, with WHIR's ratios.
pub fn per_cell(whir: &[Record], stir: &[Record], fri: &[Record], a: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for (suite, ext) in suites_of(whir) {
            for regime in REGIMES {
                let of = |r: &Record| r.get("suite") == suite && r.get("ext") == ext;
                let ranged = |r: &Record| of(r) && in_a_range(r);
                let fits = |r: &Record| of(r) && within(r);
                let v = |r: Option<&Record>| r.map_or(f64::NAN, bytes);
                let rw = smallest(whir, statement, regime, of);
                let (wr, sr, fr, ar) = (
                    v(smallest(whir, statement, regime, ranged)),
                    v(smallest(stir, statement, regime, ranged)),
                    v(smallest(fri, statement, regime, ranged)),
                    v(smallest(a, statement, regime, of)),
                );
                let (ww, sw, fw, aw) = (
                    v(smallest(whir, statement, regime, fits)),
                    v(smallest(stir, statement, regime, fits)),
                    v(smallest(fri, statement, regime, fits)),
                    v(smallest(a, statement, regime, fits)),
                );
                rows.push(vec![
                    statement.to_string(),
                    format!("{suite} {}", ext_label(ext)),
                    regime.to_string(),
                    rw.map_or("—".into(), short),
                    group(v(rw)),
                    group(wr),
                    group(sr),
                    group(fr),
                    group(ar),
                    ratio(wr, ar),
                    ratio(wr, fr),
                    ratio(wr, sr),
                    group(ww),
                    group(sw),
                    group(fw),
                    group(aw),
                    ratio(ww, aw),
                    ratio(ww, fw),
                    ratio(ww, sw),
                ]);
            }
        }
    }
    md(
        &[
            "statement",
            "suite",
            "regime",
            "WHIR's smallest",
            "WHIR bytes",
            "WHIR, ≤ 128",
            "STIR, ≤ 128",
            "FRI, ≤ 128",
            "A bytes",
            "WHIR / A, ≤ 128",
            "WHIR / FRI, ≤ 128",
            "WHIR / STIR, ≤ 128",
            "WHIR within budget",
            "STIR within budget",
            "FRI within budget",
            "A within budget",
            "WHIR / A",
            "WHIR / FRI",
            "WHIR / STIR",
        ],
        &(4..19).collect::<Vec<_>>(),
        &rows,
    )
}

/// Every WHIR record of section `name`, one row each (in the shape sweeps
/// and the model check, the measured ones).
pub fn full_table(whir: &[Record], name: &str) -> String {
    let shapes = matches!(name, "whir-shape" | "whir-extended" | "model-check");
    let rows: Vec<Vec<String>> = section(whir, name)
        .into_iter()
        .filter(|r| !shapes || measured(r))
        .map(full_row)
        .collect();
    let mut head = FULL_HEAD;
    head[5] = "queries t₀/…/t_{M−1}, samples s";
    md(&head, &[3, 8, 9, 10, 11, 12], &rows)
}

/// The first-fold table: per sweep (WHIR's shape cells, then its extended
/// cells) and regime, the size model's smallest shape with each larger first
/// fold `k_0` over its smallest with `k_0 = 1`, each cell re-tuning every
/// shape (`rows_whir::first_fold_cells`): the range over the cells, with the
/// number of cells that have such a shape when some have none, or "none". A
/// cell without a shape at `k_0 = 1` is left out.
pub fn first_fold_table(shape: &[BFriCell], extended: &[BFriCell]) -> String {
    let base = *WHIR_LOG_FIRST_FOLDINGS.start();
    let larger: Vec<usize> = WHIR_LOG_FIRST_FOLDINGS.skip(1).collect();
    let smallest = |c: &BFriCell, ff: usize| {
        c.ranked
            .iter()
            .filter(|r| r.spec.log_first_folding == ff)
            .map(|r| r.model_bytes())
            .fold(f64::INFINITY, f64::min)
    };
    let mut rows = Vec::new();
    for (name, cells) in [("shape", shape), ("extended", extended)] {
        for regime in pq_security::Regime::ALL {
            let of: Vec<(&BFriCell, f64)> = cells
                .iter()
                .filter(|c| c.base.regime == Some(regime))
                .map(|c| (c, smallest(c, base)))
                .filter(|(_, b)| b.is_finite())
                .collect();
            if of.is_empty() {
                continue;
            }
            let mut row = vec![
                name.to_string(),
                regime_name(regime).to_string(),
                of.len().to_string(),
            ];
            for &ff in &larger {
                let v: Vec<f64> = of
                    .iter()
                    .map(|(c, b)| smallest(c, ff) / b)
                    .filter(|x| x.is_finite())
                    .collect();
                row.push(if v.is_empty() {
                    "none".into()
                } else {
                    let lo = v.iter().copied().fold(f64::INFINITY, f64::min);
                    let hi = v.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                    let mut cell = format!("{lo:.2}–{hi:.2}");
                    if v.len() < of.len() {
                        let _ = write!(cell, " ({} cells)", v.len());
                    }
                    cell
                });
            }
            rows.push(row);
        }
    }
    let heads: Vec<String> = larger.iter().map(|ff| format!("`k_0 = {ff}`")).collect();
    let mut head = vec!["sweep", "regime", "cells"];
    head.extend(heads.iter().map(String::as_str));
    md(&head, &(2..head.len()).collect::<Vec<_>>(), &rows)
}

/// The byte-breakdown columns of a WHIR proof, grouped into the parts of
/// the table.
const PARTS: [(&str, &[&str]); 11] = [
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
    (
        "input leaves",
        &[
            "b_q_main",
            "b_q_prep",
            "b_q_perm",
            "b_q_quotient",
            "b_q_random",
        ],
    ),
    ("input salts", &["b_input_salts"]),
    ("input siblings", &["b_input_merkle"]),
    ("WHIR caps", &["b_iopp_commits"]),
    ("WHIR replies and sumchecks", &["b_iopp_ood"]),
    ("round leaves", &["b_iopp_siblings"]),
    ("round salts", &["b_iopp_salts"]),
    ("round siblings", &["b_iopp_merkle"]),
    ("final, PoW, lengths", &["b_final_poly", "b_pow", "b_other"]),
];

/// Where the bytes go: the breakdown of WHIR's smallest proof per statement
/// and regime, in bytes and share of the proof: the input trees' caps,
/// leaves, salts and siblings, WHIR's round caps, out-of-domain replies with
/// sumcheck values, round leaves, salts and siblings.
pub fn where_bytes_go(whir: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for regime in REGIMES {
            let Some(r) = smallest(whir, statement, regime, any) else {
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

/// The summary: B-FRI's counts and medians ([`crate::report_b::summary`])
/// for WHIR's CSV; WHIR's bytes and prove times over A's, B-FRI's and
/// B-STIR's at the same main-matrix cell; the infeasible rows' reasons, with
/// their sections.
pub fn summary(whir: &[Record], stir: &[Record], fri: &[Record], a: &[Record]) -> String {
    let mut s = crate::report_b::summary(whir);
    let main: Vec<&Record> = section(whir, "main")
        .into_iter()
        .filter(|r| measured(r))
        .collect();
    for (name, other) in [("A", a), ("B-FRI", fri), ("B-STIR", stir)] {
        let pairs: Vec<(&Record, &Record)> = main
            .iter()
            .filter_map(|r| Some((*r, same_cell(other, r)?)))
            .collect();
        let ratios = |c: &str| -> Vec<f64> {
            pairs
                .iter()
                .filter_map(|(r, o)| Some(r.num(c)? / o.num(c)?))
                .collect()
        };
        let _ = writeln!(
            s,
            "- At the same main-matrix cell (statement, suite, extension, regime, blowup), WHIR over {name}: bytes {}; prove time on four threads {}, on 16 threads {}, on one thread {}.",
            range(&ratios("bytes_mean")),
            range(&ratios("prove_ms_4t")),
            range(&ratios("prove_ms_pool")),
            range(&ratios("prove_ms_1t")),
        );
    }
    let mut reasons: BTreeMap<String, (usize, BTreeMap<String, usize>)> = BTreeMap::new();
    for r in whir.iter().filter(|r| r.get("status") == "infeasible") {
        let e = reasons.entry(r.get("reason")).or_default();
        e.0 += 1;
        *e.1.entry(r.get("section")).or_default() += 1;
    }
    if reasons.is_empty() {
        let _ = writeln!(s, "- No infeasible row.");
    }
    for (reason, (n, sections)) in reasons {
        let _ = writeln!(
            s,
            "- Infeasible, {n} rows ({}): {reason}.",
            sections
                .iter()
                .map(|(sec, k)| format!("{sec} {k}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    s
}

/// Every table of the WHIR document, B-FRI's and B-STIR's figures from their
/// committed CSVs.
pub fn markdown(whir: &[Record], a: &[Record], fri: &[Record], stir: &[Record]) -> String {
    markdown_with(whir, a, fri, stir, None, None, None)
}

/// [`markdown`], B-FRI's and B-STIR's prove times overridden by
/// `fri_recheck` and `stir_recheck` where given
/// (`report_stir::apply_fri_recheck`), and the header says so; with
/// `first_fold` (the shape and extended cells of
/// `rows_whir::first_fold_cells`), the first-fold table
/// ([`first_fold_table`]) after the WHIR shape sweep.
pub fn markdown_with(
    whir: &[Record],
    a: &[Record],
    fri: &[Record],
    stir: &[Record],
    fri_recheck: Option<&[Record]>,
    stir_recheck: Option<&[Record]>,
    first_fold: Option<(&[BFriCell], &[BFriCell])>,
) -> String {
    let take = |records: &[Record], recheck: Option<&[Record]>| match recheck {
        Some(recheck) => {
            let (r, keys) = apply_fri_recheck(records, recheck);
            let which = recheck_words(&r, &keys);
            (r, Some((keys.len(), which)))
        }
        None => (records.to_vec(), None),
    };
    let (fri, fri_rechecked) = take(fri, fri_recheck);
    let (stir, stir_rechecked) = take(stir, stir_recheck);
    let rechecks = Rechecks {
        fri: fri_rechecked,
        stir: stir_rechecked,
    };
    let mut s = String::new();
    let _ = writeln!(s, "## Basis\n");
    s += &header(&rechecks);
    let _ = writeln!(
        s,
        "\n## Headline: B-WHIR next to B-STIR, B-FRI and prover A\n"
    );
    s += &headline(whir, &stir, &fri, a);
    let _ = writeln!(s, "### Per suite and extension\n");
    s += &per_cell(whir, &stir, &fri, a);
    let _ = writeln!(s, "\n## Summary\n");
    s += &summary(whir, &stir, &fri, a);
    let _ = writeln!(s, "\n## Where the bytes go\n");
    s += &where_bytes_go(whir);
    let _ = writeln!(s, "\n## Grinding trade-off\n");
    s += &crate::report_b::grinding_tables(whir);
    let _ = writeln!(s, "## WHIR shape sweep\n");
    s += &full_table(whir, "whir-shape");
    if let Some((shape, extended)) = first_fold {
        let _ = writeln!(s, "\n### First fold\n");
        s += &first_fold_table(shape, extended);
    }
    let _ = writeln!(s, "\n## Extended sweep and frontier\n");
    s += &full_table(whir, "whir-extended");
    let _ = writeln!(s, "\n## Model check\n");
    s += &full_table(whir, "model-check");
    let _ = writeln!(s, "\n## Model accuracy\n");
    s += &crate::report_b::model_accuracy(whir);
    s.push('\n');
    s += &crate::report_stir::worst_model_errors(whir, 10);
    let _ = writeln!(s, "\n## Main matrix\n");
    s += &full_table(whir, "main");
    let _ = writeln!(s, "\n## PoQ\n");
    s += &full_table(whir, "poq");
    let _ = writeln!(s, "\n## Baseline\n");
    s += &full_table(whir, "baseline");
    s
}
