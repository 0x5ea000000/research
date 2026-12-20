//! Prover B's STIR document tables (`matrix --prover b-stir --markdown`),
//! from its CSV and those of prover A and of prover B with FRI, read, never
//! re-run: the committed ones ([`Prover::csv_stem`]), or, for a CSV of the
//! mixed suites or of KB⁶ (which prover A does not take), those `--peers`
//! names; the header names the files read; and the first-fold table
//! ([`first_fold_table`]), the one table not read from a CSV: the size model's
//! ranking of every shape of STIR's shape and extended cells (`rows_stir::first_fold_cells`),
//! nothing proven.
//!
//! "Smallest" ranks by the measured bytes (`bytes_mean`) over every section
//! of a CSV, feasible and measured rows only, as prover B's FRI document
//! ([`crate::report_b`]). Every headline row shows the three provers' cells
//! side by side with STIR's bytes over A's and over B-FRI's. The tables
//! state figures; none ranks the candidates.

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::fast_report::{configuration, grinding_words, smallest, times};
use crate::report::{ext_label, group};
use crate::report_b::{
    any, b_configuration, budget, bytes, grinding, in_a_range, md, measured, ms, no_proof, pow2,
    ratio, section, suites_of, within,
};
use crate::rows_b::BFriCell;
use crate::rows_stir::STIR_LOG_FIRST_FOLDINGS;
use crate::spec::{Prover, regime_name};
use crate::table::{self, Csv, Record};

pub(crate) const REGIMES: [&str; 3] = ["proven-UDR", "proven-JB", "conjectured"];
pub(crate) const STATEMENTS: [&str; 2] = ["ZKTransfer", "PoL"];

/// The prove-time columns a B-FRI re-measurement overrides
/// ([`apply_fri_recheck`]).
const RECHECK_POOL: [&str; 7] = [
    "prove_ms_1t",
    "prove_ms_pool",
    "fast_rng",
    "prove_ms_1t_ctr",
    "prove_ms_pool_ctr",
    "prove_ms_1t_chacha",
    "prove_ms_pool_chacha",
];

/// The four-thread columns it overrides when it has four-thread times.
const RECHECK_4T: [&str; 5] = [
    "prove_ms_4t",
    "prove_ms_4t_ctr",
    "prove_ms_4t_chacha",
    "fast_rng_4t",
    "within_budget",
];

/// B-FRI's records with the prove times of a re-measurement of some of
/// them (`recheck`, matched by key; `matrix --prover b-fri --keys …`): its
/// one-thread and pool times and generators, and, where it has four-thread
/// times, those and their budget verdict. Bytes and every calculator column
/// stay the committed CSV's. The records and the keys of those overridden.
pub fn apply_fri_recheck(fri: &[Record], recheck: &[Record]) -> (Vec<Record>, Vec<String>) {
    let mut keys = Vec::new();
    let out = fri
        .iter()
        .map(|r| {
            let mut r = r.clone();
            let again = recheck
                .iter()
                .find(|x| x.get("key") == r.get("key") && !x.get("prove_ms_pool").is_empty());
            if let Some(again) = again {
                keys.push(r.get("key"));
                for c in RECHECK_POOL {
                    r.set(c, again.get(c));
                }
                if !again.get("prove_ms_4t").is_empty() {
                    for c in RECHECK_4T {
                        r.set(c, again.get(c));
                    }
                }
            }
            r
        })
        .collect();
    (out, keys)
}

/// Which of B-FRI's rows `keys` names, in words: how many of them the
/// headline tables show, and the cells of the others.
pub fn recheck_words(fri: &[Record], keys: &[String]) -> String {
    let mut shown = Vec::new();
    for (_, keep, _) in headline_keeps() {
        for statement in STATEMENTS {
            for regime in REGIMES {
                if let Some(r) = smallest(fri, statement, regime, keep) {
                    shown.push(r.get("key"));
                }
            }
        }
    }
    let (headline, others): (Vec<&String>, Vec<&String>) =
        keys.iter().partition(|k| shown.contains(k));
    // The other rows' cells: statement, suite and extension, then regimes.
    let mut cells: Vec<(String, Vec<String>)> = Vec::new();
    for key in &others {
        let r = fri
            .iter()
            .find(|r| r.get("key") == **key)
            .expect("a re-measured key is a B-FRI row");
        let cell = format!(
            "{} {} {}",
            r.get("statement"),
            r.get("suite"),
            ext_label(&r.get("ext"))
        );
        let regime = r.get("regime");
        match cells.iter_mut().find(|(c, _)| *c == cell) {
            Some((_, regimes)) if regimes.contains(&regime) => {}
            Some((_, regimes)) => regimes.push(regime),
            None => cells.push((cell, vec![regime])),
        }
    }
    let and = |v: &[String]| match v {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    };
    let cells: Vec<String> = cells
        .iter()
        .map(|(c, regimes)| format!("{c} {}", and(regimes)))
        .collect();
    let rows = |n: usize| match n {
        1 => "the row".to_string(),
        n => format!("the {n} rows"),
    };
    let mut parts = Vec::new();
    if !headline.is_empty() {
        parts.push(format!(
            "{} of its three headline tables",
            rows(headline.len())
        ));
    }
    if !others.is_empty() {
        parts.push(format!("{} of {}", rows(others.len()), and(&cells)));
    }
    and(&parts)
}

/// `t_0/t_1/…/t_M` of a STIR record (WHIR's `t_0/…/t_{M−1}`).
pub(crate) fn queries(r: &Record) -> String {
    match r.get("round_queries") {
        t if t.is_empty() => r.get("queries"),
        t => format!("{}/{t}", r.get("queries")),
    }
}

/// A STIR configuration in words: suite and extension, rate, first and
/// later folds, final polynomial, cap, the query counts `t_0/…/t_M`, the
/// out-of-domain samples, grinding (the commit site grinds once per fold);
/// with the BCIKS20 level next to a KoalaBear proven-JB row and the
/// batching when it is the powers of one challenge.
pub fn stir_configuration(r: &Record) -> String {
    let mut s = format!(
        "{} {}, ρ = 1/{}, folds {} then {}, final {}, cap {}, queries {}, s = {}{}",
        r.get("suite"),
        ext_label(&r.get("ext")),
        pow2(r, "log_blowup"),
        pow2(r, "log_first_folding"),
        pow2(r, "log_arity"),
        pow2(r, "log_final"),
        r.get("cap"),
        queries(r),
        r.get("ood_samples"),
        grinding_words(r).replace("per round", "per fold"),
    );
    if !r.get("bciks20_bits").is_empty() && r.get("regime") == "proven-JB" {
        let _ = write!(s, " (BCIKS20: {} bits)", r.get("bciks20_bits"));
    }
    if r.get("batching") == "powers" {
        s += "; powers batching";
    }
    s
}

/// A compact STIR (or WHIR) configuration: `ρ`, folds, final, cap,
/// queries, `s`.
pub(crate) fn short(r: &Record) -> String {
    format!(
        "ρ 1/{}, k {}/{} f{} c{}, t {}, s {}",
        pow2(r, "log_blowup"),
        pow2(r, "log_first_folding"),
        pow2(r, "log_arity"),
        pow2(r, "log_final"),
        r.get("cap"),
        queries(r),
        r.get("ood_samples"),
    )
}

/// The header's lines on the machine and the wallet budget.
pub(crate) fn machine_and_budget() -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "- **Machine.** One i9-13980HX: 16 threads on its eight performance cores and their hyper-threads (CPUs 0–15, pinned), four threads on CPUs 0, 2, 4, 6 (four distinct physical performance cores), one thread pinned to the performance cores. Every proven row is measured with both bulk generators (counter-mode Poseidon2 and ChaCha12), the faster kept and both recorded."
    );
    let _ = writeln!(
        s,
        "- **Budget.** A proof fits a wallet if it proves in under 3 s (PoL) or 15 s (ZKTransfer) on four threads (CPUs 0, 2, 4, 6, `RAYON_NUM_THREADS=4`). PoQ has no budget and is reported only."
    );
    s
}

/// `csv` with the prove times of `recheck`, a re-measurement of some of its
/// rows, where given ([`apply_fri_recheck`]), and which rows those are.
pub(crate) fn rechecked(csv: &Csv, recheck: Option<&[Record]>) -> (Csv, Rechecked) {
    let Some(recheck) = recheck else {
        return (csv.clone(), None);
    };
    let (records, keys) = apply_fri_recheck(&csv.records, recheck);
    let which = recheck_words(&records, &keys);
    let csv = Csv {
        file: csv.file.clone(),
        records,
    };
    (csv, Some((keys.len(), which)))
}

/// `prover`'s committed CSV with the records `records`.
pub(crate) fn committed_csv(prover: Prover, records: &[Record]) -> Csv {
    Csv {
        file: format!("{}.csv", prover.csv_stem()),
        records: records.to_vec(),
    }
}

/// A prover's re-measurement in a document's header: how many of its rows
/// have their prove times from it, and which, in words ([`recheck_words`]).
pub(crate) type Rechecked = Option<(usize, String)>;

/// The header's line on the files the figures of prover A (`a`; `None` on a
/// CSV of KB⁶, which it does not take) and of the `others` were read from:
/// the committed CSVs, or the CSVs of the same suites `--peers` named; with
/// the re-measurement of each of the `others`.
pub(crate) fn sources(a: Option<&Csv>, others: &[(Prover, &Csv, &Rechecked)]) -> String {
    let is_committed = |p: Prover, csv: &Csv| csv.file == format!("{}.csv", p.csv_stem());
    let committed = a.is_some_and(|a| is_committed(Prover::A, a))
        && others.iter().all(|(p, csv, _)| is_committed(*p, csv));
    let mut s = String::from("- **Sources.** ");
    if a.is_none() {
        s += "Prover A does not take KB⁶: its columns read “—”. ";
    }
    let read: Vec<(&str, &Csv)> = a
        .map(|a| ("Prover A", a))
        .into_iter()
        .chain(others.iter().map(|(p, csv, _)| (p.label(), *csv)))
        .collect();
    for (i, (name, csv)) in read.iter().enumerate() {
        s += match i {
            0 => "",
            _ if i + 1 == read.len() => " and ",
            _ => ", ",
        };
        let _ = match i {
            0 if committed => write!(
                s,
                "{name}'s figures are those of its committed CSV (`{}`)",
                csv.file
            ),
            0 => write!(
                s,
                "{name}'s figures are those of its CSV of the same suites (`{}`)",
                csv.file
            ),
            _ => write!(s, "{name}'s of its own (`{}`)", csv.file),
        };
    }
    s += if read.len() > 1 {
        ", each from its own run"
    } else {
        ", from its own run"
    };
    if committed {
        s += " on the same machine and setting";
    }
    s += ", not from this run.";
    for (prover, _, rechecked) in others {
        if let Some((n, which)) = rechecked {
            let name = prover.label();
            let _ = write!(
                s,
                " For {n} of {name}'s rows, re-measured in this run ({which}), its prove times (and, where it has four-thread times, its budget verdicts) are those of the re-measurement; its bytes and every other {name} figure are its {}CSV's.",
                if committed { "committed " } else { "" }
            );
        }
    }
    s.push('\n');
    s
}

/// The header: the zero-knowledge basis, the soundness accounting, the
/// conjectured regime's derivation, the machine, the budget and the sources
/// of A's and B-FRI's figures ([`sources`]; `rechecked`: B-FRI's
/// re-measurement).
fn header(a: Option<&Csv>, fri: &Csv, rechecked: &Rechecked) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "- **Zero knowledge.** Every proof is a zero-knowledge proof of prover B with STIR (ePrint 2024/390) as its low-degree test: zero knowledge by our own combination (HAK, ePrint 2024/1037, with Aurora's masking codeword, ePrint 2018/828), proof owed. Every leaf of every private tree is salted, STIR's round trees included."
    );
    let _ = writeln!(
        s,
        "- **Soundness.** Every row is sized to 128 classical bits by prover B's calculator: calculator v2's composed levels (the algebraic terms with the additive hash term, capped at 128, never rounded up), STIR's terms round by round (ePrint 2024/390, Lemma 5.4), each proof-of-work site credited exactly. Proven-UDR and proven-JB are proven bounds; the conjectured regime is not."
    );
    let _ = writeln!(
        s,
        "- **Conjectured regime.** STIR's own conjectured setting rests on its Conjecture 5.6, a capacity-type list and proximity conjecture this calculator does not admit. The conjectured rows take instead a random-words analogue of Lemma 5.4, derived by us and not STIR's: the list size is 1, so the out-of-domain term vanishes; the fold and combination terms take the unique-decoding counts; and each query, shift or final, takes the random-words error ρ′ + ρ′·log2(e/ρ′)/log2|F| (Diamond and Gruen, ePrint 2025/2010, §1.5), ρ′ the rate of the code it queries (the previous fold's for a round's shift queries, the last fold's for the final queries). It is a heuristic, not a proof; no attack is known."
    );
    s += &machine_and_budget();
    s += &sources(a, &[(Prover::BFri, fri, rechecked)]);
    s
}

/// A titled filter of records, and whether the table adds the like-for-like
/// ratios (STIR's smallest that also lies within A's search range, against
/// the same A and B-FRI cells) and marks a STIR choice beyond that range.
pub(crate) type Keep = (&'static str, fn(&Record) -> bool, bool);

/// The filters of the three headline tables: within A's search range,
/// within the wallet budget, overall.
pub(crate) fn headline_keeps() -> [Keep; 3] {
    [
        (
            "Smallest within prover A's search range (blowup and final length at most 128): like for like",
            in_a_range,
            false,
        ),
        ("Smallest within the wallet budget", within, true),
        (
            "Smallest overall: B searched up to blowup and final length 1024, A up to 128",
            any,
            false,
        ),
    ]
}

/// The three headline tables: per statement and regime, the smallest proof
/// of each prover within A's search range (like for like), within the
/// wallet budget (with the like-for-like ratios), and overall, each row
/// A | B-FRI | B-STIR with STIR / A and STIR / FRI.
pub fn headline(stir: &[Record], fri: &[Record], a: &[Record]) -> String {
    let mut out = String::new();
    for (title, keep, like_for_like) in headline_keeps() {
        let _ = writeln!(out, "**{title}.**\n");
        let mut rows = Vec::new();
        for statement in STATEMENTS {
            for regime in REGIMES {
                let rs = smallest(stir, statement, regime, keep);
                let rf = smallest(fri, statement, regime, keep);
                let ra = smallest(a, statement, regime, keep);
                let cell = |of: &[Record],
                            r: Option<&Record>,
                            describe: fn(&Record) -> String|
                 -> [String; 3] {
                    match r {
                        Some(r) => [describe(r), format!("**{}**", group(bytes(r))), times(r)],
                        None => [no_proof(of), "—".into(), "—".into()],
                    }
                };
                let mut row = vec![statement.to_string(), regime.to_string()];
                let mut s_cell = cell(stir, rs, stir_configuration);
                if like_for_like && rs.is_some_and(|r| !in_a_range(r)) {
                    s_cell[0] += " (beyond A's range)";
                }
                row.extend(cell(a, ra, configuration));
                row.extend(cell(fri, rf, b_configuration));
                row.extend(s_cell);
                let v = |r: Option<&Record>| r.map_or(f64::NAN, bytes);
                row.push(ratio(v(rs), v(ra)));
                row.push(ratio(v(rs), v(rf)));
                if like_for_like {
                    let rsr = smallest(stir, statement, regime, |r| keep(r) && in_a_range(r));
                    row.push(ratio(v(rsr), v(ra)));
                    row.push(ratio(v(rsr), v(rf)));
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
            "STIR / A",
            "STIR / FRI",
        ];
        if like_for_like {
            head.push("STIR / A, STIR within A's range");
            head.push("STIR / FRI, STIR within A's range");
        }
        let numeric: Vec<usize> = [3, 4, 6, 7, 9, 10]
            .into_iter()
            .chain(11..head.len())
            .collect();
        out += &md(&head, &numeric, &rows);
        out.push('\n');
    }
    out
}

/// Per statement, suite and extension of STIR's CSV
/// (`report_b::suites_of`), and regime: STIR's smallest proof, overall and
/// within A's search range, next to B-FRI's and A's within that range, and
/// the three within the budget, with STIR's ratios.
pub fn per_cell(stir: &[Record], fri: &[Record], a: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for (suite, ext) in suites_of(stir) {
            for regime in REGIMES {
                let of = |r: &Record| r.get("suite") == suite && r.get("ext") == ext;
                let ranged = |r: &Record| of(r) && in_a_range(r);
                let fits = |r: &Record| of(r) && within(r);
                let v = |r: Option<&Record>| r.map_or(f64::NAN, bytes);
                let rs = smallest(stir, statement, regime, of);
                let (sr, fr, ar) = (
                    v(smallest(stir, statement, regime, ranged)),
                    v(smallest(fri, statement, regime, ranged)),
                    v(smallest(a, statement, regime, of)),
                );
                let (sw, fw, aw) = (
                    v(smallest(stir, statement, regime, fits)),
                    v(smallest(fri, statement, regime, fits)),
                    v(smallest(a, statement, regime, fits)),
                );
                rows.push(vec![
                    statement.to_string(),
                    format!("{suite} {}", ext_label(ext)),
                    regime.to_string(),
                    rs.map_or("—".into(), short),
                    group(v(rs)),
                    group(sr),
                    group(fr),
                    group(ar),
                    ratio(sr, ar),
                    ratio(sr, fr),
                    group(sw),
                    group(fw),
                    group(aw),
                    ratio(sw, aw),
                    ratio(sw, fw),
                ]);
            }
        }
    }
    md(
        &[
            "statement",
            "suite",
            "regime",
            "STIR's smallest",
            "STIR bytes",
            "STIR, ≤ 128",
            "FRI, ≤ 128",
            "A bytes",
            "STIR / A, ≤ 128",
            "STIR / FRI, ≤ 128",
            "STIR within budget",
            "FRI within budget",
            "A within budget",
            "STIR / A",
            "STIR / FRI",
        ],
        &(4..15).collect::<Vec<_>>(),
        &rows,
    )
}

/// One row of a STIR (or WHIR) full table.
pub(crate) fn full_row(r: &Record) -> Vec<String> {
    let mut row = vec![
        r.get("statement"),
        format!("{} {}", r.get("suite"), ext_label(&r.get("ext"))),
        r.get("regime"),
        pow2(r, "log_blowup"),
        format!(
            "{}/{} f{} c{}{}",
            pow2(r, "log_first_folding"),
            pow2(r, "log_arity"),
            pow2(r, "log_final"),
            r.get("cap"),
            if r.get("batching") == "powers" {
                ", powers"
            } else {
                ""
            }
        ),
    ];
    if r.get("status") != "feasible" && r.get("status") != "baseline" {
        row.push(format!("{}: {}", r.get("status"), r.get("reason")));
        row.extend((0..8).map(|_| "—".to_string()));
        return row;
    }
    row.extend([
        format!("t {}, s {}", queries(r), r.get("ood_samples")),
        grinding(r),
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

pub(crate) const FULL_HEAD: [&str; 14] = [
    "statement",
    "suite",
    "regime",
    "blowup",
    "folds k₀/k, final, cap",
    "queries t₀/…/t_M, samples s",
    "grinding l/o/b/c/q",
    "bits",
    "model B",
    "bytes",
    "4 thr ms",
    "16 thr ms",
    "1 thr ms",
    "within budget",
];

/// Every STIR record of section `name`, one row each (in the shape sweeps
/// and the model check, the measured ones).
pub fn full_table(stir: &[Record], name: &str) -> String {
    let shapes = matches!(name, "stir-shape" | "stir-extended" | "model-check");
    let rows: Vec<Vec<String>> = section(stir, name)
        .into_iter()
        .filter(|r| !shapes || measured(r))
        .map(full_row)
        .collect();
    md(&FULL_HEAD, &[3, 8, 9, 10, 11, 12], &rows)
}

/// The first-fold table: per sweep (STIR's shape cells, then its extended
/// cells) and regime, the size model's smallest shape with each larger first
/// fold `k_0` over its smallest with the smallest first fold (`k_0 = 2`),
/// each cell re-tuning every shape (`rows_stir::first_fold_cells`): the range
/// over the cells, with the number of cells that have such a shape when some
/// have none, or "none". A cell without a shape at `k_0 = 2` is left out.
pub fn first_fold_table(shape: &[BFriCell], extended: &[BFriCell]) -> String {
    let base = *STIR_LOG_FIRST_FOLDINGS.start();
    let larger: Vec<usize> = STIR_LOG_FIRST_FOLDINGS.skip(1).collect();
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
    let heads: Vec<String> = larger
        .iter()
        .map(|ff| format!("`k_0 = {}`", 1usize << ff))
        .collect();
    let mut head = vec!["sweep", "regime", "cells"];
    head.extend(heads.iter().map(String::as_str));
    md(&head, &(2..head.len()).collect::<Vec<_>>(), &rows)
}

/// The byte-breakdown columns of a STIR proof, grouped into the parts of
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
    ("STIR caps", &["b_iopp_commits"]),
    ("STIR replies", &["b_iopp_ood"]),
    ("round leaves", &["b_iopp_siblings"]),
    ("round salts", &["b_iopp_salts"]),
    ("round siblings", &["b_iopp_merkle"]),
    ("final, PoW, lengths", &["b_final_poly", "b_pow", "b_other"]),
];

/// Where the bytes go: the breakdown of STIR's smallest proof per statement
/// and regime, in bytes and share of the proof: the input trees' caps,
/// leaves, salts and siblings, STIR's round caps, out-of-domain replies,
/// round leaves, salts and siblings.
pub fn where_bytes_go(stir: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for regime in REGIMES {
            let Some(r) = smallest(stir, statement, regime, any) else {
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

/// The `n` largest model errors of the STIR CSV, with their rows.
pub fn worst_model_errors(stir: &[Record], n: usize) -> String {
    let mut errs: Vec<&Record> = stir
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
            "error",
        ],
        &[5, 6, 7, 8],
        &rows,
    )
}

/// `min–max (median, n rows)` of the ratios `v`.
pub(crate) fn range(v: &[f64]) -> String {
    if v.is_empty() {
        return "no row".into();
    }
    let lo = v.iter().copied().fold(f64::INFINITY, f64::min);
    let hi = v.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let med = table::median(v.to_vec()).unwrap_or(f64::NAN);
    format!("{lo:.2}–{hi:.2} (median {med:.2}, {} rows)", v.len())
}

/// The measured main-matrix record of `other` at `r`'s cell (statement,
/// suite, extension, regime, blowup).
pub(crate) fn same_cell<'o>(other: &'o [Record], r: &Record) -> Option<&'o Record> {
    other.iter().find(|o| {
        o.get("section") == "main"
            && measured(o)
            && ["statement", "suite", "ext", "regime", "log_blowup"]
                .iter()
                .all(|c| o.get(c) == r.get(c))
    })
}

/// The summary: B-FRI's counts and medians ([`crate::report_b::summary`])
/// for STIR's CSV; STIR's bytes and prove times over A's and B-FRI's at the
/// same main-matrix cell; the infeasible rows' reasons, with their sections.
pub fn summary(stir: &[Record], fri: &[Record], a: &[Record]) -> String {
    let mut s = crate::report_b::summary(stir);
    let main: Vec<&Record> = section(stir, "main")
        .into_iter()
        .filter(|r| measured(r))
        .collect();
    for (name, other) in [("A", a), ("B-FRI", fri)] {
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
            "- At the same main-matrix cell (statement, suite, extension, regime, blowup), STIR over {name}: bytes {}; prove time on four threads {}, on 16 threads {}, on one thread {}.",
            range(&ratios("bytes_mean")),
            range(&ratios("prove_ms_4t")),
            range(&ratios("prove_ms_pool")),
            range(&ratios("prove_ms_1t")),
        );
    }
    s += &infeasible_reasons(stir);
    s
}

/// The infeasible rows' reasons, with their counts and sections.
pub(crate) fn infeasible_reasons(records: &[Record]) -> String {
    let mut s = String::new();
    let mut reasons: BTreeMap<String, (usize, BTreeMap<String, usize>)> = BTreeMap::new();
    for r in records.iter().filter(|r| r.get("status") == "infeasible") {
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

/// Every table of the STIR document, B-FRI's figures from its committed CSV.
pub fn markdown(stir: &[Record], a: &[Record], fri: &[Record]) -> String {
    let (a, fri) = (
        committed_csv(Prover::A, a),
        committed_csv(Prover::BFri, fri),
    );
    markdown_with(stir, Some(&a), &fri, None, None)
}

/// [`markdown`] next to the CSVs `a` (`None` on a CSV of KB⁶, which prover A
/// does not take) and `fri` as read, which the header names, B-FRI's prove
/// times overridden by `fri_recheck` where given
/// ([`apply_fri_recheck`]), and the header says so; with `first_fold` (the
/// shape and extended cells of `rows_stir::first_fold_cells`), the
/// first-fold table ([`first_fold_table`]) after the STIR shape sweep.
pub fn markdown_with(
    stir: &[Record],
    a: Option<&Csv>,
    fri: &Csv,
    fri_recheck: Option<&[Record]>,
    first_fold: Option<(&[BFriCell], &[BFriCell])>,
) -> String {
    let (fri, rechecked) = rechecked(fri, fri_recheck);
    let header = header(a, &fri, &rechecked);
    let [a, fri] = [a, Some(&fri)].map(|csv| csv.map_or(&[][..], |csv| &csv.records[..]));
    let mut s = String::new();
    let _ = writeln!(s, "## Basis\n");
    s += &header;
    let _ = writeln!(s, "\n## Headline: B-STIR next to B-FRI and prover A\n");
    s += &headline(stir, fri, a);
    let _ = writeln!(s, "### Per suite and extension\n");
    s += &per_cell(stir, fri, a);
    let _ = writeln!(s, "\n## Summary\n");
    s += &summary(stir, fri, a);
    let _ = writeln!(s, "\n## Where the bytes go\n");
    s += &where_bytes_go(stir);
    let _ = writeln!(s, "\n## Grinding trade-off\n");
    s += &crate::report_b::grinding_tables(stir);
    let _ = writeln!(s, "## STIR shape sweep\n");
    s += &full_table(stir, "stir-shape");
    if let Some((shape, extended)) = first_fold {
        let _ = writeln!(s, "\n### First fold\n");
        s += &first_fold_table(shape, extended);
    }
    let _ = writeln!(s, "\n## Extended sweep and frontier\n");
    s += &full_table(stir, "stir-extended");
    let _ = writeln!(s, "\n## Model check\n");
    s += &full_table(stir, "model-check");
    let _ = writeln!(s, "\n## Model accuracy\n");
    s += &crate::report_b::model_accuracy(stir);
    s.push('\n');
    s += &worst_model_errors(stir, 10);
    let _ = writeln!(s, "\n## Main matrix\n");
    s += &full_table(stir, "main");
    let _ = writeln!(s, "\n## PoQ\n");
    s += &full_table(stir, "poq");
    let _ = writeln!(s, "\n## Baseline\n");
    s += &full_table(stir, "baseline");
    s
}
