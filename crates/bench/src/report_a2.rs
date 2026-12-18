//! Prover A2's document tables (`matrix --prover a2 --markdown`), from its
//! CSV and those of the other provers, read, never re-run: the committed
//! CSVs for a CSV of the four suites, those `--peers` names for a CSV of the
//! mixed suites.
//!
//! - **Sources.** Each prover's records come with the name of the file they
//!   were read from ([`Csv`]), and the header names these files. A CSV that
//!   does not exist, or was not named, is said to be missing where its
//!   comparison would stand.
//! - **Like for like** ([`against`]): a ratio compares two provers over the
//!   cells both CSVs hold ([`paired`]: section, statement, regime, suite and
//!   extension), so that no prover's sweep answers for a sweep the other's
//!   CSV has not. The shape sweeps of the low-degree tests (`fri-shape`,
//!   `stir-shape`, `whir-shape`) count as one section, as do their extended
//!   sweeps. Prover A searched blowups and final lengths up to 128 only:
//!   next to it every row is within that range.
//!
//! "Smallest" ranks by the measured bytes (`bytes_mean`), feasible and
//! measured rows only, as the other documents. The tables state figures;
//! none ranks the candidates.

use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::Path;

use crate::fast_report::{configuration, smallest, times};
use crate::report::{ext_label, group};
use crate::report_b::{
    any, b_configuration, budget, bytes, grinding, in_a_range, md, measured, ms, pow2, ratio,
    section, suites_of, within,
};
use crate::report_mixed::same_parameters;
use crate::report_stir::{
    REGIMES, STATEMENTS, infeasible_reasons, machine_and_budget, range, same_cell,
    stir_configuration,
};
use crate::report_whir::whir_configuration;
use crate::spec::Prover;
use crate::table::{self, Record};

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
        let records = table::read(path).map_err(|e| format!("`{file}` cannot be read: {e}"))?;
        Ok(Self { file, records })
    }
}

/// A prover the tables compare with, and its CSV or why there is none.
#[derive(Clone, Debug)]
pub struct Peer {
    /// The prover.
    pub prover: Prover,
    /// Its CSV, or the reason it is missing.
    pub csv: Result<Csv, String>,
}

/// A prover's name in the tables.
fn label(prover: Prover) -> &'static str {
    match prover {
        Prover::A => "prover A",
        Prover::A2 => "A2",
        Prover::BFri => "B-FRI",
        Prover::BStir => "B-STIR",
        Prover::BWhir => "B-WHIR",
    }
}

/// A record of `prover` in words.
fn describe(prover: Prover, r: &Record) -> String {
    match prover {
        Prover::A | Prover::A2 => configuration(r),
        Prover::BFri => b_configuration(r),
        Prover::BStir => stir_configuration(r),
        Prover::BWhir => whir_configuration(r),
    }
}

/// The section of `r`, the three shape sweeps under one name and the three
/// extended sweeps under another.
fn section_role(r: &Record) -> String {
    match r.get("section").as_str() {
        "fri-shape" | "stir-shape" | "whir-shape" => "shape sweep".into(),
        "fri-extended" | "stir-extended" | "whir-extended" => "extended sweep".into(),
        s => s.into(),
    }
}

/// The cell of `r`: section, statement, regime, suite and extension.
fn cell(r: &Record) -> [String; 5] {
    [
        section_role(r),
        r.get("statement"),
        r.get("regime"),
        r.get("suite"),
        r.get("ext"),
    ]
}

/// The records of `a` and of `b` in the cells (section, statement, regime,
/// suite and extension) both hold.
pub fn paired(a: &[Record], b: &[Record]) -> [Vec<Record>; 2] {
    let cells = |v: &[Record]| -> BTreeSet<[String; 5]> { v.iter().map(cell).collect() };
    let both: BTreeSet<_> = cells(a).intersection(&cells(b)).cloned().collect();
    [a, b].map(|v| {
        v.iter()
            .filter(|r| both.contains(&cell(r)))
            .cloned()
            .collect()
    })
}

/// A title and the rows a "smallest" may take.
type Scope = (&'static str, fn(&Record) -> bool);

const IN_RANGE: Scope = ("blowup and final length at most 128", in_a_range);

/// Within the wallet budget and prover A's search range.
fn within_in_range(r: &Record) -> bool {
    within(r) && in_a_range(r)
}

/// The scopes of a comparison with `peer`: prover A's CSV never leaves the
/// range of [`in_a_range`], so neither does what is compared with it.
fn scopes(subject: Prover, peer: Prover) -> Vec<Scope> {
    if subject == Prover::A || peer == Prover::A {
        vec![
            IN_RANGE,
            (
                "within the wallet budget, blowup and final length at most 128",
                within_in_range,
            ),
        ]
    } else {
        vec![
            IN_RANGE,
            ("within the wallet budget", within),
            ("every blowup and final length", any),
        ]
    }
}

/// The bytes of `a` over those of `b`, or which is missing.
fn ratio_cell(names: [&str; 2], a: Option<&Record>, b: Option<&Record>) -> String {
    match (a, b) {
        (Some(a), Some(b)) => ratio(bytes(a), bytes(b)),
        (None, Some(_)) => format!("no {} row", names[0]),
        (Some(_), None) => format!("no {} row", names[1]),
        (None, None) => "no row".into(),
    }
}

/// `subject`'s records next to `peer`'s, like for like (module
/// documentation): the files and the cells compared; per scope, statement
/// and regime the smallest proof of each with the ratio of their bytes; the
/// same per suite and extension; and the ratios at the same cell of the main
/// matrix. Without `peer`'s CSV, or without a cell both hold, it says so and
/// prints no ratio.
pub fn against(subject: Prover, csv: &Csv, peer: &Peer) -> String {
    let names = [label(subject), label(peer.prover)];
    let mut s = String::new();
    let _ = writeln!(s, "### {} next to {}\n", names[0], names[1]);
    let other = match &peer.csv {
        Ok(other) => other,
        Err(reason) => {
            let _ = writeln!(s, "Not compared: {reason}.\n");
            return s;
        }
    };
    let [own, theirs] = paired(&csv.records, &other.records);
    if own.is_empty() {
        let _ = writeln!(
            s,
            "Not compared: `{}` and `{}` hold no section, statement, regime, suite and extension in common.\n",
            csv.file, other.file
        );
        return s;
    }
    let roles: BTreeSet<String> = own.iter().map(section_role).collect();
    let suites = suites_of(&own);
    let _ = writeln!(
        s,
        "`{}` against `{}`, over the cells (section, statement, regime, suite and extension) both hold: sections {}; suites {}. Left out, in one CSV only: {} rows of {} and {} of {}.\n",
        csv.file,
        other.file,
        roles.into_iter().collect::<Vec<_>>().join(", "),
        suites
            .iter()
            .map(|(suite, ext)| format!("{suite} {}", ext_label(ext)))
            .collect::<Vec<_>>()
            .join(", "),
        csv.records.len() - own.len(),
        names[0],
        other.records.len() - theirs.len(),
        names[1],
    );
    s += &smallest_table([subject, peer.prover], &own, &theirs);
    s.push('\n');
    s += &per_cell_table(names, &own, &theirs);
    let pairs: Vec<(&Record, &Record)> = section(&own, "main")
        .into_iter()
        .filter(|r| measured(r))
        .filter_map(|r| Some((r, same_cell(&theirs, r)?)))
        .collect();
    let ratios = |c: &str| -> Vec<f64> {
        pairs
            .iter()
            .filter_map(|(r, o)| Some(r.num(c)? / o.num(c)?))
            .collect()
    };
    let _ = writeln!(
        s,
        "\nAt the same main-matrix cell (statement, suite, extension, regime, blowup), {} over {}: bytes {}; prove time on four threads {}, on 16 threads {}, on one thread {}.\n",
        names[0],
        names[1],
        range(&ratios("bytes_mean")),
        range(&ratios("prove_ms_4t")),
        range(&ratios("prove_ms_pool")),
        range(&ratios("prove_ms_1t")),
    );
    s
}

/// The configuration, bytes and prove times of `r`.
fn proof_cells(prover: Prover, r: Option<&Record>) -> [String; 3] {
    match r {
        Some(r) => [
            describe(prover, r),
            format!("**{}**", group(bytes(r))),
            times(r),
        ],
        None => ["none".into(), "—".into(), "—".into()],
    }
}

/// Per scope, statement and regime: the smallest proof of each prover and
/// the ratio of their bytes.
fn smallest_table(provers: [Prover; 2], own: &[Record], theirs: &[Record]) -> String {
    let names = provers.map(label);
    let mut rows = Vec::new();
    for (scope, keep) in scopes(provers[0], provers[1]) {
        for statement in STATEMENTS {
            for regime in REGIMES {
                let a = smallest(own, statement, regime, keep);
                let b = smallest(theirs, statement, regime, keep);
                let mut row = vec![scope.to_string(), statement.into(), regime.into()];
                row.extend(proof_cells(provers[0], a));
                row.extend(proof_cells(provers[1], b));
                row.push(ratio_cell(names, a, b));
                rows.push(row);
            }
        }
    }
    let ratio_head = format!("{} / {} bytes", names[0], names[1]);
    md(
        &[
            "smallest",
            "statement",
            "regime",
            names[0],
            "bytes",
            "ms, 4 / 16 / 1 thr",
            names[1],
            "bytes",
            "ms, 4 / 16 / 1 thr",
            &ratio_head,
        ],
        &[4, 5, 7, 8, 9],
        &rows,
    )
}

/// Per statement, suite and extension, and regime, at blowups and final
/// lengths up to 128: the smallest proof of each prover, and within the
/// budget, with the ratios.
fn per_cell_table(names: [&str; 2], own: &[Record], theirs: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for (suite, ext) in suites_of(own) {
            for regime in REGIMES {
                let mut row = vec![
                    statement.to_string(),
                    format!("{suite} {}", ext_label(ext)),
                    regime.to_string(),
                ];
                for keep in [in_a_range, within_in_range] {
                    let of = |r: &Record| r.get("suite") == suite && r.get("ext") == ext && keep(r);
                    let a = smallest(own, statement, regime, of);
                    let b = smallest(theirs, statement, regime, of);
                    let v = |r: Option<&Record>| r.map_or("—".into(), |r| group(bytes(r)));
                    row.extend([v(a), v(b), ratio_cell(names, a, b)]);
                }
                rows.push(row);
            }
        }
    }
    let [a, b] = names;
    let heads = [
        format!("{a} bytes"),
        format!("{b} bytes"),
        format!("{a} / {b}"),
        format!("{a} within budget"),
        format!("{b} within budget"),
        format!("{a} / {b}, within budget"),
    ];
    let mut head = vec!["statement", "suite", "regime"];
    head.extend(heads.iter().map(String::as_str));
    md(&head, &[3, 4, 5, 6, 7, 8], &rows)
}

/// The header: the zero-knowledge basis, the soundness accounting, the
/// machine, the budget, and the files the figures were read from.
pub fn header(csv: &Csv, peers: &[Peer]) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "- **Zero knowledge.** Every proof is a zero-knowledge proof of prover A2 (spec §13): Plonky3's FRI commitment scheme and Merkle trees, unpatched, with the trace, the LogUp trace and the quotient masked after Haböck and Al Kindi (ePrint 2024/1037) and a randomizer in the quotient tree; the written proof is owed. Every leaf of every private tree is salted, FRI's layers included."
    );
    let _ = writeln!(
        s,
        "- **Soundness.** Every row is sized to 128 classical bits by prover A2's calculator: calculator v2's composed levels (the algebraic terms with the additive hash term, capped at 128, never rounded up), each proof-of-work site credited exactly. Proven-UDR and proven-JB are proven bounds; the conjectured regime is not."
    );
    s += &machine_and_budget();
    let mut sources = vec![format!("A2's figures from `{}`", csv.file)];
    let mut missing = Vec::new();
    for peer in peers {
        match &peer.csv {
            Ok(other) => sources.push(format!("{}'s from `{}`", label(peer.prover), other.file)),
            Err(reason) => missing.push(format!("{} ({reason})", label(peer.prover))),
        }
    }
    let _ = writeln!(
        s,
        "- **Sources.** {}, each from its own run.{}",
        sources.join(", "),
        if missing.is_empty() {
            String::new()
        } else {
            format!(" Not read, so not compared: {}.", missing.join(", "))
        }
    );
    s
}

/// A2's own smallest proofs over its whole CSV, per scope, statement and
/// regime.
fn own_smallest(records: &[Record]) -> String {
    let mut rows = Vec::new();
    for (scope, keep) in scopes(Prover::A2, Prover::BFri) {
        for statement in STATEMENTS {
            for regime in REGIMES {
                let mut row = vec![scope.to_string(), statement.into(), regime.into()];
                row.extend(proof_cells(
                    Prover::A2,
                    smallest(records, statement, regime, keep),
                ));
                rows.push(row);
            }
        }
    }
    md(
        &[
            "smallest",
            "statement",
            "regime",
            "A2",
            "bytes",
            "ms, 4 / 16 / 1 thr",
        ],
        &[4, 5],
        &rows,
    )
}

/// One row of a full table.
fn full_row(r: &Record) -> Vec<String> {
    let mut row = vec![
        r.get("statement"),
        format!("{} {}", r.get("suite"), ext_label(&r.get("ext"))),
        r.get("regime"),
        pow2(r, "log_blowup"),
        pow2(r, "log_arity"),
        pow2(r, "log_final"),
        r.get("cap"),
    ];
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
        r.num("model_bytes").map_or("—".into(), group),
        r.num("bytes_mean").map_or("—".into(), group),
        ms(r, "prove_ms_4t"),
        ms(r, "prove_ms_pool"),
        ms(r, "prove_ms_1t"),
        budget(r),
    ]);
    row
}

/// Every record of section `name`, one row each (in the sweeps and the model
/// check, the measured ones).
pub fn full_table(records: &[Record], name: &str) -> String {
    let sweeps = matches!(name, "fri-shape" | "fri-extended" | "model-check");
    let rows: Vec<Vec<String>> = section(records, name)
        .into_iter()
        .filter(|r| !sweeps || measured(r))
        .map(full_row)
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
            "queries, grinding l/o/b/c/q",
            "bits",
            "model B",
            "bytes",
            "4 thr ms",
            "16 thr ms",
            "1 thr ms",
            "within budget",
        ],
        &[3, 4, 5, 6, 9, 10, 11, 12, 13],
        &rows,
    )
}

/// Every table of the A2 document, next to `peers`.
pub fn markdown(csv: &Csv, peers: &[Peer]) -> String {
    let records = &csv.records;
    let mut s = String::new();
    let _ = writeln!(s, "## Basis\n");
    s += &header(csv, peers);
    let _ = writeln!(s, "\n## A2's smallest proofs\n");
    s += &own_smallest(records);
    let _ = writeln!(s, "\n## Like for like\n");
    for peer in peers {
        s += &against(Prover::A2, csv, peer);
    }
    let _ = writeln!(s, "## Summary\n");
    s += &crate::report_b::summary(records);
    s += &infeasible_reasons(records);
    let _ = writeln!(s, "\n## Where the bytes go\n");
    s += &crate::report_b::where_bytes_go(records);
    let _ = writeln!(s, "\n## Grinding trade-off\n");
    s += &crate::report_b::grinding_tables(records);
    let _ = writeln!(s, "## Model accuracy\n");
    s += &crate::report_b::model_accuracy(records);
    s.push('\n');
    s += &crate::report_b::worst_model_errors(records, 10);
    for (title, name) in [
        ("FRI shape sweep", "fri-shape"),
        ("Extended sweep and frontier", "fri-extended"),
        ("Model check", "model-check"),
        ("Main matrix", "main"),
        ("PoQ", "poq"),
        ("Baseline", "baseline"),
    ] {
        let _ = writeln!(s, "\n## {title}\n");
        s += &full_table(records, name);
    }
    s
}

/// The parents section of a CSV of the mixed suites: each of its rows next
/// to its parents' rows at the same parameters
/// ([`crate::report_mixed::same_parameters`]), from `committed`, A2's CSV of
/// the four suites; without that CSV, the reason it is missing.
pub fn parents(records: &[Record], committed: &Result<Csv, String>) -> String {
    let mut s = String::from("## Against the parent suites\n\n");
    match committed {
        Ok(csv) => {
            let _ = writeln!(
                s,
                "Each row of a mixed suite next to its parents' at the same parameters (`gl-rpo-p2`: `gl-rpo` and `gl-p2`; `kb-rpo-p2`: `kb-rpo` and `kb-p2`), the parents' from `{}`.\n",
                csv.file
            );
            s += &same_parameters(records, &csv.records);
        }
        Err(reason) => {
            let _ = writeln!(s, "Not compared: {reason}.");
        }
    }
    s
}
