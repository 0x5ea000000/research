//! Prover A2's document tables (`matrix --prover a2 --markdown`), from its
//! CSV and those of the other provers, read, never re-run: the committed
//! CSVs for a CSV of the four suites, those `--peers` names for a CSV of the
//! mixed suites.
//!
//! - **Sources.** Each prover's records come with the name of the file they
//!   were read from ([`Csv`]), and the header names these files. A CSV that
//!   does not exist, or was not named, is said to be missing where its
//!   comparison would stand.
//! - **Paired cells** ([`against`]): a ratio compares two provers over the
//!   cells both CSVs hold ([`paired`]: section, statement, regime, suite and
//!   extension), so that no prover's sweep answers for a sweep the other's
//!   CSV has not. The shape sweeps of the low-degree tests (`fri-shape`,
//!   `stir-shape`, `whir-shape`) count as one section, as do their extended
//!   sweeps. Prover A searched blowups and final lengths up to 128 only:
//!   next to it every row is within that range. Within a cell the provers'
//!   sweeps still differ: each comparison states both searches
//!   (`search`, from the sweeps' own grids), names the cells left out, shows
//!   a prover's smaller proof left out of a ratio next to the paired one (of
//!   a cell only its CSV holds, or beyond the range prover A searched), and
//!   marks the rows only a frontier pass measured, without which a
//!   second ratio next to prover A, which has none, is given.
//!
//! "Smallest" ranks by the measured bytes (`bytes_mean`), feasible and
//! measured rows only, as the other documents. The tables state figures;
//! none ranks the candidates.

use std::collections::{BTreeMap, BTreeSet};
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
use crate::rows::{self, CAPS, TOP};
use crate::rows_b::{self, EXTENDED_LOG_BLOWUP_LIMIT, EXTENDED_LOG_FINAL_LIMIT, FRONTIER_LOG_MAX};
use crate::spec::{Prover, Statement, batching_name};
use crate::table::{self, Record};
use crate::{rows_a2, rows_stir, rows_whir};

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

/// The name the three shape sweeps share, and the three extended sweeps.
const SHAPE_SWEEP: &str = "shape sweep";
const EXTENDED_SWEEP: &str = "extended sweep";

/// The section of `r`, the three shape sweeps under one name and the three
/// extended sweeps under another.
fn section_role(r: &Record) -> String {
    match r.get("section").as_str() {
        "fri-shape" | "stir-shape" | "whir-shape" => SHAPE_SWEEP.into(),
        "fri-extended" | "stir-extended" | "whir-extended" => EXTENDED_SWEEP.into(),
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

/// A title, the rows a ratio's "smallest" may take, and those a proof shown
/// next to it may (the same, but for the limit to the range prover A searched
/// within the budget).
type Scope = (&'static str, Keep, Keep);

/// Which rows a "smallest" may take.
type Keep = fn(&Record) -> bool;

const IN_RANGE: Scope = (
    "blowup and final length at most 128",
    in_a_range,
    in_a_range,
);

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
                within,
            ),
        ]
    } else {
        vec![
            IN_RANGE,
            ("within the wallet budget", within, within),
            ("every blowup and final length", any, any),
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

/// One prover of a comparison.
struct Side<'a> {
    prover: Prover,
    /// Its whole CSV.
    whole: &'a Csv,
    /// Its records in the cells both CSVs hold ([`paired`]).
    paired: Vec<Record>,
    /// Its other records.
    unpaired: Vec<Record>,
    /// The keys of the rows its frontier pass alone measured
    /// ([`frontier_rows`]).
    frontier: BTreeSet<String>,
}

impl Side<'_> {
    fn name(&self) -> &'static str {
        label(self.prover)
    }

    /// Whether `r` is a row of the frontier pass alone.
    fn is_frontier(&self, r: &Record) -> bool {
        self.frontier.contains(&r.get("key"))
    }

    /// The proofs `keep` accepts that are smaller than `best`, the one the
    /// ratio takes, and that it leaves out, each with its label and `detail`,
    /// in brackets: the smallest of the cells only this CSV holds, and the
    /// smallest beyond the range prover A searched in a cell both hold
    /// (there is one only where the ratio keeps to that range). Empty
    /// without any.
    fn smaller_left_out(
        &self,
        statement: &str,
        regime: &str,
        keep: impl Fn(&Record) -> bool,
        best: Option<&Record>,
        detail: impl Fn(&Record) -> String,
    ) -> String {
        let beyond = |r: &Record| keep(r) && !in_a_range(r);
        let notes: Vec<String> = [
            (
                "not paired",
                smallest(&self.unpaired, statement, regime, &keep),
            ),
            (
                "beyond 128",
                smallest(&self.paired, statement, regime, beyond),
            ),
        ]
        .into_iter()
        .filter_map(|(label, r)| Some((label, r?)))
        .filter(|(_, r)| best.is_none_or(|b| bytes(r) < bytes(b)))
        .map(|(label, r)| format!("{label}: {}{}", group(bytes(r)), detail(r)))
        .collect();
        if notes.is_empty() {
            String::new()
        } else {
            format!(" ({})", notes.join("; "))
        }
    }
}

/// Whether `prover`'s run has a frontier pass after its extended sweep
/// ([`rows_b::frontier`]).
fn has_frontier(prover: Prover) -> bool {
    prover != Prover::A
}

/// The keys of the extended rows of `records`, `prover`'s CSV, that only its
/// frontier pass measured: in each cell, those beyond the [`TOP`] smallest by
/// the size model, which the sweep measures (the first recorded of equals).
fn frontier_rows(prover: Prover, records: &[Record]) -> BTreeSet<String> {
    let mut cells: BTreeMap<[String; 5], Vec<(f64, String)>> = BTreeMap::new();
    let extended = records
        .iter()
        .filter(|r| has_frontier(prover) && section_role(r) == EXTENDED_SWEEP)
        .filter(|r| r.get("status") == "feasible");
    for r in extended {
        let model = r.num("model_bytes").unwrap_or(f64::INFINITY);
        cells
            .entry(cell(r))
            .or_default()
            .push((model, r.get("key")));
    }
    cells
        .into_values()
        .flat_map(|mut rows| {
            rows.sort_by(|a, b| a.0.total_cmp(&b.0));
            rows.into_iter().skip(TOP).map(|(_, key)| key)
        })
        .collect()
}

/// The distinct values of `v`, ascending, by `show`, joined by commas.
fn listed(v: impl IntoIterator<Item = usize>, show: impl Fn(usize) -> usize) -> String {
    let distinct: BTreeSet<usize> = v.into_iter().collect();
    distinct
        .into_iter()
        .map(|x| show(x).to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

/// The powers of two whose logarithms are `logs`.
fn powers(logs: impl IntoIterator<Item = usize>) -> String {
    listed(logs, |log| 1 << log)
}

/// The folds `(log_first_folding, log_arity, coset_leaves)` of a sweep: the
/// arity, or the first and the later folds; and the input trees' leaves.
fn folds_words(folds: &[(usize, usize, bool)]) -> [String; 2] {
    let rounds = folds.iter().any(|f| f.0 > 0);
    let later = powers(folds.iter().map(|f| f.1));
    let leaves = match (
        folds.iter().any(|f| f.2),
        folds.iter().any(|f| !f.2),
        rounds,
    ) {
        (true, _, true) => "input leaves the first fold's cosets",
        (true, true, _) => "with and without input coset leaves",
        (true, false, _) => "input coset leaves",
        (false, ..) => "no input coset leaves",
    };
    [
        if rounds {
            format!(
                "first fold {}; later folds {later}",
                powers(folds.iter().map(|f| f.0))
            )
        } else {
            format!("arity {later}")
        },
        leaves.into(),
    ]
}

/// What `prover`'s run searches and measures, from the grids its sweeps are
/// built on, with the rows `csv` holds of them and, of the extended sweep's,
/// the `frontier` ones.
fn search(prover: Prover, csv: &Csv, frontier: usize) -> String {
    let shapes = match prover {
        // A2's grid is built on prover A's arities and final lengths.
        Prover::A | Prover::A2 => rows_a2::fri_shapes(),
        Prover::BFri => rows_b::fri_shapes(),
        Prover::BStir => rows_stir::stir_shapes(),
        Prover::BWhir => rows_whir::whir_shapes(),
    };
    let folds = match prover {
        Prover::A => rows::EXTENDED_LOG_ARITIES.map(|a| (0, a, false)).to_vec(),
        Prover::A2 => rows_a2::fri_folds(),
        Prover::BFri => rows_b::fri_folds(),
        Prover::BStir => rows_stir::stir_folds(),
        Prover::BWhir => rows_whir::whir_folds(),
    };
    let (blowups, finals, widened) = if prover == Prover::A {
        (
            powers(rows::EXTENDED_LOG_BLOWUPS),
            powers(rows::EXTENDED_LOG_FINALS),
            "not widened".to_string(),
        )
    } else {
        const { assert!(EXTENDED_LOG_BLOWUP_LIMIT == EXTENDED_LOG_FINAL_LIMIT) };
        (
            powers(rows_b::EXTENDED_LOG_BLOWUPS),
            powers(rows_b::EXTENDED_LOG_FINALS),
            format!(
                "both widened up to {} while the smallest shape sits at the edge",
                1 << EXTENDED_LOG_BLOWUP_LIMIT
            ),
        )
    };
    let caps = listed(CAPS, |c| c);
    let batchings = shapes
        .iter()
        .map(|s| batching_name(s.4))
        .collect::<BTreeSet<_>>();
    let [shape_folds, shape_leaves] =
        folds_words(&shapes.iter().map(|s| (s.0, s.1, s.3)).collect::<Vec<_>>());
    let [extended_folds, extended_leaves] = folds_words(&folds);
    let measured_in = |role: &str| {
        csv.records
            .iter()
            .filter(|r| measured(r) && section_role(r) == role)
            .count()
    };
    let max = 1usize << FRONTIER_LOG_MAX;
    let pass = if has_frontier(prover) {
        format!(
            "a frontier pass measures the smallest expected shape at each blowup up to {max}, final length at most {max}, as well"
        )
    } else {
        "no frontier pass".into()
    };
    format!(
        "- **Search, {}.** Shape sweep, at the blowup of each cell's smallest main row: {} shapes per cell ({shape_folds}; final length {}; cap height {caps}; {shape_leaves}; {} batching). Extended sweep, per statement and regime on the suite and extension with the fewest expected bytes and the best Goldilocks one: blowup {blowups}; final length {finals}; {widened}; {extended_folds}; cap height {caps}; {extended_leaves}; {} batching. Of each sweep the {TOP} shapes of each cell with the fewest expected bytes are measured; {pass}. `{}` holds {} measured rows of the shape sweep and {} of the extended sweep{}.\n",
        label(prover),
        shapes.len() * CAPS.len(),
        powers(shapes.iter().map(|s| s.2)),
        batchings.into_iter().collect::<Vec<_>>().join(" and "),
        if prover.is_b() {
            batching_name(rows_b::BATCHINGS[0])
        } else {
            batching_name(pq_prover_b::Batching::Powers)
        },
        csv.file,
        measured_in(SHAPE_SWEEP),
        measured_in(EXTENDED_SWEEP),
        if has_frontier(prover) {
            format!(", {frontier} of them by the frontier pass alone")
        } else {
            String::new()
        },
    )
}

/// The cells of `side` the other CSV does not hold, in words: per section,
/// the suites and extensions, each with its regimes and their statements.
fn left_out(side: &Side<'_>) -> String {
    let dropped = &side.unpaired;
    if dropped.is_empty() {
        return format!("- {}: nothing.\n", side.name());
    }
    let sections: BTreeSet<String> = dropped.iter().map(section_role).collect();
    let mut parts = Vec::new();
    for role in sections {
        let rows: Vec<Record> = dropped
            .iter()
            .filter(|r| section_role(r) == role)
            .map(|r| (*r).clone())
            .collect();
        // The suites with the same regimes and statements together.
        let mut groups: Vec<(String, Vec<String>)> = Vec::new();
        for (suite, ext) in suites_of(&rows) {
            let words = REGIMES
                .into_iter()
                .chain(["baseline"])
                .filter_map(|regime| {
                    let statements: Vec<&str> = Statement::ALL
                        .map(Statement::name)
                        .into_iter()
                        .filter(|statement| {
                            rows.iter().any(|r| {
                                r.get("suite") == suite
                                    && r.get("ext") == ext
                                    && r.get("regime") == regime
                                    && r.get("statement") == *statement
                            })
                        })
                        .collect();
                    (!statements.is_empty())
                        .then(|| format!("{regime} ({})", statements.join(", ")))
                })
                .collect::<Vec<_>>()
                .join(", ");
            let name = format!("{suite} {}", ext_label(ext));
            match groups.iter_mut().find(|(w, _)| *w == words) {
                Some((_, names)) => names.push(name),
                None => groups.push((words, vec![name])),
            }
        }
        let groups: Vec<String> = groups
            .into_iter()
            .map(|(words, names)| format!("{} {words}", names.join(", ")))
            .collect();
        parts.push(format!("{role}: {}", groups.join(", and ")));
    }
    format!(
        "- {}, {} row{}: {}.\n",
        side.name(),
        dropped.len(),
        if dropped.len() == 1 { "" } else { "s" },
        parts.join("; ")
    )
}

/// `subject`'s records next to `peer`'s over the cells both CSVs hold (module
/// documentation): the files, the cells compared and those left out, and what
/// each side searched; per scope, statement and regime the smallest proof of
/// each with the ratio of their bytes; the same per suite and extension; and
/// the ratios at the same cell of the main matrix. Without `peer`'s CSV, or
/// without a cell both hold, it says so and prints no ratio.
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
    let sides =
        [(subject, csv, own), (peer.prover, other, theirs)].map(|(prover, whole, paired)| {
            let both: BTreeSet<_> = paired.iter().map(cell).collect();
            let unpaired = whole.records.iter().filter(|r| !both.contains(&cell(r)));
            Side {
                prover,
                whole,
                unpaired: unpaired.cloned().collect(),
                paired,
                frontier: frontier_rows(prover, &whole.records),
            }
        });
    let [own, theirs] = &sides;
    let roles: BTreeSet<String> = own.paired.iter().map(section_role).collect();
    let _ = writeln!(
        s,
        "`{}` against `{}`, over the cells (section, statement, regime, suite and extension) both hold: sections {}; suites {}. Left out, in one CSV only:\n",
        csv.file,
        other.file,
        roles.into_iter().collect::<Vec<_>>().join(", "),
        suites_of(&own.paired)
            .iter()
            .map(|(suite, ext)| format!("{suite} {}", ext_label(ext)))
            .collect::<Vec<_>>()
            .join(", "),
    );
    s += &left_out(own);
    s += &left_out(theirs);
    let _ = writeln!(
        s,
        "\nWhat each prover searched (the grids are those this version of the harness builds, the rows are counted in the CSVs):\n"
    );
    for side in &sides {
        s += &search(side.prover, side.whole, side.frontier.len());
    }
    let _ = writeln!(
        s,
        "\nBoth tables take the proofs of the cells both CSVs hold. “Not paired” is the prover's smallest proof in the cells only its CSV holds, shown where it is smaller than the one compared; it enters no ratio.{} “Frontier row” is one only a frontier pass measured.\n",
        if [subject, peer.prover].contains(&Prover::A) {
            " Prover A searched no blowup or final length above 128, so every ratio keeps to that range: “Beyond 128” is the other prover's smallest proof above it in a cell both hold, within the budget, shown likewise; it enters no ratio either. Within the budget, a proof not paired may lie above 128 as well."
        } else {
            ""
        }
    );
    s += &smallest_table(&sides);
    s.push('\n');
    s += &per_cell_table(&sides);
    let pairs: Vec<(&Record, &Record)> = section(&own.paired, "main")
        .into_iter()
        .filter(|r| measured(r))
        .filter_map(|r| Some((r, same_cell(&theirs.paired, r)?)))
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

/// The configuration, bytes and prove times of `r`, the proof of `side` a
/// ratio takes, with the smaller ones `left_out`
/// ([`Side::smaller_left_out`]).
fn proof_cells(side: &Side<'_>, r: Option<&Record>, left_out: &str) -> [String; 3] {
    let [configuration, shown, times] = match r {
        Some(r) => [
            format!(
                "{}{}",
                describe(side.prover, r),
                if side.is_frontier(r) {
                    " (frontier row)"
                } else {
                    ""
                }
            ),
            format!("**{}**", group(bytes(r))),
            times(r),
        ],
        None => ["none".into(), "—".into(), "—".into()],
    };
    [configuration, shown + left_out, times]
}

/// Whether one of `sides` has a frontier pass and the other has none.
fn frontier_differs(sides: &[Side<'_>; 2]) -> bool {
    has_frontier(sides[0].prover) != has_frontier(sides[1].prover)
}

/// Per scope, statement and regime: the smallest proof of each prover and
/// the ratio of their bytes; where one prover has no frontier pass, also the
/// ratio without the other's frontier rows.
fn smallest_table(sides: &[Side<'_>; 2]) -> String {
    let names = [sides[0].name(), sides[1].name()];
    let without = frontier_differs(sides);
    let mut rows = Vec::new();
    let place = |r: &Record| {
        format!(
            ", {} on {} {}",
            section_role(r),
            r.get("suite"),
            ext_label(&r.get("ext"))
        )
    };
    for (scope, keep, keep_shown) in scopes(sides[0].prover, sides[1].prover) {
        for statement in STATEMENTS {
            for regime in REGIMES {
                let mut row = vec![scope.to_string(), statement.into(), regime.into()];
                let best = sides
                    .each_ref()
                    .map(|side| smallest(&side.paired, statement, regime, keep));
                for (side, r) in sides.iter().zip(best) {
                    let left_out = side.smaller_left_out(statement, regime, keep_shown, r, place);
                    row.extend(proof_cells(side, r, &left_out));
                }
                row.push(ratio_cell(names, best[0], best[1]));
                if without {
                    let [a, b] = sides.each_ref().map(|side| {
                        smallest(&side.paired, statement, regime, |r| {
                            keep(r) && !side.is_frontier(r)
                        })
                    });
                    row.push(ratio_cell(names, a, b));
                }
                rows.push(row);
            }
        }
    }
    let ratio_head = format!("{} / {} bytes", names[0], names[1]);
    let without_head = format!("{ratio_head}, without frontier rows");
    let mut head = vec![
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
    ];
    if without {
        head.push(&without_head);
    }
    md(&head, &[4, 5, 7, 8, 9, 10], &rows)
}

/// Per statement, suite and extension, and regime: the smallest proof of
/// each prover at blowups and final lengths up to 128, then within the
/// budget, with the ratios, in the first two scopes of [`smallest_table`]
/// (so the budget's keeps to 128 next to prover A only); next to a prover without a frontier pass, the
/// other's frontier rows are marked.
fn per_cell_table(sides: &[Side<'_>; 2]) -> String {
    let names = [sides[0].name(), sides[1].name()];
    let mark = frontier_differs(sides);
    let scopes = scopes(sides[0].prover, sides[1].prover);
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for (suite, ext) in suites_of(&sides[0].paired) {
            for regime in REGIMES {
                let mut row = vec![
                    statement.to_string(),
                    format!("{suite} {}", ext_label(ext)),
                    regime.to_string(),
                ];
                let of = |r: &Record| r.get("suite") == suite && r.get("ext") == ext;
                for &(_, keep, keep_shown) in &scopes[..2] {
                    let best = sides.each_ref().map(|side| {
                        smallest(&side.paired, statement, regime, |r| of(r) && keep(r))
                    });
                    for (side, r) in sides.iter().zip(best) {
                        let mut shown = r.map_or("—".into(), |r| group(bytes(r)));
                        if mark && r.is_some_and(|r| side.is_frontier(r)) {
                            shown += " (frontier row)";
                        }
                        shown += &side.smaller_left_out(
                            statement,
                            regime,
                            |r| of(r) && keep_shown(r),
                            r,
                            |_| String::new(),
                        );
                        row.push(shown);
                    }
                    row.push(ratio_cell(names, best[0], best[1]));
                }
                rows.push(row);
            }
        }
    }
    let [a, b] = names;
    let budget = if sides.iter().any(|side| side.prover == Prover::A) {
        "within budget, ≤ 128"
    } else {
        "within budget"
    };
    let heads = [
        format!("{a} bytes, ≤ 128"),
        format!("{b} bytes, ≤ 128"),
        format!("{a} / {b}, ≤ 128"),
        format!("{a} {budget}"),
        format!("{b} {budget}"),
        format!("{a} / {b}, {budget}"),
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
    for (scope, keep, _) in scopes(Prover::A2, Prover::BFri) {
        for statement in STATEMENTS {
            for regime in REGIMES {
                let mut row = vec![scope.to_string(), statement.into(), regime.into()];
                row.extend(match smallest(records, statement, regime, keep) {
                    Some(r) => [
                        configuration(r),
                        format!("**{}**", group(bytes(r))),
                        times(r),
                    ],
                    None => ["none".into(), "—".into(), "—".into()],
                });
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
    let _ = writeln!(s, "\n## A2 next to each prover\n");
    let _ = writeln!(
        s,
        "A ratio compares the cells both CSVs hold. Within a cell the two provers searched different shapes: each comparison states both searches, so a ratio carries the difference between the searches as well as the one between the provers.\n"
    );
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
