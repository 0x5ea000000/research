//! The tables of a CSV of the mixed suites (`gl-rpo-p2`,
//! `kb-rpo-p2`: RPO statements, Poseidon2 proofs; `matrix --markdown` on a
//! CSV that holds their rows, [`is_mixed`]).
//!
//! - Every comparator of the prover's tables (prover A's, B-FRI's, B-STIR's
//!   rows next to B's) is restricted to the suites and extensions of the
//!   CSV ([`of_suites`]), so that no table pairs rows of different
//!   suites; the matrix binary reads the comparators from the other
//!   provers' CSVs of the same suites (`--peers`).
//! - [`parents`]: each mixed suite next to its two parents
//!   ([`SuiteExt::parents`]) on the same prover, from the prover's
//!   committed CSV of the four suites: per statement, regime and mixed
//!   suite, the smallest proof within the wallet budget of each
//!   ([`within_budget`]); and per row of the CSV, the parents' rows at the
//!   same parameters ([`same_parameters`]).
//!
//! "Smallest" ranks by the measured bytes (`bytes_mean`), feasible and
//! measured rows only, as the other reports
//! ([`crate::fast_report::smallest`]).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::fast_report::{smallest, times};
use crate::report::{ext_label, group};
use crate::report_b::{bytes, md, ms, ratio, suites_of, within};
use crate::spec::{Spec, SuiteExt};
use crate::table::Record;

const REGIMES: [&str; 3] = ["proven-UDR", "proven-JB", "conjectured"];
const STATEMENTS: [&str; 2] = ["ZKTransfer", "PoL"];

/// The suite and extension of `r`, if it names one.
fn suite_ext(r: &Record) -> Option<SuiteExt> {
    SuiteExt::from_names(&r.get("suite"), &r.get("ext"))
}

/// Whether `records` hold a row of a suite outside the four suites
/// ([`SuiteExt::ALL`]): a CSV of the mixed suites. A CSV of the four suites
/// is not, and its tables are printed as before.
pub fn is_mixed(records: &[Record]) -> bool {
    records
        .iter()
        .any(|r| suite_ext(r).is_some_and(|s| !SuiteExt::ALL.contains(&s)))
}

/// The suites and extensions `records` hold, in table order
/// ([`suites_of`]).
pub fn suite_exts(records: &[Record]) -> Vec<SuiteExt> {
    suites_of(records)
        .into_iter()
        .filter_map(|(suite, ext)| SuiteExt::from_names(suite, ext))
        .collect()
}

/// The records of `other` whose suite and extension `records` hold
/// ([`suites_of`]): a comparator restricted to the suites of the CSV the
/// tables are of.
pub fn of_suites(other: &[Record], records: &[Record]) -> Vec<Record> {
    let suites = suites_of(records);
    other
        .iter()
        .filter(|r| {
            suites
                .iter()
                .any(|(suite, ext)| r.get("suite") == *suite && r.get("ext") == *ext)
        })
        .cloned()
        .collect()
}

/// The key of `r`'s row with its suite replaced by `parent` (every other
/// axis, the prover included, unchanged).
pub fn parent_key(r: &Record, parent: SuiteExt) -> Option<String> {
    let spec = Spec::from_key(&r.get("key"))?;
    Some(
        Spec {
            suite_ext: parent,
            ..spec
        }
        .key(),
    )
}

/// Whether `r` carries measured bytes (a feasible or a baseline row).
fn has_bytes(r: &Record) -> bool {
    !r.get("bytes_mean").is_empty()
}

/// The bytes of `r`: measured, or its status (`infeasible`, …) when
/// recorded but not measured, `—` when absent.
fn bytes_cell(r: Option<&Record>) -> String {
    match r {
        Some(r) if has_bytes(r) => group(bytes(r)),
        Some(r) => r.get("status"),
        None => "—".into(),
    }
}

/// The one-thread verification time of `r` in ms, one decimal.
fn verify(r: &Record) -> String {
    r.num("verify_ms_1t")
        .map_or("—".into(), |v| format!("{v:.1}"))
}

/// A prove time of `r` in ms (column `c`), `—` when absent.
fn time_cell(r: Option<&Record>, c: &str) -> String {
    r.map_or("—".into(), |r| ms(r, c))
}

/// The cells of the mixed row and its parents' rows by `f`, joined by ` / `.
fn joined(three: &[Option<&Record>; 3], f: impl Fn(Option<&Record>) -> String) -> String {
    three.iter().map(|x| f(*x)).collect::<Vec<_>>().join(" / ")
}

/// The mixed suites `records` hold (suite names, table order), each with
/// its parents' names.
fn mixed_suites(records: &[Record]) -> Vec<(&'static str, [&'static str; 2])> {
    let mut out: Vec<(&'static str, [&'static str; 2])> = Vec::new();
    for s in suite_exts(records) {
        if let Some([rpo, p2]) = s.parents()
            && !out.iter().any(|(m, _)| *m == s.suite())
        {
            out.push((s.suite(), [rpo.suite(), p2.suite()]));
        }
    }
    out
}

/// Per statement, mixed suite (both extensions) and regime: the smallest
/// proof within the wallet budget of the mixed suite (from `records`) and
/// of each parent (from `committed`, the same prover's CSV of the four
/// suites, in the sections `records` hold), with the mixed suite's bytes
/// over each parent's.
pub fn within_budget(records: &[Record], committed: &[Record]) -> String {
    let sections: BTreeSet<String> = records.iter().map(|r| r.get("section")).collect();
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for (mixed, [rpo, p2]) in mixed_suites(records) {
            for regime in REGIMES {
                let best = |from: &'static str, of: &[Record]| -> Option<Record> {
                    smallest(of, statement, regime, |r| {
                        r.get("suite") == from && within(r) && sections.contains(&r.get("section"))
                    })
                    .cloned()
                };
                let m = best(mixed, records);
                let r = best(rpo, committed);
                let p = best(p2, committed);
                let mut row = vec![statement.to_string(), regime.to_string()];
                for (x, suite) in [(&m, mixed), (&r, rpo), (&p, p2)] {
                    let cells: [String; 3] = match x {
                        Some(x) => [
                            format!(
                                "{} {}, {}",
                                x.get("suite"),
                                ext_label(&x.get("ext")),
                                x.get("params")
                            ),
                            format!("**{}**", group(bytes(x))),
                            times(x),
                        ],
                        None => [format!("{suite}: none"), "—".into(), "—".into()],
                    };
                    row.extend(cells);
                }
                let v = |x: &Option<Record>| x.as_ref().map_or(f64::NAN, bytes);
                row.push(ratio(v(&m), v(&r)));
                row.push(ratio(v(&m), v(&p)));
                rows.push(row);
            }
        }
    }
    md(
        &[
            "statement",
            "regime",
            "mixed suite",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "RPO parent",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "Poseidon2 parent",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "mixed / RPO parent bytes",
            "mixed / Poseidon2 parent bytes",
        ],
        &[3, 4, 6, 7, 9, 10, 11, 12],
        &rows,
    )
}

/// Per row of `records` with measured bytes, of a mixed suite: its bytes,
/// four- and 16-thread prove times and one-thread verification time next
/// to those of the rows of `committed` (the same prover's CSV of the four
/// suites) at the same parameters with the suite replaced by each parent
/// ([`parent_key`]; `—` where the parent's run built no such row), and the
/// RPO parent's prove times over the mixed suite's.
pub fn same_parameters(records: &[Record], committed: &[Record]) -> String {
    let by_key: BTreeMap<String, &Record> = committed.iter().map(|r| (r.get("key"), r)).collect();
    let mut rows = Vec::new();
    for r in records.iter().filter(|r| has_bytes(r)) {
        let Some([rpo, p2]) = suite_ext(r).and_then(SuiteExt::parents) else {
            continue;
        };
        let find = |p: SuiteExt| parent_key(r, p).and_then(|k| by_key.get(&k).copied());
        let three: [Option<&Record>; 3] = [Some(r), find(rpo), find(p2)];
        let speed = |c: &str| {
            ratio(
                three[1].and_then(|x| x.num(c)).unwrap_or(f64::NAN),
                r.num(c).unwrap_or(f64::NAN),
            )
        };
        rows.push(vec![
            r.get("section"),
            r.get("statement"),
            format!("{} {}", r.get("suite"), ext_label(&r.get("ext"))),
            r.get("regime"),
            r.get("params"),
            joined(&three, bytes_cell),
            joined(&three, |x| time_cell(x, "prove_ms_4t")),
            joined(&three, |x| time_cell(x, "prove_ms_pool")),
            joined(&three, |x| x.map_or("—".into(), verify)),
            speed("prove_ms_4t"),
            speed("prove_ms_pool"),
        ]);
    }
    md(
        &[
            "section",
            "statement",
            "suite",
            "regime",
            "parameters",
            "bytes: mixed / RPO parent / Poseidon2 parent",
            "4 thr ms: mixed / RPO / Poseidon2",
            "16 thr ms: mixed / RPO / Poseidon2",
            "verify 1 thr ms: mixed / RPO / Poseidon2",
            "RPO parent / mixed, 4 thr",
            "RPO parent / mixed, 16 thr",
        ],
        &[5, 6, 7, 8, 9, 10],
        &rows,
    )
}

/// The parents section of a mixed CSV's tables: [`within_budget`], then
/// [`same_parameters`], against `committed`, the same prover's CSV of the
/// four suites.
pub fn parents(records: &[Record], committed: &[Record]) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "## Against the parent suites\n");
    let _ = writeln!(
        s,
        "Each mixed suite next to its parents on the same prover (`gl-rpo-p2`: `gl-rpo` and `gl-p2`; `kb-rpo-p2`: `kb-rpo` and `kb-p2`), the parents' rows from the prover's CSV of the four suites.\n"
    );
    let _ = writeln!(s, "### Smallest within the wallet budget\n");
    s += &within_budget(records, committed);
    let _ = writeln!(s, "\n### Same parameters\n");
    s += &same_parameters(records, committed);
    s
}
