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
//!   committed CSV of the four suites: per statement, mixed suite and
//!   extension, regime and parent, the smallest proof within the wallet
//!   budget of each over the sections both suites hold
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
use crate::rows_b::SHAPE_SWEEP_BLOWUP;
use crate::spec::{Spec, SuiteExt};
use crate::table::{Csv, Record};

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

/// One suite of a comparison of [`within_budget`]: its records at one
/// statement, regime and extension.
struct Side<'a> {
    statement: &'a str,
    regime: &'a str,
    records: Vec<Record>,
    /// The sections they are of.
    sections: BTreeSet<String>,
}

impl<'a> Side<'a> {
    fn new(csv: &[Record], statement: &'a str, regime: &'a str, suite: SuiteExt) -> Self {
        let records: Vec<Record> = csv
            .iter()
            .filter(|r| r.get("statement") == statement && r.get("regime") == regime)
            .filter(|r| suite_ext(r) == Some(suite))
            .cloned()
            .collect();
        let sections = records.iter().map(|r| r.get("section")).collect();
        Self {
            statement,
            regime,
            records,
            sections,
        }
    }

    /// Its smallest proof within the wallet budget in a section `keep` accepts.
    fn smallest(&self, keep: impl Fn(&String) -> bool) -> Option<&Record> {
        smallest(&self.records, self.statement, self.regime, |r| {
            within(r) && keep(&r.get("section"))
        })
    }
}

/// Per statement, mixed suite and extension of `records`, regime and parent
/// ([`SuiteExt::parents`]): the smallest proof within the wallet budget of
/// the mixed suite and of the parent (from `committed`, the same prover's CSV
/// of the four suites), with the ratio of their bytes. Both are taken over
/// the sections in which both suites hold rows of that statement, regime and
/// extension, so that no sweep of one answers for a sweep the other's CSV has
/// not; the other sections are named, with the smallest proof of a suite in
/// them where it is smaller than the one compared.
pub fn within_budget(records: &[Record], committed: &[Record]) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for mixed in suite_exts(records) {
            for regime in REGIMES {
                for parent in mixed.parents().into_iter().flatten() {
                    rows.push(pair_within_budget(
                        [(records, mixed), (committed, parent)],
                        statement,
                        regime,
                    ));
                }
            }
        }
    }
    md(
        &[
            "statement",
            "mixed suite",
            "regime",
            "parent",
            "mixed suite's proof",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "parent's proof",
            "bytes",
            "ms, 4 / 16 / 1 thr",
            "mixed / parent bytes",
            "sections compared",
            "sections left out",
        ],
        &[5, 6, 8, 9, 10],
        &rows,
    )
}

/// One row of [`within_budget`]: the mixed suite, then its parent, each with
/// the CSV it is read from.
fn pair_within_budget(
    suites: [(&[Record], SuiteExt); 2],
    statement: &str,
    regime: &str,
) -> Vec<String> {
    let sides = suites.map(|(csv, suite)| Side::new(csv, statement, regime, suite));
    let both: BTreeSet<String> = sides[0]
        .sections
        .intersection(&sides[1].sections)
        .cloned()
        .collect();
    let best = sides
        .each_ref()
        .map(|side| side.smallest(|s| both.contains(s)));
    let [mixed, parent] = suites.map(|(_, s)| format!("{} {}", s.suite(), ext_label(s.ext_name())));
    let mut row = vec![statement.to_string(), mixed, regime.to_string(), parent];
    for (side, r) in sides.iter().zip(best) {
        let [proof, mut shown, ms] = match r {
            Some(r) => [
                format!("{}, {}", r.get("section"), r.get("params")),
                format!("**{}**", group(bytes(r))),
                times(r),
            ],
            None => ["none".into(), "—".into(), "—".into()],
        };
        let left_out = side.smallest(|s| !both.contains(s));
        if let Some(x) = left_out.filter(|x| r.is_none_or(|r| bytes(x) < bytes(r))) {
            let _ = write!(
                shown,
                " (not paired: {}, {})",
                group(bytes(x)),
                x.get("section")
            );
        }
        row.extend([proof, shown, ms]);
    }
    let [m, p] = best.map(|r| r.map_or(f64::NAN, bytes));
    row.push(ratio(m, p));
    let listed = |v: Vec<String>| match v {
        v if v.is_empty() => "none".to_string(),
        v => v.join(", "),
    };
    row.push(listed(both.iter().cloned().collect()));
    let left_out = |i: usize| {
        let only: Vec<String> = sides[i].sections.difference(&both).cloned().collect();
        format!("{}: {}", suites[i].1.suite(), listed(only))
    };
    row.push(format!("{}; {}", left_out(0), left_out(1)));
    row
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

/// The title of the parents section.
pub(crate) const PARENTS_TITLE: &str = "## Against the parent suites\n";

/// The parents section of a mixed CSV's tables: [`within_budget`], then
/// [`same_parameters`], against `committed`, the same prover's CSV of the
/// four suites.
pub fn parents(records: &[Record], committed: &Csv) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "{PARENTS_TITLE}");
    let _ = writeln!(
        s,
        "Each mixed suite next to its parents on the same prover (`gl-rpo-p2`: `gl-rpo` and `gl-p2`; `kb-rpo-p2`: `kb-rpo` and `kb-p2`), the parents' rows from the prover's CSV of the four suites, `{}`, of another run.\n",
        committed.file
    );
    let _ = writeln!(s, "### Smallest within the wallet budget\n");
    let _ = writeln!(
        s,
        "Each pair is compared over the sections in which both suites hold rows of that statement, regime and extension; the sections only one of them holds are left out. “Not paired” is a suite's smallest proof within the budget in the sections left out, shown where it is smaller than the one compared; it enters no ratio. The prover searches every suite by the same rules, but its sweeps follow the suite's own rows: the shape sweep sits {SHAPE_SWEEP_BLOWUP}, so the two suites of a pair may have been swept at different blowups.\n"
    );
    s += &within_budget(records, &committed.records);
    let _ = writeln!(s, "\n### Same parameters\n");
    s += &same_parameters(records, &committed.records);
    s
}
