//! The tables of a CSV of the mixed suites (`gl-rpo-p2`,
//! `kb-rpo-p2`: RPO statements, Poseidon2 proofs) or of KB⁶ (prover B's
//! alone; `matrix --markdown` on a CSV that holds their rows, [`is_mixed`]).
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
//! - [`siblings`]: each suite over KB⁶ next to itself over KB⁵ and KB⁸
//!   ([`SuiteExt::siblings`]) on the same prover, by the same two tables; the
//!   siblings' rows from the CSV itself, the one `--siblings` names and the
//!   prover's committed one, in this order ([`Source`]).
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
/// ([`SuiteExt::ALL`]): a CSV of the mixed suites, or of KB⁶. A CSV of the
/// four suites is not, and its tables are printed as before.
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

/// The key of `r`'s row with its suite and extension replaced by `other`
/// (every other axis, the prover included, unchanged).
pub fn key_with(r: &Record, other: SuiteExt) -> Option<String> {
    let spec = Spec::from_key(&r.get("key"))?;
    Some(
        Spec {
            suite_ext: other,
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

/// The cells of a row and the two it is compared with by `f`, joined by
/// ` / `.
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
    let heads = [
        "mixed suite",
        "parent",
        "mixed suite's proof",
        "parent's proof",
        "mixed / parent bytes",
    ];
    let parents = |s: SuiteExt| s.parents().into_iter().flatten().collect();
    pairs_within_budget(records, committed, parents, heads)
}

/// [`within_budget`] of each suite of `records` and the `others_of` it,
/// read from `others`; `heads` names the suite, the other, the proof of
/// each and the ratio.
fn pairs_within_budget(
    records: &[Record],
    others: &[Record],
    others_of: impl Fn(SuiteExt) -> Vec<SuiteExt>,
    heads: [&str; 5],
) -> String {
    let mut rows = Vec::new();
    for statement in STATEMENTS {
        for suite in suite_exts(records) {
            for regime in REGIMES {
                for other in others_of(suite) {
                    rows.push(pair_within_budget(
                        [(records, suite), (others, other)],
                        statement,
                        regime,
                    ));
                }
            }
        }
    }
    let [suite, other, proof, other_proof, ratio] = heads;
    md(
        &[
            "statement",
            suite,
            "regime",
            other,
            proof,
            "bytes",
            "ms, 4 / 16 / 1 thr",
            other_proof,
            "bytes",
            "ms, 4 / 16 / 1 thr",
            ratio,
            "sections compared",
            "sections left out",
        ],
        &[5, 6, 8, 9, 10],
        &rows,
    )
}

/// One row of [`pairs_within_budget`]: a suite, then the one it is compared
/// with, each with the CSV it is read from.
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
    let [suite, other] = suites.map(|(_, s)| s.label());
    let mut row = vec![statement.to_string(), suite, regime.to_string(), other];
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
    // The suites' names, with their extensions where the names are the same.
    let same_suite = suites[0].1.suite() == suites[1].1.suite();
    let left_out = |i: usize| {
        let only: Vec<String> = sides[i].sections.difference(&both).cloned().collect();
        let name = match suites[i].1 {
            s if same_suite => s.label(),
            s => s.suite().to_string(),
        };
        format!("{name}: {}", listed(only))
    };
    row.push(format!("{}; {}", left_out(0), left_out(1)));
    row
}

/// Per row of `records` with measured bytes, of a mixed suite: its bytes,
/// four- and 16-thread prove times and one-thread verification time next
/// to those of the rows of `committed` (the same prover's CSV of the four
/// suites) at the same parameters with the suite replaced by each parent
/// ([`key_with`]; `—` where the parent's run built no such row), and the
/// RPO parent's prove times over the mixed suite's.
pub fn same_parameters(records: &[Record], committed: &[Record]) -> String {
    rows_at_same_parameters(
        records,
        committed,
        SuiteExt::parents,
        [
            "bytes: mixed / RPO parent / Poseidon2 parent",
            "4 thr ms: mixed / RPO / Poseidon2",
            "16 thr ms: mixed / RPO / Poseidon2",
            "verify 1 thr ms: mixed / RPO / Poseidon2",
        ],
        &[["RPO parent / mixed, 4 thr", "RPO parent / mixed, 16 thr"]],
    )
}

/// [`same_parameters`] of each suite of `records` and the two `others_of`
/// it, read from `others`. `heads` names the columns that show the three;
/// `speeds` those of the prove times over the suite's, on four and on 16
/// threads, of as many of the two others.
fn rows_at_same_parameters(
    records: &[Record],
    others: &[Record],
    others_of: fn(SuiteExt) -> Option<[SuiteExt; 2]>,
    heads: [&str; 4],
    speeds: &[[&str; 2]],
) -> String {
    let by_key: BTreeMap<String, &Record> = others.iter().map(|r| (r.get("key"), r)).collect();
    let mut rows = Vec::new();
    for r in records.iter().filter(|r| has_bytes(r)) {
        let Some(two) = suite_ext(r).and_then(others_of) else {
            continue;
        };
        let two = two.map(|o| key_with(r, o).and_then(|k| by_key.get(&k).copied()));
        let three = [Some(r), two[0], two[1]];
        let mut row = vec![
            r.get("section"),
            r.get("statement"),
            format!("{} {}", r.get("suite"), ext_label(&r.get("ext"))),
            r.get("regime"),
            r.get("params"),
            joined(&three, bytes_cell),
            joined(&three, |x| time_cell(x, "prove_ms_4t")),
            joined(&three, |x| time_cell(x, "prove_ms_pool")),
            joined(&three, |x| x.map_or("—".into(), verify)),
        ];
        for (other, _) in two.iter().zip(speeds) {
            row.extend(["prove_ms_4t", "prove_ms_pool"].map(|c| {
                ratio(
                    other.and_then(|x| x.num(c)).unwrap_or(f64::NAN),
                    r.num(c).unwrap_or(f64::NAN),
                )
            }));
        }
        rows.push(row);
    }
    let mut head = vec!["section", "statement", "suite", "regime", "parameters"];
    head.extend(heads);
    head.extend(speeds.iter().flatten());
    md(&head, &(5..head.len()).collect::<Vec<_>>(), &rows)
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

/// The title of the siblings section.
const SIBLINGS_TITLE: &str = "## KB⁶ next to KB⁵ and KB⁸\n";

/// A CSV that gives siblings' rows to [`siblings`].
#[derive(Clone, Copy, Debug)]
pub struct Source<'a> {
    /// The CSV.
    pub csv: &'a Csv,
    /// What it is, in words (`this CSV`).
    pub what: &'a str,
    /// Whether it was named for its siblings' rows: the section then counts
    /// its other rows too, which are not used.
    pub named: bool,
}

/// The siblings section of a CSV that holds rows over KB⁶
/// ([`SuiteExt::SEXTIC`]), `records`: each of its KB⁶ suites next to the same
/// suite over KB⁵ and over KB⁸ ([`SuiteExt::siblings`]) on the same prover,
/// by the tables of [`within_budget`] and [`same_parameters`].
///
/// The siblings' rows are read from `sources` in order: of a key that
/// several hold, the first's row. The section names each source with the
/// count of rows read from it and of those it holds that are not used. A
/// sibling without a row in any source is named as missing, and is in no
/// pair.
pub fn siblings(records: &[Record], sources: &[Source]) -> String {
    let sextic: Vec<SuiteExt> = suite_exts(records)
        .into_iter()
        .filter(|s| s.siblings().is_some())
        .collect();
    let wanted: Vec<SuiteExt> = sextic
        .iter()
        .flat_map(|s| s.siblings().into_iter().flatten())
        .collect();
    let mut others: Vec<Record> = Vec::new();
    let mut keys = BTreeSet::new();
    let mut read = Vec::new();
    for Source { csv, what, named } in sources {
        let of_siblings: Vec<&Record> = csv
            .records
            .iter()
            .filter(|r| suite_ext(r).is_some_and(|s| wanted.contains(&s)))
            .collect();
        let before = others.len();
        for r in &of_siblings {
            if keys.insert(r.get("key")) {
                others.push((*r).clone());
            }
        }
        let used = others.len() - before;
        let replaced = of_siblings.len() - used;
        let foreign = csv.records.len() - of_siblings.len();
        let mut line = format!("- `{}` ({what}): {used} rows read", csv.file);
        if replaced > 0 {
            let _ = write!(
                line,
                "; {replaced} not used, their keys being in a CSV above"
            );
        }
        if *named && foreign > 0 {
            let _ = write!(line, "; {foreign} not used, of no such suite and extension");
        }
        read.push(line + ".");
    }
    let held = suite_exts(&others);
    let held_of = |s: SuiteExt| -> Vec<SuiteExt> {
        let of = s.siblings().into_iter().flatten();
        of.filter(|o| held.contains(o)).collect()
    };
    let mut s = String::new();
    let _ = writeln!(s, "{SIBLINGS_TITLE}");
    let _ = writeln!(
        s,
        "Each suite over KB⁶ next to the same suite over KB⁵ and over KB⁸ on the same prover. The siblings' rows are read from these CSVs, each of its own runs; of a key that several hold, the row of the first:\n\n{}\n",
        read.join("\n")
    );
    let missing: Vec<String> = sextic
        .iter()
        .filter_map(|s| {
            let lacking: Vec<&str> = s
                .siblings()
                .into_iter()
                .flatten()
                .filter(|o| !held.contains(o))
                .map(|o| ext_label(o.ext_name()))
                .collect();
            (!lacking.is_empty()).then(|| format!("`{}` over {}", s.suite(), lacking.join(" and ")))
        })
        .collect();
    if !missing.is_empty() {
        let _ = writeln!(
            s,
            "Missing: {}, of which these CSVs hold no row: not compared. `--siblings <stem>` names a CSV of the prover's that holds such rows.\n",
            missing.join(", ")
        );
    }
    let records: Vec<Record> = records
        .iter()
        .filter(|r| suite_ext(r).is_some_and(|s| !held_of(s).is_empty()))
        .cloned()
        .collect();
    if records.is_empty() {
        return s;
    }
    let _ = writeln!(s, "### Smallest within the wallet budget\n");
    let _ = writeln!(
        s,
        "Each pair is compared over the sections in which both extensions hold rows of that statement, suite and regime; the sections only one of them holds are left out. “Not paired” is an extension's smallest proof within the budget in the sections left out, shown where it is smaller than the one compared; it enters no ratio. The sweeps differ: the shape sweep sits {SHAPE_SWEEP_BLOWUP}, so the two of a pair may have been swept at different blowups; a run's extended sweep covers every suite over KB⁶, but over KB⁵ and KB⁸ only the suite and extension with the fewest expected bytes per statement and regime.\n"
    );
    let heads = [
        "over KB⁶",
        "sibling",
        "KB⁶'s proof",
        "sibling's proof",
        "KB⁶ / sibling bytes",
    ];
    s += &pairs_within_budget(&records, &others, held_of, heads);
    let _ = writeln!(s, "\n### Same parameters\n");
    let _ = writeln!(
        s,
        "The rows of the same section, statement, suite, regime, blowup, shape and proof-of-work budgets. The calculator gives each extension its own queries and grinding; the parameters shown are KB⁶'s. KB⁶ rows without a measured proof are not listed: {} here.\n",
        records.iter().filter(|r| !has_bytes(r)).count()
    );
    s += &rows_at_same_parameters(
        &records,
        &others,
        SuiteExt::siblings,
        [
            "bytes: KB⁶ / KB⁵ / KB⁸",
            "4 thr ms: KB⁶ / KB⁵ / KB⁸",
            "16 thr ms: KB⁶ / KB⁵ / KB⁸",
            "verify 1 thr ms: KB⁶ / KB⁵ / KB⁸",
        ],
        &[
            ["KB⁵ / KB⁶, 4 thr", "KB⁵ / KB⁶, 16 thr"],
            ["KB⁸ / KB⁶, 4 thr", "KB⁸ / KB⁶, 16 thr"],
        ],
    );
    s
}
