//! The suite selection of the matrix (`matrix --suites`,
//! `SuiteExt::select`).
//!
//! - Without `--suites` a run builds the four suites' rows, exactly the
//!   committed CSVs' (dry runs of every prover's binary find every row they
//!   build already done in its CSV).
//! - `--suites <list>` selects suites by name (both extensions of each), in
//!   table order; an unknown name is an error listing the valid ones; a
//!   mixed suite needs its own CSV (`--csv`).
//! - Every section of every prover is built on the selection: the main
//!   matrix, PoQ, the baseline and the model check on it, the grinding
//!   trade-off and the shape sweeps on its main rows.
//! - The wallet pass measures only the selected suites' rows of its CSV.
//! - The reports' per-cell tables read the suites a CSV holds: the four
//!   suites' eight for the committed CSVs, the mixed suites' for theirs.
//! - `--markdown` on a CSV of the mixed suites restricts every comparator
//!   to its suites, reads them from the other provers' CSVs (`--peers`), and
//!   adds each mixed suite next to its parents from the committed CSV.
//! - KB⁶ is prover B's alone and chosen by `--suites kb6` only: no other
//!   selection holds it, provers A and A2 refuse it, its rows need a CSV of
//!   their own, whose `--markdown` shows no figure of prover A and adds each
//!   suite next to itself over KB⁵ and KB⁸. Its extended sweep runs on each of
//!   its three suites.
//! - The wallet pass over a CSV that `--csv` names measures into a CSV of its
//!   own; `--repin` refuses what it would drop.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Output};

use pq_bench::rows::{self, MAX_GRINDING, QUERY_POW};
use pq_bench::rows_b::{self, BInstances};
use pq_bench::spec::Prover;
use pq_bench::table::{self, Csv, Record};
use pq_bench::{Instances, Section, Spec, Statement, SuiteExt};
use pq_security::Regime;

const MIXED_NAMES: &str = "kb-rpo-p2,gl-rpo-p2";

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A fresh empty directory for one test's files.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pq-bench-suites-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    dir
}

fn matrix(args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_matrix"));
    cmd.args(args);
    cmd
}

fn text(out: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// The row keys a dry run lists on stderr (the rows not done in its CSV).
fn listed_keys(stderr: &str) -> Vec<String> {
    stderr
        .lines()
        .filter_map(|l| l.split_once(": "))
        .map(|(k, _)| k.to_string())
        .filter(|k| Spec::from_key(k).is_some())
        .collect()
}

/// The rows per phase of a dry run's table (stdout).
fn phase_rows(stdout: &str) -> Vec<(String, usize)> {
    stdout
        .lines()
        .filter_map(|l| {
            let cells: Vec<&str> = l.trim_matches('|').split('|').map(str::trim).collect();
            let n = cells.get(1)?.parse().ok()?;
            (cells[0] != "total").then(|| (cells[0].to_string(), n))
        })
        .collect()
}

#[test]
fn select_names_suites_in_table_order() {
    assert_eq!(
        SuiteExt::suite_names(),
        [
            "gl-p2",
            "gl-rpo",
            "kb-p2",
            "kb-rpo",
            "gl-rpo-p2",
            "kb-rpo-p2"
        ]
    );
    assert_eq!(SuiteExt::select(MIXED_NAMES), Ok(SuiteExt::MIXED.to_vec()));
    assert_eq!(
        SuiteExt::select("gl-rpo-p2,kb-rpo-p2"),
        Ok(SuiteExt::MIXED.to_vec())
    );
    assert_eq!(
        SuiteExt::select("gl-p2,gl-rpo,kb-p2,kb-rpo"),
        Ok(SuiteExt::ALL.to_vec())
    );
    assert_eq!(
        SuiteExt::select("all"),
        Ok(SuiteExt::every().collect::<Vec<_>>())
    );
    assert_eq!(
        SuiteExt::select("kb-rpo,kb-rpo-p2"),
        Ok(vec![
            SuiteExt::KbRpoKb5,
            SuiteExt::KbRpoKb8,
            SuiteExt::KbRpoP2Kb5,
            SuiteExt::KbRpoP2Kb8
        ])
    );
    for bad in ["kb-rpo-p3", "", "kb-rpo,", "KB5", "kb-rpo-p2 KB5"] {
        let e = SuiteExt::select(bad).expect_err(bad);
        assert!(
            e.starts_with("--suites: unknown suite")
                && e.ends_with("(valid: gl-p2,gl-rpo,kb-p2,kb-rpo,gl-rpo-p2,kb-rpo-p2,all,kb6)"),
            "{bad:?}: {e}"
        );
    }
    // The model checks: one suite per field, the first of the selection.
    assert_eq!(
        SuiteExt::model_check(&SuiteExt::ALL),
        [SuiteExt::GlP2Gl3, SuiteExt::KbP2Kb5]
    );
    assert_eq!(
        SuiteExt::model_check(&SuiteExt::MIXED),
        [SuiteExt::GlRpoP2Gl3, SuiteExt::KbRpoP2Kb5]
    );
    assert_eq!(
        SuiteExt::model_check(&[SuiteExt::KbRpoP2Kb8]),
        [SuiteExt::KbRpoP2Kb8]
    );
}

/// Asserts that every spec of `specs` is of a mixed suite.
fn assert_mixed(specs: impl IntoIterator<Item = Spec>) {
    for s in specs {
        assert!(SuiteExt::MIXED.contains(&s.suite_ext), "{}", s.key());
    }
}

/// The specs of `specs` with each mixed suite replaced by its statement
/// suite (its RPO parent); every spec must be of a mixed suite.
fn as_parents(specs: impl IntoIterator<Item = Spec>) -> Vec<Spec> {
    specs
        .into_iter()
        .map(|s| {
            assert!(SuiteExt::MIXED.contains(&s.suite_ext), "{}", s.key());
            Spec {
                suite_ext: s.suite_ext.statement(),
                ..s
            }
        })
        .collect()
}

/// On the mixed suites, prover A's main matrix and baseline are the four
/// suites' rows of the parents, under the mixed suites; PoQ, the model
/// check, the grinding trade-off and the FRI shape sweep stay on them.
#[test]
fn prover_a_sections_on_the_mixed_suites() {
    let instances = Instances::build();
    let parents: Vec<SuiteExt> = SuiteExt::MIXED.iter().map(|s| s.statement()).collect();
    assert_eq!(
        as_parents(rows::main_specs(&SuiteExt::MIXED, QUERY_POW, MAX_GRINDING)),
        rows::main_specs(&parents, QUERY_POW, MAX_GRINDING)
    );
    let main = rows::main_rows(&instances, &SuiteExt::MIXED, QUERY_POW, MAX_GRINDING);
    assert_eq!(main.len(), 120);
    let baseline = rows::baseline_rows(&instances, &SuiteExt::MIXED);
    assert_eq!(baseline.len(), 20);
    assert_eq!(
        as_parents(baseline.iter().map(|r| r.spec)),
        rows::baseline_rows(&instances, &parents)
            .iter()
            .map(|r| r.spec)
            .collect::<Vec<_>>()
    );
    let poq = rows::poq_rows(&instances, &SuiteExt::MIXED);
    assert_eq!(poq.len(), 9);
    assert_mixed(poq.iter().map(|r| r.spec));
    let check = rows::model_check_rows(&instances, &SuiteExt::MIXED);
    assert_eq!(check.len(), 10);
    assert_eq!(
        check
            .iter()
            .map(|r| r.spec.suite_ext)
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([SuiteExt::GlRpoP2Gl3, SuiteExt::KbRpoP2Kb5])
    );
    let grinding = rows::grinding_rows(&instances, &main);
    assert!(!grinding.is_empty());
    assert_mixed(grinding.iter().map(|r| r.spec));
    // One cell: the shape sweep follows its main rows' suites.
    let one: Vec<_> = main
        .iter()
        .filter(|r| {
            r.spec.statement == Statement::Pol
                && r.spec.suite_ext == SuiteExt::KbRpoP2Kb5
                && r.spec.regime == Some(Regime::Conjectured)
        })
        .cloned()
        .collect();
    let cells = rows::fri_cells(&instances, &one);
    assert_eq!(cells.len(), 1);
    assert_eq!(cells[0].base.suite_ext, SuiteExt::KbRpoP2Kb5);
    assert!(
        cells[0]
            .ranked
            .iter()
            .all(|r| r.spec.suite_ext == SuiteExt::KbRpoP2Kb5)
    );
}

/// Prover B's sections on the mixed suites, for each candidate: the main
/// matrix and the baseline are the parents' specs under the mixed suites,
/// PoQ and the model check stay on them, and a shape sweep's cells take
/// the suites of its main rows.
#[test]
fn prover_b_sections_on_the_mixed_suites() {
    let instances = BInstances::build();
    let parents: Vec<SuiteExt> = SuiteExt::MIXED.iter().map(|s| s.statement()).collect();
    for prover in [Prover::BFri, Prover::BStir, Prover::BWhir] {
        assert_eq!(
            as_parents(rows_b::main_specs(
                prover,
                &SuiteExt::MIXED,
                QUERY_POW,
                MAX_GRINDING
            )),
            rows_b::main_specs(prover, &parents, QUERY_POW, MAX_GRINDING),
            "{prover:?}"
        );
        let baseline = rows_b::baseline_rows(&instances, prover, &SuiteExt::MIXED);
        assert_eq!(baseline.len(), 20, "{prover:?}");
        assert_mixed(baseline.iter().map(|r| r.spec));
        let poq = rows_b::poq_rows(&instances, prover, &SuiteExt::MIXED);
        assert_eq!(poq.len(), 9, "{prover:?}");
        assert_mixed(poq.iter().map(|r| r.spec));
    }
    assert_eq!(
        pq_bench::rows_stir::stir_main_specs(&SuiteExt::MIXED).len(),
        120
    );
    assert_eq!(
        pq_bench::rows_whir::whir_main_specs(&SuiteExt::MIXED).len(),
        120
    );
    for check in [
        pq_bench::rows_stir::model_check_rows(&instances, &SuiteExt::MIXED),
        pq_bench::rows_whir::model_check_rows(&instances, &SuiteExt::MIXED),
    ] {
        assert_eq!(check.len(), 8);
        assert_eq!(
            check
                .iter()
                .map(|r| r.spec.suite_ext)
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([SuiteExt::GlRpoP2Gl3, SuiteExt::KbRpoP2Kb5])
        );
    }
    // One FRI cell on two shapes: the cell is the main row's suite.
    let main: Vec<_> = rows_b::main_rows(&instances, Prover::BFri, &SuiteExt::MIXED, 16, 16)
        .into_iter()
        .filter(|r| {
            r.spec.statement == Statement::Pol
                && r.spec.suite_ext == SuiteExt::GlRpoP2Gl3
                && r.spec.regime == Some(Regime::Conjectured)
        })
        .collect();
    let cells = rows_b::shape_cells(
        &instances,
        &main,
        Section::FriShape,
        &rows_b::fri_shapes()[..2],
    );
    assert_eq!(cells.len(), 1);
    assert_eq!(cells[0].base.suite_ext, SuiteExt::GlRpoP2Gl3);
    let grinding = rows_b::grinding_rows(&instances, &main);
    assert!(!grinding.is_empty());
    assert_mixed(grinding.iter().map(|r| r.spec));
}

/// Without `--suites`, every prover's run builds exactly the rows of its
/// committed CSV: a dry run of the main, PoQ, baseline and grinding sections
/// (and the model checks of prover A, B-STIR and B-WHIR; B-FRI's run has
/// none) finds every row it builds done there, and
/// builds the committed counts. With `--suites kb-rpo-p2,gl-rpo-p2` and a
/// CSV of its own, the run builds those suites' rows only and writes
/// nothing.
#[test]
fn default_runs_build_the_committed_rows() {
    let out = scratch("dry");
    let runs: Vec<(Prover, &str, std::process::Child, std::process::Child)> = [
        (Prover::A, "main,poq,baseline,grinding,model-check"),
        (Prover::BFri, "main,poq,baseline,grinding"),
        (Prover::BStir, "main,poq,baseline,grinding,model-check"),
        (Prover::BWhir, "main,poq,baseline,grinding,model-check"),
    ]
    .into_iter()
    .map(|(prover, sections)| {
        let spawn = |extra: &[&str]| {
            let mut args = vec!["--prover", prover.name(), "--sections", sections];
            args.extend(extra);
            args.push("--dry-run");
            matrix(&args)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("run the matrix binary")
        };
        let stem = format!("mixed-{}", prover.name());
        let default = spawn(&[]);
        let mixed = spawn(&[
            "--suites",
            MIXED_NAMES,
            "--csv",
            &stem,
            "--out",
            out.to_str().expect("a UTF-8 path"),
        ]);
        (prover, sections, default, mixed)
    })
    .collect();
    for (prover, sections, default, mixed) in runs {
        let label = format!("{} --sections {sections}", prover.name());
        let d = default.wait_with_output().expect("the default dry run");
        assert!(d.status.success(), "{label}: {d:?}");
        let (stdout, stderr) = text(&d);
        assert_eq!(listed_keys(&stderr), Vec::<String>::new(), "{label}");
        let phases = phase_rows(&stdout);
        let tag = |s: &str| pq_bench::progress::phase_label(prover, s);
        for (s, n) in [("main", 240), ("poq", 9), ("baseline", 40)] {
            assert!(phases.contains(&(tag(s), n)), "{label}: {phases:?}");
        }
        let m = mixed.wait_with_output().expect("the mixed dry run");
        assert!(m.status.success(), "{label} --suites: {m:?}");
        let (stdout, stderr) = text(&m);
        let keys = listed_keys(&stderr);
        let phases = phase_rows(&stdout);
        let total: usize = phases.iter().map(|(_, n)| n).sum();
        assert_eq!(keys.len(), total, "{label} --suites: every row is new");
        for key in &keys {
            let spec = Spec::from_key(key).expect("a key");
            assert!(SuiteExt::MIXED.contains(&spec.suite_ext), "{key}");
            assert_eq!(spec.prover, prover, "{key}");
        }
        for (s, n) in [("main", 120), ("poq", 9), ("baseline", 20)] {
            assert!(phases.contains(&(tag(s), n)), "{label}: {phases:?}");
        }
    }
    assert_eq!(
        std::fs::read_dir(&out)
            .expect("the scratch directory")
            .count(),
        0,
        "a dry run writes nothing"
    );
    std::fs::remove_dir_all(&out).ok();
}

/// `--suites` errors exit with status 2 before sizing any row: an unknown
/// name (listing the valid ones); a mixed suite on the default CSV or on a
/// committed CSV named by `--csv`, which hold the four suites' rows (for a
/// run, the wallet pass and the markdown alike), and a `--keys` row of a
/// mixed suite there; a selection with `--repin`.
#[test]
fn suites_errors_exit_before_sizing() {
    for args in [
        &["--suites", "kb-rpo-p3", "--dry-run"][..],
        &["--prover", "b-whir", "--suites", "gl-p2,x", "--dry-run"],
    ] {
        let out = matrix(args).output().expect("run the matrix binary");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        let (stdout, stderr) = text(&out);
        assert!(
            stderr.contains("--suites: unknown suite")
                && stderr.contains("valid: gl-p2,gl-rpo,kb-p2,kb-rpo,gl-rpo-p2,kb-rpo-p2,all,kb6"),
            "{stderr}"
        );
        assert!(stdout.is_empty());
    }
    for args in [
        &["--suites", MIXED_NAMES, "--dry-run"][..],
        &["--prover", "b-stir", "--suites", "all", "--dry-run"],
        &[
            "--prover",
            "b-fri",
            "--suites",
            "kb-rpo-p2",
            "--wallet",
            "--dry-run",
        ],
        &["--suites", "gl-rpo-p2", "--markdown"],
        // A committed CSV named explicitly, the prover's own or another's.
        &[
            "--suites",
            MIXED_NAMES,
            "--csv",
            pq_bench::fast_report::CSV_STEM,
            "--dry-run",
        ],
        &[
            "--prover",
            "b-fri",
            "--suites",
            "kb-rpo-p2",
            "--csv",
            rows_b::CSV_STEM,
            "--dry-run",
        ],
        &[
            "--prover",
            "b-stir",
            "--suites",
            "gl-rpo-p2",
            "--csv",
            pq_bench::rows_stir::STIR_CSV_STEM,
            "--wallet",
            "--dry-run",
        ],
        &[
            "--prover",
            "b-whir",
            "--suites",
            "all",
            "--csv",
            pq_bench::rows_whir::WHIR_CSV_STEM,
            "--markdown",
        ],
        &[
            "--suites",
            "kb-rpo-p2",
            "--csv",
            rows_b::CSV_STEM,
            "--dry-run",
        ],
    ] {
        let out = matrix(args).output().expect("run the matrix binary");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        let (stdout, stderr) = text(&out);
        assert!(
            stderr.contains("needs --csv <stem> of its own")
                && stderr.contains("holds the rows of"),
            "{args:?}: {stderr}"
        );
        assert!(stdout.is_empty());
    }
    // A `--keys` row of a mixed suite on a committed CSV, the prover's own
    // or another's: the keys name their suites.
    let a_key = rows::main_specs(&SuiteExt::MIXED, QUERY_POW, MAX_GRINDING)[0].key();
    let b_key =
        rows_b::main_specs(Prover::BStir, &SuiteExt::MIXED, QUERY_POW, MAX_GRINDING)[0].key();
    for args in [
        vec![
            "--keys",
            a_key.as_str(),
            "--csv",
            pq_bench::fast_report::CSV_STEM,
            "--dry-run",
        ],
        vec![
            "--keys",
            a_key.as_str(),
            "--csv",
            pq_bench::rows_whir::WHIR_CSV_STEM,
            "--dry-run",
        ],
        vec![
            "--prover",
            "b-stir",
            "--keys",
            b_key.as_str(),
            "--csv",
            pq_bench::rows_stir::STIR_CSV_STEM,
            "--dry-run",
        ],
    ] {
        let out = matrix(&args).output().expect("run the matrix binary");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        let (stdout, stderr) = text(&out);
        assert!(
            stderr.contains("--keys: ")
                && stderr.contains("needs --csv <stem> of its own")
                && stderr.contains("holds the rows of"),
            "{args:?}: {stderr}"
        );
        assert!(stdout.is_empty());
    }
    // `--repin` refuses a selection, before sizing anything.
    let out = matrix(&[
        "--repin",
        "docs/benchmarks/2026-12-10-prover-a-fast.csv",
        "--suites",
        "kb-rpo",
        "--dry-run",
    ])
    .output()
    .expect("run the matrix binary");
    assert_eq!(out.status.code(), Some(2));
    let (stdout, stderr) = text(&out);
    assert!(
        stderr.contains("--repin re-pins the whole CSV: --suites is refused"),
        "{stderr}"
    );
    assert!(stdout.is_empty());
}

/// `profile_b --suites` needs a CSV of its own: without `--csv`, or with a
/// default CSV's name, it exits with status 2 before profiling anything.
#[test]
#[cfg(feature = "profile-b")]
fn profile_suites_need_their_own_csv() {
    for csv in [
        None,
        Some("docs/benchmarks/2026-12-13-prover-b-stir-profile.csv"),
        Some("elsewhere/2026-12-11-prover-b-profile.csv"),
        Some("target/pq-bench/prover-b-whir-profile.csv"),
    ] {
        let mut args = vec!["--iopp", "stir", "--suites", "kb-rpo-p2", "--dry-run"];
        if let Some(c) = csv {
            args.extend(["--csv", c]);
        }
        let out = Command::new(env!("CARGO_BIN_EXE_profile_b"))
            .args(&args)
            .output()
            .expect("run the profile binary");
        assert_eq!(out.status.code(), Some(2), "{csv:?}");
        let (stdout, stderr) = text(&out);
        assert!(stderr.contains("--suites needs --csv"), "{stderr}");
        assert!(stdout.is_empty());
    }
}

/// The wallet pass of `--suites` measures the selected suites' rows of its
/// CSV, every measured row without it: a dry run over a CSV of baseline
/// rows of every suite announces 10 rows of kb-rpo-p2 (five statements, two
/// extensions), 20 of the mixed suites, 60 of every suite.
#[test]
fn wallet_pass_takes_the_selected_suites() {
    let dir = scratch("wallet");
    let instances = Instances::build();
    let all: Vec<SuiteExt> = SuiteExt::every().collect();
    let records: Vec<Record> = rows::baseline_rows(&instances, &all)
        .iter()
        .map(|row| {
            let mut r = table::record(row, None, None);
            r.set("bytes_mean", "1000");
            r.set("prove_ms_1t", "100");
            r
        })
        .collect();
    assert_eq!(records.len(), 60);
    table::write(&dir.join("wallet.csv"), &records).expect("write the CSV");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    for (suites, n) in [
        (Some("kb-rpo-p2"), 10),
        (Some(MIXED_NAMES), 20),
        (Some("kb-rpo"), 10),
        (None, 60),
    ] {
        let mut args = vec!["--wallet", "--csv", "wallet", "--out", dir_str, "--dry-run"];
        if let Some(s) = suites {
            args.extend(["--suites", s]);
        }
        let out = matrix(&args).output().expect("run the matrix binary");
        assert!(out.status.success(), "{suites:?}: {out:?}");
        let (_, stderr) = text(&out);
        assert!(
            stderr.contains(&format!("wallet pass: {n} rows to measure")),
            "{suites:?}: {stderr}"
        );
    }
    let again = table::read(&dir.join("wallet.csv")).expect("read the CSV");
    assert_eq!(again.len(), 60, "a dry run writes nothing");
    std::fs::remove_dir_all(&dir).ok();
}

/// The rows of `records` whose suite and extension `to` maps, renamed to
/// what it gives (suite, extension and key; every other column kept).
fn renamed(records: &[Record], to: impl Fn(SuiteExt) -> Option<SuiteExt>) -> Vec<Record> {
    records
        .iter()
        .filter_map(|r| {
            let suite_ext = to(SuiteExt::from_names(&r.get("suite"), &r.get("ext"))?)?;
            let mut r = r.clone();
            r.set("suite", suite_ext.suite());
            r.set("ext", suite_ext.ext_name());
            let spec = Spec::from_key(&r.get("key")).expect("a row key");
            r.set("key", Spec { suite_ext, ..spec }.key());
            Some(r)
        })
        .collect()
}

/// The rows of the RPO suites of `records` renamed to their mixed suites: a
/// CSV of the mixed suites whose rows are their RPO parents' at the same
/// parameters.
fn renamed_mixed(records: &[Record]) -> Vec<Record> {
    renamed(records, |se| {
        SuiteExt::MIXED.into_iter().find(|m| m.statement() == se)
    })
}

/// The KB⁸ rows of `records` renamed to KB⁶: a CSV of KB⁶ whose rows are
/// their KB⁸ siblings' at the same parameters.
fn renamed_kb6(records: &[Record]) -> Vec<Record> {
    renamed(records, |se| {
        SuiteExt::SEXTIC
            .into_iter()
            .find(|s| s.siblings().is_some_and(|[_, kb8]| kb8 == se))
    })
}

/// The data rows of a Markdown table: its cells, trimmed.
fn md_rows(table: &str) -> Vec<Vec<String>> {
    table
        .lines()
        .skip(2)
        .map(|l| {
            l.trim()
                .trim_matches('|')
                .split('|')
                .map(|c| c.trim().to_string())
                .collect()
        })
        .collect()
}

/// The four suites' names as a table prints them before an extension.
const PARENT_CELLS: [&str; 4] = ["gl-p2 ", "gl-rpo ", "kb-p2 ", "kb-rpo "];

fn committed(stem: &str) -> Vec<Record> {
    table::read(&root().join(format!("docs/benchmarks/{stem}.csv"))).expect("a committed CSV")
}

/// The reports' per-cell tables read the suites their CSV holds: each
/// committed CSV holds the four suites' eight, in the order the tables had,
/// so the committed documents' tables are unchanged; a CSV of the mixed
/// suites gives their rows only.
#[test]
fn reports_read_the_suites_of_their_csv() {
    use pq_bench::report_b::suites_of;
    let eight: Vec<(&str, &str)> = SuiteExt::ALL
        .iter()
        .map(|s| (s.suite(), s.ext_name()))
        .collect();
    for stem in [
        pq_bench::fast_report::CSV_STEM,
        rows_b::CSV_STEM,
        pq_bench::rows_stir::STIR_CSV_STEM,
        pq_bench::rows_whir::WHIR_CSV_STEM,
    ] {
        assert_eq!(suites_of(&committed(stem)), eight, "{stem}");
    }
    // A mixed CSV: B-FRI's records renamed to the mixed suites.
    let mixed = renamed_mixed(&committed(rows_b::CSV_STEM));
    let four: Vec<(&str, &str)> = SuiteExt::MIXED
        .iter()
        .map(|s| (s.suite(), s.ext_name()))
        .collect();
    assert_eq!(suites_of(&mixed), four);
    let table = pq_bench::report_b::per_cell(&mixed, &committed(pq_bench::fast_report::CSV_STEM));
    for (suite, _) in &four {
        assert!(table.contains(suite), "{suite}");
    }
    for parent in ["| gl-p2 ", "| kb-p2 ", "| gl-rpo ", "| kb-rpo "] {
        assert!(!table.contains(parent), "{parent}");
    }
    // 2 statements × 4 suites and extensions × 3 regimes, header and rule.
    assert_eq!(table.lines().count(), 2 + 2 * 4 * 3);
}

/// `--markdown` on a mixed CSV compares it only with rows of its own suites:
/// the comparators restricted to them hold no row of the four suites, so
/// no headline or per-cell table pairs a mixed row with a parent's (which
/// the committed comparators, unrestricted, do).
#[test]
fn mixed_comparators_hold_the_csv_suites_only() {
    use pq_bench::report_mixed::{is_mixed, of_suites};
    let a = committed(pq_bench::fast_report::CSV_STEM);
    let fri = committed(rows_b::CSV_STEM);
    let stir = committed(pq_bench::rows_stir::STIR_CSV_STEM);
    let whir = committed(pq_bench::rows_whir::WHIR_CSV_STEM);
    for four in [&a, &fri, &stir, &whir] {
        assert!(!is_mixed(four));
    }
    let (ma, mfri, mstir, mwhir) = (
        renamed_mixed(&a),
        renamed_mixed(&fri),
        renamed_mixed(&stir),
        renamed_mixed(&whir),
    );
    assert!(is_mixed(&mfri) && is_mixed(&mwhir));
    // The committed comparators hold none of the mixed suites' rows; the
    // mixed ones keep every row.
    assert!(of_suites(&a, &mfri).is_empty());
    assert_eq!(of_suites(&ma, &mfri).len(), ma.len());
    // Only KB⁵ rows: a comparator keeps KB⁵ rows only.
    let kb5: Vec<Record> = mfri
        .iter()
        .filter(|r| r.get("ext") == "KB5")
        .cloned()
        .collect();
    let kept = of_suites(&ma, &kb5);
    assert!(!kept.is_empty());
    assert!(
        kept.iter()
            .all(|r| r.get("suite") == "kb-rpo-p2" && r.get("ext") == "KB5")
    );
    let restricted = |c: &[Record]| of_suites(c, &mwhir);
    let tables = [
        pq_bench::report_b::headline(&mfri, &of_suites(&ma, &mfri)),
        pq_bench::report_b::per_cell(&mfri, &of_suites(&ma, &mfri)),
        pq_bench::report_whir::headline(
            &mwhir,
            &restricted(&mstir),
            &restricted(&mfri),
            &restricted(&ma),
        ),
        pq_bench::report_whir::per_cell(
            &mwhir,
            &restricted(&mstir),
            &restricted(&mfri),
            &restricted(&ma),
        ),
    ];
    for table in &tables {
        assert!(table.contains("rpo-p2 "), "{table}");
        for parent in PARENT_CELLS {
            assert!(!table.contains(parent), "{parent}: {table}");
        }
    }
    // The comparator columns are filled, not all "—".
    let rows = md_rows(&tables[1]);
    assert!(rows.iter().any(|r| r[6] != "—"), "{}", tables[1]);
    // Unrestricted, the committed comparator pairs mixed rows with the
    // four suites' rows.
    let unrestricted = pq_bench::report_b::headline(&mfri, &a);
    assert!(PARENT_CELLS.iter().any(|p| unrestricted.contains(p)));
}

/// The parents section: per row of a mixed CSV, the same prover's rows of
/// its two parents at the same parameters, and per statement, mixed suite and
/// extension, regime and parent the smallest proof of each within the budget.
/// On a mixed CSV that is its RPO parent's rows renamed, the mixed and RPO
/// cells agree everywhere, and the Poseidon2 parent's are the committed rows
/// of the same key with the suite replaced.
#[test]
fn parents_section_reads_the_parents_rows() {
    use pq_bench::report::group;
    use pq_bench::report_mixed::{parents, same_parameters, within_budget};
    let a = committed(pq_bench::fast_report::CSV_STEM);
    let mixed = renamed_mixed(&a);
    let measured: Vec<&Record> = mixed
        .iter()
        .filter(|r| !r.get("bytes_mean").is_empty())
        .collect();
    assert!(!measured.is_empty());
    // Same parameters: one row per measured mixed row, in CSV order.
    let same = same_parameters(&mixed, &a);
    let rows = md_rows(&same);
    assert_eq!(rows.len(), measured.len());
    let mut p2_differs = false;
    for (row, r) in rows.iter().zip(&measured) {
        assert_eq!(row[0], r.get("section"));
        assert_eq!(row[4], r.get("params"));
        let bytes: Vec<&str> = row[5].split(" / ").collect();
        assert_eq!(bytes.len(), 3, "{row:?}");
        assert_eq!(bytes[0], bytes[1], "{row:?}");
        assert_eq!(bytes[0], group(r.num("bytes_mean").expect("bytes")));
        // The Poseidon2 parent: the committed row of the key whose suite
        // field is the parent's.
        let p2 = if r.get("suite") == "kb-rpo-p2" {
            "kb-p2"
        } else {
            "gl-p2"
        };
        let key: Vec<String> = r
            .get("key")
            .split('|')
            .map(|f| {
                if f == r.get("suite") {
                    p2.to_string()
                } else {
                    f.to_string()
                }
            })
            .collect();
        let key = key.join("|");
        let expected = match a.iter().find(|c| c.get("key") == key) {
            Some(c) if !c.get("bytes_mean").is_empty() => {
                group(c.num("bytes_mean").expect("bytes"))
            }
            Some(c) => c.get("status"),
            None => "—".to_string(),
        };
        assert_eq!(bytes[2], expected, "{row:?}");
        p2_differs |= bytes[2] != bytes[0];
        for speed in [&row[9], &row[10]] {
            assert!(speed == "1.00" || speed == "—", "{row:?}");
        }
    }
    assert!(p2_differs, "the Poseidon2 parent's rows are read");
    // Within the budget: 2 statements × 4 mixed suites and extensions × 3
    // regimes × 2 parents.
    let within = within_budget(&mixed, &a);
    let rows = md_rows(&within);
    assert_eq!(rows.len(), 48);
    let mut ratios = [0, 0];
    for row in &rows {
        let (suite, ext) = row[1].split_once(' ').expect("a suite and extension");
        let (parent, parent_ext) = row[3].split_once(' ').expect("a suite and extension");
        assert_eq!(ext, parent_ext, "{row:?}");
        let rpo = suite.strip_suffix("-p2").expect("a mixed suite");
        if parent == rpo {
            assert!(row[10] == "1.00" || row[10] == "—", "{row:?}");
            assert_eq!(row[12], format!("{suite}: none; {rpo}: none"));
        } else {
            assert_eq!(parent, rpo.replace("rpo", "p2"), "{row:?}");
        }
        ratios[usize::from(parent == rpo)] += usize::from(row[10] != "—");
    }
    assert!(ratios.iter().all(|n| *n > 0), "{within}");
    // A CSV of one extension: its parents' rows of that extension only.
    let kb8: Vec<Record> = mixed
        .iter()
        .filter(|r| r.get("ext") == "KB8")
        .cloned()
        .collect();
    let rows = md_rows(&within_budget(&kb8, &a));
    assert_eq!(rows.len(), 12);
    for row in &rows {
        assert_eq!(row[1], "kb-rpo-p2 KB⁸");
        assert!(["kb-rpo KB⁸", "kb-p2 KB⁸"].contains(&row[3].as_str()));
    }
    let csv = Csv {
        file: "four.csv".into(),
        records: a,
    };
    let section = parents(&mixed, &csv);
    assert!(section.starts_with("## Against the parent suites\n"));
    assert!(section.contains(&within) && section.contains(&same));
    assert!(section.contains("`four.csv`"));
}

/// A parent is compared over the sections both suites hold rows of, for the
/// same statement, regime and extension: the committed CSVs hold extended
/// sweeps and grinding rows of the RPO suites only, so a Poseidon2 parent is
/// never compared with a mixed suite's, which stands next to the ratio as not
/// paired where it is smaller; and the same the other way round.
#[test]
fn parents_are_compared_over_the_sections_both_hold() {
    use pq_bench::report::{ext_label, group};
    use pq_bench::report_mixed::within_budget;
    let extended = |section: &str| section.ends_with("-extended");
    let check = |mixed: &[Record], four: &[Record]| -> usize {
        // The sections of a cell and its smallest proof within the budget
        // over those `keep` accepts.
        let cell = |csv: &[Record], of: [&str; 4]| -> Vec<Record> {
            csv.iter()
                .filter(|r| {
                    ["statement", "regime", "suite"].map(|c| r.get(c)) == [of[0], of[1], of[2]]
                        && ext_label(&r.get("ext")) == of[3]
                })
                .cloned()
                .collect()
        };
        let sections = |rows: &[Record]| -> BTreeSet<String> {
            rows.iter().map(|r| r.get("section")).collect()
        };
        let best = |rows: &[Record], of: &BTreeSet<String>| -> Option<f64> {
            rows.iter()
                .filter(|r| r.get("within_budget") == "true" && r.get("status") == "feasible")
                .filter(|r| of.contains(&r.get("section")))
                .filter_map(|r| r.num("bytes_mean"))
                .min_by(f64::total_cmp)
        };
        let mut not_paired = 0;
        for row in md_rows(&within_budget(mixed, four)) {
            let (suite, ext) = row[1].split_once(' ').expect("a suite");
            let parent = row[3].split_once(' ').expect("a suite").0;
            let sides = [(mixed, suite), (four, parent)]
                .map(|(csv, suite)| cell(csv, [&row[0], &row[2], suite, ext]));
            let held = sides.each_ref().map(|rows| sections(rows));
            let both: BTreeSet<String> = held[0].intersection(&held[1]).cloned().collect();
            let compared = sides.each_ref().map(|rows| best(rows, &both));
            for (at, side) in [(4, 0), (7, 1)] {
                let section = row[at].split(',').next().expect("a section");
                assert!(section == "none" || both.contains(section), "{row:?}");
                let only: BTreeSet<String> = held[side].difference(&both).cloned().collect();
                let left_out =
                    best(&sides[side], &only).filter(|x| compared[side].is_none_or(|b| *x < b));
                let shown = compared[side].map_or("—".into(), |b| format!("**{}**", group(b)));
                match left_out {
                    Some(x) => {
                        let note = format!("{shown} (not paired: {}, ", group(x));
                        assert!(row[at + 1].starts_with(&note), "{note}: {row:?}");
                        not_paired += 1;
                    }
                    None => assert_eq!(row[at + 1], shown, "{row:?}"),
                }
            }
            let ratio = match compared {
                [Some(m), Some(p)] => format!("{:.2}", m / p),
                _ => "—".into(),
            };
            assert_eq!(row[10], ratio, "{row:?}");
        }
        not_paired
    };
    for prover in [Prover::A, Prover::BFri, Prover::BStir, Prover::BWhir] {
        let four = committed(prover.csv_stem());
        let mixed = renamed_mixed(&four);
        for p2 in ["gl-p2", "kb-p2"] {
            assert!(
                !four
                    .iter()
                    .any(|r| r.get("suite") == p2 && extended(&r.get("section")))
            );
        }
        assert!(check(&mixed, &four) > 0, "{prover:?}");
        // A mixed CSV without extended rows: the RPO parent's are left out.
        let short: Vec<Record> = mixed
            .iter()
            .filter(|r| !extended(&r.get("section")))
            .cloned()
            .collect();
        assert!(check(&short, &four) > 0, "{prover:?}");
    }
}

/// The header of B-STIR's and B-WHIR's tables names the CSVs the comparators
/// were read from: those of the mixed suites on a mixed CSV, the committed
/// ones else; a re-measurement is said to be one of the same CSVs.
#[test]
fn mixed_headers_name_the_csvs_read() {
    use pq_bench::{report_stir, report_whir};
    let mixed = |prover: Prover, file: &str| Csv {
        file: file.into(),
        records: renamed_mixed(&committed(prover.csv_stem())),
    };
    let (a, fri, stir) = (
        mixed(Prover::A, "mix-a.csv"),
        mixed(Prover::BFri, "mix-fri.csv"),
        mixed(Prover::BStir, "mix-stir.csv"),
    );
    let whir = renamed_mixed(&committed(Prover::BWhir.csv_stem()));
    let again = |csv: &Csv| -> Vec<Record> {
        let measured = csv
            .records
            .iter()
            .find(|r| !r.get("prove_ms_pool").is_empty());
        vec![measured.expect("a measured row").clone()]
    };
    let source = |doc: &str| -> String {
        let line = doc.lines().find(|l| l.starts_with("- **Sources.**"));
        line.expect("the sources").to_string()
    };
    let of_stir = source(&report_stir::markdown_with(
        &stir.records,
        Some(&a),
        &fri,
        Some(&again(&fri)),
        None,
    ));
    let of_whir = source(&report_whir::markdown_with(
        &whir,
        Some(&a),
        &fri,
        &stir,
        None,
        Some(&again(&stir)),
        None,
    ));
    assert!(
        of_stir.starts_with(
            "- **Sources.** Prover A's figures are those of its CSV of the same suites (`mix-a.csv`) and B-FRI's of its own (`mix-fri.csv`), each from its own run, not from this run. For 1 of B-FRI's rows, re-measured in this run ("
        ),
        "{of_stir}"
    );
    assert!(
        of_whir.contains(
            "(`mix-a.csv`), B-FRI's of its own (`mix-fri.csv`) and B-STIR's of its own (`mix-stir.csv`), each"
        ),
        "{of_whir}"
    );
    for line in [&of_stir, &of_whir] {
        assert!(!line.contains("committed"), "{line}");
        for prover in Prover::ALL {
            assert!(!line.contains(prover.csv_stem()), "{line}");
        }
    }
    let four = |prover: Prover| Csv {
        file: format!("{}.csv", prover.csv_stem()),
        records: Vec::new(),
    };
    let doc =
        report_stir::markdown_with(&[], Some(&four(Prover::A)), &four(Prover::BFri), None, None);
    assert_eq!(
        source(&doc),
        "- **Sources.** Prover A's figures are those of its committed CSV (`2026-12-10-prover-a-fast.csv`) and B-FRI's of its own (`2026-12-11-prover-b-fri.csv`), each from its own run on the same machine and setting, not from this run."
    );
}

/// B-STIR's and B-WHIR's `--markdown` on mixed CSVs: the header names the
/// `--peers` CSVs; a re-measurement applies to its rows of the mixed suites
/// only, and one without any exits with status 2 before anything is printed.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: sizes the first-fold tables")]
fn mixed_rechecks_keep_to_the_csv_suites() {
    let dir = scratch("rechecks");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let write = |stem: &str, records: &[Record]| -> String {
        let path = dir.join(format!("{stem}.csv"));
        table::write(&path, records).expect("write the CSV");
        path.to_str().expect("a UTF-8 path").to_string()
    };
    let four = committed(Prover::BFri.csv_stem());
    let mixed = renamed_mixed(&four);
    write("mix-a", &renamed_mixed(&committed(Prover::A.csv_stem())));
    write("mix-fri", &mixed);
    for prover in [Prover::BStir, Prover::BWhir] {
        write(prover.name(), &renamed_mixed(&committed(prover.csv_stem())));
    }
    let timed = |records: &[Record]| -> Record {
        let r = records.iter().find(|r| !r.get("prove_ms_pool").is_empty());
        r.expect("a measured row").clone()
    };
    let parent_only = write("parent-only", &[timed(&four)]);
    let both = write("both", &[timed(&four), timed(&mixed)]);
    for (prover, peers) in [
        ("b-stir", "a=mix-a,b-fri=mix-fri"),
        ("b-whir", "a=mix-a,b-fri=mix-fri,b-stir=b-stir"),
    ] {
        let run = |recheck: &str| {
            let args = [
                "--prover",
                prover,
                "--markdown",
                "--csv",
                prover,
                "--out",
                dir_str,
                "--suites",
                "kb-rpo-p2",
                "--peers",
                peers,
                "--fri-recheck",
                recheck,
            ];
            matrix(&args).output().expect("run the matrix binary")
        };
        let out = run(&parent_only);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let (stdout, stderr) = text(&out);
        assert!(
            stderr.contains("re-measures no row of b-fri's `mix-fri.csv`"),
            "{stderr}"
        );
        assert!(stdout.is_empty());
        let out = run(&both);
        assert!(out.status.success(), "{out:?}");
        let (stdout, _) = text(&out);
        assert!(stdout.contains("For 1 of B-FRI's rows, re-measured in this run ("));
        let line = stdout.lines().find(|l| l.starts_with("- **Sources.**"));
        let line = line.expect("the sources");
        assert!(
            line.contains("`mix-a.csv`") && line.contains("`mix-fri.csv`"),
            "{line}"
        );
        assert!(!line.contains("committed"), "{line}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// The binary's `--markdown` on mixed CSVs: B-FRI's needs prover A's CSV of
/// the same suites (`--peers a=<stem>`) and prints no row of the four
/// suites before its parents section; prover A's needs none; a missing,
/// unknown or absent peer, and `--peers` on a CSV of the four suites, exit
/// with status 2 before anything is printed.
#[test]
fn mixed_markdown_reads_its_peers() {
    let dir = scratch("markdown");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    table::write(
        &dir.join("mixed-a.csv"),
        &renamed_mixed(&committed(pq_bench::fast_report::CSV_STEM)),
    )
    .expect("write the CSV");
    table::write(
        &dir.join("mixed-fri.csv"),
        &renamed_mixed(&committed(rows_b::CSV_STEM)),
    )
    .expect("write the CSV");
    let fri = [
        "--prover",
        "b-fri",
        "--markdown",
        "--csv",
        "mixed-fri",
        "--out",
        dir_str,
    ];
    let run = |extra: &[&str]| {
        let mut args = fri.to_vec();
        args.extend(extra);
        matrix(&args).output().expect("run the matrix binary")
    };
    let out = run(&["--peers", "a=mixed-a"]);
    assert!(out.status.success(), "{out:?}");
    let (stdout, _) = text(&out);
    let (tables, parents) = stdout
        .split_once("## Against the parent suites")
        .expect("the parents section");
    assert!(tables.starts_with("Every comparator restricted to this CSV's suites"));
    assert!(tables.contains("## Headline: prover B against prover A"));
    for parent in PARENT_CELLS {
        assert!(!tables.contains(parent), "{parent}");
    }
    assert!(parents.contains("### Same parameters"));
    for (extra, error) in [
        (&[][..], "--peers needs a=<stem>"),
        (&["--peers", "a=absent"][..], "`absent.csv` does not exist"),
        (
            &["--peers", "a=mixed-a,b-stir=mixed-a"][..],
            "b-stir is not a comparator",
        ),
        (&["--peers", "a"][..], "is not <prover>=<stem>"),
        (&["--peers", "c=mixed-a"][..], "unknown prover"),
    ] {
        let out = run(extra);
        assert_eq!(out.status.code(), Some(2), "{extra:?}");
        let (stdout, stderr) = text(&out);
        assert!(stderr.contains(error), "{extra:?}: {stderr}");
        assert!(stdout.is_empty(), "{extra:?}");
    }
    // Prover A's: the wallet table and the parents section.
    let out = matrix(&["--markdown", "--csv", "mixed-a", "--out", dir_str])
        .output()
        .expect("run the matrix binary");
    assert!(out.status.success(), "{out:?}");
    let (stdout, _) = text(&out);
    assert!(stdout.starts_with("## Wallet budget"));
    assert!(stdout.contains("## Against the parent suites"));
    // The re-pin's tables are of the four suites: `--before` is refused.
    let out = matrix(&[
        "--markdown",
        "--csv",
        "mixed-a",
        "--out",
        dir_str,
        "--before",
        "any",
    ])
    .output()
    .expect("run the matrix binary");
    assert_eq!(out.status.code(), Some(2));
    let (stdout, stderr) = text(&out);
    assert!(
        stderr.contains("--before: mixed-a holds rows of a mixed suite"),
        "{stderr}"
    );
    assert!(stdout.is_empty());
    // `--peers` on a CSV of the four suites (B-FRI's committed CSV).
    let out = matrix(&["--prover", "b-fri", "--markdown", "--peers", "a=mixed-a"])
        .output()
        .expect("run the matrix binary");
    assert_eq!(out.status.code(), Some(2));
    let (stdout, stderr) = text(&out);
    assert!(stderr.contains("holds no mixed suite's row"), "{stderr}");
    assert!(stdout.is_empty());
    std::fs::remove_dir_all(&dir).ok();
}

/// `kb6` selects the three KoalaBear suites over KB⁶, alone or joined with
/// suite names, after the other suites; no other selection holds it: `all`
/// keeps its 12, a suite name its two extensions.
#[test]
fn kb6_is_selected_by_name_only() {
    use SuiteExt::{
        KbP2Kb5, KbP2Kb6, KbP2Kb8, KbRpoKb5, KbRpoKb6, KbRpoKb8, KbRpoP2Kb5, KbRpoP2Kb6, KbRpoP2Kb8,
    };
    let sextic = [KbP2Kb6, KbRpoKb6, KbRpoP2Kb6];
    assert_eq!(SuiteExt::SEXTIC, sextic);
    assert_eq!(SuiteExt::select("kb6"), Ok(sextic.to_vec()));
    let joined = Ok(vec![KbP2Kb5, KbP2Kb8, KbP2Kb6, KbRpoKb6, KbRpoP2Kb6]);
    assert_eq!(SuiteExt::select("kb-p2,kb6"), joined);
    assert_eq!(SuiteExt::select("kb6, kb-p2"), joined);
    let all = SuiteExt::select("all").expect("a selection");
    assert_eq!(all.len(), 12);
    assert_eq!(
        SuiteExt::select("all,kb6"),
        Ok([&all[..], &sextic].concat())
    );
    for name in SuiteExt::suite_names().into_iter().chain(["all"]) {
        let selected = SuiteExt::select(name).expect(name);
        assert!(!selected.iter().any(|s| sextic.contains(s)), "{name}");
    }
    let siblings = [
        [KbP2Kb5, KbP2Kb8],
        [KbRpoKb5, KbRpoKb8],
        [KbRpoP2Kb5, KbRpoP2Kb8],
    ];
    for (s, siblings) in sextic.into_iter().zip(siblings) {
        assert!(!SuiteExt::every().any(|other| other == s));
        assert_eq!(s.ext(), pq_security::Extension::KB6);
        assert_eq!(s.ext_name(), "KB6");
        assert_eq!(SuiteExt::from_names(s.suite(), "KB6"), Some(s));
        assert_eq!(s.siblings(), Some(siblings));
        assert!(siblings.iter().all(|x| x.suite() == s.suite()));
        assert_eq!(s.parents(), None);
        assert_eq!(s.statement().ext(), s.ext());
        assert_eq!(s.statement().suite(), siblings[0].statement().suite());
    }
    assert_eq!(SuiteExt::from_names("gl-p2", "KB6"), None);
    assert_eq!(SuiteExt::model_check(&sextic), [KbP2Kb6]);
    // Every extension has a name and a label of its own.
    let names: BTreeSet<&str> = SuiteExt::every()
        .chain(sextic)
        .map(|s| s.ext_name())
        .collect();
    assert_eq!(names, BTreeSet::from(["GL3", "GL5", "KB5", "KB6", "KB8"]));
    for s in SuiteExt::every().chain(sextic) {
        let ext = s.ext();
        let field = match ext.field {
            pq_security::BaseField::Goldilocks => "GL",
            pq_security::BaseField::KoalaBear => "KB",
        };
        assert_eq!(s.ext_name(), format!("{field}{}", ext.degree));
    }
    let labels: BTreeSet<&str> = names.into_iter().map(pq_bench::report::ext_label).collect();
    assert_eq!(labels, BTreeSet::from(["GL³", "GL⁵", "KB⁵", "KB⁶", "KB⁸"]));
    for s in SuiteExt::every() {
        assert_eq!(s.siblings(), None);
        for prover in Prover::ALL {
            assert_eq!(prover.check_takes(s), Ok(()));
        }
    }
    for s in sextic {
        for prover in [Prover::BFri, Prover::BStir, Prover::BWhir] {
            assert_eq!(prover.check_takes(s), Ok(()));
        }
    }
}

/// Provers A and A2 refuse KB⁶ in the library too: neither sizes a row of
/// it, and prover A's measurement proves none.
#[test]
fn provers_a_and_a2_do_not_take_kb6() {
    for s in SuiteExt::SEXTIC {
        assert_eq!(
            Prover::A.check_takes(s),
            Err("prover A does not take KB⁶".into())
        );
        assert_eq!(
            Prover::A2.check_takes(s),
            Err("prover A2 does not take KB⁶".into())
        );
    }
    let suite = SuiteExt::KbRpoKb6;
    let spec = rows::main_specs(&[suite], QUERY_POW, MAX_GRINDING)[0];
    let row = rows::evaluate(&spec, &rows::instance_of(suite, spec.statement));
    assert_eq!(
        row.status,
        pq_bench::Status::Infeasible("prover A does not take KB⁶".into())
    );
    let e = pq_bench::measure::measure_params(
        &spec,
        pq_prover::ZkParams::baseline(6),
        1,
        pq_prover::BulkRng::ChaCha12,
    )
    .expect_err("a refusal");
    assert_eq!(e, "prover A does not take KB⁶");
    let spec = pq_bench::rows_a2::main_specs(&[suite], QUERY_POW, MAX_GRINDING)[0];
    let shape = pq_bench::rows_a2::shape_of(suite, spec.statement);
    let row = pq_bench::rows_a2::evaluate(&spec, &shape);
    assert!(
        matches!(&row.status, pq_bench::Status::Infeasible(_)) && row.params.is_none(),
        "{:?}",
        row.status
    );
}

/// KB⁶'s main matrix for each candidate: 90 rows (two statements, three
/// suites, three regimes, five blowups), every key read back to its row; and
/// a shape sweep has a cell for a KB⁶ row.
#[test]
fn prover_b_rows_on_kb6() {
    let instances = BInstances::build();
    for prover in [Prover::BFri, Prover::BStir, Prover::BWhir] {
        let main = rows_b::main_specs(prover, &SuiteExt::SEXTIC, QUERY_POW, MAX_GRINDING);
        assert_eq!(main.len(), 90);
        for s in &main {
            assert!(s.key().contains("|KB6|"), "{}", s.key());
            assert_eq!(Spec::from_key(&s.key()), Some(*s));
        }
        // One cell of the main matrix, on two shapes.
        let one: Vec<Spec> = main
            .into_iter()
            .filter(|s| {
                s.statement == Statement::Pol
                    && s.suite_ext == SuiteExt::KbRpoKb6
                    && s.regime == Some(Regime::Conjectured)
            })
            .collect();
        let one = rows_b::evaluate_all(&instances, &one);
        let (section, shapes) = match prover {
            Prover::BStir => (Section::StirShape, pq_bench::rows_stir::stir_shapes()),
            Prover::BWhir => (Section::WhirShape, pq_bench::rows_whir::whir_shapes()),
            _ => (Section::FriShape, rows_b::fri_shapes()),
        };
        let cells = rows_b::shape_cells(&instances, &one, section, &shapes[..2]);
        assert_eq!(cells.len(), 1, "{prover:?}");
        assert_eq!(cells[0].base.suite_ext, SuiteExt::KbRpoKb6);
    }
}

/// `--suites kb6` with a CSV of its own builds KB⁶'s rows alone, for each
/// candidate, every one new; a dry run writes nothing.
#[test]
fn kb6_dry_runs_build_its_rows() {
    let out = scratch("kb6-dry");
    for (prover, sections, total) in [
        (Prover::BFri, "main,poq,baseline", 114),
        (Prover::BStir, "main,poq,baseline,model-check", 118),
        (Prover::BWhir, "main,poq,baseline,model-check", 118),
    ] {
        let o = matrix(&["--prover", prover.name(), "--sections", sections])
            .args(["--suites", "kb6", "--csv", "kb6", "--dry-run", "--out"])
            .arg(&out)
            .output()
            .expect("run the matrix binary");
        assert!(o.status.success(), "{o:?}");
        let (stdout, stderr) = text(&o);
        let phases = phase_rows(&stdout);
        let tag = |s: &str| pq_bench::progress::phase_label(prover, s);
        for (s, n) in [("main", 90), ("poq", 9), ("baseline", 15)] {
            assert!(phases.contains(&(tag(s), n)), "{phases:?}");
        }
        assert_eq!(phases.iter().map(|(_, n)| n).sum::<usize>(), total);
        let keys = listed_keys(&stderr);
        assert_eq!(keys.len(), total, "every row is new");
        for key in &keys {
            let spec = Spec::from_key(key).expect("a key");
            assert!(SuiteExt::SEXTIC.contains(&spec.suite_ext), "{key}");
            assert_eq!(spec.prover, prover, "{key}");
        }
    }
    assert_eq!(std::fs::read_dir(&out).expect("the directory").count(), 0);
    std::fs::remove_dir_all(&out).ok();
}

/// Runs the binary with `args`: it must exit with status 2, print nothing on
/// stdout and say `error`.
fn assert_refused(args: &[&str], error: &str) {
    let out = matrix(args).output().expect("run the matrix binary");
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(2), "{args:?}: {stderr}");
    assert!(stderr.contains(error), "{args:?}: {stderr}");
    assert!(stdout.is_empty(), "{args:?}");
}

/// KB⁶ with prover A or A2, selected or named by a key, exits with status 2,
/// whatever the CSV; so does a KB⁶ selection or key on a committed CSV, or
/// a selection without `--csv`.
#[test]
fn kb6_errors_exit_before_sizing() {
    let key = |specs: Vec<Spec>| -> String {
        let spec = specs.into_iter().find(|s| s.statement == Statement::Pol);
        spec.expect("a PoL spec").key()
    };
    let kb6 = &SuiteExt::SEXTIC;
    let a_key = key(rows::main_specs(kb6, QUERY_POW, MAX_GRINDING));
    let a2_key = key(pq_bench::rows_a2::main_specs(kb6, QUERY_POW, MAX_GRINDING));
    let b_key = |p: Prover| key(rows_b::main_specs(p, kb6, QUERY_POW, MAX_GRINDING));
    let fri_key = b_key(Prover::BFri);
    for (prover, own, error) in [
        ("a", &a_key, "prover A does not take KB⁶"),
        ("a2", &a2_key, "prover A2 does not take KB⁶"),
    ] {
        for mode in ["--pool-only", "--markdown", "--wallet"] {
            let args = ["--prover", prover, "--suites", "kb6", mode, "--dry-run"];
            assert_refused(&args, error);
            assert_refused(&[&args[..], &["--csv", "kb6-own"]].concat(), error);
            let joined = [
                "--prover",
                prover,
                "--suites",
                "kb-p2,kb6",
                mode,
                "--dry-run",
            ];
            assert_refused(&joined, error);
        }
        for key in [own, &fri_key] {
            let args = ["--prover", prover, "--keys", key, "--dry-run"];
            assert_refused(&args, error);
            assert_refused(&[&args[..], &["--csv", "kb6-own"]].concat(), error);
        }
        // A key of prover A or A2 under prover B.
        let args = ["--prover", "b-fri", "--keys", own, "--dry-run"];
        assert_refused(&args, error);
    }
    for prover in [Prover::BFri, Prover::BStir, Prover::BWhir] {
        let error = "needs --csv <stem> of its own";
        for mode in ["--pool-only", "--markdown", "--wallet"] {
            for suites in ["kb6", "kb-p2,kb6"] {
                let args = [
                    "--prover",
                    prover.name(),
                    "--suites",
                    suites,
                    mode,
                    "--dry-run",
                ];
                assert_refused(&args, error);
                assert_refused(&args, "--suites: kb-p2 KB⁶ needs");
                for stem in [prover.csv_stem(), Prover::A.csv_stem()] {
                    assert_refused(&[&args[..], &["--csv", stem]].concat(), error);
                }
            }
        }
        let key = b_key(prover);
        let args = ["--prover", prover.name(), "--keys", &key, "--dry-run"];
        let committed = ["--csv", prover.csv_stem()];
        assert_refused(&[&args[..], &committed].concat(), error);
        assert_refused(&[&args[..], &committed].concat(), "is a row of kb-p2 KB⁶");
    }
}

/// No run over KB⁶, selected or named by a key, takes a CSV tracked in
/// `docs/benchmarks` unless the CSV holds rows outside the four suites: the
/// files are listed by git, so that one committed later is checked too.
#[test]
fn kb6_never_lands_in_a_committed_csv() {
    let out = Command::new("git")
        .args(["ls-files", "docs/benchmarks/*.csv"])
        .current_dir(root())
        .output()
        .expect("run git");
    assert!(out.status.success(), "{out:?}");
    let files = text(&out).0;
    let stems: Vec<&str> = files
        .lines()
        .filter_map(|f| f.strip_prefix("docs/benchmarks/")?.strip_suffix(".csv"))
        .filter(|stem| !pq_bench::report_mixed::is_mixed(&committed(stem)))
        .collect();
    assert!(stems.len() >= 16, "{stems:?}");
    for prover in [Prover::BFri, Prover::BStir, Prover::BWhir] {
        let specs = rows_b::main_specs(prover, &SuiteExt::SEXTIC, QUERY_POW, MAX_GRINDING);
        let key = specs[0].key();
        for stem in &stems {
            let elsewhere = format!("../benchmarks/{stem}");
            for csv in [*stem, &elsewhere] {
                let args = ["--prover", prover.name(), "--dry-run", "--csv", csv];
                for of in [["--suites", "kb6"], ["--keys", &key]] {
                    let out = matrix(&args)
                        .args(of)
                        .args(["--sections", "main"])
                        .output()
                        .expect("run the matrix binary");
                    assert_eq!(out.status.code(), Some(2), "{args:?} {of:?}");
                    assert!(text(&out).0.is_empty(), "{args:?} {of:?}");
                }
            }
        }
    }
}

/// Every mode that appends to a CSV or rewrites it (a run, `--keys`, the
/// wallet pass, `--repin`) refuses, with status 2, one that holds a row of
/// another prover, and leaves it as it was.
#[test]
fn no_run_takes_a_csv_of_another_prover() {
    let dir = scratch("other-prover");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let stir = renamed_kb6(&committed(Prover::BStir.csv_stem()));
    let mut mostly_a = committed(Prover::A.csv_stem());
    mostly_a.push(stir[0].clone());
    let fri_key =
        rows_b::main_specs(Prover::BFri, &SuiteExt::ALL, QUERY_POW, MAX_GRINDING)[0].key();
    let a_key = rows::main_specs(&SuiteExt::ALL, QUERY_POW, MAX_GRINDING)[0].key();
    for (stem, records) in [("kb6-stir", &stir), ("mostly-a", &mostly_a)] {
        let path = dir.join(format!("{stem}.csv"));
        table::write(&path, records).expect("write the CSV");
        let before = std::fs::read(&path).expect("the CSV");
        let error = format!("{stem}.csv holds a row that is not ");
        let csv = ["--out", dir_str, "--csv", stem, "--sections", "main"];
        for (prover, key) in [("b-fri", &fri_key), ("a", &a_key)] {
            for mode in [&[][..], &["--keys", key], &["--wallet"]] {
                let args = [&["--prover", prover, "--dry-run"], &csv[..], mode].concat();
                assert_refused(&args, &format!("{error}{prover}'s"));
            }
        }
        let path_str = path.to_str().expect("a UTF-8 path");
        assert_refused(&["--repin", path_str], &format!("{error}a's"));
        assert_eq!(std::fs::read(&path).expect("the CSV"), before, "{stem}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// `profile_b` runs KB⁵ and GL³ only: `--suites kb6` exits with status 2.
#[test]
#[cfg(feature = "profile-b")]
fn profile_does_not_take_kb6() {
    for suites in ["kb6", "kb-p2,kb6"] {
        let out = Command::new(env!("CARGO_BIN_EXE_profile_b"))
            .args(["--iopp", "stir", "--suites", suites, "--dry-run"])
            .args(["--csv", "target/pq-bench/kb6-profile.csv"])
            .output()
            .expect("run the profile binary");
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(2), "{stderr}");
        assert!(stderr.contains("KB⁶ is not profiled"), "{stderr}");
        assert!(stdout.is_empty());
    }
}

/// A record of B-FRI on `suite_ext` at blowup 8 in `section`, ZKTransfer
/// proven-JB, of `bytes` bytes within the wallet budget (infeasible without).
fn kb6_row(suite_ext: SuiteExt, section: Section, bytes: Option<&str>) -> Record {
    let spec = Spec {
        section,
        ..rows_b::main_spec(
            Prover::BFri,
            Statement::ZkTransfer,
            suite_ext,
            Regime::ProvenJb,
            3,
        )
    };
    let mut r = Record::default();
    for (column, value) in [
        ("key", spec.key()),
        ("section", section.name().into()),
        ("statement", spec.statement.name().into()),
        ("suite", suite_ext.suite().into()),
        ("ext", suite_ext.ext_name().into()),
        ("regime", "proven-JB".into()),
        ("log_blowup", "3".into()),
        ("log_final", "0".into()),
        ("params", format!("{} params", suite_ext.ext_name())),
    ] {
        r.set(column, value);
    }
    match bytes {
        None => r.set("status", "infeasible"),
        Some(bytes) => {
            for (column, value) in [
                ("status", "feasible"),
                ("bytes_mean", bytes),
                ("within_budget", "true"),
                ("prove_ms_4t", if bytes == "200000" { "300" } else { "100" }),
                ("prove_ms_pool", "50"),
                ("prove_ms_1t", "400"),
                ("verify_ms_1t", "2.5"),
            ] {
                r.set(column, value);
            }
        }
    }
    r
}

/// KB⁶ next to KB⁵ and KB⁸: the smallest proofs within the budget are
/// compared over the sections both hold, the others named and in no ratio;
/// rows at the same parameters show the sibling's bytes, its status where it
/// has none, a dash where it has no row; a sibling that is in no CSV is named
/// as missing and not compared; of a key that several CSVs hold, the first's
/// row is read, and the rows read and not used are counted per file.
#[test]
fn kb6_is_compared_with_its_siblings() {
    use SuiteExt::{KbP2Kb6, KbRpoKb5, KbRpoKb6, KbRpoKb8, KbRpoP2Kb5, KbRpoP2Kb6, KbRpoP2Kb8};
    use pq_bench::report_mixed::{Source, siblings};
    let kb6 = [
        kb6_row(KbRpoKb6, Section::Main, Some("100000")),
        // A section neither sibling holds: smaller, but not paired.
        kb6_row(KbRpoKb6, Section::FriExtended, Some("50000")),
        kb6_row(KbRpoP2Kb6, Section::Main, Some("90000")),
    ];
    let four = Csv {
        file: "four.csv".into(),
        records: vec![
            kb6_row(KbRpoKb5, Section::Main, Some("200000")),
            // Smaller, in a section KB⁶ does not hold.
            kb6_row(KbRpoKb5, Section::FriShape, Some("30000")),
            kb6_row(KbRpoKb8, Section::Main, None),
        ],
    };
    let tables = |s: &str| -> [Vec<Vec<String>>; 2] {
        let (budget, same) = s.split_once("### Same parameters").expect("two tables");
        [budget, same].map(|part| {
            let lines: Vec<&str> = part.lines().filter(|l| l.starts_with('|')).collect();
            md_rows(&lines.join("\n"))
        })
    };
    let source = |csv, what, named| Source { csv, what, named };
    let of_four = source(&four, "the four suites", false);
    let alone = siblings(&kb6, &[of_four]);
    assert!(alone.starts_with("## KB⁶ next to KB⁵ and KB⁸\n"), "{alone}");
    let line = "- `four.csv` (the four suites): 3 rows read.\n";
    assert!(alone.contains(line), "{alone}");
    assert!(alone.contains("a measured proof are not listed: 0 here."));
    assert!(
        alone.contains("Missing: `kb-rpo-p2` over KB⁵ and KB⁸") && alone.contains("--siblings"),
        "{alone}"
    );
    let [budget, same] = tables(&alone);
    // kb-rpo alone: two statements, three regimes, two siblings.
    assert_eq!(budget.len(), 12);
    assert!(budget.iter().all(|r| r[1] == "kb-rpo KB⁶"));
    let cell = |sibling: &str| -> &Vec<String> {
        let mut rows = budget
            .iter()
            .filter(|r| r[0] == "ZKTransfer" && r[2] == "proven-JB" && r[3] == sibling);
        rows.next().expect("a row")
    };
    let kb5 = cell("kb-rpo KB⁵");
    assert_eq!(kb5[4], "main, KB6 params");
    assert_eq!(kb5[5], "**100 000** (not paired: 50 000, fri-extended)");
    assert_eq!(kb5[7], "main, KB5 params");
    assert_eq!(kb5[8], "**200 000** (not paired: 30 000, fri-shape)");
    assert_eq!(kb5[10], "0.50");
    assert_eq!(kb5[11], "main");
    assert_eq!(kb5[12], "kb-rpo KB⁶: fri-extended; kb-rpo KB⁵: fri-shape");
    // KB⁸ holds the section but no proof: no ratio.
    let kb8 = cell("kb-rpo KB⁸");
    assert_eq!([&kb8[7], &kb8[8], &kb8[10]], ["none", "—", "—"]);
    // Every other cell holds nothing.
    let empty = budget.iter().filter(|r| r[5] == "—" && r[10] == "—");
    assert_eq!(empty.count(), 10);
    assert_eq!(same.len(), 2);
    assert_eq!(same[0][2], "kb-rpo KB⁶");
    assert_eq!(same[0][5], "100 000 / 200 000 / infeasible");
    assert_eq!(same[0][6], "100 / 300 / —");
    assert_eq!(same[0][9..], ["3.00", "1.00", "—", "—"]);
    assert_eq!(same[1][5], "50 000 / — / —");
    // With the CSV of kb-rpo-p2 over KB⁵ and KB⁸, its rows are compared too.
    let own = Csv {
        file: "own.csv".into(),
        records: vec![
            kb6_row(KbRpoP2Kb5, Section::Main, Some("180000")),
            kb6_row(KbRpoP2Kb8, Section::Main, Some("120000")),
        ],
    };
    let with = siblings(&kb6, &[source(&own, "named", true), of_four]);
    assert!(with.contains(
        "- `own.csv` (named): 2 rows read.\n- `four.csv` (the four suites): 3 rows read.\n"
    ));
    assert!(!with.contains("Missing"), "{with}");
    let [budget, same] = tables(&with);
    assert_eq!(budget.len(), 24);
    let ratios: Vec<&str> = budget
        .iter()
        .filter(|r| r[1] == "kb-rpo-p2 KB⁶" && r[10] != "—")
        .map(|r| r[10].as_str())
        .collect();
    assert_eq!(ratios, ["0.50", "0.75"]);
    assert_eq!(same.len(), 3);
    assert_eq!(same[2][5], "90 000 / 180 000 / 120 000");
    // kb-p2 in no CSV at all: named, and no table.
    let none = siblings(
        &[kb6_row(KbP2Kb6, Section::Main, Some("100000"))],
        &[of_four],
    );
    assert!(none.contains("Missing: `kb-p2` over KB⁵ and KB⁸"), "{none}");
    assert!(!none.contains("\n|"), "{none}");
    // One sibling of two: the other is missing, and in no pair.
    let kb5 = Csv {
        file: "kb5.csv".into(),
        records: vec![
            kb6_row(KbRpoP2Kb5, Section::Main, Some("180000")),
            kb6_row(KbP2Kb6, Section::Main, Some("1")),
        ],
    };
    let half = siblings(&kb6[2..], &[source(&kb5, "named", true), of_four]);
    assert!(half.contains("Missing: `kb-rpo-p2` over KB⁸, of"), "{half}");
    let line = "- `kb5.csv` (named): 1 rows read; 1 not used, of no such suite and extension.\n";
    assert!(half.contains(line), "{half}");
    let [budget, same] = tables(&half);
    assert_eq!(budget.len(), 6);
    assert!(budget.iter().all(|r| r[3] == "kb-rpo-p2 KB⁵"));
    assert_eq!(same[0][5], "90 000 / 180 000 / —");
    // The same key in two CSVs, and a KB⁶ row without a proof.
    let again = Csv {
        file: "again.csv".into(),
        records: vec![kb6_row(KbRpoKb8, Section::Main, Some("400000"))],
    };
    let kb6 = [
        kb6_row(KbRpoKb6, Section::Main, Some("100000")),
        kb6_row(KbRpoKb6, Section::FriShape, None),
    ];
    let first = siblings(&kb6, &[source(&again, "named", true), of_four]);
    let line = "- `four.csv` (the four suites): 2 rows read; 1 not used, their keys being in a CSV above.\n";
    assert!(first.contains(line), "{first}");
    assert!(first.contains("are not listed: 1 here."), "{first}");
    let [_, same] = tables(&first);
    assert_eq!(same.len(), 1);
    assert_eq!(same[0][5], "100 000 / 200 000 / 400 000");
}

/// On a CSV of KB⁶ prover A has no figure: in each candidate's tables its
/// columns and the ratios over it read "—", and the header says why;
/// the other candidates' columns are filled.
#[test]
fn kb6_tables_have_no_prover_a_figures() {
    use pq_bench::{report_b, report_stir, report_whir};
    let kb6 = |prover: Prover| Csv {
        file: format!("kb6-{}.csv", prover.name()),
        records: renamed_kb6(&committed(prover.csv_stem())),
    };
    let (fri, stir, whir) = (kb6(Prover::BFri), kb6(Prover::BStir), kb6(Prover::BWhir));
    let docs = [
        report_b::markdown(&fri.records, &[]),
        report_stir::markdown_with(&stir.records, None, &fri, None, None),
        report_whir::markdown_with(&whir.records, None, &fri, &stir, None, None, None),
    ];
    for (doc, others) in docs.iter().zip([0, 1, 2]) {
        assert!(!doc.contains("NaN") && !doc.contains("inf "), "{doc}");
        let (headline, rest) = doc
            .split_once("### Per suite and extension\n\n")
            .expect("the headline");
        let per_cell = rest.split("\n\n").next().expect("the table");
        let mut tables = vec![per_cell.to_string()];
        tables.extend(headline.split("**Smallest").skip(1).map(|t| {
            let lines: Vec<&str> = t.lines().filter(|l| l.starts_with('|')).collect();
            lines.join("\n")
        }));
        assert_eq!(tables.len(), 4);
        for table in &tables {
            let head: Vec<&str> = table.lines().next().expect("a head").split('|').collect();
            let head: Vec<&str> = head[1..head.len() - 1].iter().map(|h| h.trim()).collect();
            // Prover A's columns: those that name it, and, in the headline, the
            // bytes and times after its configuration.
            let mut of_a: BTreeSet<usize> = (0..head.len())
                .filter(|&i| head[i].contains("/ A") || head[i].starts_with("A "))
                .collect();
            if let Some(i) = head.iter().position(|h| *h == "prover A") {
                of_a.extend([i, i + 1, i + 2]);
            }
            assert!(of_a.len() >= 4, "{head:?}");
            let rows = md_rows(table);
            assert!(!rows.is_empty());
            for row in &rows {
                for &i in &of_a {
                    assert_eq!(row[i], "—", "{}: {row:?}", head[i]);
                }
            }
            // The ratios over the other candidates are there.
            for other in ["/ FRI", "/ STIR"] {
                for (i, _) in head.iter().enumerate().filter(|(_, h)| h.contains(other)) {
                    assert!(rows.iter().any(|r| r[i] != "—"), "{}", head[i]);
                }
            }
        }
        let sources = doc.lines().find(|l| l.starts_with("- **Sources.**"));
        assert_eq!(sources.is_some(), others > 0);
        if let Some(line) = sources {
            assert!(
                line.starts_with("- **Sources.** Prover A does not take KB⁶: its columns read “—”. B-FRI's figures are those of its CSV of the same suites (`kb6-b-fri.csv`)"),
                "{line}"
            );
            assert_eq!(line.contains("`kb6-b-stir.csv`"), others == 2, "{line}");
            assert!(!line.contains("prover-a"), "{line}");
        }
    }
}

/// The binary's `--markdown` on a CSV of KB⁶: B-FRI's needs no peer,
/// B-STIR's and B-WHIR's the other candidates' and never prover A's;
/// `--siblings` gives kb-rpo-p2's siblings and is refused where it is not
/// used; provers A and A2 refuse the CSV.
#[test]
fn kb6_markdown_reads_its_peers_and_siblings() {
    let dir = scratch("kb6-markdown");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let write = |stem: &str, records: &[Record]| {
        table::write(&dir.join(format!("{stem}.csv")), records).expect("write the CSV");
    };
    // The four suites' rows and the mixed suites', both renamed to KB⁶.
    let four = committed(Prover::BFri.csv_stem());
    let mixed = renamed_mixed(&four);
    write("mixed", &mixed);
    write("four", &four);
    write("kb6", &[renamed_kb6(&four), renamed_kb6(&mixed)].concat());
    write("kb6-four", &renamed_kb6(&four));
    let stir = committed(Prover::BStir.csv_stem());
    write("kb6-stir", &renamed_kb6(&stir));
    write("mixed-stir", &renamed_mixed(&stir));
    let args = |prover: &'static str, csv: &'static str| {
        [
            "--prover",
            prover,
            "--markdown",
            "--out",
            dir_str,
            "--csv",
            csv,
        ]
    };
    let run = |args: &[&str]| -> String {
        let out = matrix(args).output().expect("run the matrix binary");
        assert!(out.status.success(), "{out:?}");
        text(&out).0
    };
    let title = "## KB⁶ next to KB⁵ and KB⁸";
    let alone = run(&args("b-fri", "kb6"));
    assert!(alone.starts_with("Prover A does not take KB⁶"), "{alone}");
    assert!(alone.contains("## Headline: prover B against prover A"));
    assert!(!alone.contains("## Against the parent suites"));
    let (_, section) = alone.split_once(title).expect("the section");
    assert!(section.contains("Missing: `kb-rpo-p2`"));
    assert!(section.contains("2026-12-11-prover-b-fri.csv"));
    assert!(!section.contains("`kb6.csv`"));
    let with = run(&[&args("b-fri", "kb6")[..], &["--siblings", "mixed"]].concat());
    let (_, section) = with.split_once(title).expect("the section");
    assert!(section.contains("`mixed.csv`") && !section.contains("Missing"));
    // KB⁶'s rows are KB⁸'s renamed: the same bytes.
    let budget = section
        .split("### Same parameters")
        .next()
        .expect("a table");
    let lines: Vec<&str> = budget.lines().filter(|l| l.starts_with('|')).collect();
    let rows = md_rows(&lines.join("\n"));
    assert_eq!(rows.len(), 2 * 3 * 3 * 2);
    for suite in ["kb-p2", "kb-rpo", "kb-rpo-p2"] {
        let kb8: Vec<&Vec<String>> = rows
            .iter()
            .filter(|r| r[3] == format!("{suite} KB⁸"))
            .collect();
        assert_eq!(kb8.len(), 6);
        assert!(kb8.iter().all(|r| r[10] == "1.00" || r[10] == "—"));
        assert!(kb8.iter().any(|r| r[10] == "1.00"), "{suite}");
    }
    let refused = |args: [&str; 7], extra: &[&str], error: &str| {
        assert_refused(&[&args[..], extra].concat(), error);
    };
    let kb6 = args("b-fri", "kb6");
    refused(kb6, &["--peers", "a=four"], "prover A does not take KB⁶");
    refused(kb6, &["--peers", "a2=four"], "prover A2 does not take KB⁶");
    refused(
        kb6,
        &["--siblings", "absent"],
        "`absent.csv` does not exist",
    );
    let error = "--siblings: `mixed-stir.csv` holds a row that is not b-fri's";
    refused(kb6, &["--siblings", "mixed-stir"], error);
    let error = "mixed.csv holds no row of kb-p2 KB⁵, kb-p2 KB⁸, kb-rpo KB⁵, kb-rpo KB⁸";
    refused(args("b-fri", "kb6-four"), &["--siblings", "mixed"], error);
    for csv in ["four", "mixed"] {
        let error = "holds no row over KB⁶";
        refused(args("b-fri", csv), &["--siblings", "mixed"], error);
    }
    refused(args("a", "kb6"), &[], "prover A does not take KB⁶");
    refused(args("a2", "kb6"), &[], "prover A2 does not take KB⁶");
    let stir = args("b-stir", "kb6-stir");
    refused(stir, &[], "holds rows of KB⁶: --peers needs b-fri=<stem>");
    refused(stir, &["--peers", "a=four"], "prover A does not take KB⁶");
    std::fs::remove_dir_all(&dir).ok();
}

/// The rows of kb-p2, kb-rpo and kb-rpo-p2 over KB⁵ and KB⁸ that a CSV of KB⁶
/// is compared with come from every CSV that has them: the CSV itself, the one
/// `--siblings` names and the committed one, the first that holds a key. The
/// section names the files and the rows of a named one that it does not use.
#[test]
fn kb6_siblings_come_from_every_csv() {
    let dir = scratch("kb6-siblings");
    let write = |stem: &str, sets: &[&[Record]]| {
        table::write(&dir.join(format!("{stem}.csv")), &sets.concat()).expect("write the CSV");
    };
    let four = committed(Prover::BFri.csv_stem());
    let mixed = renamed_mixed(&four);
    // B-FRI's committed CSV has an extended sweep of kb-rpo over KB⁵ and none
    // over KB⁸: the same rows as a later run over KB⁸ and KB⁶ would add them.
    let extended = |to: SuiteExt, bytes: &str| -> Vec<Record> {
        let mut rows = renamed(&four, |s| (s == SuiteExt::KbRpoKb5).then_some(to));
        rows.retain(|r| r.get("section") == "fri-extended" && !r.get("bytes_mean").is_empty());
        rows.truncate(1);
        rows[0].set("bytes_mean", bytes);
        rows
    };
    let kb8 = extended(SuiteExt::KbRpoKb8, "77777");
    assert!(!four.iter().any(|r| r.get("key") == kb8[0].get("key")));
    let kb6 = [
        renamed_kb6(&four),
        renamed_kb6(&mixed),
        extended(SuiteExt::KbRpoKb6, "66666"),
    ]
    .concat();
    let main = |bytes: &str| -> Vec<Record> {
        let mut row = four
            .iter()
            .find(|r| {
                ["section", "suite", "ext"].map(|c| r.get(c)) == ["main", "kb-rpo", "KB8"]
                    && !r.get("bytes_mean").is_empty()
            })
            .expect("a measured row")
            .clone();
        row.set("bytes_mean", bytes);
        vec![row]
    };
    write("kb6", &[&kb6]);
    write("next-to", &[&mixed, &kb8]);
    write("alone", &[&kb8]);
    write("joined", &[&kb6, &kb8, &mixed]);
    write("again", &[&main("88888")]);
    write("both", &[&kb6, &main("99999")]);
    let a = committed(Prover::A.csv_stem());
    write("a", &[&a, &renamed_mixed(&a)]);
    let section = |csv: &str, siblings: Option<&str>| -> String {
        let mut cmd = matrix(&["--prover", "b-fri", "--markdown", "--csv", csv]);
        if let Some(stem) = siblings {
            cmd.args(["--siblings", stem]);
        }
        // A CSV that holds other rows than KB⁶'s has prover A as a comparator.
        if csv != "kb6" {
            cmd.args(["--peers", "a=a"]);
        }
        let out = cmd.arg("--out").arg(&dir).output().expect("run the binary");
        assert!(out.status.success(), "{csv} {siblings:?}: {out:?}");
        let (stdout, _) = text(&out);
        let joined = "Prover A does not take KB⁶: it has no figure on the suites over KB⁶.";
        assert_eq!(stdout.contains(joined), csv != "kb6");
        let title = "## KB⁶ next to KB⁵ and KB⁸";
        stdout.split_once(title).expect("the section").1.to_string()
    };
    // The new KB⁸ rows next to the KB⁶ row of the same parameters.
    let next = |s: &str| s.contains("| 66 666 / ") && s.contains(" / 77 777 |");
    let s = section("kb6", None);
    assert!(!next(&s) && s.contains("Missing: `kb-rpo-p2` over KB⁵ and KB⁸"));
    let s = section("kb6", Some("next-to"));
    assert!(next(&s) && !s.contains("Missing"), "{s}");
    let unused = mixed.iter().filter(|r| r.get("suite") == "gl-rpo-p2");
    let unused = format!("; {} not used, of no such suite", unused.count());
    let line = |s: &str, file: &str| -> String {
        let line = s.lines().find(|l| l.starts_with(&format!("- `{file}`")));
        line.unwrap_or_else(|| panic!("{file}: {s}")).to_string()
    };
    assert!(line(&s, "next-to.csv").contains(&unused), "{s}");
    let s = section("kb6", Some("alone"));
    assert!(next(&s) && s.contains("Missing: `kb-rpo-p2`"), "{s}");
    let s = section("joined", None);
    assert!(next(&s) && !s.contains("Missing"), "{s}");
    assert!(line(&s, "joined.csv").contains("(this CSV)"), "{s}");
    // A key that the committed CSV holds too.
    let four_csv = format!("{}.csv", Prover::BFri.csv_stem());
    let s = section("kb6", Some("again"));
    assert!(s.contains(" / 88 888 |"), "{s}");
    assert!(line(&s, &four_csv).contains("; 1 not used, their keys"));
    let s = section("both", Some("again"));
    assert!(s.contains(" / 99 999 |") && !s.contains("88 888"), "{s}");
    assert!(line(&s, "again.csv").contains("0 rows read; 1 not used"));
    std::fs::remove_dir_all(&dir).ok();
}

/// The wallet pass over a CSV that `--csv` names measures into a CSV named
/// after its stem and its directory, the same however the CSV is named;
/// without `--csv` the pass CSV keeps its name.
#[test]
fn wallet_pass_has_a_csv_per_csv() {
    let dir = scratch("pass");
    for sub in ["x", "y"] {
        std::fs::create_dir(dir.join(sub)).expect("a directory");
    }
    let pass = |args: &[&str]| -> String {
        let out = matrix(&["--prover", "b-fri", "--wallet", "--dry-run"])
            .args(args)
            .output()
            .expect("run the matrix binary");
        assert!(out.status.success(), "{out:?}");
        let (_, stderr) = text(&out);
        let line = stderr.lines().find(|l| l.starts_with("wallet pass: "));
        let path = line
            .expect("the pass")
            .rsplit_once("; into ")
            .expect("a path")
            .1;
        let name = PathBuf::from(path);
        name.file_name().expect("a file").to_string_lossy().into()
    };
    let x = dir.join("x");
    let y = dir.join("y");
    let [x, y] = [&x, &y].map(|d| d.to_str().expect("a UTF-8 path"));
    let of_x = pass(&["--out", x, "--csv", "rows"]);
    assert!(of_x.starts_with("b-fri-wallet-4t-rows-"), "{of_x}");
    let others = [
        pass(&["--out", y, "--csv", "rows"]),
        pass(&["--out", x, "--csv", "rows2"]),
        pass(&["--out", x, "--csv", "rows", "--phase", "again"]),
        pass(&[]),
    ];
    assert!(!others.contains(&of_x), "{of_x}: {others:?}");
    assert_eq!(others[3], "b-fri-wallet-4t.csv");
    assert_eq!(pass(&["--out", y, "--csv", "../x/rows"]), of_x);
    std::fs::remove_dir_all(&dir).ok();
}

/// `--repin` refuses, with status 2 and before it writes anything, prover A's
/// CSV with rows of a suite that the re-pin does not build, and any prover but
/// A.
#[test]
fn repin_refuses_what_it_would_drop() {
    let dir = scratch("repin");
    let a = committed(Prover::A.csv_stem());
    let mixed = renamed_mixed(&a);
    let one = [&a[..], &mixed[..1]].concat();
    let error = "holds rows of gl-rpo-p2 GL³, which a re-pin does not build and would drop";
    for (stem, records) in [("mixed", &mixed), ("one", &one)] {
        let path = dir.join(format!("{stem}.csv"));
        table::write(&path, records).expect("write the CSV");
        let before = std::fs::read(&path).expect("the CSV");
        let path_str = path.to_str().expect("a UTF-8 path");
        assert_refused(&["--repin", path_str, "--dry-run"], error);
        assert_refused(&["--repin", path_str], error);
        assert_eq!(std::fs::read(&path).expect("the CSV"), before, "{stem}");
    }
    for prover in [Prover::A2, Prover::BFri, Prover::BStir, Prover::BWhir] {
        let path = dir.join(format!("{}.csv", prover.name()));
        let path_str = path.to_str().expect("a UTF-8 path");
        if prover.is_b() {
            let records = renamed_kb6(&committed(prover.csv_stem()));
            table::write(&path, &records).expect("write the CSV");
        }
        let args = ["--prover", prover.name(), "--repin", path_str, "--dry-run"];
        let error = format!("re-pins prover A's CSV only, not {}'s", prover.name());
        assert_refused(&args, &error);
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// KB⁶'s extended sweep and its frontier run on each of its three suites, for
/// each candidate: in every statement and regime each suite has a row at
/// blowup 128. (Every other selection sweeps the smallest suite and the best
/// Goldilocks one: `default_runs_build_the_committed_rows` and the sweeps'
/// tests of `tests/matrix.rs`.)
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: sizes the sweeps")]
fn kb6_extended_sweep_covers_every_suite() {
    let out = scratch("kb6-extended");
    for (prover, section) in [
        (Prover::BFri, "fri-extended"),
        (Prover::BStir, "stir-extended"),
        (Prover::BWhir, "whir-extended"),
    ] {
        let o = matrix(&["--prover", prover.name(), "--sections", section])
            .args(["--suites", "kb6", "--csv", "kb6", "--dry-run", "--out"])
            .arg(&out)
            .output()
            .expect("run the matrix binary");
        assert!(o.status.success(), "{o:?}");
        let (stdout, stderr) = text(&o);
        // Three suites, two statements, three regimes: 18 cells of three
        // shapes, and a frontier of seven blowups each.
        let tag = |s: &str| pq_bench::progress::phase_label(prover, s);
        let phases = [(tag(section), 18 * rows::TOP), (tag("frontier"), 18 * 7)];
        assert_eq!(phase_rows(&stdout), phases, "{prover:?}");
        let at_128: BTreeSet<(Statement, SuiteExt, String)> = listed_keys(&stderr)
            .iter()
            .filter_map(|k| Spec::from_key(k))
            .filter(|s| s.log_blowup == 7)
            .map(|s| (s.statement, s.suite_ext, format!("{:?}", s.regime)))
            .collect();
        assert_eq!(at_128.len(), 18, "{prover:?}: {at_128:?}");
    }
    std::fs::remove_dir_all(&out).ok();
}

/// B-WHIR's whole `--markdown` on a CSV of KB⁶, next to B-FRI's and B-STIR's,
/// its first-fold table sized on KB⁶.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: sizes the first-fold table")]
fn kb6_whir_markdown_reads_both_candidates() {
    let dir = scratch("kb6-whir");
    for prover in [Prover::BFri, Prover::BStir, Prover::BWhir] {
        let records = renamed_kb6(&committed(prover.csv_stem()));
        table::write(&dir.join(format!("{}.csv", prover.name())), &records).expect("write");
    }
    let out = matrix(&["--prover", "b-whir", "--markdown", "--csv", "b-whir"])
        .args(["--peers", "b-fri=b-fri,b-stir=b-stir", "--out"])
        .arg(&dir)
        .output()
        .expect("run the matrix binary");
    assert!(out.status.success(), "{out:?}");
    let (stdout, _) = text(&out);
    assert!(stdout.starts_with("Every comparator restricted to this CSV's suites and extensions (kb-p2 KB⁶, kb-rpo KB⁶), from b-fri: `b-fri.csv`, b-stir: `b-stir.csv`."));
    let (_, first_fold) = stdout.split_once("### First fold\n\n").expect("the table");
    let first_fold = first_fold.split("\n\n").next().expect("a table");
    let rows = md_rows(first_fold);
    // Two statements and two suites per regime in the shape sweep.
    assert!(
        rows.iter().any(|r| r[0] == "shape" && r[2] == "4"),
        "{rows:?}"
    );
    assert!(stdout.contains("## KB⁶ next to KB⁵ and KB⁸"));
    std::fs::remove_dir_all(&dir).ok();
}

/// `--markdown` checks whose rows it reads: its own CSV's must be the
/// prover's, a re-measurement's the prover's it re-measures, and, on a CSV of
/// KB⁶ or of the mixed suites, each peer's that peer's, and a peer must hold
/// a suite and extension of the CSV; otherwise it exits with status 2 before
/// it prints anything.
#[test]
fn markdown_checks_whose_rows_it_reads() {
    let dir = scratch("whose-rows");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let write = |stem: &str, records: &[Record]| {
        table::write(&dir.join(format!("{stem}.csv")), records).expect("write the CSV");
    };
    for prover in [Prover::A, Prover::BFri, Prover::BStir] {
        let four = committed(prover.csv_stem());
        write(&format!("four-{}", prover.name()), &four);
        write(&format!("mixed-{}", prover.name()), &renamed_mixed(&four));
        write(&format!("kb6-{}", prover.name()), &renamed_kb6(&four));
    }
    let refused = |prover: &str, csv: &str, extra: &[&str], error: &str| {
        let args = ["--prover", prover, "--markdown", "--out", dir_str, "--csv"];
        assert_refused(&[&args[..], &[csv], extra].concat(), error);
    };
    // Its own CSV is another prover's.
    let error = "--csv: `kb6-b-stir.csv` holds a row that is not b-fri's";
    refused("b-fri", "kb6-b-stir", &[], error);
    for prover in ["a", "a2"] {
        let error = format!("--csv: `mixed-b-fri.csv` holds a row that is not {prover}'s");
        refused(prover, "mixed-b-fri", &[], &error);
    }
    // So is a CSV of the four suites, a committed one included.
    let error = "--csv: `four-b-stir.csv` holds a row that is not b-fri's";
    refused("b-fri", "four-b-stir", &[], error);
    let error = "--csv: `four-b-fri.csv` holds a row that is not ";
    for prover in ["a", "a2", "b-stir", "b-whir"] {
        refused(prover, "four-b-fri", &[], &format!("{error}{prover}'s"));
    }
    let of_a = "2026-12-09-prover-a-matrix";
    let error = format!("--csv: `{of_a}.csv` holds a row that is not b-fri's");
    let args = ["--prover", "b-fri", "--markdown", "--csv", of_a];
    assert_refused(&args, &error);
    // A re-measurement is another prover's, for either kind of CSV.
    let path = |stem: &str| dir.join(format!("{stem}.csv")).display().to_string();
    let [fri, stir] = ["four-b-fri", "four-b-stir"].map(path);
    for prover in ["b-stir", "b-whir"] {
        let args = ["--prover", prover, "--markdown", "--fri-recheck", &stir];
        assert_refused(&args, "four-b-stir.csv holds a row that is not b-fri's");
    }
    let args = ["--prover", "b-whir", "--markdown", "--stir-recheck", &fri];
    assert_refused(&args, "four-b-fri.csv holds a row that is not b-stir's");
    let extra = ["--peers", "b-fri=kb6-b-fri", "--fri-recheck", &stir];
    let error = "--fri-recheck: ";
    refused("b-stir", "kb6-b-stir", &extra, error);
    // A peer's CSV is another prover's.
    let error = "--peers b-fri: `kb6-b-stir.csv` holds a row that is not b-fri's";
    refused(
        "b-stir",
        "kb6-b-stir",
        &["--peers", "b-fri=kb6-b-stir"],
        error,
    );
    let peers = ["--peers", "a=mixed-b-fri"];
    let error = "--peers a: `mixed-b-fri.csv` holds a row that is not a's";
    refused("b-fri", "mixed-b-fri", &peers, error);
    let peers = ["--peers", "a=mixed-a,a2=mixed-a"];
    let error = "--peers a2: `mixed-a.csv` holds a row that is not a2's";
    refused("b-fri", "mixed-b-fri", &peers, error);
    let shapes = pq_bench::rows_a2::A2Shapes::build();
    let a2 = pq_bench::rows_a2::baseline_rows(&shapes, &[SuiteExt::KbRpoP2Kb5]);
    let a2: Vec<Record> = a2
        .iter()
        .map(|row| pq_bench::MatrixRow::record(row, None, None))
        .collect();
    write("mixed-a2", &a2);
    let error = "--peers b-fri: `mixed-a.csv` holds a row that is not b-fri's";
    refused("a2", "mixed-a2", &["--peers", "b-fri=mixed-a"], error);
    // A peer holds none of the CSV's suites and extensions.
    for stem in ["four-b-fri", "mixed-b-fri"] {
        let error = format!("--peers b-fri: `{stem}.csv` holds no row of kb-p2 KB⁶, kb-rpo KB⁶");
        let peers = format!("b-fri={stem}");
        refused("b-stir", "kb6-b-stir", &["--peers", &peers], &error);
    }
    let error = "--peers a: `four-a.csv` holds no row of gl-rpo-p2 GL³";
    refused("b-fri", "mixed-b-fri", &["--peers", "a=four-a"], error);
    std::fs::remove_dir_all(&dir).ok();
}

// ---------------------------------------------------------------------------
// Prover C (`--prover c`).

use pq_bench::rows_c;

/// The keys of C's rows of `statements` on `suites` at the blowups (as
/// `log2`) `log_blowups`, in `section`, spelled out here.
fn c_keys(
    section: Section,
    statements: &[Statement],
    suites: &[SuiteExt],
    log_blowups: std::ops::RangeInclusive<usize>,
) -> BTreeSet<String> {
    let mut keys = BTreeSet::new();
    for &st in statements {
        for se in suites {
            for regime in ["proven-UDR", "proven-JB", "conjectured"] {
                for lb in log_blowups.clone() {
                    keys.insert(format!(
                        "c|{}|{}|{}|{}|{regime}|lb{lb}",
                        section.name(),
                        st.name(),
                        se.suite(),
                        se.ext_name()
                    ));
                }
            }
        }
    }
    keys
}

/// A record of C at `spec`, sized by its calculator and measured `bytes`
/// (the other measurement columns fixed): its CSV row as a run writes it.
fn c_record(spec: Spec, bytes: usize) -> Record {
    use pq_bench::{Breakdown, MatrixRow, Measured, ProofStats};
    let row = rows_c::evaluate(&spec, rows_c::circuit_in(spec.suite_ext, spec.statement));
    let m = Measured {
        setup_ms: 10.0,
        proofs: vec![ProofStats {
            bytes,
            prove_ms: 100.0,
            attempts: 1,
            breakdown: Breakdown::default(),
        }],
        verify_ms: vec![5.0],
        verify_read_ms: vec![2.0],
        verify_config_ms: vec![20.0],
        fresh_key_ok: true,
        max_rss_kib: 1 << 20,
        ..Measured::default()
    };
    row.record(Some(&m), Some(&m))
}

/// `--prover c --dry-run` lists every row of its sections, with the reason
/// of each infeasible one: ZKTransfer and PoL on every suite, extension and
/// regime at blowups 2 to 32 (`c main`), PoQ's three roles in each regime
/// (`c poq`), and ZKTransfer and PoL at 64 and 128 on each suite (`c
/// c-extended`), on every suite of `--suites all`.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: hundreds of calls of C's tuner"
)]
fn c_dry_run_lists_every_row() {
    let dir = scratch("c-dry");
    let names = "all";
    let suites = SuiteExt::select(names).expect("suites");
    assert_eq!(suites.len(), 12);
    let out = matrix(&[
        "--prover",
        "c",
        "--dry-run",
        "--suites",
        names,
        "--csv",
        "c",
        "--out",
        dir.to_str().expect("a UTF-8 path"),
    ])
    .output()
    .expect("run the matrix binary");
    let (stdout, stderr) = text(&out);
    assert!(out.status.success(), "{stderr}");
    let n = suites.len();
    assert_eq!(
        phase_rows(&stdout),
        [
            ("c main".to_string(), 30 * n),
            ("c poq".to_string(), 9),
            ("c c-extended".to_string(), 12 * n)
        ]
    );
    let mut listed: BTreeSet<String> = listed_keys(&stderr).into_iter().collect();
    // PoQ's rows: each regime's three roles at one suite, extension and
    // blowup of the main matrix's.
    let poq: Vec<Spec> = listed
        .iter()
        .filter_map(|k| Spec::from_key(k))
        .filter(|s| s.section == Section::Poq)
        .collect();
    assert_eq!(poq.len(), 9);
    for regime in Regime::ALL {
        let of: Vec<&Spec> = poq.iter().filter(|s| s.regime == Some(regime)).collect();
        let roles: BTreeSet<Statement> = of.iter().map(|s| s.statement).collect();
        assert_eq!(roles, Statement::POQ.into_iter().collect(), "{regime:?}");
        assert!(of.iter().all(|s| (s.suite_ext, s.log_blowup)
            == (of[0].suite_ext, of[0].log_blowup)
            && suites.contains(&s.suite_ext)
            && (1..=5).contains(&s.log_blowup)));
    }
    listed.retain(|k| !k.starts_with("c|poq|"));
    let pair = [Statement::ZkTransfer, Statement::Pol];
    let mut expected = c_keys(Section::Main, &pair, &suites, 1..=5);
    expected.extend(c_keys(
        Section::CExtended,
        &[Statement::ZkTransfer, Statement::Pol],
        &suites,
        6..=7,
    ));
    assert_eq!(listed, expected);
    let mut infeasible = 0;
    for line in stderr.lines().filter(|l| l.starts_with("c|")) {
        let (key, rest) = line.split_once(": ").expect("key: verdict");
        if let Some(reason) = rest.strip_prefix("infeasible ") {
            infeasible += 1;
            assert!(!reason.starts_with('('), "{key}: no reason");
        } else {
            assert!(rest.starts_with("feasible "), "{line}");
        }
    }
    assert!(infeasible > 0, "C's proven-JB rows on KB⁵ are infeasible");
    assert_eq!(std::fs::read_dir(&dir).expect("the directory").count(), 0);
    std::fs::remove_dir_all(&dir).ok();
}

/// C takes the mixed suites and KB⁶ (`--suites kb6`), each into a CSV of its
/// own: without `--csv`, or with C's CSV of the four suites, a selection or a
/// key of them exits with status 2 before sizing.
#[test]
fn c_takes_mixed_suites_and_kb6_in_a_csv_of_their_own() {
    let dir = scratch("c-mixed");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let out = matrix(&[
        "--prover",
        "c",
        "--dry-run",
        "--suites",
        "kb6,gl-rpo-p2",
        "--sections",
        "c-extended",
        "--csv",
        "c-other",
        "--out",
        dir_str,
    ])
    .output()
    .expect("run the matrix binary");
    let (stdout, stderr) = text(&out);
    assert!(out.status.success(), "{stderr}");
    let suites = [
        SuiteExt::GlRpoP2Gl3,
        SuiteExt::GlRpoP2Gl5,
        SuiteExt::KbP2Kb6,
        SuiteExt::KbRpoKb6,
        SuiteExt::KbRpoP2Kb6,
    ];
    assert_eq!(phase_rows(&stdout), [("c c-extended".to_string(), 60)]);
    let listed: BTreeSet<String> = listed_keys(&stderr).into_iter().collect();
    let expected = c_keys(
        Section::CExtended,
        &[Statement::ZkTransfer, Statement::Pol],
        &suites,
        6..=7,
    );
    assert_eq!(listed, expected);
    let kb6_key = rows_c::main_specs(&[SuiteExt::KbP2Kb6])[0].key();
    for csv in [&[][..], &["--csv", rows_c::C_CSV_STEM]] {
        for of in [
            ["--suites", "kb6"],
            ["--suites", "kb-rpo-p2"],
            ["--keys", &kb6_key],
        ] {
            let args = [&["--prover", "c", "--dry-run"], csv, &of].concat();
            if of[0] == "--keys" && csv.is_empty() {
                // A key without `--csv` goes to its pass CSV, not C's.
                continue;
            }
            assert_refused(&args, "of its own");
        }
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// A CSV holds one prover's rows: no run of another prover takes a CSV with
/// a row of C, and no run of C (a run, `--keys`, the wallet pass,
/// `--markdown`) one with another prover's row; each exits with status 2 and
/// leaves the CSV as it was. C's own budgets are refused too, as are the
/// sections it does not build.
#[test]
fn c_csvs_hold_c_rows_only() {
    let dir = scratch("c-own");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let spec = rows_c::main_specs(&[SuiteExt::KbP2Kb5])[0];
    let c_key = spec.key();
    let mut mostly_a = committed(Prover::A.csv_stem());
    mostly_a.push(c_record(spec, 40_000));
    let mut mostly_c = vec![c_record(spec, 40_000)];
    mostly_c.push(committed(Prover::BFri.csv_stem())[0].clone());
    for (stem, records) in [("mostly-a", &mostly_a), ("mostly-c", &mostly_c)] {
        let path = dir.join(format!("{stem}.csv"));
        table::write(&path, records).expect("write the CSV");
        let before = std::fs::read(&path).expect("the CSV");
        let csv = ["--out", dir_str, "--csv", stem, "--sections", "main"];
        let a_key = rows::main_specs(&SuiteExt::ALL, QUERY_POW, MAX_GRINDING)[0].key();
        for (prover, key) in [("c", &c_key), ("a", &a_key), ("b-fri", &a_key)] {
            for mode in [&[][..], &["--keys", key], &["--wallet"]] {
                if prover == "b-fri" && !mode.is_empty() {
                    continue;
                }
                let args = [&["--prover", prover, "--dry-run"], &csv[..], mode].concat();
                assert_refused(&args, &format!("holds a row that is not {prover}'s"));
            }
        }
        assert_refused(
            &[
                "--prover",
                "c",
                "--markdown",
                "--out",
                dir_str,
                "--csv",
                stem,
            ],
            "holds a row that is not c's",
        );
        assert_eq!(std::fs::read(&path).expect("the CSV"), before, "{stem}");
    }
    for budget in [["--query-pow", "20"], ["--max-grinding", "8"]] {
        let args = [&["--prover", "c", "--dry-run"][..], &budget].concat();
        assert_refused(&args, "prover C's tuner grinds the queries at 16 bits");
    }
    assert_refused(
        &["--prover", "c", "--dry-run", "--sections", "main,fri-shape"],
        "fri-shape is not a section of prover c (its sections: main,poq,c-extended)",
    );
    std::fs::remove_dir_all(&dir).ok();
}

/// `--prover c --markdown`: next to the other candidates' committed CSVs for
/// a CSV of the four suites (a missing one said to be missing), next to the
/// CSVs `--peers` names, restricted to its suites, for a CSV of the mixed
/// suites or of KB⁶ (a peer not named is missing, its column "—"; provers A
/// and A2 said not to take KB⁶ on a CSV of KB⁶ alone). `--peers`
/// on a CSV of the four suites, prover A or A2 named on a CSV of KB⁶, a peer
/// without a row of the CSV's suites, `--siblings`, and a feasible row of C
/// below 128.00 bits exit with status 2, printing nothing.
#[test]
fn c_markdown_reads_its_peers() {
    let dir = scratch("c-md");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let write = |stem: &str, records: &[Record]| {
        table::write(&dir.join(format!("{stem}.csv")), records).expect("write the CSV");
    };
    let spec = |se: SuiteExt| Spec::of_c(Section::Main, Statement::Pol, se, Regime::Conjectured, 3);
    let four = vec![c_record(spec(SuiteExt::KbRpoKb5), 40_000)];
    write("c-four", &four);
    let run = |extra: &[&str]| {
        let args = [
            &["--prover", "c", "--markdown", "--out", dir_str][..],
            extra,
        ]
        .concat();
        matrix(&args).output().expect("run the matrix binary")
    };
    let out = run(&["--csv", "c-four"]);
    let (stdout, stderr) = text(&out);
    assert!(out.status.success(), "{stderr}");
    assert!(
        stdout.starts_with(pq_bench::report_c::PROVISIONAL),
        "{stdout}"
    );
    assert!(
        stdout.contains("prover A, `2026-12-10-prover-a-fast.csv`"),
        "{stdout}"
    );
    assert!(
        stdout.contains("B-WHIR, `2026-12-15-prover-b-whir.csv`"),
        "{stdout}"
    );
    assert!(
        stdout.contains(
            "C's rows stop at blowup 128, while the other candidates' CSVs may reach 1024"
        ),
        "{stdout}"
    );
    let row = stdout
        .lines()
        .find(|l| l.starts_with("| PoL | kb-rpo KB⁵ | conjectured | 40 000 (ρ 1/8) |"))
        .expect("C's cell next to the others'");
    assert_eq!(row.matches('|').count(), 10, "{row}");
    assert_refused(
        &[
            "--prover",
            "c",
            "--markdown",
            "--out",
            dir_str,
            "--csv",
            "c-four",
            "--peers",
            "a=x",
        ],
        "its comparators are the committed CSVs",
    );

    // The mixed suites: B-FRI's CSV of them named, the others not.
    let mixed = vec![c_record(spec(SuiteExt::KbRpoP2Kb5), 41_000)];
    write("c-mixed", &mixed);
    write(
        "fri-mixed",
        &renamed_mixed(&committed(Prover::BFri.csv_stem())),
    );
    let out = run(&["--csv", "c-mixed", "--peers", "b-fri=fri-mixed"]);
    let (stdout, stderr) = text(&out);
    assert!(out.status.success(), "{stderr}");
    assert!(
        stdout.contains("prover A, missing (no CSV of the same suites named, `--peers a=<stem>`)"),
        "{stdout}"
    );
    let row = stdout
        .lines()
        .find(|l| l.starts_with("| PoL | kb-rpo-p2 KB⁵ | conjectured | 41 000 (ρ 1/8) | — |"))
        .unwrap_or_else(|| panic!("{stdout}"));
    let cells: Vec<&str> = row.trim_matches('|').split('|').map(str::trim).collect();
    assert_ne!(cells[6], "—", "B-FRI's cell: {row}");
    write("fri-four", &committed(Prover::BFri.csv_stem()));
    assert_refused(
        &[
            "--prover",
            "c",
            "--markdown",
            "--out",
            dir_str,
            "--csv",
            "c-mixed",
            "--peers",
            "b-fri=fri-four",
        ],
        "holds no row of kb-rpo-p2 KB⁵",
    );

    // KB⁶: provers A and A2 have none.
    let kb6 = vec![c_record(spec(SuiteExt::KbP2Kb6), 42_000)];
    write("c-kb6", &kb6);
    for peer in ["a=c-four", "a2=c-four"] {
        assert_refused(
            &[
                "--prover",
                "c",
                "--markdown",
                "--out",
                dir_str,
                "--csv",
                "c-kb6",
                "--peers",
                peer,
            ],
            "does not take KB⁶",
        );
    }
    let out = run(&["--csv", "c-kb6"]);
    let (stdout, stderr) = text(&out);
    assert!(out.status.success(), "{stderr}");
    assert!(
        stdout.contains("; prover A does not take KB⁶; prover A2 does not take KB⁶;"),
        "{stdout}"
    );
    assert!(
        !stdout.contains("--peers a=") && !stdout.contains("--peers a2="),
        "{stdout}"
    );
    assert_refused(
        &[
            "--prover",
            "c",
            "--markdown",
            "--out",
            dir_str,
            "--csv",
            "c-kb6",
            "--siblings",
            "c-four",
        ],
        "--siblings: not used by the tables of c",
    );

    // A feasible row of C below 128 bits.
    let mut below = four;
    below[0].set("composed_bits", "127.99");
    write("c-below", &below);
    assert_refused(
        &[
            "--prover",
            "c",
            "--markdown",
            "--out",
            dir_str,
            "--csv",
            "c-below",
        ],
        "below 128.00 bits",
    );
    std::fs::remove_dir_all(&dir).ok();
}
