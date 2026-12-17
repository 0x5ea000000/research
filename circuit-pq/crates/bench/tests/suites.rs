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

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Output};

use pq_bench::rows::{self, MAX_GRINDING, QUERY_POW};
use pq_bench::rows_b::{self, BInstances};
use pq_bench::spec::Prover;
use pq_bench::table::{self, Record};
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
                && e.ends_with("(valid: gl-p2,gl-rpo,kb-p2,kb-rpo,gl-rpo-p2,kb-rpo-p2,all)"),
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
                && stderr.contains("valid: gl-p2,gl-rpo,kb-p2,kb-rpo,gl-rpo-p2,kb-rpo-p2,all"),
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

/// The rows of the RPO suites of `records` renamed to their mixed suites
/// (suite and key; every other column kept): a CSV of the mixed suites whose
/// rows are their RPO parents' at the same parameters.
fn renamed_mixed(records: &[Record]) -> Vec<Record> {
    records
        .iter()
        .filter_map(|r| {
            let se = SuiteExt::from_names(&r.get("suite"), &r.get("ext"))?;
            let m = SuiteExt::MIXED.into_iter().find(|m| m.statement() == se)?;
            let mut r = r.clone();
            r.set("suite", m.suite());
            let spec = Spec::from_key(&r.get("key")).expect("a row key");
            r.set(
                "key",
                Spec {
                    suite_ext: m,
                    ..spec
                }
                .key(),
            );
            Some(r)
        })
        .collect()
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
/// its two parents at the same parameters, and per statement, regime and
/// mixed suite the smallest proof of each within the budget. On a mixed CSV
/// that is its RPO parent's rows renamed, the mixed and RPO cells agree
/// everywhere, and the Poseidon2 parent's are the committed rows of the
/// same key with the suite replaced.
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
    // Within the budget: 2 statements × 2 mixed suites × 3 regimes.
    let within = within_budget(&mixed, &a);
    let rows = md_rows(&within);
    assert_eq!(rows.len(), 12);
    for row in &rows {
        assert!(
            row[2].starts_with("gl-rpo-p2") || row[2].starts_with("kb-rpo-p2"),
            "{row:?}"
        );
        assert!(
            row[5].starts_with("gl-rpo") || row[5].starts_with("kb-rpo"),
            "{row:?}"
        );
        assert!(
            row[8].starts_with("gl-p2") || row[8].starts_with("kb-p2"),
            "{row:?}"
        );
        assert!(row[11] == "1.00" || row[11] == "—", "{row:?}");
    }
    assert!(rows.iter().any(|r| r[12] != "—"), "{within}");
    let section = parents(&mixed, &a);
    assert!(section.starts_with("## Against the parent suites\n"));
    assert!(section.contains(&within) && section.contains(&same));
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
        (&["--peers", "a=absent"][..], "absent.csv does not exist"),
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
