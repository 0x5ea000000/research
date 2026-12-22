//! Prover A2 in the matrix (`--prover a2`, `pq_bench::rows_a2`,
//! `pq_bench::measure_a2`, `pq_bench::report_a2`): its row sets, its figures
//! against `pq-security`'s, sampled rows proven and measured, the binary's
//! dry runs, and its tables on synthetic measurements.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use pq_bench::report_a2::{self, Peer};
use pq_bench::rows::{self, MAX_GRINDING, QUERY_POW};
use pq_bench::rows_a2::{self, A2Row, A2Shapes};
use pq_bench::rows_b::{self, BFriCell, BInstances};
use pq_bench::spec::Prover;
use pq_bench::table::{self, Csv, Record};
use pq_bench::{MatrixRow, Section, Spec, Statement, Status, SuiteExt};
use pq_prover::{BulkRng, ZkParams};
use pq_security::prover_a2::{self as calc, A2Shape};
use pq_security::prover_a2_size::model_bytes;
use pq_security::{BaseField, Regime};

fn every() -> Vec<SuiteExt> {
    SuiteExt::every().collect()
}

/// A fresh empty directory for one test's files.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pq-bench-a2-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    dir
}

fn matrix(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_matrix"))
        .args(args)
        .output()
        .expect("run the matrix binary")
}

fn text(out: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// The checks every A2 row must pass whatever its section.
fn check_row(row: &A2Row) {
    let spec = &row.spec;
    assert_eq!(spec.prover, Prover::A2);
    assert!(spec.key().starts_with("a2|"), "{}", spec.key());
    assert_eq!(Spec::from_key(&spec.key()), Some(*spec));
    match &row.status {
        Status::Feasible => {
            let regime = spec.regime.expect("a regime");
            let p = row.params.as_ref().expect("a configuration");
            let report = row
                .reports
                .iter()
                .find(|r| r.regime == regime)
                .expect("a report per regime");
            assert!(
                report.passes_128 && report.composed_bits >= 128.0,
                "{spec:?}"
            );
            assert!(report.zk.passes_128 && report.zk.salts_ok && report.zk.budget_ok);
            assert_eq!(p.grinding.query, spec.query_pow, "{spec:?}");
            let g = p.grinding;
            assert!(
                [g.lookup, g.ood, g.batch, g.commit_per_round]
                    .iter()
                    .all(|&bits| bits <= spec.max_grinding),
                "{spec:?}"
            );
            assert_eq!(
                (p.log_blowup, p.log_arity, p.log_final_len, p.cap_height),
                (spec.log_blowup, spec.log_arity, spec.log_final, spec.cap)
            );
            assert!(row.model.is_some() && row.fold_rounds > 0);
        }
        Status::Baseline => {
            assert!(spec.regime.is_none());
            assert!(row.params.is_some() && row.model.is_some());
        }
        Status::Infeasible(reason) => assert!(!reason.is_empty(), "{spec:?}"),
        Status::Unbuildable(_) => panic!("the calculator never marks a row unbuildable"),
    }
}

/// A2's main matrix, PoQ candidates, baseline and model check are prover
/// A's specs under A2, on the four suites and on the mixed ones; every row
/// passes [`check_row`].
#[test]
fn a2_rows_are_prover_as_specs() {
    let shapes = A2Shapes::build();
    let a = |specs: Vec<Spec>| -> Vec<Spec> {
        specs
            .into_iter()
            .map(|s| Spec {
                prover: Prover::A2,
                ..s
            })
            .collect()
    };
    for (suites, main, baseline) in [(&SuiteExt::ALL[..], 240, 40), (&SuiteExt::MIXED, 120, 20)] {
        let specs = |rows: &[A2Row]| -> Vec<Spec> {
            rows.iter()
                .inspect(|r| check_row(r))
                .map(|r| r.spec)
                .collect()
        };
        let got = rows_a2::main_rows(&shapes, suites, QUERY_POW, MAX_GRINDING);
        assert_eq!(got.len(), main);
        assert_eq!(
            specs(&got),
            a(rows::main_specs(suites, QUERY_POW, MAX_GRINDING))
        );
        let feasible = got.iter().filter(|r| r.status == Status::Feasible).count();
        assert!(feasible > main / 2, "{feasible} feasible main rows");
        let got = rows_a2::baseline_rows(&shapes, suites);
        assert_eq!(got.len(), baseline);
        assert_eq!(specs(&got), a(rows::baseline_specs(suites)));
        for row in &got {
            let p = row.params.as_ref().expect("the baseline's parameters");
            let zk = ZkParams::baseline(row.spec.suite_ext.ext().degree);
            assert_eq!(row.status, Status::Baseline, "{:?}", row.spec);
            assert_eq!((p.num_queries, zk.num_queries), (38, 38));
            assert_eq!(p.grinding.query, 16);
        }
        let got = rows_a2::model_check_rows(&shapes, suites);
        assert_eq!(got.len(), 2 * rows::MODEL_CHECK_SHAPES.len());
        assert_eq!(specs(&got), a(rows::model_check_specs(suites)));
        let poq = rows_a2::poq_rows(&shapes, suites);
        assert_eq!(poq.len(), 9);
        assert!(poq.iter().all(|r| suites.contains(&r.spec.suite_ext)));
        assert_eq!(
            poq.iter()
                .map(|r| r.spec.statement)
                .collect::<BTreeSet<_>>(),
            Statement::POQ.into_iter().collect()
        );
        poq.iter().for_each(check_row);
    }
    let key = rows_a2::main_specs(&[SuiteExt::KbP2Kb5], QUERY_POW, MAX_GRINDING)
        .into_iter()
        .find(|s| {
            s.statement == Statement::Pol
                && s.regime == Some(Regime::Conjectured)
                && s.log_blowup == 3
        })
        .expect("a main spec")
        .key();
    assert_eq!(
        key,
        "a2|main|PoL|kb-p2|KB5|conjectured|lb3|a1|f0|c0|qp16|mg16"
    );
    assert_eq!(Prover::from_name("a2"), Some(Prover::A2));
    // A mixed suite's shape is its statement suite's with its own proof hash.
    for se in SuiteExt::MIXED {
        let own = shapes.get(se, Statement::Pol);
        let parent = shapes.get(se.statement(), Statement::Pol);
        assert_ne!(own.hash, parent.hash, "{se:?}");
        assert_eq!(
            *own,
            A2Shape {
                hash: se.hash(),
                ..parent.clone()
            }
        );
    }
}

/// A2's sweeps: the grinding trade-off; the FRI shape sweep over prover A's
/// 120 shapes per cell; the extended sweep over the grid of B-FRI's without
/// its coset leaves, widened while the smallest shape sits at the edge, with
/// its frontier; and the calibration's 24 rows over every section.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: thousands of calls of tune")]
fn a2_sections_counts() {
    let shapes = A2Shapes::build();
    let main = rows_a2::main_rows(&shapes, &SuiteExt::ALL, QUERY_POW, MAX_GRINDING);
    let grinding = rows_a2::grinding_rows(&shapes, &main);
    assert!(grinding.len() == 6 * 36 || grinding.len() == 7 * 36);
    grinding.iter().for_each(check_row);

    let cells = rows_a2::fri_cells(&shapes, &main);
    let with_main: BTreeSet<(Statement, SuiteExt, Option<usize>)> = main
        .iter()
        .filter(|r| r.status == Status::Feasible)
        .map(|r| {
            let regime = r.spec.regime.expect("a regime");
            let i = Regime::ALL.iter().position(|x| *x == regime);
            (r.spec.statement, r.spec.suite_ext, i)
        })
        .collect();
    assert_eq!(cells.len(), with_main.len());
    assert_eq!(rows_a2::FRI_SHAPES, 120);
    let ranked = |cell: &BFriCell<A2Row>, section: Section| {
        assert!(!cell.ranked.is_empty(), "{:?}", cell.base);
        assert!(
            cell.ranked
                .windows(2)
                .all(|p| p[0].model_bytes() <= p[1].model_bytes())
        );
        for row in &cell.ranked {
            assert_eq!(row.spec.section, section);
            assert_eq!(row.status, Status::Feasible);
            check_row(row);
        }
    };
    let smallest = |rows: &[&A2Row], keep: &dyn Fn(&Spec) -> bool| -> Spec {
        rows.iter()
            .filter(|r| r.status == Status::Feasible && keep(&r.spec))
            .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()))
            .expect("a feasible row")
            .spec
    };
    let main_rows: Vec<&A2Row> = main.iter().collect();
    for cell in &cells {
        assert_eq!(cell.evaluated, rows_a2::FRI_SHAPES, "{:?}", cell.base);
        ranked(cell, Section::FriShape);
        // The document's rule: at the blowup of the cell's smallest main row.
        let of = |s: &Spec| {
            (s.statement, s.suite_ext, s.regime)
                == (cell.base.statement, cell.base.suite_ext, cell.base.regime)
        };
        let best = smallest(&main_rows, &of).log_blowup;
        assert!(cell.ranked.iter().all(|r| r.spec.log_blowup == best));
    }
    let extended = rows_a2::fri_extended_cells(&shapes, &main, &cells);
    assert!((6..=12).contains(&extended.len()), "{}", extended.len());
    // The document's rule: per statement and regime, the suite and extension
    // with the fewest expected bytes and the best Goldilocks one.
    let pool: Vec<&A2Row> = main
        .iter()
        .chain(cells.iter().flat_map(|c| &c.ranked))
        .collect();
    for statement in [Statement::ZkTransfer, Statement::Pol] {
        for regime in Regime::ALL {
            let of = |s: &Spec| s.statement == statement && s.regime == Some(regime);
            let gl = |s: &Spec| of(s) && s.suite_ext.ext().field == BaseField::Goldilocks;
            let rule: BTreeSet<SuiteExt> = [smallest(&pool, &of), smallest(&pool, &gl)]
                .map(|s| s.suite_ext)
                .into();
            let swept: BTreeSet<SuiteExt> = extended
                .iter()
                .filter(|c| of(&c.base))
                .map(|c| c.base.suite_ext)
                .collect();
            assert_eq!(swept, rule, "{statement:?} {regime:?}");
        }
    }
    for cell in &extended {
        assert!(cell.evaluated >= 7 * 8 * 4 * 5, "{:?}", cell.base);
        ranked(cell, Section::FriExtended);
        let best = cell.ranked[0].spec;
        assert!(
            best.log_blowup < cell.max_log_blowup
                || cell.max_log_blowup == rows_b::EXTENDED_LOG_BLOWUP_LIMIT,
            "{best:?}: smallest at the blowup edge"
        );
        assert!(
            best.log_final < cell.max_log_final
                || cell.max_log_final == rows_b::EXTENDED_LOG_FINAL_LIMIT,
            "{best:?}: smallest at the final-length edge"
        );
        assert!(!cell.frontier.is_empty());
        for row in &cell.frontier {
            assert!(row.spec.log_blowup <= 7 && row.spec.log_final <= 7);
            let first = cell
                .ranked
                .iter()
                .find(|r| r.spec.log_blowup == row.spec.log_blowup && r.spec.log_final <= 7);
            assert_eq!(first.map(|r| r.spec), Some(row.spec));
        }
    }

    let top = |cells: &[BFriCell<A2Row>]| -> Vec<A2Row> {
        cells
            .iter()
            .flat_map(|c| c.ranked.iter().take(rows::TOP).cloned())
            .collect()
    };
    let mut all = main;
    all.extend(rows_a2::poq_rows(&shapes, &SuiteExt::ALL));
    all.extend(rows_a2::baseline_rows(&shapes, &SuiteExt::ALL));
    all.extend(grinding);
    all.extend(top(&cells));
    all.extend(rows_a2::model_check_rows(&shapes, &SuiteExt::ALL));
    all.extend(top(&extended));
    all.extend(extended.iter().flat_map(|c| c.frontier.clone()));
    let keys = rows_a2::calibration_keys(&all.iter().collect::<Vec<_>>());
    assert_eq!(keys.len(), rows_a2::CALIBRATION_ROWS);
    let specs: Vec<Spec> = keys
        .iter()
        .map(|k| Spec::from_key(k).expect("a key"))
        .collect();
    let sections: BTreeSet<Section> = specs.iter().map(|s| s.section).collect();
    assert_eq!(
        sections,
        Section::of(Prover::A2)
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
    );
    for field in [BaseField::Goldilocks, BaseField::KoalaBear] {
        assert!(specs.iter().any(|s| s.suite_ext.ext().field == field));
    }
    for spec in &specs {
        let row = all.iter().find(|r| r.spec == *spec).expect("a built row");
        assert!(row.status.is_proven(), "{spec:?}");
    }
}

/// A record's calculator columns equal the figures `pq_security::prover_a2`
/// gives for the configuration its other columns name, on a shape read
/// afresh from the circuit.
fn check_record(rec: &Record, shape: &A2Shape) {
    let key = rec.get("key");
    let spec = Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}"));
    assert_eq!(rec.get("suite"), spec.suite_ext.suite(), "{key}");
    let n = |c: &str| -> usize {
        rec.get(c)
            .parse()
            .unwrap_or_else(|_| panic!("{key}: {c} = {:?}", rec.get(c)))
    };
    if rec.get("status") == "infeasible" {
        assert!(!rec.get("reason").is_empty(), "{key}");
        return;
    }
    let params = calc::A2Params {
        ext: spec.suite_ext.ext(),
        log_blowup: n("log_blowup"),
        num_queries: n("queries"),
        grinding: pq_security::Grinding {
            lookup: n("g_lookup"),
            ood: n("g_ood"),
            batch: n("g_batch"),
            commit_per_round: n("g_commit"),
            query: n("g_query"),
        },
        log_arity: n("log_arity"),
        log_final_len: n("log_final"),
        cap_height: n("cap"),
        salt_elems: spec.suite_ext.salt_elems(),
    };
    let dims = calc::dims_for(shape, &params).unwrap_or_else(|e| panic!("{key}: {e}"));
    let reports = calc::evaluate(shape, &params).unwrap_or_else(|e| panic!("{key}: {e}"));
    let f2 = |x: f64| format!("{x:.2}");
    for (r, name) in reports.iter().zip(["udr", "jb", "conj"]) {
        assert_eq!(
            rec.get(&format!("{name}_bits")),
            f2(r.composed_bits),
            "{key}"
        );
        assert_eq!(rec.get(&format!("{name}_binding")), r.binding_term, "{key}");
    }
    match spec.regime {
        Some(regime) => {
            let r = reports
                .iter()
                .find(|r| r.regime == regime)
                .expect("a report");
            assert!(r.passes_128, "{key}");
            assert_eq!(rec.get("composed_bits"), f2(r.composed_bits), "{key}");
            assert_eq!(rec.get("algebraic_bits"), f2(r.algebraic_bits), "{key}");
        }
        None => assert_eq!(rec.get("composed_bits"), "", "{key}"),
    }
    let zk = &reports[0].zk;
    assert_eq!(rec.get("zk_total"), f2(zk.total), "{key}");
    assert_eq!(rec.get("log2_leaves"), f2(zk.log2_leaves), "{key}");
    let model = model_bytes(&dims, &params);
    assert_eq!(
        rec.get("model_bytes"),
        format!("{:.0}", model.total()),
        "{key}"
    );
    assert_eq!(
        rec.get("model_digests"),
        format!("{:.1}", model.input_digests + model.fri_digests),
        "{key}"
    );
    let rounds = dims.fold_schedule.len();
    assert_eq!(n("fold_rounds"), rounds, "{key}");
    assert_eq!(
        rec.get("expected_hashes"),
        format!("{:.0}", params.grinding.work(rounds, shape.logup.is_some())),
        "{key}"
    );
}

/// A dry run of the binary on the six suites, against the calculator: it
/// lists every row of the main, PoQ, baseline, grinding and model-check
/// sections once, proven or refused with a reason, with the expected bytes
/// of the row sized here; the rows' records, written and read back as A2's
/// CSV (prover A's columns), hold `pq-security`'s figures; and the run
/// writes nothing. A committed A2 CSV, if there is one, is checked the same
/// way.
#[test]
fn a2_csv_matches_the_calculator() {
    let dir = scratch("dry");
    let out = matrix(&[
        "--prover",
        "a2",
        "--sections",
        "main,poq,baseline,grinding,model-check",
        "--suites",
        "all",
        "--csv",
        "a2-all",
        "--out",
        dir.to_str().expect("a UTF-8 path"),
        "--dry-run",
    ]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(std::fs::read_dir(&dir).expect("the directory").count(), 0);
    let (stdout, stderr) = text(&out);
    for (phase, n) in [("a2 main", 360), ("a2 poq", 9), ("a2 baseline", 60)] {
        assert!(stdout.contains(&format!("| {phase} | {n} |")), "{stdout}");
    }
    assert!(stdout.contains("calibration ("), "{stdout}");
    let shapes = A2Shapes::build();
    let csv = dir.join("a2-all.csv");
    let mut keys = BTreeSet::new();
    for line in stderr.lines() {
        let Some((key, listed)) = line.split_once(": ") else {
            continue;
        };
        let Some(spec) = Spec::from_key(key) else {
            continue;
        };
        assert!(keys.insert(key.to_string()), "{key}: listed twice");
        let row = rows_a2::evaluate(&spec, shapes.get(spec.suite_ext, spec.statement));
        check_row(&row);
        assert_eq!(
            listed,
            format!(
                "{} {} ({:.0} B expected)",
                row.status.name(),
                row.status.reason(),
                row.model_bytes()
            ),
            "{key}"
        );
        table::append(&csv, &row.record(None, None)).expect("append");
    }
    let total: usize = stdout
        .lines()
        .find_map(|l| {
            l.strip_prefix("| total | ")?
                .split(" |")
                .next()?
                .parse()
                .ok()
        })
        .expect("a total");
    assert_eq!(keys.len(), total, "every row is listed");
    let records = table::read(&csv).expect("read back");
    assert_eq!(records.len(), total);
    assert_eq!(table::columns_of(&records), table::COLUMNS);
    let fresh: BTreeMap<(&str, Statement), A2Shape> = SuiteExt::every()
        .flat_map(|se| Statement::ALL.map(|st| (se, st)))
        .map(|(se, st)| ((se.suite(), st), shapes.get(se, st).clone()))
        .collect();
    let committed = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
        "../../docs/benchmarks/{}.csv",
        rows_a2::A2_CSV_STEM
    ));
    let committed = table::read(&committed).expect("read the committed CSV, if any");
    for rec in records.iter().chain(&committed) {
        let spec = Spec::from_key(&rec.get("key")).expect("a row key");
        check_record(rec, &fresh[&(spec.suite_ext.suite(), spec.statement)]);
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// One A2 row per suite, extension and regime that has a feasible main row
/// from blowup 8 up, ZKTransfer, PoL and a PoQ role in turn, both bulk
/// generators in turn, proven and verified with a key rebuilt from the
/// circuit: the decoded breakdown accounts for the proof, part by part as
/// the size model where the model is exact, and the whole within 12 % of
/// it; the record carries prover A's columns, the retries included.
///
/// The size model is an expectation over the query positions, which each proof
/// draws afresh (operating-system entropy): the queries share more or fewer
/// Merkle nodes. Over 50 proofs of each of these 24 rows, the model's relative
/// error has a mean within 0.6 %, a standard deviation of 0.7 to 2.3 % and a
/// largest value of 8.8 %. The limit, 12 %, is five of the largest standard
/// deviations (11.3 %) rounded up to the next whole percent.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_a2_rows_verify_with_a_fresh_key() {
    let shapes = A2Shapes::build();
    let main = rows_a2::main_specs(&every(), QUERY_POW, MAX_GRINDING);
    let mut proven = 0;
    for (i, se) in SuiteExt::every().enumerate() {
        for (j, regime) in Regime::ALL.into_iter().enumerate() {
            let st = [Statement::ZkTransfer, Statement::Pol, Statement::PoqLeader][(i + j) % 3];
            let row = (3..=5).find_map(|lb| {
                let spec = main.iter().find(|s| {
                    s.suite_ext == se && s.regime == Some(regime) && s.log_blowup == lb
                })?;
                let spec = Spec {
                    statement: st,
                    ..*spec
                };
                let row = rows_a2::evaluate(&spec, shapes.get(se, st));
                (row.status == Status::Feasible).then_some(row)
            });
            let Some(row) = row else { continue };
            let what = row.spec.key();
            let m = pq_bench::measure_a2::measure(&row, 1, BulkRng::ALL[(i + j) % 2])
                .unwrap_or_else(|e| panic!("{what}: {e}"));
            assert!(m.fresh_key_ok, "{what}");
            let b = &m.proofs[0].breakdown;
            let model = row.model.expect("a model");
            assert_eq!(b.commitments, model.commitments, "{what}");
            assert_eq!(
                b.ood,
                [
                    model.ood_main,
                    model.ood_prep,
                    model.ood_perm,
                    model.ood_quotient,
                    model.ood_random
                ],
                "{what}"
            );
            assert_eq!(
                b.query_values,
                [
                    model.q_main,
                    model.q_prep,
                    model.q_perm,
                    model.q_quotient,
                    model.q_random
                ],
                "{what}"
            );
            assert_eq!(b.input_salts, model.input_salts, "{what}");
            assert_eq!(b.fri_commits, model.fri_commits, "{what}");
            assert_eq!(b.fri_siblings, model.fri_siblings, "{what}");
            assert_eq!(b.fri_salts, model.fri_salts, "{what}");
            assert_eq!(b.final_poly, model.final_poly, "{what}");
            assert_eq!(b.pow, model.pow, "{what}");
            // The sibling counts, one or two bytes each.
            let openings = shapes.get(se, st);
            let trees = 2
                + usize::from(openings.prep_width > 0)
                + usize::from(openings.logup.is_some())
                + row.fold_rounds;
            assert!(
                (trees as f64..=2.0 * trees as f64).contains(&b.other),
                "{what}: other {}",
                b.other
            );
            let err = (row.model_bytes() - b.total) / b.total;
            assert!(err.abs() < 0.12, "{what}: model error {err}");
            let rec = row.record(Some(&m), None);
            assert_eq!(rec.get("retries"), (m.proofs[0].attempts - 1).to_string());
            assert_eq!(rec.get("b_fri_merkle"), format!("{:.0}", b.fri_merkle));
            assert_eq!(rec.line().split(',').count(), table::COLUMNS.len());
            proven += 1;
        }
    }
    assert!(proven >= 30, "{proven} rows proven");
}

/// A2's sections are prover A's without the AIR optimization; its phases
/// are tagged `a2`; a mixed suite needs a CSV of its own; `--keys` and the
/// wallet pass take A2's rows; `--repin` stays prover A's.
#[test]
fn a2_flags_follow_the_other_provers() {
    use pq_bench::progress::phase_label;
    assert_eq!(Section::of(Prover::A2), &Section::ALL);
    assert!(Section::check_for(Prover::A2, [Section::AirOpt]).is_err());
    assert!(Section::check_for(Prover::A2, [Section::StirShape]).is_err());
    assert_eq!(phase_label(Prover::A2, "main"), "a2 main");
    assert_eq!(phase_label(Prover::A2, "a2 main"), "a2 main");
    for (args, error) in [
        (
            &["--suites", "kb-rpo-p2"][..],
            "needs --csv <stem> of its own",
        ),
        (
            &["--suites", "gl-rpo-p2", "--csv", rows_a2::A2_CSV_STEM],
            "needs --csv <stem> of its own",
        ),
        (
            &["--sections", "air-opt"],
            "air-opt is not a section of prover a2",
        ),
    ] {
        let mut all = vec!["--prover", "a2", "--dry-run"];
        all.extend(args);
        let out = matrix(&all);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        let (stdout, stderr) = text(&out);
        assert!(stderr.contains(error), "{args:?}: {stderr}");
        assert!(stdout.is_empty());
    }
    let shapes = A2Shapes::build();
    let rows = rows_a2::baseline_rows(&shapes, &[SuiteExt::KbP2Kb5, SuiteExt::KbRpoP2Kb5]);
    let key = rows[0].spec.key();
    let out = matrix(&["--prover", "a2", "--keys", &key, "--dry-run"]);
    assert!(out.status.success(), "{out:?}");
    assert!(text(&out).1.contains(&format!("{key}: baseline")));
    let other = matrix(&["--prover", "b-fri", "--keys", &key, "--dry-run"]);
    assert!(!other.status.success() && text(&other).1.contains("not a key of b-fri"));

    let dir = scratch("wallet");
    let records: Vec<Record> = rows
        .iter()
        .map(|row| {
            let mut r = row.record(None, None);
            r.set("bytes_mean", "1000");
            r.set("prove_ms_1t", "100");
            r
        })
        .collect();
    table::write(&dir.join("w.csv"), &records).expect("write the CSV");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    for (suites, n) in [("all", 10), ("kb-rpo-p2", 5)] {
        let args = [
            "--prover",
            "a2",
            "--wallet",
            "--csv",
            "w",
            "--out",
            dir_str,
            "--suites",
            suites,
            "--dry-run",
        ];
        let out = matrix(&args);
        assert!(out.status.success(), "{out:?}");
        let stderr = text(&out).1;
        assert!(
            stderr.contains(&format!("wallet pass: {n} rows to measure")),
            "{stderr}"
        );
        assert!(stderr.contains("/a2-wallet-4t-w-"), "{stderr}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

// ---------------------------------------------------------------------------
// The tables, on synthetic measurements.

/// A synthetic measured record of `prover`: `bytes`, within the budget.
fn synthetic(
    prover: Prover,
    section: Section,
    se: SuiteExt,
    (statement, regime): (Statement, Regime),
    log_blowup: usize,
    bytes: usize,
) -> Record {
    let spec = Spec {
        section,
        prover,
        log_first_folding: usize::from(prover.has_rounds()),
        statement,
        regime: Some(regime),
        log_blowup,
        ..rows::main_specs(&[se], QUERY_POW, MAX_GRINDING)[0]
    };
    let mut r = Record::default();
    for (c, v) in [
        ("key", spec.key()),
        ("section", section.name().into()),
        ("statement", statement.name().into()),
        ("suite", se.suite().into()),
        ("ext", se.ext_name().into()),
        ("regime", pq_bench::spec::regime_name(regime).into()),
        ("log_blowup", log_blowup.to_string()),
        ("log_arity", "1".into()),
        ("log_final", "0".into()),
        ("cap", "0".into()),
        ("status", "feasible".into()),
        ("params", format!("lb{log_blowup}")),
        ("queries", "40".into()),
        ("g_query", "16".into()),
        ("bytes_mean", bytes.to_string()),
        ("prove_ms_4t", "400".into()),
        ("prove_ms_pool", "200".into()),
        ("prove_ms_1t", "1600".into()),
        ("within_budget", "true".into()),
    ] {
        r.set(c, v);
    }
    r
}

const POL: (Statement, Regime) = (Statement::Pol, Regime::Conjectured);

fn csv(file: &str, records: Vec<Record>) -> Csv {
    Csv {
        file: file.into(),
        records,
    }
}

fn peer(prover: Prover, file: &str, records: Vec<Record>) -> Peer {
    Peer {
        prover,
        csv: Ok(csv(file, records)),
    }
}

/// The cells of column `head` (its `nth` of that name) of a comparison's
/// table of smallest proofs, in the rows of `row` (statement, regime), by
/// scope.
fn column(table: &str, row: (&str, &str), head: &str, nth: usize) -> Vec<String> {
    let cells = |l: &str| -> Vec<String> {
        l.trim_matches('|')
            .split('|')
            .map(|c| c.trim().to_string())
            .collect()
    };
    let mut lines = table
        .lines()
        .skip_while(|l| !l.starts_with("| smallest"))
        .take_while(|l| l.starts_with('|'));
    let heads = cells(lines.next().expect("the table of smallest proofs"));
    let at = heads
        .iter()
        .enumerate()
        .filter(|(_, h)| *h == head)
        .nth(nth)
        .unwrap_or_else(|| panic!("{head}: {heads:?}"))
        .0;
    lines
        .filter(|l| l.contains(&format!("| {} | {} |", row.0, row.1)))
        .map(|l| cells(l).swap_remove(at))
        .collect()
}

/// The ratio of the bytes in each PoL conjectured row of a comparison's
/// table of smallest proofs, by scope.
fn ratios(table: &str) -> Vec<String> {
    let head = table
        .lines()
        .find(|l| l.starts_with("| smallest"))
        .and_then(|l| l.split('|').map(str::trim).find(|c| c.ends_with(" bytes")))
        .unwrap_or_else(|| panic!("a ratio column: {table}"));
    column(table, ("PoL", "conjectured"), head, 0)
}

/// A ratio compares the cells (section, statement, regime, suite and
/// extension) both CSVs hold: a smaller proof in a section, on a suite, with
/// an extension, or in a section of another suite that only one of them
/// holds never enters it, on either side; the shape sweeps of two low-degree
/// tests are one section.
#[test]
fn ratios_compare_what_both_csvs_hold() {
    use Section::{FriExtended, FriShape, Main, StirShape};
    use SuiteExt::{KbP2Kb5, KbRpoKb5, KbRpoKb8};
    let own = |section, se, bytes| synthetic(Prover::A2, section, se, POL, 3, bytes);
    let base = vec![own(Main, KbRpoKb5, 80_000), own(Main, KbP2Kb5, 90_000)];
    let a_main = |bytes| synthetic(Prover::A, Main, KbRpoKb5, POL, 3, bytes);
    let compare = |mine: Vec<Record>, theirs: Peer| {
        report_a2::against(Prover::A2, &csv("a2.csv", mine), &theirs)
    };
    // Each alone in A2's CSV: an extended sweep, a suite, an extension.
    for extra in [
        own(FriExtended, KbRpoKb5, 10_000),
        own(Main, KbP2Kb5, 10_000),
        own(Main, KbRpoKb8, 10_000),
    ] {
        let mine = [base.clone(), vec![extra.clone()]].concat();
        let table = compare(
            mine.clone(),
            peer(Prover::A, "a.csv", vec![a_main(100_000)]),
        );
        assert_eq!(ratios(&table), ["0.80", "0.80"], "{table}");
        // The same the other way round.
        let table = report_a2::against(
            Prover::A,
            &csv("a.csv", vec![a_main(100_000)]),
            &peer(Prover::A2, "a2.csv", mine),
        );
        assert_eq!(ratios(&table), ["1.25", "1.25"], "{table}");
    }
    // An extended sweep both hold, but on different suites.
    let mine = [base.clone(), vec![own(FriExtended, KbRpoKb5, 10_000)]].concat();
    let theirs = vec![
        a_main(100_000),
        synthetic(Prover::A, FriExtended, KbP2Kb5, POL, 3, 5_000),
    ];
    let table = compare(mine, peer(Prover::A, "a.csv", theirs));
    assert_eq!(ratios(&table), ["0.80", "0.80"], "{table}");
    // A shape sweep on both sides is compared, whatever its name.
    let mine = [base, vec![own(FriShape, KbRpoKb5, 40_000)]].concat();
    let stir = |section, bytes| synthetic(Prover::BStir, section, KbRpoKb5, POL, 3, bytes);
    let theirs = vec![stir(Main, 100_000), stir(StirShape, 50_000)];
    let table = compare(mine, peer(Prover::BStir, "stir.csv", theirs));
    assert_eq!(ratios(&table), ["0.80"; 3], "{table}");
    assert!(table.contains("sections main, shape sweep; suites kb-rpo KB⁵"));
    // Nothing in common: said, no ratio.
    let table = compare(
        vec![own(Main, KbP2Kb5, 90_000)],
        peer(Prover::A, "a.csv", vec![a_main(100_000)]),
    );
    assert!(
        table.contains("Not compared: `a2.csv` and `a.csv` hold no section"),
        "{table}"
    );
    assert!(!table.contains('|'), "{table}");
    // A row one CSV lacks in a cell both hold: said in the ratio's place.
    let mut refused = a_main(1);
    refused.set("status", "infeasible");
    refused.set("bytes_mean", "");
    let table = compare(
        vec![own(Main, KbRpoKb5, 80_000)],
        peer(Prover::A, "a.csv", vec![refused]),
    );
    assert_eq!(ratios(&table), ["no prover A row"; 2], "{table}");
}

/// Next to prover A, whose sweep stops at blowup and final length 128, A2's
/// rows beyond are left out of every ratio; next to B, which widens as A2
/// does, they are compared under their own scope.
#[test]
fn ratios_stay_in_the_range_both_searched() {
    let row = |p, lb, bytes| synthetic(p, Section::FriExtended, SuiteExt::KbRpoKb5, POL, lb, bytes);
    let mine = csv(
        "a2.csv",
        vec![row(Prover::A2, 7, 60_000), row(Prover::A2, 9, 30_000)],
    );
    let a = peer(Prover::A, "a.csv", vec![row(Prover::A, 7, 100_000)]);
    assert_eq!(
        ratios(&report_a2::against(Prover::A2, &mine, &a)),
        ["0.60", "0.60"]
    );
    let b = peer(
        Prover::BFri,
        "b.csv",
        vec![row(Prover::BFri, 7, 80_000), row(Prover::BFri, 9, 40_000)],
    );
    assert_eq!(
        ratios(&report_a2::against(Prover::A2, &mine, &b)),
        ["0.75", "0.75", "0.75"]
    );
}

/// The header names the files the figures were read from, and no other; a
/// CSV that is missing is said to be, in the header and in its comparison's
/// place, where no ratio is printed.
#[test]
fn sources_are_the_files_read() {
    let dir = scratch("sources");
    let row = |p| synthetic(p, Section::Main, SuiteExt::KbRpoKb5, POL, 3, 80_000);
    table::write(&dir.join("my-a2.csv"), &[row(Prover::A2)]).expect("write");
    table::write(&dir.join("my-a.csv"), &[row(Prover::A)]).expect("write");
    let own = Csv::read(&dir.join("my-a2.csv")).expect("A2's CSV");
    let peers =
        [(Prover::A, "my-a.csv"), (Prover::BFri, "my-fri.csv")].map(|(prover, file)| Peer {
            prover,
            csv: Csv::read(&dir.join(file)),
        });
    std::fs::remove_dir_all(&dir).ok();
    let doc = report_a2::markdown(&own, &peers);
    assert!(
        doc.contains(
            "- **Sources.** A2's figures from `my-a2.csv`, prover A's from `my-a.csv`, each from \
             its own run. Not read, so not compared: B-FRI (`my-fri.csv` does not exist)."
        ),
        "{doc}"
    );
    assert!(doc.contains("`my-a2.csv` against `my-a.csv`, over the cells"));
    assert!(doc.contains("### A2 next to B-FRI\n\nNot compared: `my-fri.csv` does not exist.\n"));
    for stem in [
        pq_bench::fast_report::CSV_STEM,
        rows_b::CSV_STEM,
        rows_a2::A2_CSV_STEM,
    ] {
        assert!(!doc.contains(stem), "{stem} was not read");
    }
    for word in ["recommend", "winner", "better"] {
        assert!(!doc.to_lowercase().contains(word), "{word}");
    }
    for title in [
        "## A2's smallest proofs",
        "## Where the bytes go",
        "## Grinding trade-off",
        "## FRI shape sweep",
        "## Extended sweep and frontier",
        "## Model check",
        "## Main matrix",
        "## PoQ",
        "## Baseline",
    ] {
        assert!(doc.contains(title), "{title}");
    }
}

/// A CSV without four-thread times is named, since no proof of it can stand
/// within the budget; with them, nothing is said. The summary prints no
/// undefined median.
#[test]
fn csvs_without_four_thread_times_are_named() {
    let row = |p| synthetic(p, Section::Main, SuiteExt::KbRpoKb5, POL, 3, 80_000);
    let mut untimed = row(Prover::A2);
    for c in ["prove_ms_4t", "within_budget"] {
        untimed.set(c, "");
    }
    let a = [peer(Prover::A, "a.csv", vec![row(Prover::A)])];
    let doc = report_a2::markdown(&csv("a2.csv", vec![untimed]), &a);
    assert!(
        doc.contains("- **No four-thread times** in `a2.csv`: the tables show none"),
        "{doc}"
    );
    assert!(!doc.contains("NaN"), "{doc}");
    let doc = report_a2::markdown(&csv("a2.csv", vec![row(Prover::A2)]), &a);
    assert!(!doc.contains("No four-thread times"), "{doc}");
}

/// Every record of the binary's `--markdown` for A2, on a CSV of the four
/// suites (next to the committed CSVs) and of a mixed suite (next to the
/// CSVs `--peers` names, in `--out`), and A2 as a peer of B's mixed tables.
#[test]
fn a2_markdown_reads_its_peers() {
    let dir = scratch("markdown");
    let dir_str = dir.to_str().expect("a UTF-8 path");
    let write = |stem: &str, records: &[Record]| {
        table::write(&dir.join(format!("{stem}.csv")), records).expect("write the CSV");
    };
    let main = |p, se, bytes| synthetic(p, Section::Main, se, POL, 3, bytes);
    write("four", &[main(Prover::A2, SuiteExt::KbRpoKb5, 80_000)]);
    let run = |args: &[&str]| {
        let mut all = vec!["--markdown", "--out", dir_str];
        all.extend(args);
        matrix(&all)
    };
    let out = run(&["--prover", "a2", "--csv", "four"]);
    assert!(out.status.success(), "{out:?}");
    let (stdout, _) = text(&out);
    for stem in [
        pq_bench::fast_report::CSV_STEM,
        rows_b::CSV_STEM,
        pq_bench::rows_stir::STIR_CSV_STEM,
        pq_bench::rows_whir::WHIR_CSV_STEM,
    ] {
        assert!(
            stdout.contains(&format!("`four.csv` against `{stem}.csv`")),
            "{stem}"
        );
    }
    assert!(!stdout.contains("## Against the parent suites"));
    // A missing CSV of its own, and --peers on the four suites: status 2.
    for (args, error) in [
        (&["--csv", "absent"][..], "`absent.csv` does not exist"),
        (
            &["--csv", "four", "--peers", "a=four"],
            "holds no mixed suite's row",
        ),
    ] {
        let mut all = vec!["--prover", "a2"];
        all.extend(args);
        let out = run(&all);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        let (stdout, stderr) = text(&out);
        assert!(stderr.contains(error) && stdout.is_empty(), "{stderr}");
    }

    let mixed = SuiteExt::KbRpoP2Kb5;
    write("mix-a2", &[main(Prover::A2, mixed, 80_000)]);
    write("mix-a", &[main(Prover::A, mixed, 100_000)]);
    write("mix-fri", &[main(Prover::BFri, mixed, 64_000)]);
    write("mix-whir", &[main(Prover::BWhir, mixed, 50_000)]);
    let out = run(&[
        "--prover",
        "a2",
        "--csv",
        "mix-a2",
        "--peers",
        "a=mix-a,b-fri=absent,b-whir=mix-whir",
    ]);
    assert!(out.status.success(), "{out:?}");
    let (stdout, _) = text(&out);
    let part = |title: &str| -> &str {
        let at = stdout
            .find(title)
            .unwrap_or_else(|| panic!("{title}: {stdout}"));
        let rest = &stdout[at + title.len()..];
        &rest[..rest
            .find("\n## ")
            .into_iter()
            .chain(rest.find("\n### "))
            .min()
            .unwrap_or(rest.len())]
    };
    assert_eq!(ratios(part("### A2 next to prover A\n")), ["0.80"; 2]);
    assert_eq!(ratios(part("### A2 next to B-WHIR\n")), ["1.60"; 3]);
    assert!(part("### A2 next to B-FRI\n").contains("Not compared: `absent.csv` does not exist."));
    assert!(
        part("### A2 next to B-STIR\n")
            .contains("Not compared: no CSV of the same suites named, `--peers b-stir=<stem>`.")
    );
    let parents = part("## Against the parent suites\n");
    let own = format!("{}.csv", rows_a2::A2_CSV_STEM);
    assert!(parents.contains(&own), "{parents}");
    let exists = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/benchmarks")
        .join(&own)
        .exists();
    assert_eq!(parents.contains("does not exist"), !exists, "{parents}");
    // With a CSV of the four suites, both parents tables, and its name.
    let four = Csv {
        file: "my-four.csv".into(),
        records: [SuiteExt::KbRpoKb5, SuiteExt::KbP2Kb5]
            .map(|se| main(Prover::A2, se, 100_000))
            .to_vec(),
    };
    let section = report_a2::parents(&[main(Prover::A2, mixed, 80_000)], &Ok(four));
    assert!(section.contains("`my-four.csv`"), "{section}");
    assert!(section.contains("### Smallest within the wallet budget\n"));
    assert!(section.contains("### Same parameters\n"));
    for parent in ["kb-rpo KB⁵", "kb-p2 KB⁵"] {
        let row = format!("| PoL | kb-rpo-p2 KB⁵ | conjectured | {parent} |");
        let row = section
            .lines()
            .find(|l| l.starts_with(&row))
            .expect("a row");
        assert!(row.contains("| 0.80 | main | "), "{row}");
    }
    let out = run(&["--prover", "a2", "--csv", "mix-a2", "--peers", "a2=mix-a2"]);
    assert_eq!(out.status.code(), Some(2));

    // A2 as a peer of the others' mixed tables: one more section.
    let fri = ["--prover", "b-fri", "--csv", "mix-fri", "--peers"];
    let without = run(&[&fri[..], &["a=mix-a"]].concat());
    let with = run(&[&fri[..], &["a=mix-a,a2=mix-a2"]].concat());
    assert!(
        without.status.success() && with.status.success(),
        "{with:?}"
    );
    let (without, with) = (text(&without).0, text(&with).0);
    assert!(!without.contains("prover A2"));
    let (before, section) = with
        .split_once("## Next to prover A2\n")
        .expect("the A2 section");
    assert_eq!(ratios(section), ["0.80"; 3], "{section}");
    assert!(section.contains("`mix-fri.csv` against `mix-a2.csv`"));
    assert!(before.contains("a2: `mix-a2.csv`"));
    let out = run(&[&fri[..], &["a=mix-a,a2=absent"]].concat());
    assert_eq!(out.status.code(), Some(2));
    assert!(text(&out).0.is_empty());
    std::fs::remove_dir_all(&dir).ok();
}

/// `--markdown` refuses a flag the prover's tables do not use, with status 2
/// and nothing printed, rather than ignoring it.
#[test]
fn markdown_refuses_flags_its_tables_do_not_use() {
    for (prover, flags) in [
        ("a", &["--fri-recheck", "--stir-recheck"][..]),
        ("a2", &["--before", "--fri-recheck", "--stir-recheck"]),
        ("b-fri", &["--before", "--fri-recheck", "--stir-recheck"]),
        ("b-stir", &["--before", "--stir-recheck"]),
        ("b-whir", &["--before"]),
    ] {
        for flag in flags {
            let out = matrix(&["--prover", prover, "--markdown", flag, "any.csv"]);
            assert_eq!(out.status.code(), Some(2), "{prover} {flag}");
            let (stdout, stderr) = text(&out);
            let error = format!("{flag}: not used by the tables of {prover} ");
            assert!(stderr.contains(&error), "{prover} {flag}: {stderr}");
            assert!(stdout.is_empty(), "{prover} {flag}");
        }
    }
    // Prover A's document of the AIR of version 1 has no re-pin tables.
    let out = matrix(&[
        "--markdown",
        "--csv",
        "2026-12-09-prover-a-matrix",
        "--before",
        "any.csv",
    ]);
    assert_eq!(out.status.code(), Some(2));
    let (stdout, stderr) = text(&out);
    assert!(
        stderr.contains("--before: not used by the tables of 2026-12-09-prover-a-matrix"),
        "{stderr}"
    );
    assert!(stdout.is_empty());
}

/// A2 leaves the other provers' rows alone: B's instances and A's specs do
/// not name it, and its keys never parse as another prover's.
#[test]
fn a2_keys_are_its_own() {
    let a = rows::main_specs(&SuiteExt::ALL, QUERY_POW, MAX_GRINDING);
    let a2 = rows_a2::main_specs(&SuiteExt::ALL, QUERY_POW, MAX_GRINDING);
    for (a, a2) in a.iter().zip(&a2) {
        assert_eq!(a2.key(), format!("a2|{}", a.key()));
        assert_eq!(Spec::from_key(&a.key()).map(|s| s.prover), Some(Prover::A));
    }
    let instances = BInstances::build();
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        rows_b::evaluate(&a2[0], instances.get(a2[0].suite_ext, a2[0].statement))
    }));
    assert!(refused.is_err(), "an A2 spec is not prover B's");
}

/// Each comparison states what each side searched, from the sweeps' own
/// grids: the shapes per cell of the shape sweep and their axes, the
/// extended sweep's, what is measured of them, and whether a frontier is.
#[test]
fn comparisons_state_each_search() {
    let row = |p| synthetic(p, Section::Main, SuiteExt::KbRpoKb5, POL, 3, 80_000);
    let own = csv("a2.csv", vec![row(Prover::A2)]);
    let table = |p| report_a2::against(Prover::A2, &own, &peer(p, "peer.csv", vec![row(p)]));
    let search = |table: &str, name: &str| -> String {
        table
            .lines()
            .find(|l| l.starts_with(&format!("- **Search, {name}.**")))
            .unwrap_or_else(|| panic!("{name}'s search: {table}"))
            .to_string()
    };
    let holds = |line: &str, parts: &[&str]| {
        for part in parts {
            assert!(line.contains(part), "{part}: {line}");
        }
    };
    let frontier = "a frontier pass measures";
    let a = table(Prover::A);
    holds(
        &search(&a, "A2"),
        &[
            "120 shapes per cell (arity 2, 4, 8, 16; final length 1, 2, 4, 8, 16, 32; cap height 0, 1, 2, 3, 4; no input coset leaves; powers batching)",
            "blowup 2, 4, 8, 16, 32, 64, 128; final length 1, 2, 4, 8, 16, 32, 64, 128; both widened up to 1024",
            "the 3 shapes of each cell",
            frontier,
        ],
    );
    let line = search(&a, "prover A");
    holds(
        &line,
        &[
            "120 shapes per cell",
            "blowup 2, 4, 8, 16, 32, 64, 128; final length 32, 64, 128; not widened; arity 8, 16;",
            "the 3 shapes of each cell",
            "no frontier pass",
        ],
    );
    assert!(!line.contains(frontier), "{line}");
    for (prover, name, parts) in [
        (
            Prover::BFri,
            "B-FRI",
            [
                "480 shapes per cell (arity 2, 4, 8, 16;",
                "with and without input coset leaves; independent and powers batching",
            ],
        ),
        (
            Prover::BStir,
            "B-STIR",
            [
                "840 shapes per cell (first fold 2, 4, 8, 16; later folds 4, 8, 16; final length 1, 2, 4, 8, 16, 32, 64;",
                "input leaves the first fold's cosets; independent and powers batching",
            ],
        ),
        (
            Prover::BWhir,
            "B-WHIR",
            [
                "1280 shapes per cell (first fold 2, 4, 8, 16; later folds 2, 4, 8, 16; final length 1, 2, 4, 8, 16, 32, 64, 128;",
                "input leaves the first fold's cosets; independent and powers batching",
            ],
        ),
    ] {
        let table = table(prover);
        holds(&search(&table, name), &parts);
        holds(
            &search(&table, name),
            &["both widened up to 1024", frontier],
        );
        holds(&search(&table, "A2"), &["120 shapes per cell", frontier]);
    }
    let doc = report_a2::markdown(&own, &[]);
    assert!(
        !doc.to_lowercase().contains("like for like"),
        "the searches differ"
    );
    assert!(doc.contains("- **Times.** The provers' timers do not cover the same work."));
    // Where the sweeps sat is read from the CSVs: the shape sweep's blowups,
    // the extended sweep's suites.
    for (prover, name, stem) in COMMITTED {
        let csv = committed(stem);
        let of = |sweep: &str| -> Vec<&Record> {
            csv.records
                .iter()
                .filter(|r| role(r) == sweep && r.get("status") == "feasible")
                .filter(|r| !r.get("bytes_mean").is_empty())
                .collect()
        };
        let shape = of("shape sweep");
        let blowups: BTreeSet<u32> = shape
            .iter()
            .map(|r| 1 << r.get("log_blowup").parse::<u32>().expect("a blowup"))
            .collect();
        let blowups: Vec<String> = blowups.iter().map(u32::to_string).collect();
        let extended = of("extended sweep");
        let suites: BTreeSet<String> = extended.iter().map(|r| suite(r)).collect();
        let own = Peer {
            prover,
            csv: Ok(csv.clone()),
        };
        let table = report_a2::against(prover, &csv, &own);
        let line = search(&table, name);
        let (shape, extended) = (shape.len(), extended.len());
        holds(
            &line,
            &[
                &format!(
                    "{shape} measured rows of the shape sweep (blowup {}) and {extended} of the extended sweep (",
                    blowups.join(", ")
                ),
                "Shape sweep, at the blowup of each cell's smallest main row:",
                "Extended sweep, per statement and regime on the suite and extension with the fewest expected bytes and the best Goldilocks one:",
            ],
        );
        for suite in &suites {
            let place = line
                .rsplit_once("of the extended sweep (")
                .expect("the suites")
                .1;
            assert!(place.contains(suite.as_str()), "{suite}: {line}");
        }
    }
}

/// What pairing leaves out is named, by section, suite and extension, regime
/// and statement, on each side, with its rows.
#[test]
fn cells_left_out_are_named() {
    use Section::{FriExtended, Main, WhirExtended};
    use SuiteExt::{KbP2Kb5, KbRpoKb5, KbRpoKb8};
    let jb = |st| (st, Regime::ProvenJb);
    let a2 = |section, se, cell| synthetic(Prover::A2, section, se, cell, 3, 80_000);
    let whir = |section, se, cell| synthetic(Prover::BWhir, section, se, cell, 3, 80_000);
    let mine = vec![
        a2(Main, KbRpoKb5, POL),
        a2(FriExtended, KbRpoKb5, jb(Statement::Pol)),
        a2(FriExtended, KbRpoKb5, jb(Statement::ZkTransfer)),
        a2(FriExtended, KbRpoKb5, POL),
        a2(Main, KbP2Kb5, POL),
    ];
    let theirs = vec![
        whir(Main, KbRpoKb5, POL),
        whir(WhirExtended, KbRpoKb8, jb(Statement::Pol)),
    ];
    let table = report_a2::against(
        Prover::A2,
        &csv("a2.csv", mine),
        &peer(Prover::BWhir, "whir.csv", theirs),
    );
    for line in [
        "- A2, 4 rows: extended sweep: kb-rpo KB⁵ proven-JB (ZKTransfer, PoL), conjectured (PoL); main: kb-p2 KB⁵ conjectured (PoL).",
        "- B-WHIR, 1 row: extended sweep: kb-rpo KB⁸ proven-JB (PoL).",
    ] {
        assert!(table.lines().any(|l| l == line), "{line}\n{table}");
    }
    // Nothing left out: said.
    let table = report_a2::against(
        Prover::A2,
        &csv("a2.csv", vec![a2(Main, KbRpoKb5, POL)]),
        &peer(Prover::BWhir, "whir.csv", vec![whir(Main, KbRpoKb5, POL)]),
    );
    assert!(table.lines().any(|l| l == "- A2: nothing."), "{table}");
    assert!(table.lines().any(|l| l == "- B-WHIR: nothing."), "{table}");
}

/// A prover's smaller proof that pairing leaves out stands next to its
/// paired one, labelled, on either side and in both tables; it enters no
/// ratio, and without one nothing is added.
#[test]
fn smaller_unpaired_proofs_are_shown() {
    use Section::{Main, StirExtended, StirShape};
    let se = SuiteExt::KbRpoKb5;
    let a2 = |bytes| synthetic(Prover::A2, Main, se, POL, 3, bytes);
    let stir = |section, lb, bytes| synthetic(Prover::BStir, section, se, POL, lb, bytes);
    let table = report_a2::against(
        Prover::A2,
        &csv("a2.csv", vec![a2(80_000)]),
        &peer(
            Prover::BStir,
            "stir.csv",
            vec![
                stir(Main, 3, 100_000),
                stir(StirShape, 3, 70_000),
                stir(StirExtended, 9, 40_000),
            ],
        ),
    );
    assert_eq!(ratios(&table), ["0.80"; 3], "{table}");
    let row = ("PoL", "conjectured");
    let g = |x: f64| pq_bench::report::group(x);
    assert_eq!(
        column(&table, row, "bytes", 0),
        vec![format!("**{}**", g(80_000.0)); 3]
    );
    let with = |x: f64, what: &str| {
        format!(
            "**{}** (not paired: {}, {what} on kb-rpo KB⁵)",
            g(100_000.0),
            g(x)
        )
    };
    assert_eq!(
        column(&table, row, "bytes", 1),
        [
            with(70_000.0, "shape sweep"),
            with(40_000.0, "extended sweep"),
            with(40_000.0, "extended sweep"),
        ]
    );
    let cell = format!("{} (not paired: {})", g(100_000.0), g(70_000.0));
    assert!(
        table.contains(&format!("| {} | {cell} | 0.80 |", g(80_000.0))),
        "{table}"
    );
    assert!(table.contains("“Not paired”"), "{table}");
    // Next to prover A, within the budget, a smaller A2 proof beyond the
    // range A searched is shown too.
    let a = peer(
        Prover::A,
        "a.csv",
        vec![synthetic(Prover::A, Main, se, POL, 3, 100_000)],
    );
    let far = synthetic(Prover::A2, Main, se, POL, 9, 30_000);
    let table = report_a2::against(Prover::A2, &csv("a2.csv", vec![a2(80_000), far]), &a);
    assert_eq!(ratios(&table), ["0.80"; 2], "{table}");
    assert_eq!(
        column(&table, row, "bytes", 0),
        [
            format!("**{}**", g(80_000.0)),
            format!(
                "**{}** (beyond 128: {}, main on kb-rpo KB⁵)",
                g(80_000.0),
                g(30_000.0)
            ),
        ]
    );
}

/// A figure that only a frontier pass measured says so on its row, and next
/// to prover A, which has none, a second ratio leaves such rows out. On
/// B-FRI's committed CSV, whose extended sweep and frontier A2's follow, the
/// rows named are those outside the three smallest shapes by the size model
/// of their cell.
#[test]
fn frontier_rows_are_marked_next_to_prover_a() {
    let (fri, a) = (
        committed(rows_b::CSV_STEM),
        committed(pq_bench::fast_report::CSV_STEM),
    );
    let frontier = frontier_keys(&fri.records);
    assert!(frontier.len() > 20, "{} frontier rows", frontier.len());
    let peer_a = Peer {
        prover: Prover::A,
        csv: Ok(a.clone()),
    };
    let table = report_a2::against(Prover::BFri, &fri, &peer_a);
    assert!(
        table.contains(&format!(
            "{} of them by the frontier pass alone",
            frontier.len()
        )),
        "{table}"
    );
    // The paired CSVs, recomputed here.
    let [own, theirs] = report_a2::paired(&fri.records, &a.records);
    let in_range =
        |r: &&Record| r.num("log_blowup") <= Some(7.0) && r.num("log_final") <= Some(7.0);
    let mut marked = 0;
    for statement in ["ZKTransfer", "PoL"] {
        for regime in ["proven-UDR", "proven-JB", "conjectured"] {
            let smallest = |rows: &[Record], keep: &dyn Fn(&Record) -> bool| -> (f64, String) {
                rows.iter()
                    .filter(|r| {
                        r.get("statement") == statement
                            && r.get("regime") == regime
                            && r.get("status") == "feasible"
                            && r.num("bytes_mean").is_some()
                    })
                    .filter(in_range)
                    .filter(|r| keep(r))
                    .map(|r| (r.num("bytes_mean").expect("bytes"), r.get("key")))
                    .min_by(|a, b| a.0.total_cmp(&b.0))
                    .expect("a row")
            };
            let within = |r: &Record| r.get("within_budget") == "true";
            let expected: Vec<(bool, String, String)> = [false, true]
                .into_iter()
                .map(|budget| {
                    let keep = |r: &Record| !budget || within(r);
                    let (b, key) = smallest(&own, &keep);
                    let (bare, _) =
                        smallest(&own, &|r| keep(r) && !frontier.contains(&r.get("key")));
                    let (a, _) = smallest(&theirs, &keep);
                    let ratio = |x: f64| format!("{:.2}", x / a);
                    (frontier.contains(&key), ratio(b), ratio(bare))
                })
                .collect();
            let row = (statement, regime);
            let names = column(&table, row, "B-FRI", 0);
            let ratio = column(&table, row, "B-FRI / prover A bytes", 0);
            let bare = column(
                &table,
                row,
                "B-FRI / prover A bytes, without frontier rows",
                0,
            );
            for (i, (is_frontier, with, without)) in expected.into_iter().enumerate() {
                assert_eq!(
                    names[i].ends_with(" (frontier row)"),
                    is_frontier,
                    "{row:?}"
                );
                assert_eq!((&ratio[i], &bare[i]), (&with, &without), "{row:?}");
                marked += usize::from(is_frontier);
            }
        }
    }
    assert!(marked > 0, "a headline figure comes from the frontier");
    let lean = "The ratio without frontier rows can lean the other way, towards prover A: where the 3 smallest shapes of a cell of B-FRI's extended sweep lie above 128, it leaves B-FRI no row of that cell, while prover A keeps its own.";
    assert!(table.contains(lean), "{table}");
    // Prover A's rows are never marked, and next to B, which has a frontier
    // pass too, there is no second ratio.
    assert!(!column(&table, ("PoL", "conjectured"), "prover A", 0)[0].contains("frontier"));
    let same = Peer {
        prover: Prover::BFri,
        csv: Ok(fri.clone()),
    };
    let table = report_a2::against(Prover::A2, &fri, &same);
    assert!(!table.contains("without frontier rows"));
    // Its frontier rows are marked all the same, in both tables.
    for first in ["| smallest", "| statement | suite"] {
        let rows = rows_from(&table, first);
        assert!(
            rows.iter().flatten().any(|c| c.contains("(frontier row)")),
            "{first}: {table}"
        );
    }
}

/// The committed CSVs: each prover, its name in the tables and its CSV's stem.
const COMMITTED: [(Prover, &str, &str); 4] = [
    (Prover::A, "prover A", pq_bench::fast_report::CSV_STEM),
    (Prover::BFri, "B-FRI", rows_b::CSV_STEM),
    (Prover::BStir, "B-STIR", pq_bench::rows_stir::STIR_CSV_STEM),
    (Prover::BWhir, "B-WHIR", pq_bench::rows_whir::WHIR_CSV_STEM),
];

/// A committed CSV.
fn committed(stem: &str) -> Csv {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks");
    Csv::read(&dir.join(format!("{stem}.csv"))).expect("a committed CSV")
}

/// The section of `r`, the provers' sweeps of one kind under one name.
fn role(r: &Record) -> String {
    match r.get("section").as_str() {
        "fri-shape" | "stir-shape" | "whir-shape" => "shape sweep".to_string(),
        "fri-extended" | "stir-extended" | "whir-extended" => "extended sweep".to_string(),
        section => section.to_string(),
    }
}

/// The suite and extension of `r`, as the tables name them.
fn suite(r: &Record) -> String {
    format!(
        "{} {}",
        r.get("suite"),
        pq_bench::report::ext_label(&r.get("ext"))
    )
}

/// The keys of the rows of `records` (a CSV of a prover with a frontier pass)
/// that only that pass measured: in each cell of the extended sweep, those
/// outside its three smallest shapes by the size model.
fn frontier_keys(records: &[Record]) -> BTreeSet<String> {
    let mut cells: BTreeMap<[String; 4], Vec<&Record>> = BTreeMap::new();
    for r in records {
        if role(r) == "extended sweep" && r.get("status") == "feasible" {
            let cell = ["statement", "regime", "suite", "ext"].map(|c| r.get(c));
            cells.entry(cell).or_default().push(r);
        }
    }
    let mut frontier = BTreeSet::new();
    for rows in cells.values_mut() {
        rows.sort_by(|a, b| {
            let m = |r: &Record| r.num("model_bytes").expect("a model");
            m(a).total_cmp(&m(b))
        });
        for r in &rows[rows::TOP..] {
            assert!(r.num("log_blowup") <= Some(7.0) && r.num("log_final") <= Some(7.0));
            frontier.insert(r.get("key"));
        }
    }
    frontier
}

/// The cells of the table rows of `doc` that start with `first`.
fn rows_from<'a>(doc: &'a str, first: &str) -> Vec<Vec<&'a str>> {
    doc.lines()
        .skip_while(|l| !l.starts_with(first))
        .skip(2)
        .take_while(|l| l.starts_with('|'))
        .map(|l| l.trim_matches('|').split('|').map(str::trim).collect())
        .collect()
}

/// In a cell both CSVs hold, a proof with a final length of 512 is paired:
/// next to a B prover, which searched as far, it enters the budget's ratio
/// in both tables and carries no label; next to prover A, which did not, the
/// ratio stays within 128 and the proof stands next to it as beyond 128.
#[test]
fn paired_proofs_beyond_128_are_not_called_unpaired() {
    let se = SuiteExt::KbRpoKb5;
    let row = |p, section, log_final: usize, bytes| {
        let mut r = synthetic(p, section, se, POL, 3, bytes);
        r.set("log_final", log_final.to_string());
        r
    };
    let rows = |p, section| vec![row(p, section, 7, 80_000), row(p, section, 9, 60_000)];
    let mine = csv("a2.csv", rows(Prover::A2, Section::FriExtended));
    let g = |x: f64| pq_bench::report::group(x);
    let (near, far) = (g(80_000.0), g(60_000.0));
    for (prover, section) in [
        (Prover::BFri, Section::FriExtended),
        (Prover::BStir, Section::StirExtended),
        (Prover::BWhir, Section::WhirExtended),
    ] {
        let theirs = peer(prover, "b.csv", rows(prover, section));
        let table = report_a2::against(Prover::A2, &mine, &theirs);
        assert!(table.contains("- A2: nothing."), "{table}");
        assert!(!table.contains("(not paired:"), "{table}");
        assert!(!table.contains("beyond 128"), "{table}");
        let per_suite = rows_from(&table, "| statement | suite");
        let row = per_suite
            .iter()
            .find(|r| r[0] == "PoL" && r[2] == "conjectured")
            .expect("the row");
        assert_eq!(
            row[3..],
            [&near, &near, "1.00", &far, &far, "1.00"],
            "{table}"
        );
        assert_eq!(
            column(&table, ("PoL", "conjectured"), "bytes", 0),
            [&near, &far, &far].map(|x| format!("**{x}**"))
        );
    }
    let a = peer(
        Prover::A,
        "a.csv",
        vec![row(Prover::A, Section::FriExtended, 7, 100_000)],
    );
    let table = report_a2::against(Prover::A2, &mine, &a);
    assert!(!table.contains("(not paired:"), "{table}");
    assert_eq!(ratios(&table), ["0.80"; 2], "{table}");
    assert_eq!(
        column(&table, ("PoL", "conjectured"), "bytes", 0),
        [
            format!("**{near}**"),
            format!("**{near}** (beyond 128: {far}, extended sweep on kb-rpo KB⁵)"),
        ]
    );
    let per_suite = rows_from(&table, "| statement | suite");
    let row = per_suite
        .iter()
        .find(|r| r[0] == "PoL" && r[2] == "conjectured")
        .expect("the row");
    assert_eq!(row[3], near);
    assert_eq!(row[6], format!("{near} (beyond 128: {far})"));
    assert!(table.contains("“Beyond 128”"), "{table}");
}

/// On the committed CSVs, for every pair of provers: each figure labelled
/// "not paired" is of a cell only its prover's CSV holds, and each labelled
/// "beyond 128", found next to prover A only, of a cell both hold, at a
/// blowup or final length above 128; each figure of either label that only a
/// frontier pass measured says so.
#[test]
fn unpaired_figures_are_of_cells_one_csv_holds() {
    let committed = COMMITTED.map(|(prover, _, stem)| {
        let csv = committed(stem);
        let frontier = if prover == Prover::A {
            BTreeSet::new()
        } else {
            frontier_keys(&csv.records)
        };
        (prover, csv, frontier)
    });
    let cell = |r: &Record| {
        let axes = ["statement", "regime", "suite", "ext"].map(|c| r.get(c));
        (role(r), axes)
    };
    let beyond = |r: &Record| r.num("log_blowup") > Some(7.0) || r.num("log_final") > Some(7.0);
    let (mut unpaired, mut far, mut marked) = (0, 0, 0);
    for (p, mine, my_frontier) in &committed {
        for (q, theirs, their_frontier) in committed.iter().filter(|(q, ..)| q != p) {
            let theirs = Peer {
                prover: *q,
                csv: Ok(theirs.clone()),
            };
            let doc = report_a2::against(*p, mine, &theirs);
            let theirs = theirs.csv.expect("read");
            let next_to_a = [*p, *q].contains(&Prover::A);
            // The figures of a table cell after `label`, up to the next.
            let labelled = |shown: &str, label: &str| -> Option<String> {
                let rest = shown.split_once(&format!("{label}: "))?.1;
                let end = rest.find([';', ')']).expect("a closed note");
                Some(rest[..end].to_string())
            };
            let mut check =
                |shown: &str, side: usize, statement: &str, regime: &str, of: Option<&str>| {
                    let ([own, other], frontier) = if side == 0 {
                        ([mine, &theirs], my_frontier)
                    } else {
                        ([&theirs, mine], their_frontier)
                    };
                    let held: BTreeSet<_> = other.records.iter().map(cell).collect();
                    for label in ["not paired", "beyond 128"] {
                        let Some(note) = labelled(shown, label) else {
                            continue;
                        };
                        // "<bytes>, <section> on <suite>" or "<bytes>",
                        // then ", frontier row".
                        let (note, mark) = match note.strip_suffix(", frontier row") {
                            Some(note) => (note, true),
                            None => (note.as_str(), false),
                        };
                        let (bytes, place) = match note.split_once(", ") {
                            Some((bytes, place)) => (bytes, place.split_once(" on ")),
                            None => (note, None),
                        };
                        let figures: Vec<&Record> = own
                            .records
                            .iter()
                            .filter(|r| {
                                r.get("statement") == statement
                                    && r.get("regime") == regime
                                    && r.num("bytes_mean")
                                        .is_some_and(|b| pq_bench::report::group(b) == bytes)
                                    && of.is_none_or(|of| suite(r) == of)
                                    && place.is_none_or(|(s, on)| role(r) == s && suite(r) == on)
                            })
                            .collect();
                        let what = format!("{p:?} next to {q:?}, {statement} {regime}: {shown}");
                        assert!(!figures.is_empty(), "{what}");
                        // The figure shown is the first of equals.
                        assert_eq!(mark, frontier.contains(&figures[0].get("key")), "{what}");
                        marked += usize::from(mark);
                        for r in figures {
                            let both = held.contains(&cell(r));
                            if label == "not paired" {
                                assert!(!both, "{what}: a cell both hold");
                                unpaired += 1;
                            } else {
                                assert!(both && beyond(r) && next_to_a, "{what}");
                                far += 1;
                            }
                        }
                    }
                };
            for row in rows_from(&doc, "| smallest") {
                check(row[4], 0, row[1], row[2], None);
                check(row[7], 1, row[1], row[2], None);
            }
            for row in rows_from(&doc, "| statement | suite") {
                for (at, side) in [(3, 0), (4, 1), (6, 0), (7, 1)] {
                    check(row[at], side, row[0], row[2], Some(row[1]));
                }
            }
        }
    }
    assert!(
        unpaired > 0 && far > 0 && marked > 0,
        "{unpaired} unpaired, {far} beyond 128, {marked} of a frontier pass"
    );
}
