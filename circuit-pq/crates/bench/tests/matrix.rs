//! The benchmark matrix's row sets and figures.
//!
//! - The row set is the benchmark matrix less security review §4.7's
//!   forbidden rows, by construction: every axis value is listed here, and
//!   none of the forbidden configurations can be expressed (no GL² or KB⁴, no
//!   other proof hash than the suite's proof permutation, grinding per site).
//! - Every reported figure is `pq-security`'s: each row's CSV record is
//!   compared with a fresh `assess` of its configuration.
//! - A proof of one row per suite, extension and regime verifies with a key
//!   rebuilt from the circuit (release only: it proves).

use std::collections::BTreeSet;

use pq_bench::rows::{self, GRINDING_BUDGETS, LOG_BLOWUPS, MAX_GRINDING, QUERY_POW};
use pq_bench::spec::Prover;
use pq_bench::table::{self, Csv, Record};
use pq_bench::{Instances, Row, Section, Spec, Statement, Status, SuiteExt, measure};
use pq_prover::{BulkRng, ZkParams};
use pq_prover_b::Batching;
use pq_security::size::size;
use pq_security::{
    BaseField, Extension, FriShape, HashConfig, Instance, Regime, TARGET_BITS, ZkShape, assess,
};

/// The suites and extensions of a `matrix` run without `--suites`: the row
/// sets of the committed CSVs.
const DEFAULT: &[SuiteExt] = &SuiteExt::ALL;

fn main_spec(st: Statement, se: SuiteExt, regime: Regime, log_blowup: usize) -> Spec {
    Spec {
        section: Section::Main,
        statement: st,
        suite_ext: se,
        regime: Some(regime),
        log_blowup,
        log_arity: 1,
        log_final: 0,
        cap: 0,
        query_pow: QUERY_POW,
        max_grinding: MAX_GRINDING,
        prover: Prover::A,
        batching: Batching::Powers,
        coset_leaves: false,
        log_first_folding: 0,
    }
}

/// The checks every row must pass whatever its section.
fn check_row(row: &Row) {
    let se = row.spec.suite_ext;
    // §4.7 items 2 and 4: GL³, GL⁵, KB⁵, KB⁸ only.
    assert!(
        [
            Extension::GL3,
            Extension::GL5,
            Extension::KB5,
            Extension::KB8
        ]
        .contains(&se.ext()),
        "{:?}",
        row.spec
    );
    // §4.7 item 6: the suite's own proof hash, never Plonky3's KB example
    // (W = 2D); its hash term reaches 128.
    let hash = se.hash();
    assert_ne!(hash, HashConfig::plonky3_koalabear_example());
    assert!(hash.compression_fixed_lanes > 0);
    assert!(hash.hash_term().expect("a hash term").bits >= TARGET_BITS);
    match &row.status {
        Status::Feasible => {
            let regime = row.spec.regime.expect("a regime");
            let fri = row.fri.expect("a configuration");
            let report = &row.reports[Regime::ALL.iter().position(|r| *r == regime).unwrap()];
            assert!(report.passes_128, "{:?}", row.spec);
            // Feasible means D4 and the salt check too, not soundness alone.
            assert!(report.zk.passes_128 && report.zk.salts_ok, "{:?}", row.spec);
            assert!(
                report.zk.salt_bits >= TARGET_BITS + report.zk.log2_leaves,
                "{:?}",
                row.spec
            );
            // §4.7 item 7: grinding per site; the query site is the budget,
            // every other site within the cap.
            assert_eq!(fri.grinding.query, row.spec.query_pow);
            let others = [
                fri.grinding.lookup,
                fri.grinding.ood,
                fri.grinding.batch,
                fri.grinding.commit_per_round,
            ];
            assert!(
                others.iter().all(|&g| g <= row.spec.max_grinding),
                "{:?}",
                row.spec
            );
            if regime == Regime::ProvenJb {
                assert!(report.m.is_some(), "proven-JB carries its m");
            }
            assert!(row.model.is_some());
        }
        Status::Baseline => {
            assert!(row.spec.regime.is_none());
            assert_eq!(
                row.params().expect("parameters"),
                ZkParams::baseline(se.ext().degree)
            );
        }
        Status::Infeasible(reason) => assert!(!reason.is_empty(), "{:?}", row.spec),
        Status::Unbuildable(_) => panic!("the calculator never marks a row unbuildable"),
    }
}

#[test]
fn main_row_set_is_the_matrix() {
    let instances = Instances::build();
    let main = rows::main_rows(&instances, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut expected = BTreeSet::new();
    for st in [Statement::ZkTransfer, Statement::Pol] {
        for se in SuiteExt::ALL {
            for regime in Regime::ALL {
                for lb in [1, 2, 3, 4, 5] {
                    expected.insert(main_spec(st, se, regime, lb));
                }
            }
        }
    }
    assert_eq!(LOG_BLOWUPS, [1, 2, 3, 4, 5]);
    let got: BTreeSet<Spec> = main.iter().map(|r| r.spec).collect();
    assert_eq!(got.len(), main.len(), "no duplicate row");
    assert_eq!(got, expected);
    assert_eq!(main.len(), 2 * 8 * 3 * 5);
    for row in &main {
        check_row(row);
    }
    // The extension decides feasibility, not the suite's columns alone:
    // conjectured at ρ = 1/8 is 38 queries everywhere (security review §4.3)
    // but on GL³, 39 under calculator v2's composed target (the hash term
    // added to the algebraic level, not taken in the minimum).
    for se in SuiteExt::ALL {
        let row = main
            .iter()
            .find(|r| r.spec == main_spec(Statement::Pol, se, Regime::Conjectured, 3))
            .unwrap();
        assert_eq!(row.status, Status::Feasible, "{se:?}");
        let queries = if se.ext() == Extension::GL3 { 39 } else { 38 };
        assert_eq!(row.fri.unwrap().num_queries, queries, "{se:?}");
    }
}

#[test]
fn poq_baseline_and_grinding_row_sets() {
    // The row sets of the committed matrix: its AIR (version 1).
    let instances = Instances::air_v1();
    let main = rows::main_rows(&instances, DEFAULT, QUERY_POW, MAX_GRINDING);

    // PoQ: the three roles at one configuration per regime, the smallest of
    // the main matrix's shape for the PoQ circuit.
    let poq = rows::poq_rows(&instances, DEFAULT);
    assert_eq!(poq.len(), 9);
    for regime in Regime::ALL {
        let roles: Vec<&Row> = poq
            .iter()
            .filter(|r| r.spec.regime == Some(regime))
            .collect();
        assert_eq!(
            roles.iter().map(|r| r.spec.statement).collect::<Vec<_>>(),
            Statement::POQ
        );
        let spec = roles[0].spec;
        assert!(roles.iter().all(|r| Spec {
            statement: spec.statement,
            ..r.spec
        } == spec));
        assert_eq!(spec.section, Section::Poq);
        // No other main-shape configuration of PoQ is smaller.
        for se in SuiteExt::ALL {
            for lb in LOG_BLOWUPS {
                let other = pq_bench::evaluate(
                    &Spec {
                        suite_ext: se,
                        log_blowup: lb,
                        ..spec
                    },
                    instances.get(se, Statement::PoqCore),
                );
                if other.status == Status::Feasible {
                    assert!(other.model_bytes() >= roles[0].model_bytes());
                }
            }
        }
    }
    for row in &poq {
        assert_eq!(row.status, Status::Feasible);
        check_row(row);
    }

    // The baseline: every statement, suite and extension at the non-ZK baseline's
    // parameters.
    let baseline = rows::baseline_rows(&instances, DEFAULT);
    assert_eq!(baseline.len(), 5 * 8);
    let pairs: BTreeSet<(Statement, SuiteExt)> = baseline
        .iter()
        .map(|r| (r.spec.statement, r.spec.suite_ext))
        .collect();
    assert_eq!(pairs.len(), 40);
    for row in &baseline {
        assert_eq!(row.spec.section, Section::Baseline);
        assert_eq!(row.status, Status::Baseline);
        check_row(row);
    }

    // The grinding trade-off: the smallest ZKTransfer and PoL row per
    // regime, both budgets over {0, 8, 12, 16, 20, 24}.
    assert_eq!(GRINDING_BUDGETS, [0, 8, 12, 16, 20, 24]);
    let grinding = rows::grinding_rows(&instances, &main);
    // The smallest ZKTransfer and PoL per regime, then the smallest KB⁵
    // proven-JB PoL (the cap on the other sites matters only there).
    // (Under calculator v2 the KB⁵ row can be the smallest proven-JB PoL
    // itself: its sweep is then not repeated.)
    let kb5 = rows::smallest_by(&main, |s| {
        s.statement == Statement::Pol
            && s.suite_ext.ext() == Extension::KB5
            && s.regime == Some(Regime::ProvenJb)
    })
    .expect("a KB⁵ proven-JB row");
    let kb5_is_smallest = rows::smallest(&main, Statement::Pol, Regime::ProvenJb)
        .is_some_and(|best| best.spec == kb5.spec);
    assert_eq!(grinding.len(), (3 * 2 + usize::from(!kb5_is_smallest)) * 36);
    let kb5_sweep: Vec<&Row> = grinding
        .iter()
        .filter(|r| {
            r.spec.statement == Statement::Pol
                && r.spec.suite_ext == kb5.spec.suite_ext
                && r.spec.regime == kb5.spec.regime
                && r.spec.log_blowup == kb5.spec.log_blowup
        })
        .collect();
    assert_eq!(kb5_sweep.len(), 36);
    assert!(
        kb5_sweep
            .iter()
            .all(|r| r.spec.log_blowup == kb5.spec.log_blowup)
    );
    // The cap binds there: a lower cap needs more queries or fails.
    let at = |qp: usize, mg: usize| {
        kb5_sweep
            .iter()
            .find(|r| r.spec.query_pow == qp && r.spec.max_grinding == mg)
            .unwrap()
    };
    assert_ne!(
        at(16, 8).fri.map(|f| f.num_queries),
        at(16, 24).fri.map(|f| f.num_queries)
    );
    for regime in Regime::ALL {
        for st in [Statement::ZkTransfer, Statement::Pol] {
            let best = rows::smallest(&main, st, regime).expect("a feasible row");
            let sweep: BTreeSet<(usize, usize)> = grinding
                .iter()
                .filter(|r| {
                    r.spec.regime == Some(regime)
                        && r.spec.statement == st
                        && r.spec.suite_ext == best.spec.suite_ext
                        && r.spec.log_blowup == best.spec.log_blowup
                })
                .inspect(|r| assert_eq!(r.spec.section, Section::Grinding))
                .map(|r| (r.spec.query_pow, r.spec.max_grinding))
                .collect();
            assert_eq!(sweep.len(), 36);
            // At the main table's budgets the configuration is the main row's.
            let same = grinding
                .iter()
                .find(|r| {
                    r.spec.regime == Some(regime)
                        && r.spec.statement == st
                        && r.spec.suite_ext == best.spec.suite_ext
                        && r.spec.query_pow == QUERY_POW
                        && r.spec.max_grinding == MAX_GRINDING
                })
                .unwrap();
            assert_eq!(same.fri, best.fri);
        }
    }
    for row in &grinding {
        check_row(row);
    }

    // The model check covers the shapes the sweep's top ranks miss.
    let check = rows::model_check_rows(&instances, DEFAULT);
    assert_eq!(check.len(), 10);
    let arities: BTreeSet<usize> = check.iter().map(|r| r.spec.log_arity).collect();
    let finals: BTreeSet<usize> = check.iter().map(|r| r.spec.log_final).collect();
    let caps: BTreeSet<usize> = check.iter().map(|r| r.spec.cap).collect();
    assert!(arities.contains(&2) && arities.contains(&4));
    assert_eq!(finals, BTreeSet::from([3, 4, 5]));
    assert_eq!(caps, BTreeSet::from([3, 4]));
    for row in &check {
        assert_eq!(row.status, Status::Feasible, "{:?}", row.spec);
        check_row(row);
    }
}

/// The instance and hash configuration, rebuilt here from `pq-security`
/// and the circuits, apart from the crate's own.
fn fresh_instance(se: SuiteExt, st: Statement) -> Instance {
    use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
    use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
    macro_rules! of {
        ($s:ty) => {
            match st {
                Statement::ZkTransfer => Instance::from_circuit(&transfer_circuit::<$s>(), true),
                Statement::Pol => Instance::from_circuit(&pol_circuit::<$s>(), true),
                _ => Instance::from_circuit(&poq_circuit::<$s>(), true),
            }
        };
    }
    match se.suite() {
        "gl-p2" => of!(GlP2),
        "gl-rpo" => of!(GlRpo),
        "kb-p2" => of!(KbP2),
        "kb-rpo" => of!(KbRpo),
        "gl-rpo-p2" => of!(GlRpoP2),
        "kb-rpo-p2" => of!(KbRpoP2),
        other => panic!("unknown suite {other}"),
    }
}

fn fresh_hash(se: SuiteExt) -> HashConfig {
    use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
    match se.suite() {
        "gl-p2" => HashConfig::of_suite::<GlP2>(),
        "gl-rpo" => HashConfig::of_suite::<GlRpo>(),
        "kb-p2" => HashConfig::of_suite::<KbP2>(),
        "kb-rpo" => HashConfig::of_suite::<KbRpo>(),
        "gl-rpo-p2" => HashConfig::of_suite::<GlRpoP2>(),
        "kb-rpo-p2" => HashConfig::of_suite::<KbRpoP2>(),
        other => panic!("unknown suite {other}"),
    }
}

/// The mixed suites resolve: by name and extension, to their statement
/// suite (`Suite::STATEMENT_NAME`) over the same extension, whose circuits
/// they share (prover A's and prover B's instances equal the parent's,
/// rebuilt from their own circuits and prover), with their own proof hash's
/// configuration (Poseidon2's sizes: the Poseidon2 suite's of the field).
#[test]
fn mixed_suites_resolve_to_their_statement_suite() {
    use pq_primitives::{GlRpoP2, KbRpoP2, Suite};
    assert_eq!(SuiteExt::every().count(), 12);
    for se in SuiteExt::MIXED {
        assert!(!SuiteExt::ALL.contains(&se));
        assert_eq!(SuiteExt::from_names(se.suite(), se.ext_name()), Some(se));
        let parent = se.statement();
        assert!(SuiteExt::ALL.contains(&parent));
        assert_eq!(parent.ext(), se.ext());
        let statement_name = match se.suite() {
            "gl-rpo-p2" => GlRpoP2::STATEMENT_NAME,
            _ => KbRpoP2::STATEMENT_NAME,
        };
        assert_eq!(parent.suite(), statement_name);
        let poseidon2 = SuiteExt::ALL
            .into_iter()
            .find(|s| s.ext() == se.ext() && s.suite().ends_with("-p2"))
            .expect("the field's Poseidon2 suite");
        assert_eq!(se.hash(), fresh_hash(se));
        assert_eq!(
            HashConfig {
                design_note: "",
                ..se.hash()
            },
            HashConfig {
                design_note: "",
                ..poseidon2.hash()
            }
        );
        for st in [Statement::ZkTransfer, Statement::Pol, Statement::PoqCore] {
            assert_eq!(
                fresh_instance(se, st),
                fresh_instance(parent, st),
                "{se:?} {st:?}"
            );
            assert_eq!(rows::instance_of(se, st), rows::instance_of(parent, st));
            assert_eq!(
                pq_bench::rows_b::instance_of(se, st),
                pq_bench::rows_b::instance_of(parent, st),
                "{se:?} {st:?}"
            );
        }
    }
    for se in SuiteExt::ALL {
        assert_eq!(se.statement(), se);
    }
}

/// The tight LogUp count: the
/// row-0 tuples' constant denominators count once, the per-row tuples on the
/// `h` rows before the ZK doubling. kb-p2 KB⁵ ZKTransfer of AIR version 1 in
/// proven-UDR: 130.77 bits with every tuple on all `2h` rows, 136.00 tight.
/// The AIR-v1 kb-rpo ZKTransfer reproduces the independently computed
/// LogUp zero-denominator figure (`2^-133.67`).
#[test]
fn logup_tight_count() {
    let v1 = Instances::air_v1();
    let se = SuiteExt::KbP2Kb5;
    let inst = v1.get(se, Statement::ZkTransfer);
    let lookups = inst.lookups.expect("lookups");
    assert_eq!(
        (lookups.interactions, lookups.row0_interactions),
        (150, 142)
    );
    let ext = se.ext();
    let fri = FriShape {
        log_blowup: 3,
        num_queries: 50,
        log_folding_factor: 1,
        log_final_poly_len: 0,
        cap_height: 0,
        grinding: pq_security::Grinding {
            query: 16,
            ..pq_security::Grinding::NONE
        },
    };
    let reports = assess(inst, &fri, ext, &se.hash(), &rows::zk_shape(se)).expect("assess");
    let logup = reports[0]
        .terms
        .iter()
        .find(|t| t.label == pq_security::LOGUP_LABEL)
        .expect("a LogUp term")
        .bits;
    let width = (lookups.max_message_width as f64 + 2.0).log2();
    let loose = ext.modulus_bits() as f64
        - (lookups.interactions as f64 * (inst.log_trace as f64).exp2()).log2()
        - width;
    assert!((loose - 130.77).abs() < 0.005, "{loose}");
    assert!((logup - 136.00).abs() < 0.05, "{logup}");
    let kb_rpo = v1.get(SuiteExt::KbRpoKb5, Statement::ZkTransfer);
    let z = pq_security::zk::terms(kb_rpo, &fri, ext, &rows::zk_shape(SuiteExt::KbRpoKb5))
        .expect("zk terms");
    assert!(
        (z.logup_zero_denominator - 133.67).abs() < 0.05,
        "{}",
        z.logup_zero_denominator
    );
}

/// `{:.2}`, as the CSV writes a figure.
fn f2(x: f64) -> String {
    format!("{x:.2}")
}

#[test]
fn every_figure_comes_from_pq_security() {
    let instances = Instances::build();
    let main = rows::main_rows(&instances, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut all = main.clone();
    all.extend(rows::poq_rows(&instances, DEFAULT));
    all.extend(rows::baseline_rows(&instances, DEFAULT));
    all.extend(rows::grinding_rows(&instances, &main));
    let mut fresh_instances = std::collections::HashMap::new();
    let mut checked = 0;
    for row in &all {
        let rec: Record = table::record(row, None, None);
        assert_eq!(rec.get("key"), row.spec.key());
        assert_eq!(Spec::from_key(&rec.get("key")), Some(row.spec));
        assert_eq!(rec.get("status"), row.status.name());
        let Some(fri) = row.fri else {
            assert_eq!(rec.get("queries"), "");
            continue;
        };
        let se = row.spec.suite_ext;
        let instance = fresh_instances
            .entry((se.suite(), row.spec.statement.circuit()))
            .or_insert_with(|| fresh_instance(se, row.spec.statement))
            .clone();
        let hash = fresh_hash(se);
        let ext = se.ext();
        let zk = ZkShape {
            salt_elems: match ext.field {
                BaseField::Goldilocks => 3,
                BaseField::KoalaBear => 5,
            },
            num_random_codewords: ext.degree,
            retry_mitigated: true,
        };
        let fresh: FriShape = FriShape::from(&row.params().unwrap());
        assert_eq!(fresh, fri);
        let reports = assess(&instance, &fri, ext, &hash, &zk).expect("assess");
        let model = size(&instance, &fri, ext, &hash, &zk).expect("size");
        for (i, name) in ["udr", "jb", "conj"].iter().enumerate() {
            assert_eq!(
                rec.get(&format!("{name}_bits")),
                f2(reports[i].composed_bits)
            );
            assert_eq!(rec.get(&format!("{name}_binding")), reports[i].binding_term);
            assert_eq!(
                rec.get(&format!("{name}_quantum")),
                f2(reports[i].quantum_bits)
            );
        }
        assert_eq!(
            rec.get("jb_m"),
            reports[1].m.map_or(String::new(), |m| m.to_string())
        );
        let g = fri.grinding;
        for (col, v) in [
            ("queries", fri.num_queries),
            ("g_lookup", g.lookup),
            ("g_ood", g.ood),
            ("g_batch", g.batch),
            ("g_commit", g.commit_per_round),
            ("g_query", g.query),
        ] {
            assert_eq!(rec.get(col), v.to_string(), "{col}");
        }
        let zkt = &reports[0].zk;
        assert_eq!(rec.get("zk_total"), f2(zkt.total));
        assert_eq!(rec.get("salt_bits"), f2(zkt.salt_bits));
        assert_eq!(rec.get("log2_leaves"), f2(zkt.log2_leaves));
        assert_eq!(rec.get("salts_ok"), zkt.salts_ok.to_string());
        assert_eq!(rec.get("budget_ok"), zkt.budget_ok.to_string());
        assert_eq!(rec.get("model_bytes"), format!("{:.0}", model.total()));
        let rounds = fri.fold_schedule(instance.log_trace + fri.log_blowup).len();
        assert_eq!(
            rec.get("expected_hashes"),
            format!("{:.0}", g.work(rounds, instance.lookups.is_some()))
        );
        checked += 1;
    }
    assert!(checked > 300, "{checked} rows with a configuration");
}

#[test]
fn records_round_trip_and_resume() {
    let instances = Instances::build();
    let rows = rows::baseline_rows(&instances, DEFAULT);
    let dir = std::env::temp_dir().join(format!("pq-bench-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("m.csv");
    let _ = std::fs::remove_file(&path);
    for row in &rows[..3] {
        table::append(&path, &table::record(row, None, None)).unwrap();
    }
    let read = table::read(&path).unwrap();
    assert_eq!(read.len(), 3);
    let keys = table::keys(&read);
    for row in &rows[..3] {
        assert!(keys.contains(&row.spec.key()));
    }
    assert!(!keys.contains(&rows[3].spec.key()));
    // A reason with a comma survives.
    let mut odd = rows[3].clone();
    odd.status = Status::Infeasible("a, b \"c\"".into());
    table::append(&path, &table::record(&odd, None, None)).unwrap();
    let read = table::read(&path).unwrap();
    assert_eq!(read[3].get("reason"), "a; b 'c'");
    std::fs::remove_dir_all(&dir).unwrap();
}

/// One row per suite, extension and regime, ZKTransfer and PoL in turn,
/// proven and verified with a key rebuilt from the circuit by a
/// configuration built afresh (`ZkConfig::verify`, inside `measure`).
///
/// The size model is an expectation over the query positions, which each
/// proof draws afresh (operating-system entropy): the queries share more or
/// fewer Merkle nodes. Over 50 proofs of each of these rows, the model's
/// relative error has a mean within 0.4 %, a standard deviation of 0.7 to
/// 1.9 % and a largest value of 4.3 %; 800 proofs of one row reached 6.2 %.
/// The limit, 10 %, is five of the largest standard deviations.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_rows_verify_with_a_fresh_key() {
    let instances = Instances::build();
    let main = rows::main_rows(&instances, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut proven = 0;
    for (i, se) in SuiteExt::ALL.into_iter().enumerate() {
        for (j, regime) in Regime::ALL.into_iter().enumerate() {
            let st = if (i + j) % 2 == 0 {
                Statement::ZkTransfer
            } else {
                Statement::Pol
            };
            // The cheapest feasible blowup: ρ = 1/8 if feasible, else the
            // smallest row.
            let row = main
                .iter()
                .find(|r| r.spec == main_spec(st, se, regime, 3) && r.status == Status::Feasible)
                .or_else(|| {
                    rows::smallest_by(&main, |s| {
                        s.statement == st && s.suite_ext == se && s.regime == Some(regime)
                    })
                })
                .unwrap_or_else(|| panic!("a feasible {st:?} {se:?} {regime:?} row"));
            // Both bulk generators, in turn.
            let bulk = BulkRng::ALL[(i + j) % 2];
            let m = measure(row, 1, bulk).unwrap_or_else(|e| panic!("{:?}: {e}", row.spec));
            assert!(m.fresh_key_ok, "{:?}", row.spec);
            assert_eq!(m.proofs.len(), 1);
            let b = &m.proofs[0].breakdown;
            // Only container lengths and the LogUp terminal are left
            // unassigned: a varint per query and matrix, under 1 %.
            assert!(
                b.other >= 0.0 && b.other < 0.01 * b.total,
                "{:?}: other {}",
                row.spec,
                b.other
            );
            let model = row.model_bytes();
            let err = (model - b.total) / b.total;
            assert!(
                err.abs() < 0.1,
                "{:?}: model {model}, measured {}",
                row.spec,
                b.total
            );
            proven += 1;
        }
    }
    assert_eq!(proven, 24);
}

/// `prover`'s committed CSV by name, with the records `records`.
fn committed_csv(prover: Prover, records: &[Record]) -> Csv {
    Csv {
        file: format!("{}.csv", prover.csv_stem()),
        records: records.to_vec(),
    }
}

/// The committed CSV (`docs/benchmarks/2026-12-09-prover-a-matrix.csv`).
fn committed() -> Vec<Record> {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/benchmarks/2026-12-09-prover-a-matrix.csv");
    table::read(&path).expect("the committed CSV")
}

/// The CSVs of 2026-12-09 (the matrix on AIR version 1 and the AIR
/// optimization's configurations on the current AIR) are calculator v1's:
/// they have no `calculator` column, so every record reads as
/// [`table::CALCULATOR_V1`], and their calculator columns are no longer
/// compared with the calculator (v2 re-tunes many of their rows; the
/// 2026-12-10 fast CSV is the re-pinned one). Their row sets stay pinned:
/// the section counts, the AIR optimization's rows exactly
/// `rows::air_opt_rows` of the matrix CSV, and every measured row verified
/// with a rebuilt key.
#[test]
fn historical_csvs_are_calculator_v1() {
    let records = committed();
    let air_opt = committed_air_opt();
    for rec in records.iter().chain(&air_opt) {
        assert_eq!(rec.calculator(), table::CALCULATOR_V1, "{}", rec.get("key"));
        assert_eq!(rec.get("calculator"), "", "{}", rec.get("key"));
        // Every measured row verified with a rebuilt key.
        if !rec.get("bytes_mean").is_empty() {
            assert_eq!(rec.get("fresh_key_ok"), "true", "{}", rec.get("key"));
        }
    }
    let mut per_section = std::collections::BTreeMap::<String, usize>::new();
    for rec in &records {
        let key = rec.get("key");
        assert!(Spec::from_key(&key).is_some(), "a row key: {key}");
        *per_section.entry(rec.get("section")).or_default() += 1;
    }
    assert_eq!(records.len(), 731);
    assert_eq!(per_section["main"], 240);
    assert_eq!(per_section["poq"], 9);
    assert_eq!(per_section["baseline"], 40);
    assert_eq!(per_section["grinding"], (3 * 2 + 1) * 36);
    assert_eq!(per_section["fri-shape"], 48 * rows::TOP);
    assert_eq!(per_section["model-check"], 10);
    assert_eq!(per_section["fri-extended"], 12 * rows::TOP);
    assert!(records.iter().all(|r| r.get("section") != "air-opt"));

    // The AIR optimization's rows: the matrix CSV's picks (by measured bytes,
    // whatever the calculator), each measured.
    let instances = Instances::build();
    let expected: BTreeSet<String> = rows::air_opt_rows(&instances, &records)
        .iter()
        .map(|r| r.spec.key())
        .collect();
    let got: BTreeSet<String> = air_opt.iter().map(|r| r.get("key")).collect();
    assert_eq!(got.len(), air_opt.len(), "no duplicate row");
    assert_eq!(got, expected);
    assert_eq!(air_opt.len(), 14);
    for rec in &air_opt {
        let key = rec.get("key");
        assert_eq!(
            Spec::from_key(&key).map(|s| s.section),
            Some(Section::AirOpt)
        );
        assert_eq!(rec.get("status"), "feasible", "{key}");
        assert!(!rec.get("bytes_mean").is_empty(), "{key}: measured");
    }
}

/// The FRI shape sweep: one cell per (ZKTransfer or PoL, suite and
/// extension, regime), each at the blowup of its smallest main row with
/// every arity × final length × cap evaluated, every shape feasible (D4
/// included) and ranked by expected bytes.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: 5 760 calls of tune")]
fn fri_cells_cover_every_shape() {
    let instances = Instances::build();
    let main = rows::main_rows(&instances, DEFAULT, QUERY_POW, MAX_GRINDING);
    let cells = rows::fri_cells(&instances, &main);
    assert_eq!(cells.len(), 2 * 8 * 3);
    let shapes = rows::LOG_ARITIES.len() * rows::LOG_FINALS.len() * rows::CAPS.len();
    assert_eq!(shapes, 120);
    let mut keys = BTreeSet::new();
    for cell in &cells {
        let best = rows::smallest_by(&main, |s| {
            s.statement == cell.base.statement
                && s.suite_ext == cell.base.suite_ext
                && s.regime == cell.base.regime
        })
        .unwrap();
        assert_eq!(cell.base, best.spec);
        assert_eq!(cell.evaluated, shapes);
        assert_eq!(cell.ranked.len(), shapes, "{:?}", cell.base);
        let distinct: BTreeSet<(usize, usize, usize)> = cell
            .ranked
            .iter()
            .map(|r| (r.spec.log_arity, r.spec.log_final, r.spec.cap))
            .collect();
        assert_eq!(distinct.len(), shapes);
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        for row in &cell.ranked {
            assert_eq!(row.status, Status::Feasible);
            assert_eq!(row.spec.log_blowup, cell.base.log_blowup);
            assert_eq!(row.spec.section, Section::FriShape);
            check_row(row);
            keys.insert(row.spec);
        }
    }
    assert_eq!(keys.len(), 48 * 120);
}

/// The extended sweep: for ZKTransfer and PoL in every regime, the winning
/// suite and extension of the main matrix and the FRI shape sweep and the
/// best Goldilocks one, each over blowups 2 to 128 × final lengths 32 to 128
/// × arity 8 and 16 × caps 0 to 4, ranked by expected bytes, every ranked
/// shape feasible.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: 8 280 calls of tune")]
fn fri_extended_cells_cover_the_larger_shapes() {
    let instances = Instances::build();
    let main = rows::main_rows(&instances, DEFAULT, QUERY_POW, MAX_GRINDING);
    let cells = rows::fri_cells(&instances, &main);
    let extended = rows::fri_extended_cells(&instances, &main, &cells);
    let pool: Vec<&Row> = main
        .iter()
        .chain(cells.iter().flat_map(|c| &c.ranked))
        .collect();
    let shapes = rows::EXTENDED_LOG_BLOWUPS.len()
        * rows::EXTENDED_LOG_FINALS.len()
        * rows::EXTENDED_LOG_ARITIES.len()
        * rows::CAPS.len();
    assert_eq!(shapes, 7 * 3 * 2 * 5);
    let mut seen = BTreeSet::new();
    for regime in Regime::ALL {
        for st in [Statement::ZkTransfer, Statement::Pol] {
            let suites: Vec<SuiteExt> = extended
                .iter()
                .filter(|c| c.base.regime == Some(regime) && c.base.statement == st)
                .map(|c| c.base.suite_ext)
                .collect();
            // The winner over the main matrix and the sweep comes first.
            let winner = pool
                .iter()
                .filter(|r| {
                    r.status == Status::Feasible
                        && r.spec.statement == st
                        && r.spec.regime == Some(regime)
                })
                .min_by(|a, b| a.model_bytes().total_cmp(&b.model_bytes()))
                .unwrap();
            assert_eq!(suites[0], winner.spec.suite_ext);
            assert!(
                suites
                    .iter()
                    .any(|s| s.ext().field == BaseField::Goldilocks)
            );
            assert!(suites.len() <= 2);
        }
    }
    for cell in &extended {
        assert_eq!(cell.base.section, Section::FriExtended);
        assert_eq!(cell.evaluated, shapes);
        assert!(!cell.ranked.is_empty());
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        for row in &cell.ranked {
            assert_eq!(row.status, Status::Feasible);
            assert!(rows::EXTENDED_LOG_BLOWUPS.contains(&row.spec.log_blowup));
            assert!(rows::EXTENDED_LOG_FINALS.contains(&row.spec.log_final));
            assert!(rows::EXTENDED_LOG_ARITIES.contains(&row.spec.log_arity));
            check_row(row);
            assert!(seen.insert(row.spec), "{:?}", row.spec);
        }
    }
    assert_eq!(extended.len(), 12);
}

/// The AIR optimization's committed CSV.
fn committed_air_opt() -> Vec<Record> {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/benchmarks/2026-12-09-prover-a-air-opt.csv");
    table::read(&path).expect("the AIR optimization CSV")
}

/// The Winterfell comparison quotes the current winners: for PoL in the
/// conjectured and proven-JB regimes, the measured bytes of the AIR
/// optimization row with the fewest expected bytes, and their ratio to the
/// exploration's estimate; never a superseded figure of the matrix.
#[test]
fn winterfell_comparison_quotes_the_current_winners() {
    let after = committed_air_opt();
    let text = pq_bench::report::winterfell_comparison(&committed(), &after);
    for regime in ["conjectured", "proven-JB"] {
        let winner = after
            .iter()
            .filter(|r| r.get("statement") == "PoL" && r.get("regime") == regime)
            .min_by(|a, b| {
                let m = |r: &Record| r.num("model_bytes").expect("expected bytes");
                m(a).total_cmp(&m(b))
            })
            .expect("a PoL winner");
        let bytes = winner.num("bytes_mean").expect("measured");
        let quoted = format!("**{} B**", pq_bench::report::group(bytes));
        assert!(text.contains(&quoted), "{regime}: {quoted} in {text}");
        let ratio = format!("{:.2}×", bytes / pq_bench::report::WINTERFELL_ZK_POL_BYTES);
        assert!(text.contains(&ratio), "{regime}: {ratio} in {text}");
    }
    // The pre-optimization extended winners are not quoted as the smallest.
    assert!(
        !text.contains("98 950") && !text.contains("178 155"),
        "{text}"
    );
}

/// The zero-knowledge accounting: per field, the margin `s − log2 L − 128`
/// at the largest `L` of every measured row with a claimed level, and the
/// abort term, by the calculator; the README and the spec quote the same
/// margins.
#[test]
fn zk_accounting_margins_are_the_calculators() {
    let before = committed();
    let after = committed_air_opt();
    let text = pq_bench::report::zk_accounting(&before, &after);
    let mut margins = Vec::new();
    for (field, name, salt_bits) in [("GL", "Goldilocks", 191.0), ("KB", "KoalaBear", 154.0)] {
        let margin = before
            .iter()
            .chain(&after)
            .filter(|r| {
                r.get("ext").starts_with(field)
                    && r.get("status") == "feasible"
                    && !r.get("bytes_mean").is_empty()
            })
            .map(|r| r.num("salt_bits").unwrap() - r.num("log2_leaves").unwrap())
            .fold(f64::INFINITY, f64::min);
        assert!(
            (margin - salt_bits + 22.05).abs() < 0.01,
            "{name}: margin {margin}"
        );
        let spare = format!("{:.2}", margin - TARGET_BITS);
        assert!(
            text.contains(&format!("| {name} |")) && text.contains(&format!("| {spare} |")),
            "{name}: {spare} in {text}"
        );
        margins.push(spare);
    }
    // The abort is far below 2^-128 on both fields.
    assert!(
        text.contains("2^-1024.0") && text.contains("2^-991.6"),
        "{text}"
    );
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let readme = std::fs::read_to_string(root.join("README.md")).expect("README");
    let spec = std::fs::read_to_string(root.join("spec/pq-statements.md")).expect("spec");
    let quoted = format!(
        "{} bits on Goldilocks and {} bits on KoalaBear",
        margins[0], margins[1]
    );
    assert!(readme.contains(&quoted), "README: {quoted}");
    assert!(spec.replace('\n', " ").contains(&quoted), "spec: {quoted}");
}

/// The fast prover's CSV (`docs/benchmarks/2026-12-10-prover-a-fast.csv`):
/// every section re-run on the current AIR, every row measured with both
/// bulk generators. Calculator only, nothing proven. Until the run is
/// committed there is no such file, and nothing to check.
///
/// - Every row is a row the binary builds for its section on the current
///   AIR, sized again by `rows::evaluate` to the same status and calculator
///   columns, with no duplicate key; once complete, the section counts are
///   the matrix's.
/// - Every measured row verified with a rebuilt key, names the faster
///   generator (`fast_rng`), carries both generators' pool times (and both
///   one-thread times outside the grinding trade-off), and reports the
///   faster's times as its own.
/// - Once the wallet pass is merged: every measured PoL and ZKTransfer row
///   has four-thread times or is `skipped: over budget estimate` (then its
///   estimate is over twice the budget); a row with four-thread times names
///   the faster generator (`fast_rng_4t`), reports its time, and is within
///   budget exactly when that time is under it (PoQ: no verdict); a copy
///   carries its source's four-thread figures.
#[test]
fn committed_fast_csv_matches_the_calculator() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/benchmarks/2026-12-10-prover-a-fast.csv");
    if !path.exists() {
        eprintln!("{}: not committed yet", path.display());
        return;
    }
    let records = table::read(&path).expect("the fast prover's CSV");
    let instances = Instances::build();
    let first_measured = table::COLUMNS
        .iter()
        .position(|c| *c == table::FIRST_MEASURED)
        .unwrap();
    let mut keys = BTreeSet::new();
    let mut per_section = std::collections::BTreeMap::<String, usize>::new();
    for rec in &records {
        let key = rec.get("key");
        assert!(keys.insert(key.clone()), "{key}: duplicate");
        // Re-pinned on calculator v2: every row.
        assert_eq!(rec.get("calculator"), table::CALCULATOR, "{key}");
        let spec = Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}"));
        let row = pq_bench::evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
        let fresh = table::record(&row, None, None);
        let unbuildable = rec.get("status") == "unbuildable";
        if unbuildable {
            assert_eq!(row.status, Status::Feasible, "{key}");
        }
        for c in &table::COLUMNS[..first_measured] {
            if unbuildable && (*c == "status" || *c == "reason") {
                continue;
            }
            assert_eq!(rec.get(c), fresh.get(c), "{key}: column {c}");
        }
        if !rec.get("bytes_mean").is_empty() {
            assert_eq!(rec.get("fresh_key_ok"), "true", "{key}");
            let fast = BulkRng::from_name(&rec.get("fast_rng"))
                .unwrap_or_else(|| panic!("{key}: fast_rng {:?}", rec.get("fast_rng")));
            let pool = |b: BulkRng| {
                rec.num(&format!("prove_ms_pool_{}", table::generator_suffix(b)))
                    .unwrap_or_else(|| panic!("{key}: {} pool time", b.name()))
            };
            for b in BulkRng::ALL {
                assert!(
                    pool(fast) <= pool(b),
                    "{key}: {} is not the faster",
                    fast.name()
                );
            }
            let g = table::generator_suffix(fast);
            assert_eq!(
                rec.get("prove_ms_pool"),
                rec.get(&format!("prove_ms_pool_{g}"))
            );
            assert_eq!(rec.get("prove_ms_1t"), rec.get(&format!("prove_ms_1t_{g}")));
            if spec.section != Section::Grinding {
                for b in BulkRng::ALL {
                    let one = format!("prove_ms_1t_{}", table::generator_suffix(b));
                    assert!(rec.num(&one).is_some(), "{key}: {one}");
                }
            }
        }
        *per_section.entry(rec.get("section")).or_default() += 1;
    }
    let wallet = records.iter().any(|r| !r.get("within_budget").is_empty());
    for rec in records
        .iter()
        .filter(|r| wallet && !r.get("bytes_mean").is_empty())
    {
        let key = rec.get("key");
        let budget = table::wallet_budget_ms(&rec.get("statement"));
        let within = rec.get("within_budget");
        if within == table::SKIPPED_OVER_BUDGET {
            assert!(table::over_budget_estimate(rec), "{key}: skipped");
            assert!(rec.get("prove_ms_4t").is_empty(), "{key}");
            continue;
        }
        let four = rec
            .num("prove_ms_4t")
            .unwrap_or_else(|| panic!("{key}: no four-thread time"));
        let fast = BulkRng::from_name(&rec.get("fast_rng_4t"))
            .unwrap_or_else(|| panic!("{key}: fast_rng_4t {:?}", rec.get("fast_rng_4t")));
        let t = |b: BulkRng| {
            rec.num(&format!("prove_ms_4t_{}", table::generator_suffix(b)))
                .unwrap_or_else(|| panic!("{key}: {} four-thread time", b.name()))
        };
        for b in BulkRng::ALL {
            assert!(t(fast) <= t(b), "{key}: {} is not the faster", fast.name());
        }
        assert_eq!(four, t(fast), "{key}");
        match budget {
            Some(budget) => assert_eq!(within, (four < budget).to_string(), "{key}"),
            None => assert_eq!(within, "", "{key}"),
        }
        let source = rec.get("measured_as");
        if !source.is_empty() {
            let from = records.iter().find(|r| r.get("key") == source).unwrap();
            for c in ["prove_ms_4t", "fast_rng_4t", "within_budget"] {
                assert_eq!(rec.get(c), from.get(c), "{key}: {c} (as {source})");
            }
        }
    }
    // The KB⁵ proven-JB PoL sweep is not repeated when that row is the
    // smallest proven-JB PoL (`rows::grinding_rows`); on the current AIR it
    // is not, so the section keeps its seven sweeps.
    let main = rows::main_rows(&instances, DEFAULT, QUERY_POW, MAX_GRINDING);
    let kb5 = rows::smallest_by(&main, |s| {
        s.statement == Statement::Pol
            && s.suite_ext.ext() == Extension::KB5
            && s.regime == Some(Regime::ProvenJb)
    })
    .expect("a KB⁵ proven-JB row");
    let kb5_is_smallest = rows::smallest(&main, Statement::Pol, Regime::ProvenJb)
        .is_some_and(|best| best.spec == kb5.spec);
    assert!(!kb5_is_smallest);
    let complete = [
        ("main", 240),
        ("poq", 9),
        ("baseline", 40),
        ("grinding", (3 * 2 + usize::from(!kb5_is_smallest)) * 36),
        ("model-check", 10),
        ("air-opt", 14),
    ];
    if complete.iter().all(|(s, _)| per_section.contains_key(*s)) {
        for (s, n) in complete {
            assert_eq!(per_section[s], n, "{s}");
        }
        assert!(per_section["fri-shape"] >= 48 * rows::TOP);
        assert!(per_section["fri-extended"] >= 12 * rows::TOP);
    }
}

/// A row measured with both generators reports the faster one in the pool
/// (`fast_rng`) and its times as the row's, and keeps each generator's own
/// one-thread and pool medians.
#[test]
fn generator_columns_report_the_faster() {
    use pq_bench::{Breakdown, Measured, ProofStats};
    let instances = Instances::build();
    let row = rows::baseline_rows(&instances, DEFAULT)[0].clone();
    let measured = |ms: &[f64]| Measured {
        setup_ms: 1.0,
        proofs: ms
            .iter()
            .map(|&prove_ms| ProofStats {
                bytes: 1000,
                prove_ms,
                attempts: 1,
                breakdown: Breakdown::default(),
            })
            .collect(),
        verify_ms: vec![1.0],
        fresh_key_ok: true,
        max_rss_kib: 1024,
        ..Measured::default()
    };
    let runs = [
        table::GeneratorRun {
            bulk: BulkRng::CounterPoseidon2,
            one: Some(measured(&[500.0])),
            pool: measured(&[120.0, 118.0, 130.0]),
        },
        table::GeneratorRun {
            bulk: BulkRng::ChaCha12,
            one: Some(measured(&[480.0])),
            pool: measured(&[110.0, 140.0, 111.0]),
        },
    ];
    let rec = table::record_generators(&row, &runs);
    assert_eq!(rec.get("fast_rng"), "chacha12");
    assert_eq!(rec.get("prove_ms_pool"), "111");
    assert_eq!(rec.get("prove_ms_1t"), "480");
    assert_eq!(rec.get("prove_ms_pool_ctr"), "120");
    assert_eq!(rec.get("prove_ms_1t_ctr"), "500");
    assert_eq!(rec.get("prove_ms_pool_chacha"), "111");
    assert_eq!(rec.get("prove_ms_1t_chacha"), "480");
    assert_eq!(rec.get("proofs"), "4");
    // A record copied under another key carries the generator columns.
    let mut copy = table::record(&rows::baseline_rows(&instances, DEFAULT)[1], None, None);
    table::copy_measurement(&mut copy, &rec);
    assert_eq!(copy.get("fast_rng"), "chacha12");
    assert_eq!(copy.get("prove_ms_pool_ctr"), "120");
}

/// The wallet pass merges into the CSV by key: the measured row and its copy
/// get the pass's four-thread figures and verdict, a row over twice its
/// budget is recorded skipped (never within budget), and no other column
/// changes.
#[test]
fn wallet_pass_merges_by_key() {
    let rec = |key: &str, statement: &str, as_: &str, one: &str| {
        let mut r = Record::default();
        for (c, v) in [
            ("key", key),
            ("statement", statement),
            ("bytes_mean", "1000"),
            ("prove_ms_1t", one),
            ("prove_ms_pool", "100"),
            ("fast_rng", "ctr-p2"),
            ("measured_as", as_),
        ] {
            r.set(c, v);
        }
        r
    };
    let mut records = vec![
        rec("a", "PoL", "", "9000"),
        rec("b", "PoL", "a", "9000"),
        rec("c", "ZKTransfer", "", "200000"),
        rec("d", "PoQ Core", "", "500000"),
        rec("e", "ZKTransfer", "", "90000"),
    ];
    let before = records.clone();
    let mut pass = Record::default();
    for (c, v) in [
        ("key", "a"),
        ("prove_ms_pool", "2950"),
        ("fast_rng", "chacha12"),
        ("prove_ms_pool_ctr", "3010"),
        ("prove_ms_pool_chacha", "2950"),
    ] {
        pass.set(c, v);
    }
    let mut over = pass.clone();
    over.set("key", "e");
    over.set("prove_ms_pool", "15000");
    let merged = table::merge_wallet(&mut records, &[pass, over], true);
    assert_eq!(merged, 3);
    for r in &records[..2] {
        assert_eq!(r.get("prove_ms_4t"), "2950");
        assert_eq!(r.get("prove_ms_4t_ctr"), "3010");
        assert_eq!(r.get("prove_ms_4t_chacha"), "2950");
        assert_eq!(r.get("fast_rng_4t"), "chacha12");
        assert_eq!(r.get("within_budget"), "true");
    }
    // 200 000 / 4.5 ms is over twice 15 s.
    assert_eq!(records[2].get("within_budget"), table::SKIPPED_OVER_BUDGET);
    assert_eq!(records[2].get("prove_ms_4t"), "");
    // No budget for PoQ; not measured: nothing.
    assert_eq!(records[3].get("within_budget"), "");
    assert_eq!(records[4].get("within_budget"), "false");
    for (r, b) in records.iter().zip(&before) {
        for c in table::COLUMNS {
            if !c.contains("4t") && *c != "within_budget" {
                assert_eq!(r.get(c), b.get(c), "{}: {c}", r.get("key"));
            }
        }
    }
    // A CSV rewritten with them reads back the same.
    let dir = std::env::temp_dir().join(format!("pq-bench-wallet-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("m.csv");
    table::write(&path, &records).unwrap();
    let read = table::read(&path).unwrap();
    for (r, b) in read.iter().zip(&records) {
        assert_eq!(r.line(), b.line());
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A synthetic calculator-v1 CSV of three measured main rows: the first
/// recorded at the configuration calculator v2 re-tunes it to, the second
/// one query short of it, the third with one bit less batch grinding. Its
/// header has no calculator-v2 column, as the CSVs written before.
fn synthetic_v1_csv(instances: &Instances) -> (Vec<Row>, Vec<Record>) {
    let rows: Vec<Row> = [
        main_spec(Statement::Pol, SuiteExt::KbRpoKb5, Regime::Conjectured, 3),
        main_spec(Statement::Pol, SuiteExt::GlRpoGl3, Regime::ProvenUdr, 3),
        main_spec(
            Statement::ZkTransfer,
            SuiteExt::KbP2Kb5,
            Regime::ProvenJb,
            4,
        ),
    ]
    .iter()
    .map(|s| pq_bench::evaluate(s, instances.get(s.suite_ext, s.statement)))
    .collect();
    let mut records = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row.status, Status::Feasible, "{:?}", row.spec);
        let mut rec = table::record(row, None, None);
        for (c, v) in [
            ("proofs", "4"),
            ("bytes_mean", "100000"),
            ("prove_ms_1t", "9000"),
            ("prove_ms_pool", "1000"),
            ("fast_rng", "chacha12"),
            ("prove_ms_4t", "2500"),
            ("within_budget", "true"),
            ("fresh_key_ok", "true"),
            // A calculator-v1 figure, which a re-pin replaces.
            ("zk_total", "999.00"),
        ] {
            rec.set(c, v);
        }
        let fri = row.fri.expect("a configuration");
        match i {
            1 => rec.set("queries", (fri.num_queries - 1).to_string()),
            2 => {
                assert!(fri.grinding.batch > 0, "{:?}", row.spec);
                rec.set("g_batch", (fri.grinding.batch - 1).to_string());
            }
            _ => {}
        }
        records.push(rec);
    }
    // Written with calculator v1's columns, then read back.
    let dir = std::env::temp_dir().join(format!("pq-bench-repin-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("v1.csv");
    let v2_only = [
        "calculator",
        "algebraic_bits",
        "composed_bits",
        "jb_bound",
        "bciks20_bits",
        "zk_logup_bits",
    ];
    let header: Vec<&str> = table::COLUMNS
        .iter()
        .copied()
        .filter(|c| !v2_only.contains(c))
        .collect();
    let mut text = header.join(",") + "\n";
    for rec in &records {
        let line: Vec<String> = header.iter().map(|c| rec.get(c)).collect();
        text += &(line.join(",") + "\n");
    }
    std::fs::write(&path, text).unwrap();
    let read = table::read(&path).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(read.len(), 3);
    for rec in &read {
        assert_eq!(rec.calculator(), table::CALCULATOR_V1);
    }
    (rows, read)
}

/// The re-pin keeps the measurement of a row whose re-tuned configuration
/// (queries and every grinding site) is the recorded one, and gives it the
/// calculator-v2 columns.
#[test]
fn repin_keeps_measurements_of_unchanged_rows() {
    let instances = Instances::build();
    let (rows, records) = synthetic_v1_csv(&instances);
    let plan = pq_bench::repin::repin(&records, &instances);
    assert_eq!(plan.unchanged.len(), 1);
    let kept = &plan.unchanged[0];
    assert_eq!(kept.get("key"), rows[0].spec.key());
    let fresh = table::record(&rows[0], None, None);
    let first_measured = table::COLUMNS
        .iter()
        .position(|c| *c == table::FIRST_MEASURED)
        .unwrap();
    // Fresh calculator columns, v2 among them.
    for c in &table::COLUMNS[..first_measured] {
        assert_eq!(kept.get(c), fresh.get(c), "column {c}");
    }
    assert_eq!(kept.get("calculator"), table::CALCULATOR);
    assert_ne!(kept.get("zk_total"), "999.00");
    assert!(!kept.get("composed_bits").is_empty());
    assert!(!kept.get("zk_logup_bits").is_empty());
    // The measurement as it was.
    for c in &table::COLUMNS[first_measured..] {
        assert_eq!(kept.get(c), records[0].get(c), "column {c}");
    }
}

/// The re-pin clears the measurement of a row whose re-tuned configuration
/// differs (one query, one grinding site), so that the resumable run
/// measures it again; its calculator columns are calculator v2's.
#[test]
fn repin_clears_changed_rows() {
    let instances = Instances::build();
    let (rows, records) = synthetic_v1_csv(&instances);
    let plan = pq_bench::repin::repin(&records, &instances);
    assert_eq!(plan.changed.len(), 2);
    let first_measured = table::COLUMNS
        .iter()
        .position(|c| *c == table::FIRST_MEASURED)
        .unwrap();
    for ((rec, row), expected) in plan.changed.iter().zip(&rows[1..]) {
        assert_eq!(row.spec, expected.spec);
        assert_eq!(rec.get("key"), expected.spec.key());
        let fresh = table::record(expected, None, None);
        for c in &table::COLUMNS[..first_measured] {
            assert_eq!(rec.get(c), fresh.get(c), "{}: column {c}", rec.get("key"));
        }
        for c in &table::COLUMNS[first_measured..] {
            assert_eq!(rec.get(c), "", "{}: column {c}", rec.get("key"));
        }
        // Not done: the run measures it again.
        assert!(!table::is_done(rec, row), "{}", rec.get("key"));
    }
    // The unchanged row is done; the CSV in its order, every row v2.
    assert!(table::is_done(&plan.unchanged[0], &rows[0]));
    let all = plan.records(&records, |_| true);
    assert_eq!(
        all.iter().map(|r| r.get("key")).collect::<Vec<_>>(),
        rows.iter().map(|r| r.spec.key()).collect::<Vec<_>>()
    );
    assert!(all.iter().all(|r| r.calculator() == table::CALCULATOR));
}

/// `--repin <csv>` by the binary: a dry run prints the counts and leaves the
/// CSV as it was; the re-pin rewrites it with the rows the run builds (the
/// unchanged one keeps its measurement, the two re-tuned ones lose it, the
/// one the run no longer builds is dropped); a second re-pin changes
/// nothing.
#[test]
fn repin_rewrites_the_csv() {
    let instances = Instances::build();
    let (rows, mut records) = synthetic_v1_csv(&instances);
    // A key of other budgets, which no section builds.
    let dropped = pq_bench::evaluate(
        &Spec {
            max_grinding: 8,
            ..rows[0].spec
        },
        instances.get(rows[0].spec.suite_ext, rows[0].spec.statement),
    );
    records.push(table::record(&dropped, None, None));
    let dir = std::env::temp_dir().join(format!("pq-bench-repin-run-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("repinned.csv");
    table::write(&path, &records).unwrap();
    let before = std::fs::read(&path).unwrap();
    // The total's counts: rows before and after, unchanged, re-tuned to
    // measure, re-tuned and not proven, dropped.
    let repin = |dry_run: bool| -> Vec<String> {
        let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_matrix"));
        command.arg("--repin").arg(&path);
        if dry_run {
            command.arg("--dry-run");
        }
        command.args(["--sections", "main"]);
        command.arg("--progress").arg(dir.join("progress.log"));
        let out = command.output().expect("run the matrix binary");
        assert!(out.status.success(), "{out:?}");
        let stdout = String::from_utf8(out.stdout).unwrap();
        let total = stdout
            .lines()
            .find(|l| l.starts_with("| total |"))
            .unwrap_or_else(|| panic!("{stdout}"));
        total
            .split('|')
            .skip(2)
            .take(6)
            .map(|c| c.trim().to_string())
            .collect()
    };
    assert_eq!(repin(true), ["4", "3", "1", "2", "0", "1"]);
    assert_eq!(
        std::fs::read(&path).unwrap(),
        before,
        "a dry run writes nothing"
    );
    assert_eq!(repin(false), ["4", "3", "1", "2", "0", "1"]);
    // The CSV is the plan's records, in every column.
    let expected =
        pq_bench::repin::repin(&records[..3], &instances).records(&records[..3], |_| true);
    let assert_rewritten = || {
        let after = table::read(&path).unwrap();
        assert_eq!(after.len(), expected.len());
        for (a, e) in after.iter().zip(&expected) {
            for c in table::COLUMNS {
                assert_eq!(a.get(c), e.get(c), "{}: column {c}", e.get("key"));
            }
        }
        after
    };
    let after = assert_rewritten();
    assert_eq!(after[0].get("bytes_mean"), "100000");
    assert!(after[1..].iter().all(|r| r.get("bytes_mean").is_empty()));
    assert_eq!(repin(false), ["3", "3", "3", "0", "0", "0"]);
    assert_rewritten();
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A copy whose source was cleared by the re-pin (or dropped) keeps its
/// measurement, of its own configuration: it names another row measured at
/// that configuration, or holds the measurement itself.
#[test]
fn repin_rehomes_copies_of_cleared_rows() {
    let rec = |key: &str, params: &str, bytes: &str, as_: &str| {
        let mut r = Record::default();
        for (c, v) in [
            ("key", key),
            ("statement", "PoL"),
            ("suite", "kb-rpo"),
            ("ext", "KB5"),
            ("params", params),
            ("bytes_mean", bytes),
            ("measured_as", as_),
        ] {
            r.set(c, v);
        }
        r
    };
    let mut records = vec![
        // The source, re-tuned: cleared.
        rec("a", "q2", "", ""),
        rec("b", "q1", "100", "a"),
        rec("c", "q1", "100", "a"),
        // Another source of the same configuration stays.
        rec("d", "q3", "300", ""),
        rec("e", "q3", "300", "x"),
    ];
    pq_bench::repin::rehome_copies(&mut records);
    assert_eq!(records[1].get("measured_as"), "");
    assert_eq!(records[2].get("measured_as"), "b");
    assert_eq!(records[4].get("measured_as"), "d");
    assert_eq!(records[1].get("bytes_mean"), "100");
}

/// The wallet pass takes a pass record only at the record's own
/// configuration: a stale one (another `params`, from before a re-pin) is
/// not merged.
#[test]
fn wallet_pass_ignores_stale_configurations() {
    let mut rec = Record::default();
    for (c, v) in [
        ("key", "a"),
        ("statement", "PoL"),
        ("params", "lb3 q40"),
        ("bytes_mean", "1000"),
        ("prove_ms_1t", "9000"),
    ] {
        rec.set(c, v);
    }
    let mut pass = Record::default();
    for (c, v) in [
        ("key", "a"),
        ("params", "lb3 q39"),
        ("prove_ms_pool", "2950"),
        ("fast_rng", "chacha12"),
        ("prove_ms_pool_ctr", "3010"),
        ("prove_ms_pool_chacha", "2950"),
    ] {
        pass.set(c, v);
    }
    let mut records = vec![rec.clone()];
    assert_eq!(
        table::merge_wallet(&mut records, std::slice::from_ref(&pass), true),
        0
    );
    assert_eq!(records[0].get("prove_ms_4t"), "");
    pass.set("params", "lb3 q40");
    assert_eq!(table::merge_wallet(&mut records, &[pass], true), 1);
    assert_eq!(records[0].get("prove_ms_4t"), "2950");
}

/// The fast document's wallet table is the generator's
/// (`matrix --markdown`): the committed document holds it as printed from
/// the committed CSV.
#[test]
fn fast_doc_wallet_table_is_current() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let records = table::read(&root.join("docs/benchmarks/2026-12-10-prover-a-fast.csv"))
        .expect("the fast prover's CSV");
    let doc = std::fs::read_to_string(root.join("docs/benchmarks/2026-12-10-prover-a-fast.md"))
        .expect("the fast prover's document");
    let generated = pq_bench::fast_report::wallet_table(&records);
    assert!(
        doc.contains(&generated),
        "stale: regenerate with `matrix -- --markdown`\n{generated}"
    );
}

/// The wallet table picks, per statement and regime, the smallest measured
/// proof within the budget and the smallest overall; a KoalaBear proven-JB
/// choice carries its BCIKS20 level.
#[test]
fn wallet_table_picks_the_smallest() {
    let rec = |key: &str, bytes: &str, within: &str, bciks: &str| {
        let mut r = Record::default();
        let spec = Spec::from_key(key).unwrap();
        for (c, v) in [
            ("key", key),
            ("statement", spec.statement.name()),
            ("suite", spec.suite_ext.suite()),
            ("ext", spec.suite_ext.ext_name()),
            ("regime", "proven-JB"),
            ("status", "feasible"),
            ("log_blowup", &spec.log_blowup.to_string()),
            ("log_arity", "3"),
            ("log_final", "7"),
            ("cap", "0"),
            ("queries", "35"),
            ("g_lookup", "0"),
            ("g_ood", "1"),
            ("g_batch", "16"),
            ("g_commit", "10"),
            ("g_query", "16"),
            ("bytes_mean", bytes),
            ("prove_ms_4t", "2000"),
            ("prove_ms_pool", "1000"),
            ("prove_ms_1t", "7000"),
            ("within_budget", within),
            ("bciks20_bits", bciks),
        ] {
            r.set(c, v);
        }
        r
    };
    let records = vec![
        rec(
            "main|PoL|kb-rpo|KB5|proven-JB|lb7|a3|f7|c0|qp16|mg16",
            "160000",
            "false",
            "101.63",
        ),
        rec(
            "main|PoL|kb-rpo|KB5|proven-JB|lb5|a3|f7|c0|qp16|mg16",
            "190000",
            "true",
            "106.95",
        ),
        rec(
            "main|PoL|kb-rpo|KB5|proven-JB|lb4|a3|f7|c0|qp16|mg16",
            "230000",
            "true",
            "108.00",
        ),
    ];
    let text = pq_bench::fast_report::wallet_table(&records);
    let line = text
        .lines()
        .find(|l| l.starts_with("| PoL | proven-JB |"))
        .unwrap();
    assert!(
        line.contains("ρ = 1/32") && line.contains("**190 000**"),
        "{line}"
    );
    assert!(
        line.contains("ρ = 1/128") && line.contains("| 160 000 |"),
        "{line}"
    );
    assert!(line.contains("2 000 (over) / 1 000 / 7 000"), "{line}");
    assert!(line.contains("(BCIKS20: 106.95 bits)"), "{line}");
    assert!(
        line.contains("grinding ood 1, batch 16, commit 10 per round"),
        "{line}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("| ZKTransfer | proven-UDR | none |"))
    );
}

/// The re-pin's findings: each re-tuned row is attributed by its field,
/// regime and the columns that moved.
#[test]
fn repin_findings_by_field_and_regime() {
    let rec = |ext: &str, regime: &str, q: &str, lookup: &str, ood: &str| {
        let mut r = Record::default();
        for (c, v) in [
            ("ext", ext),
            ("regime", regime),
            ("queries", q),
            ("g_lookup", lookup),
            ("g_ood", ood),
        ] {
            r.set(c, v);
        }
        r
    };
    use pq_bench::fast_report;
    let f = fast_report::findings;
    assert_eq!(
        f(
            &rec("GL3", "proven-UDR", "123", "0", "0"),
            &rec("GL3", "proven-UDR", "124", "0", "0")
        ),
        [fast_report::HASH_TERM]
    );
    assert_eq!(
        f(
            &rec("GL3", "proven-JB", "33", "0", "0"),
            &rec("GL3", "proven-JB", "34", "0", "0")
        ),
        [fast_report::BCIKS20_GL]
    );
    assert_eq!(
        f(
            &rec("GL5", "proven-JB", "75", "0", "0"),
            &rec("GL5", "proven-JB", "76", "0", "0")
        ),
        [fast_report::HASH_TERM]
    );
    assert_eq!(
        f(
            &rec("KB5", "proven-JB", "39", "1", "0"),
            &rec("KB5", "proven-JB", "39", "0", "1")
        ),
        [fast_report::DEEP_L2, fast_report::TIGHT_LOGUP]
    );
    assert_eq!(
        f(
            &rec("KB5", "conjectured", "17", "0", "0"),
            &rec("KB5", "conjectured", "18", "0", "0")
        ),
        [fast_report::GRINDING_CREDIT]
    );
}

// ---------------------------------------------------------------------------
// Prover B with FRI (`--prover b-fri`, `pq_bench::rows_b`).

use pq_bench::MatrixRow;
use pq_bench::rows_b::{self, BInstances, BRow};
use pq_security::prover_b as calc_b;
use pq_security::prover_b_size;

fn b_main_spec(st: Statement, se: SuiteExt, regime: Regime, log_blowup: usize) -> Spec {
    Spec {
        prover: Prover::BFri,
        batching: Batching::Independent,
        ..main_spec(st, se, regime, log_blowup)
    }
}

/// The checks every prover-B row must pass whatever its section.
fn check_b_row(row: &BRow) {
    let spec = &row.spec;
    let se = spec.suite_ext;
    assert_eq!(spec.prover, Prover::BFri);
    assert!(
        [
            Extension::GL3,
            Extension::GL5,
            Extension::KB5,
            Extension::KB8
        ]
        .contains(&se.ext()),
        "{spec:?}"
    );
    let hash = se.hash();
    assert!(hash.hash_term().expect("a hash term").bits >= TARGET_BITS);
    match &row.status {
        Status::Feasible => {
            let regime = spec.regime.expect("a regime");
            let params = row.params.as_ref().expect("a configuration");
            let fri = row.fri().expect("FRI's parameters");
            let report = &row.reports[Regime::ALL.iter().position(|r| *r == regime).unwrap()];
            assert!(report.passes_128, "{spec:?}");
            assert!(
                report.zk.passes_128 && report.zk.salts_ok && report.zk.budget_ok,
                "{spec:?}"
            );
            assert_eq!(params.pow.query, spec.query_pow, "{spec:?}");
            let p = params.pow;
            assert!(
                [p.lookup, p.ood, p.batch, p.commit]
                    .iter()
                    .all(|&g| g <= spec.max_grinding),
                "{spec:?}"
            );
            assert_eq!(params.batching, spec.batching);
            assert_eq!(params.log_blowup, spec.log_blowup);
            assert_eq!(params.cap_height, spec.cap);
            assert_eq!(
                (fri.log_arity, fri.log_final_len, fri.input_coset_leaves),
                (spec.log_arity, spec.log_final, spec.coset_leaves)
            );
            if regime == Regime::ProvenJb {
                assert!(report.m.is_some(), "proven-JB carries its m");
            }
            assert!(row.model.is_some());
        }
        Status::Baseline => {
            assert!(spec.regime.is_none());
            let params = row.params.as_ref().expect("parameters");
            let a = ZkParams::baseline(se.ext().degree);
            assert_eq!(
                (params.log_blowup, params.num_queries, params.pow.query),
                (a.log_blowup, a.num_queries, a.query_pow_bits)
            );
            assert_eq!(
                [
                    params.pow.lookup,
                    params.pow.ood,
                    params.pow.batch,
                    params.pow.commit
                ],
                [0; 4]
            );
        }
        Status::Infeasible(reason) => assert!(!reason.is_empty(), "{spec:?}"),
        Status::Unbuildable(_) => panic!("the calculator never marks a row unbuildable"),
    }
}

/// The main matrix of prover B: {ZKTransfer, PoL} × the eight suites and
/// extensions × the three regimes × blowups 2 to 32, binary folding to a
/// constant, the root as the cap, no input coset leaves, independent
/// batching, query proof of work 16 and every other site at most 16.
#[test]
fn b_main_row_set_is_the_matrix() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BFri, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut expected = BTreeSet::new();
    for st in [Statement::ZkTransfer, Statement::Pol] {
        for se in SuiteExt::ALL {
            for regime in Regime::ALL {
                for lb in [1, 2, 3, 4, 5] {
                    expected.insert(b_main_spec(st, se, regime, lb));
                }
            }
        }
    }
    let got: BTreeSet<Spec> = main.iter().map(|r| r.spec).collect();
    assert_eq!(got.len(), main.len(), "no duplicate row");
    assert_eq!(got, expected);
    assert_eq!(main.len(), 240);
    for row in &main {
        check_b_row(row);
        assert!(
            row.spec.key().starts_with("b-fri|main|"),
            "{}",
            row.spec.key()
        );
        assert_eq!(Spec::from_key(&row.spec.key()), Some(row.spec));
    }
    // A's keys are unchanged.
    let a = main_spec(Statement::Pol, SuiteExt::KbP2Kb5, Regime::Conjectured, 3);
    assert_eq!(
        a.key(),
        "main|PoL|kb-p2|KB5|conjectured|lb3|a1|f0|c0|qp16|mg16"
    );
    assert_eq!(Spec::from_key(&a.key()), Some(a));
    let feasible = main.iter().filter(|r| r.status == Status::Feasible).count();
    assert!(feasible >= 200, "{feasible} feasible main rows");
}

/// The other sections of prover B: PoQ's three roles at the smallest
/// configuration per regime; the baseline at A's baseline parameters; the
/// grinding trade-off as A's; the FRI shape sweep (arity × final length ×
/// cap × input coset leaves × batching, 480 shapes per cell, ranked by the
/// size model); the extended sweep (blowups up to 128 and beyond where its
/// smallest shape sits at the edge, final lengths up to 128).
/// `--query-pow` and `--max-grinding` reach prover B's main rows as A's:
/// every row carries the budgets and every tuned row grinds its queries at
/// `query_pow` and every other site at most `max_grinding`.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: hundreds of calls of tune_fri"
)]
fn b_main_rows_take_query_pow() {
    let instances = BInstances::build();
    for (query_pow, max_grinding) in [(20, 8), (12, 0)] {
        let main = rows_b::main_rows(&instances, Prover::BFri, DEFAULT, query_pow, max_grinding);
        assert_eq!(main.len(), 240);
        let mut tuned = 0;
        for row in &main {
            assert_eq!(
                (row.spec.query_pow, row.spec.max_grinding),
                (query_pow, max_grinding)
            );
            if let Some(p) = row
                .params
                .as_ref()
                .filter(|_| row.status == Status::Feasible)
            {
                tuned += 1;
                assert_eq!(p.pow.query, query_pow, "{:?}", row.spec);
                let others = [p.pow.lookup, p.pow.ood, p.pow.batch, p.pow.commit];
                assert!(
                    others.iter().all(|&g| g <= max_grinding),
                    "{:?}: {others:?}",
                    row.spec
                );
            }
        }
        assert!(tuned > 0, "no feasible row at {query_pow}/{max_grinding}");
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: thousands of calls of tune_fri"
)]
fn b_sections_counts() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BFri, DEFAULT, QUERY_POW, MAX_GRINDING);
    let poq = rows_b::poq_rows(&instances, Prover::BFri, DEFAULT);
    assert_eq!(poq.len(), 9);
    for regime in Regime::ALL {
        let of: Vec<&BRow> = poq
            .iter()
            .filter(|r| r.spec.regime == Some(regime))
            .collect();
        assert_eq!(of.len(), 3, "{regime:?}");
        let roles: BTreeSet<Statement> = of.iter().map(|r| r.spec.statement).collect();
        assert_eq!(roles, Statement::POQ.into_iter().collect());
        let shapes: BTreeSet<(SuiteExt, usize)> = of
            .iter()
            .map(|r| (r.spec.suite_ext, r.spec.log_blowup))
            .collect();
        assert_eq!(shapes.len(), 1, "one configuration per regime");
    }
    poq.iter().for_each(check_b_row);
    let baseline = rows_b::baseline_rows(&instances, Prover::BFri, DEFAULT);
    assert_eq!(baseline.len(), 5 * 8);
    for row in &baseline {
        assert_eq!(row.status, Status::Baseline, "{:?}", row.spec);
        check_b_row(row);
    }
    let grinding = rows_b::grinding_rows(&instances, &main);
    assert!(grinding.len() == 6 * 36 || grinding.len() == 7 * 36);
    let budgets: BTreeSet<(usize, usize)> = grinding
        .iter()
        .map(|r| (r.spec.query_pow, r.spec.max_grinding))
        .collect();
    assert_eq!(budgets.len(), 36);
    grinding.iter().for_each(check_b_row);

    let cells = rows_b::fri_cells(&instances, &main);
    assert_eq!(cells.len(), 2 * 8 * 3);
    assert_eq!(rows_b::FRI_SHAPES, 4 * 6 * 5 * 2 * 2);
    for cell in &cells {
        assert_eq!(cell.evaluated, rows_b::FRI_SHAPES, "{:?}", cell.base);
        assert!(!cell.ranked.is_empty(), "{:?}", cell.base);
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        for row in &cell.ranked {
            assert_eq!(row.status, Status::Feasible);
            assert_eq!(row.spec.section, Section::FriShape);
            assert_eq!(row.spec.log_blowup, cell.base.log_blowup);
            check_b_row(row);
        }
    }
    let extended = rows_b::fri_extended_cells(&instances, &main, &cells);
    // Two statements × three regimes × two suite pairs: the smallest pair
    // of every cell is a KoalaBear one, so the best Goldilocks one is
    // swept too.
    assert_eq!(extended.len(), 12);
    for cell in &extended {
        assert!(cell.evaluated >= 7 * 8 * 4 * 5 * 2, "{:?}", cell.base);
        let best = cell.ranked.first().expect("a feasible extended shape");
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        // Widened where the smallest shape sat at the edge: it is inside
        // the range evaluated, or at the widening's limit.
        assert!(cell.max_log_blowup >= 7 && cell.max_log_final >= 7);
        assert!(
            best.spec.log_blowup < cell.max_log_blowup
                || cell.max_log_blowup >= rows_b::EXTENDED_LOG_BLOWUP_LIMIT,
            "{:?}: smallest at the blowup edge",
            best.spec
        );
        assert!(
            best.spec.log_final < cell.max_log_final
                || cell.max_log_final >= rows_b::EXTENDED_LOG_FINAL_LIMIT,
            "{:?}: smallest at the final-length edge",
            best.spec
        );
        cell.ranked.iter().for_each(check_b_row);
        // The frontier: at each blowup up to 128 with a feasible shape of
        // final length at most 128, the model's smallest such shape.
        for lb in 1..=rows_b::FRONTIER_LOG_MAX {
            let at: Vec<&BRow> = cell
                .ranked
                .iter()
                .filter(|r| r.spec.log_blowup == lb && r.spec.log_final <= rows_b::FRONTIER_LOG_MAX)
                .collect();
            let f: Vec<&BRow> = cell
                .frontier
                .iter()
                .filter(|r| r.spec.log_blowup == lb)
                .collect();
            match at.first() {
                None => assert!(f.is_empty()),
                Some(best) => {
                    assert_eq!(f.len(), 1, "{:?} lb{lb}", cell.base);
                    assert_eq!(f[0].spec, best.spec);
                    assert!(at.iter().all(|r| r.model_bytes() >= f[0].model_bytes()));
                }
            }
        }
    }
}

/// Prover B's instance of `st` in `se`'s suite, rebuilt here from the
/// prover's shape at a configuration of its own.
fn fresh_b_instance(se: SuiteExt, st: Statement) -> calc_b::Instance {
    use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
    use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb6, Kb8};
    use pq_prover_b::{FriParams, Prepared, ProofShape, stark::BParams, stark::PowSites};
    fn shape<S: pq_air::AirSuite, EF: pq_prover_b::BExt<S::F>>(st: Statement) -> calc_b::Instance
    where
        S::F: p3_field::TwoAdicField + Ord,
    {
        let circuit = match st {
            Statement::ZkTransfer => transfer_circuit::<S>(),
            Statement::Pol => pol_circuit::<S>(),
            _ => poq_circuit::<S>(),
        };
        let params = BParams {
            log_blowup: 2,
            num_queries: 3,
            pow: PowSites::default(),
            batching: Batching::Independent,
            cap_height: 1,
            salt_elems: pq_prover_b::zk::salt_elems::<S::F>(),
        };
        let fri = FriParams {
            log_arity: 2,
            log_final_len: 1,
            input_coset_leaves: false,
        };
        let p = Prepared::<S, EF, pq_prover_b::Fri>::new(st.id(), circuit, params, fri)
            .expect("a configuration B accepts");
        calc_b::Instance::from_shape(&ProofShape::of(&p))
    }
    use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
    match se {
        SuiteExt::GlP2Gl3 => shape::<GlP2, Gl3>(st),
        SuiteExt::GlP2Gl5 => shape::<GlP2, Gl5>(st),
        SuiteExt::GlRpoGl3 => shape::<GlRpo, Gl3>(st),
        SuiteExt::GlRpoGl5 => shape::<GlRpo, Gl5>(st),
        SuiteExt::KbP2Kb5 => shape::<KbP2, Kb5>(st),
        SuiteExt::KbP2Kb8 => shape::<KbP2, Kb8>(st),
        SuiteExt::KbRpoKb5 => shape::<KbRpo, Kb5>(st),
        SuiteExt::KbRpoKb8 => shape::<KbRpo, Kb8>(st),
        SuiteExt::GlRpoP2Gl3 => shape::<GlRpoP2, Gl3>(st),
        SuiteExt::GlRpoP2Gl5 => shape::<GlRpoP2, Gl5>(st),
        SuiteExt::KbRpoP2Kb5 => shape::<KbRpoP2, Kb5>(st),
        SuiteExt::KbRpoP2Kb8 => shape::<KbRpoP2, Kb8>(st),
        SuiteExt::KbP2Kb6 => shape::<KbP2, Kb6>(st),
        SuiteExt::KbRpoKb6 => shape::<KbRpo, Kb6>(st),
        SuiteExt::KbRpoP2Kb6 => shape::<KbRpoP2, Kb6>(st),
    }
}

/// Prover B's instances over KB⁶, held and built alone, are the prover's
/// shapes, rebuilt here.
#[test]
fn kb6_instances_are_the_provers() {
    let instances = BInstances::build();
    for se in SuiteExt::SEXTIC {
        for st in [Statement::ZkTransfer, Statement::Pol, Statement::PoqCore] {
            let fresh = fresh_b_instance(se, st);
            assert_eq!(*instances.get(se, st), fresh, "{se:?} {st:?}");
            assert_eq!(rows_b::instance_of(se, st), fresh, "{se:?} {st:?}");
        }
    }
}

/// One KB⁶ row per candidate, suite and regime at blowup 8, ZKTransfer and
/// PoL in turn, proven and verified with a key rebuilt by a statement
/// prepared afresh; the size model is within 8 % of the proof. STIR's main
/// shape is refused on the two RPO statement suites in proven-UDR there.
///
/// The size model is an expectation over the query positions, which each proof
/// draws afresh (operating-system entropy): the queries share more or fewer
/// Merkle nodes. Over 50 proofs of each of these 25 rows, the model's relative
/// error has a mean within 0.3 %, a standard deviation of 0.5 to 1.4 % and a
/// largest value of 3.6 %. The limit, 8 %, is five of the largest standard
/// deviations (7.2 %) rounded up to the next whole percent.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_kb6_rows_verify_with_a_fresh_key() {
    let instances = BInstances::build();
    let mut i = 0;
    let mut infeasible = Vec::new();
    for prover in [Prover::BFri, Prover::BStir, Prover::BWhir] {
        for se in SuiteExt::SEXTIC {
            for regime in Regime::ALL {
                let st = [Statement::ZkTransfer, Statement::Pol][i % 2];
                let spec = rows_b::main_spec(prover, st, se, regime, 3);
                let row = rows_b::evaluate(&spec, instances.get(se, st));
                i += 1;
                if row.status != Status::Feasible {
                    infeasible.push((prover, se, regime));
                    continue;
                }
                let m = pq_bench::measure_b::measure(&row, 1, BulkRng::ALL[i % 2])
                    .unwrap_or_else(|e| panic!("{spec:?}: {e}"));
                assert!(m.fresh_key_ok, "{spec:?}");
                let total = m.proofs[0].breakdown.total;
                let err = (row.model_bytes() - total) / total;
                assert!(err.abs() < 0.08, "{spec:?}: {err}");
            }
        }
    }
    let refused = [SuiteExt::KbRpoKb6, SuiteExt::KbRpoP2Kb6];
    assert_eq!(
        infeasible,
        refused.map(|se| (Prover::BStir, se, Regime::ProvenUdr))
    );
}

/// Every figure of a prover-B record is `pq-security`'s: compared with a
/// fresh `assess_fri` and `prover_b_size::size` of its configuration, on an
/// instance rebuilt from the prover.
#[test]
fn every_b_figure_comes_from_pq_security() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BFri, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut all = main.clone();
    all.extend(rows_b::baseline_rows(&instances, Prover::BFri, DEFAULT));
    let mut fresh = std::collections::HashMap::new();
    let mut checked = 0;
    for row in &all {
        let rec: Record = row.record(None, None);
        assert_eq!(rec.get("key"), row.spec.key());
        assert_eq!(Spec::from_key(&rec.get("key")), Some(row.spec));
        assert_eq!(rec.get("status"), row.status.name());
        assert_eq!(
            rec.get("batching"),
            pq_bench::spec::batching_name(row.spec.batching)
        );
        assert_eq!(rec.get("coset_leaves"), row.spec.coset_leaves.to_string());
        let (Some(params), Some(fri)) = (&row.params, row.fri()) else {
            assert_eq!(rec.get("queries"), "");
            continue;
        };
        let se = row.spec.suite_ext;
        let inst = fresh
            .entry((se, row.spec.statement.circuit()))
            .or_insert_with(|| fresh_b_instance(se, row.spec.statement))
            .clone();
        assert_eq!(&inst, instances.get(se, row.spec.statement));
        let ext = se.ext();
        let hash = fresh_hash(se);
        let reports = calc_b::assess_fri(&inst, params, &fri, ext, &hash).expect("assess_fri");
        let model = prover_b_size::size(&inst, params, &fri, ext, &hash).expect("size");
        for (i, name) in ["udr", "jb", "conj"].iter().enumerate() {
            assert_eq!(
                rec.get(&format!("{name}_bits")),
                f2(reports[i].composed_bits)
            );
            assert_eq!(rec.get(&format!("{name}_binding")), reports[i].binding_term);
            assert_eq!(
                rec.get(&format!("{name}_quantum")),
                f2(reports[i].quantum_bits)
            );
        }
        if let Some(regime) = row.spec.regime {
            let r = reports.iter().find(|r| r.regime == regime).unwrap();
            assert_eq!(rec.get("composed_bits"), f2(r.composed_bits));
            assert_eq!(rec.get("algebraic_bits"), f2(r.algebraic_bits));
        }
        assert_eq!(
            rec.get("jb_m"),
            reports[1].m.map_or(String::new(), |m| m.to_string())
        );
        let p = params.pow;
        for (col, v) in [
            ("queries", params.num_queries),
            ("g_lookup", p.lookup),
            ("g_ood", p.ood),
            ("g_batch", p.batch),
            ("g_commit", p.commit),
            ("g_query", p.query),
        ] {
            assert_eq!(rec.get(col), v.to_string(), "{col}");
        }
        let zkt = &reports[0].zk;
        assert_eq!(rec.get("zk_total"), f2(zkt.total));
        assert_eq!(rec.get("salt_bits"), f2(zkt.salt_bits));
        assert_eq!(rec.get("log2_leaves"), f2(zkt.log2_leaves));
        assert_eq!(rec.get("salts_ok"), zkt.salts_ok.to_string());
        assert_eq!(rec.get("budget_ok"), zkt.budget_ok.to_string());
        assert_eq!(rec.get("model_bytes"), format!("{:.0}", model.total()));
        let rounds = pq_prover_b::iopp::fri::fold_schedule(
            inst.log_degree(),
            fri.log_arity,
            fri.log_final_len,
        )
        .len();
        assert_eq!(
            rec.get("expected_hashes"),
            format!(
                "{:.0}",
                calc_b::grinding(&p).work(rounds, inst.logup.is_some())
            )
        );
        checked += 1;
    }
    assert!(checked > 230, "{checked} rows with a configuration");
}

/// One prover-B row per suite, extension and regime, ZKTransfer and PoL in
/// turn, both bulk generators in turn, proven and verified with a key
/// rebuilt from the circuit by a statement prepared afresh (inside
/// `measure_b::measure`); the decoded byte breakdown accounts for the
/// proof, and the size model, an expectation over the query positions, is
/// within 7 % of it.
///
/// The size model is an expectation over the query positions, which each proof
/// draws afresh (operating-system entropy): the queries share more or fewer
/// Merkle nodes. Over 50 proofs of each of these 24 rows, the model's relative
/// error has a mean within 0.2 %, a standard deviation of 0.5 to 1.2 % and a
/// largest value of 4.2 %. The limit, 7 %, is five of the largest standard
/// deviations (6.2 %) rounded up to the next whole percent.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_b_rows_verify_with_a_fresh_key() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BFri, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut proven = 0;
    for (i, se) in SuiteExt::ALL.into_iter().enumerate() {
        for (j, regime) in Regime::ALL.into_iter().enumerate() {
            let st = if (i + j) % 2 == 0 {
                Statement::ZkTransfer
            } else {
                Statement::Pol
            };
            let row = main
                .iter()
                .find(|r| r.spec == b_main_spec(st, se, regime, 3) && r.status == Status::Feasible)
                .unwrap_or_else(|| panic!("a feasible {st:?} {se:?} {regime:?} row"));
            let bulk = BulkRng::ALL[(i + j) % 2];
            let m = pq_bench::measure_b::measure(row, 1, bulk)
                .unwrap_or_else(|e| panic!("{:?}: {e}", row.spec));
            assert!(m.fresh_key_ok, "{:?}", row.spec);
            assert_eq!(m.proofs.len(), 1);
            let b = &m.proofs[0].breakdown;
            // Only the multi-openings' LEB128 counts are left unassigned.
            assert!(
                b.other >= 0.0 && b.other < 0.01 * b.total,
                "{:?}: other {}",
                row.spec,
                b.other
            );
            let model = row.model_bytes();
            let err = (model - b.total) / b.total;
            assert!(
                err.abs() < 0.07,
                "{:?}: model {model}, measured {}",
                row.spec,
                b.total
            );
            proven += 1;
        }
    }
    assert_eq!(proven, 24);
}

/// Prover B's CSV (`docs/benchmarks/<rows_b::CSV_STEM>.csv`), which must
/// exist. Calculator only, nothing proven.
///
/// - Every row is sized again by `rows_b::evaluate` from its key to the same
///   status and calculator columns, with no duplicate key; the main, PoQ,
///   baseline and grinding sections hold exactly the binary's rows (by
///   count; `b_csv_sweeps_are_the_binarys` checks the FRI shape and extended
///   sections' key sets, release only).
/// - Every measured row verified with a rebuilt key, names the faster
///   generator, carries both generators' times, reports the faster's.
/// - Every measured row has four-thread times or is `skipped: over budget
///   estimate`; a row with four-thread times is within budget exactly when
///   its time is under it.
#[test]
fn b_csv_matches_the_calculator() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../docs/benchmarks/{}.csv", rows_b::CSV_STEM));
    // Committed with the document: its absence is a failure.
    assert!(path.exists(), "{}: missing", path.display());
    let records = table::read(&path).expect("prover B's CSV");
    let instances = BInstances::build();
    let columns = table::columns_of(&records);
    let first_measured = columns
        .iter()
        .position(|c| *c == table::FIRST_MEASURED)
        .unwrap();
    let mut keys = BTreeSet::new();
    let mut per_section = std::collections::BTreeMap::<String, usize>::new();
    for rec in &records {
        let key = rec.get("key");
        assert!(keys.insert(key.clone()), "{key}: duplicate");
        let spec = Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}"));
        assert_eq!(spec.prover, Prover::BFri, "{key}");
        let row = rows_b::evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
        let fresh = row.record(None, None);
        let unbuildable = rec.get("status") == "unbuildable";
        if unbuildable {
            assert_eq!(row.status, Status::Feasible, "{key}");
        }
        for c in &columns[..first_measured] {
            if unbuildable && (*c == "status" || *c == "reason") {
                continue;
            }
            assert_eq!(rec.get(c), fresh.get(c), "{key}: column {c}");
        }
        if !rec.get("bytes_mean").is_empty() {
            assert_eq!(rec.get("fresh_key_ok"), "true", "{key}");
            let fast = BulkRng::from_name(&rec.get("fast_rng"))
                .unwrap_or_else(|| panic!("{key}: fast_rng {:?}", rec.get("fast_rng")));
            let pool = |b: BulkRng| {
                rec.num(&format!("prove_ms_pool_{}", table::generator_suffix(b)))
                    .unwrap_or_else(|| panic!("{key}: {} pool time", b.name()))
            };
            for b in BulkRng::ALL {
                assert!(
                    pool(fast) <= pool(b),
                    "{key}: {} is not the faster",
                    fast.name()
                );
            }
            let g = table::generator_suffix(fast);
            assert_eq!(
                rec.get("prove_ms_pool"),
                rec.get(&format!("prove_ms_pool_{g}"))
            );
            assert_eq!(rec.get("prove_ms_1t"), rec.get(&format!("prove_ms_1t_{g}")));
            if spec.section != Section::Grinding {
                for b in BulkRng::ALL {
                    let one = format!("prove_ms_1t_{}", table::generator_suffix(b));
                    assert!(rec.num(&one).is_some(), "{key}: {one}");
                }
            }
            // The size model is within 5 % of the measured mean.
            let err: f64 = rec.num("model_err_pct").expect("a model error");
            assert!(err.abs() < 5.0, "{key}: model error {err} %");
        }
        *per_section.entry(rec.get("section")).or_default() += 1;
    }
    for rec in records.iter().filter(|r| !r.get("bytes_mean").is_empty()) {
        let key = rec.get("key");
        let budget = table::wallet_budget_ms(&rec.get("statement"));
        let within = rec.get("within_budget");
        if within == table::SKIPPED_OVER_BUDGET {
            assert!(table::over_budget_estimate(rec), "{key}: skipped");
            assert!(rec.get("prove_ms_4t").is_empty(), "{key}");
            continue;
        }
        let four = rec
            .num("prove_ms_4t")
            .unwrap_or_else(|| panic!("{key}: no four-thread time"));
        let fast = BulkRng::from_name(&rec.get("fast_rng_4t"))
            .unwrap_or_else(|| panic!("{key}: fast_rng_4t {:?}", rec.get("fast_rng_4t")));
        let t = |b: BulkRng| {
            rec.num(&format!("prove_ms_4t_{}", table::generator_suffix(b)))
                .unwrap_or_else(|| panic!("{key}: {} four-thread time", b.name()))
        };
        for b in BulkRng::ALL {
            assert!(t(fast) <= t(b), "{key}: {} is not the faster", fast.name());
        }
        assert_eq!(four, t(fast), "{key}");
        match budget {
            Some(budget) => assert_eq!(within, (four < budget).to_string(), "{key}"),
            None => assert_eq!(within, "", "{key}"),
        }
    }
    let main = rows_b::main_rows(&instances, Prover::BFri, DEFAULT, QUERY_POW, MAX_GRINDING);
    let grinding = rows_b::grinding_rows(&instances, &main).len();
    for (s, n) in [
        ("main", 240),
        ("poq", 9),
        ("baseline", 40),
        ("grinding", grinding),
    ] {
        assert_eq!(per_section.get(s).copied().unwrap_or(0), n, "{s}");
    }
    assert!(per_section["fri-shape"] >= 48 * rows::TOP);
    assert!(per_section["fri-extended"] >= 6 * rows::TOP);
}

/// The FRI shape and extended sections of prover B's CSV hold exactly the
/// rows the binary builds: the top `TOP` shapes of every FRI shape
/// cell; the top `TOP` of every extended cell and its frontier
/// (`rows_b::frontier`). No row was unbuildable, so the top ones are the
/// first ranked.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: thousands of calls of tune_fri"
)]
fn b_csv_sweeps_are_the_binarys() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../docs/benchmarks/{}.csv", rows_b::CSV_STEM));
    assert!(path.exists(), "{}: missing", path.display());
    let records = table::read(&path).expect("prover B's CSV");
    assert!(records.iter().all(|r| r.get("status") != "unbuildable"));
    let keys = |section: &str| -> BTreeSet<String> {
        records
            .iter()
            .filter(|r| r.get("section") == section)
            .map(|r| r.get("key"))
            .collect()
    };
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BFri, DEFAULT, QUERY_POW, MAX_GRINDING);
    let cells = rows_b::fri_cells(&instances, &main);
    let top = |cells: &[rows_b::BFriCell]| -> BTreeSet<String> {
        cells
            .iter()
            .flat_map(|c| c.ranked.iter().take(rows::TOP))
            .map(|r| r.spec.key())
            .collect()
    };
    assert_eq!(keys("fri-shape"), top(&cells));
    let extended = rows_b::fri_extended_cells(&instances, &main, &cells);
    let mut built = top(&extended);
    built.extend(
        extended
            .iter()
            .flat_map(|c| &c.frontier)
            .map(|r| r.spec.key()),
    );
    assert_eq!(keys("fri-extended"), built);
}

// ---------------------------------------------------------------------------
// Prover B with STIR (`--prover b-stir`, `pq_bench::rows_stir`).

use pq_bench::rows_stir;
use pq_prover_b::iopp::stir::{self as stir_iopp, StirParams};
use pq_security::prover_b_stir as calc_stir;

fn stir_main_spec(st: Statement, se: SuiteExt, regime: Regime, log_blowup: usize) -> Spec {
    Spec {
        prover: Prover::BStir,
        batching: Batching::Independent,
        log_arity: 4,
        log_final: 6,
        coset_leaves: true,
        log_first_folding: 1,
        ..main_spec(st, se, regime, log_blowup)
    }
}

/// The checks every STIR row must pass whatever its section.
fn check_stir_row(row: &BRow) {
    let spec = &row.spec;
    assert_eq!(spec.prover, Prover::BStir);
    assert!(
        spec.coset_leaves,
        "STIR's input leaves are cosets: {spec:?}"
    );
    assert!(spec.log_first_folding >= 1, "{spec:?}");
    assert!(row.fri().is_none(), "{spec:?}");
    match &row.status {
        Status::Feasible => {
            let regime = spec.regime.expect("a regime");
            let params = row.params.as_ref().expect("a configuration");
            let s = row.stir().expect("STIR's parameters");
            let report = &row.reports[Regime::ALL.iter().position(|r| *r == regime).unwrap()];
            assert!(report.passes_128, "{spec:?}");
            assert!(report.composed_bits >= 128.0, "{spec:?}");
            assert!(
                report.zk.passes_128 && report.zk.salts_ok && report.zk.budget_ok,
                "{spec:?}"
            );
            assert_eq!(params.pow.query, spec.query_pow, "{spec:?}");
            let p = params.pow;
            assert!(
                [p.lookup, p.ood, p.batch, p.commit]
                    .iter()
                    .all(|&g| g <= spec.max_grinding),
                "{spec:?}"
            );
            assert_eq!(params.batching, spec.batching);
            assert_eq!(params.log_blowup, spec.log_blowup);
            assert_eq!(params.cap_height, spec.cap);
            assert_eq!(
                (s.log_first_folding, s.log_folding, s.log_final_len),
                (spec.log_first_folding, spec.log_arity, spec.log_final)
            );
            assert_eq!(s.round_queries.len() + 1, row.fold_rounds, "{spec:?}");
            if regime == Regime::ProvenJb {
                assert!(report.m.is_some(), "proven-JB carries its m");
                assert_eq!(report.round_m.len(), s.round_queries.len(), "{spec:?}");
            }
            assert!(row.model.is_some());
        }
        Status::Baseline => {
            assert!(spec.regime.is_none());
            assert!(row.stir().is_some());
        }
        Status::Infeasible(reason) => assert!(!reason.is_empty(), "{spec:?}"),
        Status::Unbuildable(_) => panic!("the calculator never marks a row unbuildable"),
    }
}

/// STIR's main matrix: {ZKTransfer, PoL} × the eight suites and extensions
/// × the three regimes × blowups 2 to 32 at STIR's main shape (first fold
/// by 2, later folds by 16, final polynomial 64, the root as the cap,
/// independent batching, query proof of work 16, every other site at most
/// 16), keyed `b-stir|main|…`.
#[test]
fn stir_main_row_set_is_the_matrix() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BStir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut expected = BTreeSet::new();
    for st in [Statement::ZkTransfer, Statement::Pol] {
        for se in SuiteExt::ALL {
            for regime in Regime::ALL {
                for lb in [1, 2, 3, 4, 5] {
                    expected.insert(stir_main_spec(st, se, regime, lb));
                }
            }
        }
    }
    assert_eq!(
        (rows_stir::STIR_FIRST_MAIN, rows_stir::STIR_MAIN),
        (1, (4, 6))
    );
    let got: BTreeSet<Spec> = main.iter().map(|r| r.spec).collect();
    assert_eq!(got.len(), main.len(), "no duplicate row");
    assert_eq!(got, expected);
    assert_eq!(main.len(), 240);
    assert_eq!(
        rows_stir::stir_main_specs(DEFAULT)
            .into_iter()
            .collect::<BTreeSet<_>>(),
        expected
    );
    for row in &main {
        check_stir_row(row);
        let key = row.spec.key();
        assert!(key.starts_with("b-stir|main|"), "{key}");
        assert!(key.ends_with("|independent|cl1|ff1"), "{key}");
        assert_eq!(Spec::from_key(&key), Some(row.spec));
    }
    // B-FRI's keys are unchanged.
    let fri = b_main_spec(Statement::Pol, SuiteExt::KbP2Kb5, Regime::Conjectured, 3);
    assert_eq!(
        fri.key(),
        "b-fri|main|PoL|kb-p2|KB5|conjectured|lb3|a1|f0|c0|qp16|mg16|independent|cl0"
    );
    let feasible = main.iter().filter(|r| r.status == Status::Feasible).count();
    assert!(feasible >= 200, "{feasible} feasible main rows");
}

/// STIR's other sections: PoQ's three roles at one configuration per
/// regime; the baseline of every statement; the grinding trade-off; the
/// STIR shape sweep (first fold × later folds × final length × cap ×
/// batching, 840 shapes per cell, ranked by the size model); the extended
/// sweep (every first and later fold, widened while its smallest shape sits
/// at the edge) with its frontier; the model check (later folds by 4, final
/// lengths 8 to 16, caps 3 and 4, every first fold: finals of 2 or 4 are
/// refused with folds by 4, `t_{M−1} + s` staying below `d_M`); and the
/// calibration's 24 rows spread over them.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: thousands of calls of tune_stir"
)]
fn stir_sections_counts() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BStir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let poq = rows_b::poq_rows(&instances, Prover::BStir, DEFAULT);
    assert_eq!(poq.len(), 9);
    for regime in Regime::ALL {
        let of: Vec<&BRow> = poq
            .iter()
            .filter(|r| r.spec.regime == Some(regime))
            .collect();
        assert_eq!(of.len(), 3, "{regime:?}");
        let roles: BTreeSet<Statement> = of.iter().map(|r| r.spec.statement).collect();
        assert_eq!(roles, Statement::POQ.into_iter().collect());
        let shapes: BTreeSet<(SuiteExt, usize)> = of
            .iter()
            .map(|r| (r.spec.suite_ext, r.spec.log_blowup))
            .collect();
        assert_eq!(shapes.len(), 1, "one configuration per regime");
    }
    poq.iter().for_each(check_stir_row);
    let baseline = rows_b::baseline_rows(&instances, Prover::BStir, DEFAULT);
    assert_eq!(baseline.len(), 5 * 8);
    baseline.iter().for_each(check_stir_row);
    let grinding = rows_b::grinding_rows(&instances, &main);
    assert!(grinding.len() == 6 * 36 || grinding.len() == 7 * 36);
    let budgets: BTreeSet<(usize, usize)> = grinding
        .iter()
        .map(|r| (r.spec.query_pow, r.spec.max_grinding))
        .collect();
    assert_eq!(budgets.len(), 36);
    grinding.iter().for_each(check_stir_row);

    let cells = rows_stir::stir_cells(&instances, &main);
    let with_main: BTreeSet<String> = main
        .iter()
        .filter(|r| r.status == Status::Feasible)
        .map(|r| format!("{:?}", (r.spec.statement, r.spec.suite_ext, r.spec.regime)))
        .collect();
    assert_eq!(cells.len(), with_main.len());
    assert_eq!(rows_stir::STIR_SHAPES, 4 * 3 * 7 * 5 * 2);
    for cell in &cells {
        assert_eq!(cell.evaluated, rows_stir::STIR_SHAPES, "{:?}", cell.base);
        assert!(!cell.ranked.is_empty(), "{:?}", cell.base);
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        for row in &cell.ranked {
            assert_eq!(row.status, Status::Feasible);
            assert_eq!(row.spec.section, Section::StirShape);
            assert_eq!(row.spec.log_blowup, cell.base.log_blowup);
            assert!(rows_stir::STIR_LOG_FIRST_FOLDINGS.contains(&row.spec.log_first_folding));
            assert!(rows_stir::STIR_LOG_FOLDINGS.contains(&row.spec.log_arity));
            assert!(rows_stir::STIR_LOG_FINALS.contains(&row.spec.log_final));
            check_stir_row(row);
        }
    }
    let extended = rows_stir::stir_extended_cells(&instances, &main, &cells);
    assert!(
        (6..=12).contains(&extended.len()),
        "{} extended cells",
        extended.len()
    );
    for cell in &extended {
        assert!(cell.evaluated >= 7 * 8 * 12 * 5, "{:?}", cell.base);
        let best = cell.ranked.first().expect("a feasible extended shape");
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        assert!(cell.max_log_blowup >= 7 && cell.max_log_final >= 7);
        assert!(
            best.spec.log_blowup < cell.max_log_blowup
                || cell.max_log_blowup >= rows_b::EXTENDED_LOG_BLOWUP_LIMIT,
            "{:?}: smallest at the blowup edge",
            best.spec
        );
        assert!(
            best.spec.log_final < cell.max_log_final
                || cell.max_log_final >= rows_b::EXTENDED_LOG_FINAL_LIMIT,
            "{:?}: smallest at the final-length edge",
            best.spec
        );
        for row in &cell.ranked {
            assert_eq!(row.spec.section, Section::StirExtended);
            check_stir_row(row);
        }
        assert_eq!(
            cell.frontier.iter().map(|r| r.spec).collect::<Vec<_>>(),
            rows_b::frontier(&cell.ranked)
                .iter()
                .map(|r| r.spec)
                .collect::<Vec<_>>()
        );
        assert!(!cell.frontier.is_empty(), "{:?}", cell.base);
    }
    let check = rows_stir::model_check_rows(&instances, DEFAULT);
    let first_folds: BTreeSet<usize> = check
        .iter()
        .filter(|r| r.status == Status::Feasible)
        .map(|r| r.spec.log_first_folding)
        .collect();
    assert_eq!(
        first_folds,
        rows_stir::STIR_LOG_FIRST_FOLDINGS.collect(),
        "a feasible model-check row per first fold"
    );
    for row in &check {
        assert_eq!(row.spec.section, Section::ModelCheck);
        assert_eq!(row.spec.log_arity, 2);
        assert!((3..=4).contains(&row.spec.log_final));
        assert!((3..=4).contains(&row.spec.cap));
        check_stir_row(row);
    }

    // The calibration: 24 proven rows over the sections, both statements,
    // both fields, low and high blowups.
    let top = |cells: &[rows_b::BFriCell]| -> Vec<BRow> {
        cells
            .iter()
            .flat_map(|c| c.ranked.iter().take(rows::TOP).cloned())
            .collect()
    };
    let mut all: Vec<BRow> = main.clone();
    all.extend(poq);
    all.extend(baseline);
    all.extend(grinding);
    all.extend(top(&cells));
    all.extend(check);
    all.extend(top(&extended));
    all.extend(extended.iter().flat_map(|c| c.frontier.clone()));
    let refs: Vec<&BRow> = all.iter().collect();
    let keys = rows_stir::calibration_keys(&refs);
    assert_eq!(keys.len(), rows_stir::CALIBRATION_ROWS);
    assert_eq!(keys.iter().collect::<BTreeSet<_>>().len(), keys.len());
    let specs: Vec<Spec> = keys
        .iter()
        .map(|k| Spec::from_key(k).expect("a key"))
        .collect();
    for spec in &specs {
        let row = all.iter().find(|r| r.spec == *spec).expect("a built row");
        assert!(row.status.is_proven(), "{spec:?}");
    }
    let sections: BTreeSet<Section> = specs.iter().map(|s| s.section).collect();
    assert_eq!(sections, Section::STIR.into_iter().collect());
    let statements: BTreeSet<Statement> = specs.iter().map(|s| s.statement).collect();
    assert!(statements.contains(&Statement::ZkTransfer) && statements.contains(&Statement::Pol));
    for field in [BaseField::Goldilocks, BaseField::KoalaBear] {
        assert!(
            specs.iter().any(|s| s.suite_ext.ext().field == field),
            "{field:?}"
        );
    }
    assert!(specs.iter().any(|s| s.log_blowup <= 2));
    assert!(specs.iter().any(|s| s.log_blowup >= 5));
}

/// Every figure of a STIR record is `pq-security`'s: compared with a fresh
/// `assess_stir` and `size_stir` of its configuration, on an instance
/// rebuilt from the prover; STIR's own columns (first fold, `s`, `t_1/…/t_M`,
/// the proven-JB round multiplicities) are its parameters and report's.
#[test]
fn every_stir_figure_comes_from_pq_security() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BStir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut all = main.clone();
    all.extend(rows_b::baseline_rows(&instances, Prover::BStir, DEFAULT));
    let mut fresh = std::collections::HashMap::new();
    let join = |v: &[usize]| {
        v.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("/")
    };
    let mut checked = 0;
    for row in &all {
        let rec: Record = row.record(None, None);
        assert_eq!(rec.get("key"), row.spec.key());
        assert_eq!(Spec::from_key(&rec.get("key")), Some(row.spec));
        assert_eq!(rec.get("status"), row.status.name());
        assert_eq!(rec.get("batching"), "independent");
        assert_eq!(rec.get("coset_leaves"), "true");
        assert_eq!(rec.get("log_first_folding"), "1");
        let (Some(params), Some(s)) = (&row.params, row.stir()) else {
            assert_eq!(rec.get("queries"), "");
            assert_eq!(rec.get("round_queries"), "");
            continue;
        };
        let se = row.spec.suite_ext;
        let inst = fresh
            .entry((se, row.spec.statement.circuit()))
            .or_insert_with(|| fresh_b_instance(se, row.spec.statement))
            .clone();
        assert_eq!(&inst, instances.get(se, row.spec.statement));
        let ext = se.ext();
        let hash = fresh_hash(se);
        let reports = calc_stir::assess_stir(&inst, params, s, ext, &hash).expect("assess_stir");
        let model = prover_b_size::size_stir(&inst, params, s, ext, &hash).expect("size_stir");
        for (i, name) in ["udr", "jb", "conj"].iter().enumerate() {
            assert_eq!(
                rec.get(&format!("{name}_bits")),
                f2(reports[i].composed_bits)
            );
            assert_eq!(rec.get(&format!("{name}_binding")), reports[i].binding_term);
        }
        if let Some(regime) = row.spec.regime {
            let r = reports.iter().find(|r| r.regime == regime).unwrap();
            assert_eq!(rec.get("composed_bits"), f2(r.composed_bits));
            assert_eq!(rec.get("algebraic_bits"), f2(r.algebraic_bits));
        } else {
            assert_eq!(rec.get("composed_bits"), "");
        }
        assert_eq!(
            rec.get("jb_m"),
            reports[1].m.map_or(String::new(), |m| m.to_string())
        );
        assert_eq!(rec.get("round_m"), join(&reports[1].round_m));
        assert_eq!(rec.get("ood_samples"), s.ood_samples.to_string());
        assert_eq!(rec.get("round_queries"), join(&s.round_queries));
        let p = params.pow;
        for (col, v) in [
            ("queries", params.num_queries),
            ("g_lookup", p.lookup),
            ("g_ood", p.ood),
            ("g_batch", p.batch),
            ("g_commit", p.commit),
            ("g_query", p.query),
        ] {
            assert_eq!(rec.get(col), v.to_string(), "{col}");
        }
        let zkt = &reports[0].zk;
        assert_eq!(rec.get("zk_total"), f2(zkt.total));
        assert_eq!(rec.get("log2_leaves"), f2(zkt.log2_leaves));
        assert_eq!(rec.get("salts_ok"), zkt.salts_ok.to_string());
        assert_eq!(rec.get("budget_ok"), zkt.budget_ok.to_string());
        assert_eq!(rec.get("model_bytes"), format!("{:.0}", model.total()));
        // STIR folds M + 1 times, each ground at the commit site.
        let folds =
            stir_iopp::rounds(inst.log_degree() + params.log_blowup, inst.log_degree(), s).len();
        assert_eq!(folds, s.round_queries.len() + 1);
        assert_eq!(rec.get("fold_rounds"), folds.to_string());
        assert_eq!(
            rec.get("expected_hashes"),
            format!(
                "{:.0}",
                calc_b::grinding(&p).work(folds, inst.logup.is_some())
            )
        );
        checked += 1;
    }
    assert!(checked > 240, "{checked} rows with a configuration");
}

/// One STIR row per suite, extension and regime (the first feasible main
/// row from blowup 8 up), ZKTransfer and PoL in turn, both bulk generators
/// in turn, proven and verified with a key rebuilt from the circuit by a
/// statement prepared afresh (inside `measure_b::measure`); the decoded
/// byte breakdown accounts for the proof (its out-of-domain replies `s`
/// per round), and the size model is within 5 % of it.
///
/// The size model is an expectation over the query positions, which each proof
/// draws afresh (operating-system entropy): the queries share more or fewer
/// Merkle nodes. Over 50 proofs of each of these 24 rows, the model's relative
/// error has a mean within 0.2 %, a standard deviation of 0.4 to 1.0 % and a
/// largest value of 4.3 %. The limit, 5 %, is five of the largest standard
/// deviations (4.8 %) rounded up to the next whole percent.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_stir_rows_verify_with_a_fresh_key() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BStir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut proven = 0;
    for (i, se) in SuiteExt::ALL.into_iter().enumerate() {
        for (j, regime) in Regime::ALL.into_iter().enumerate() {
            let st = if (i + j) % 2 == 0 {
                Statement::ZkTransfer
            } else {
                Statement::Pol
            };
            let row = (3..=5)
                .find_map(|lb| {
                    main.iter().find(|r| {
                        r.spec == stir_main_spec(st, se, regime, lb) && r.status == Status::Feasible
                    })
                })
                .unwrap_or_else(|| panic!("a feasible {st:?} {se:?} {regime:?} row"));
            let s = row.stir().expect("STIR's parameters");
            let bulk = BulkRng::ALL[(i + j) % 2];
            let m = pq_bench::measure_b::measure(row, 1, bulk)
                .unwrap_or_else(|e| panic!("{:?}: {e}", row.spec));
            assert!(m.fresh_key_ok, "{:?}", row.spec);
            assert_eq!(m.proofs.len(), 1);
            let b = &m.proofs[0].breakdown;
            assert!(
                b.other >= 0.0 && b.other < 0.01 * b.total,
                "{:?}: other {}",
                row.spec,
                b.other
            );
            assert_eq!(
                b.iopp_ood,
                (s.ood_samples * s.round_queries.len() * se.ext().element_bytes()) as f64,
                "{:?}",
                row.spec
            );
            assert!(b.fri_commits > 0.0 && b.fri_siblings > 0.0 && b.fri_salts > 0.0);
            let model = row.model_bytes();
            let err = (model - b.total) / b.total;
            assert!(
                err.abs() < 0.05,
                "{:?}: model {model}, measured {}",
                row.spec,
                b.total
            );
            // The record names the IOPP's parts `b_iopp_*`.
            let rec = row.record(Some(&m), None);
            assert_eq!(rec.get("b_iopp_ood"), format!("{:.0}", b.iopp_ood));
            assert_eq!(rec.get("b_iopp_commits"), format!("{:.0}", b.fri_commits));
            assert_eq!(
                rec.get("b_fri_commits"),
                "",
                "STIR's record names them b_iopp_*"
            );
            assert!(rec.line().split(',').count() == table::columns_for("b-stir|").len());
            proven += 1;
        }
    }
    assert_eq!(proven, 24);
}

/// STIR's baseline: every statement, suite and extension at `ρ = 1/8`,
/// every query count A's 38 (`t_0 = … = t_M`), one out-of-domain sample,
/// STIR's main shape, 16 bits at the commit and query sites and none
/// elsewhere, independent batching, no level claimed.
#[test]
fn stir_baseline_has_38_queries_per_round() {
    let instances = BInstances::build();
    let baseline = rows_b::baseline_rows(&instances, Prover::BStir, DEFAULT);
    assert_eq!(baseline.len(), 5 * 8);
    let mut specs = BTreeSet::new();
    for row in &baseline {
        let spec = row.spec;
        specs.insert((spec.statement, spec.suite_ext));
        assert_eq!(row.status, Status::Baseline, "{spec:?}");
        assert_eq!(spec.section, Section::Baseline);
        assert_eq!(spec.regime, None);
        assert_eq!(
            (
                spec.log_blowup,
                spec.log_first_folding,
                spec.log_arity,
                spec.log_final,
                spec.cap
            ),
            (3, 1, 4, 6, 0),
            "{spec:?}"
        );
        assert_eq!((spec.query_pow, spec.max_grinding), (16, 16));
        assert!(spec.key().starts_with("b-stir|baseline|"));
        let params = row.params.as_ref().expect("parameters");
        let s = row.stir().expect("STIR's parameters");
        let a = ZkParams::baseline(spec.suite_ext.ext().degree);
        assert_eq!(a.num_queries, 38);
        assert_eq!(params.log_blowup, 3);
        assert_eq!(params.num_queries, 38);
        assert!(!s.round_queries.is_empty());
        assert!(s.round_queries.iter().all(|&t| t == 38), "{s:?}");
        assert_eq!(s.ood_samples, 1);
        assert_eq!(
            (s.log_first_folding, s.log_folding, s.log_final_len),
            (1, 4, 6)
        );
        let p = params.pow;
        assert_eq!((p.commit, p.query), (16, 16));
        assert_eq!([p.lookup, p.ood, p.batch], [0; 3]);
        assert_eq!(params.batching, Batching::Independent);
        let rec = row.record(None, None);
        assert_eq!(rec.get("status"), "baseline");
        assert_eq!(rec.get("regime"), "baseline");
        assert_eq!(rec.get("composed_bits"), "");
        assert!(rec.get("model_bytes").parse::<f64>().is_ok());
        let _: &StirParams = s;
    }
    assert_eq!(specs.len(), 40, "every statement, suite and extension");
}

/// B-FRI's committed CSV reads by the new IOPP column names: every
/// `b_iopp_<part>` is its `b_fri_<part>`; its columns are unchanged, so
/// writing its records back gives the file byte for byte (the CSV is never
/// rewritten); and B-STIR's columns are B-FRI's with STIR's own.
#[test]
fn fri_csv_reads_unchanged() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../docs/benchmarks/{}.csv", rows_b::CSV_STEM));
    let original = std::fs::read_to_string(&path).expect("B-FRI's CSV");
    let records = table::read(&path).expect("B-FRI's CSV");
    assert!(records.len() > 500);
    assert!(
        table::columns_of(&records)
            .iter()
            .all(|c| !c.starts_with("b_iopp_"))
    );
    let mut measured = 0;
    for r in &records {
        for part in table::IOPP_PARTS {
            assert_eq!(
                r.get(&format!("b_iopp_{part}")),
                r.get(&format!("b_fri_{part}")),
                "{}",
                r.get("key")
            );
        }
        assert_eq!(r.get("b_iopp_ood"), "");
        assert_eq!(r.get("log_first_folding"), "");
        measured += usize::from(!r.get("b_fri_commits").is_empty());
    }
    assert!(measured > 500);
    let out = std::env::temp_dir().join(format!("pq-bench-fri-{}.csv", std::process::id()));
    table::write(&out, &records).expect("write");
    let again = std::fs::read_to_string(&out).expect("read back");
    std::fs::remove_file(&out).ok();
    assert_eq!(again, original, "B-FRI's CSV round-trips byte for byte");
    // B-STIR's columns.
    let stir = table::columns_for("b-stir|main|x");
    let fri = table::columns_for("b-fri|main|x");
    for c in [
        "log_first_folding",
        "ood_samples",
        "round_queries",
        "round_m",
        "b_iopp_commits",
        "b_iopp_siblings",
        "b_iopp_salts",
        "b_iopp_merkle",
        "b_iopp_digests",
        "b_iopp_ood",
    ] {
        assert!(stir.contains(&c), "{c}");
        assert!(!fri.contains(&c), "{c}");
    }
    assert_eq!(stir.len(), fri.len() + 5);
    assert!(stir.iter().all(|c| !c.starts_with("b_fri_")));
}

/// The progress log names the candidate: B's phases are `b-fri <section>`
/// and `b-stir <section>` (A's untagged); a STIR shape row shows its first
/// fold, later folds, final length, cap and batching; the line format is
/// otherwise prover A's.
#[test]
fn progress_lines_name_the_candidate() {
    use pq_bench::progress::{Done, Progress, phase_label};
    assert_eq!(phase_label(Prover::A, "main"), "main");
    assert_eq!(phase_label(Prover::BFri, "main"), "b-fri main");
    assert_eq!(phase_label(Prover::BStir, "main"), "b-stir main");
    assert_eq!(phase_label(Prover::BStir, "b-stir main"), "b-stir main");
    assert_eq!(phase_label(Prover::BWhir, "main"), "b-whir main");
    assert_eq!(
        phase_label(Prover::BStir, Section::StirShape.name()),
        "b-stir stir-shape"
    );
    let instances = BInstances::build();
    let spec = Spec {
        section: Section::StirShape,
        log_first_folding: 2,
        log_arity: 3,
        ..stir_main_spec(Statement::Pol, SuiteExt::KbP2Kb5, Regime::Conjectured, 5)
    };
    let row = rows_b::evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
    assert_eq!(row.status, Status::Feasible, "{:?}", row.status);
    let rec = row.record(None, None);
    let mut p = Progress::open(None);
    p.phase(&phase_label(Prover::BStir, "stir-shape"), 1);
    p.row(&rec, Done::Skipped);
    let line = p.line(&rec, Done::Skipped);
    assert!(
        line.starts_with("[b-stir stir-shape] 1/1 (100%) PoL kb-p2 KB5 conjectured b=32 q="),
        "{line}"
    );
    assert!(
        line.contains(" first=4 folding=8 final=64 cap=0 independent → "),
        "{line}"
    );
    let main = rows_b::evaluate(
        &stir_main_spec(
            Statement::ZkTransfer,
            SuiteExt::GlP2Gl3,
            Regime::ProvenUdr,
            2,
        ),
        instances.get(SuiteExt::GlP2Gl3, Statement::ZkTransfer),
    );
    p.phase(&phase_label(Prover::BStir, "main"), 2);
    p.row(&main.record(None, None), Done::Skipped);
    let line = p.line(&main.record(None, None), Done::Skipped);
    assert!(
        line.starts_with("[b-stir main] 1/2 (50%) ZKTransfer gl-p2 GL3 proven-UDR b=4 q="),
        "{line}"
    );
    assert!(!line.contains("first="), "{line}");
}

/// A synthetic measured record of `prover` for the headline tests.
fn synthetic(prover: &str, statement: &str, regime: &str, bytes: f64, ms: f64) -> Record {
    let mut r = Record::default();
    for (c, v) in [
        ("key", format!("{prover}|main|{statement}|{regime}")),
        ("section", "main".into()),
        ("statement", statement.into()),
        ("suite", "kb-rpo".into()),
        ("ext", "KB5".into()),
        ("regime", regime.into()),
        ("log_blowup", "3".into()),
        ("log_arity", "4".into()),
        ("log_final", "6".into()),
        ("log_first_folding", "1".into()),
        ("cap", "0".into()),
        ("status", "feasible".into()),
        ("queries", "40".into()),
        ("round_queries", "12/8".into()),
        ("ood_samples", "0".into()),
        ("g_query", "16".into()),
        ("bytes_mean", format!("{bytes}")),
        ("prove_ms_4t", format!("{ms}")),
        ("prove_ms_pool", format!("{}", ms / 2.0)),
        ("prove_ms_1t", format!("{}", ms * 4.0)),
        ("within_budget", "true".into()),
    ] {
        r.set(c, v);
    }
    r
}

/// The STIR document's headline: three tables (within A's search range,
/// within the budget with the like-for-like ratios, overall), each row the
/// three provers' cells with STIR / A and STIR / FRI; its header states the
/// zero-knowledge basis with the proof owed, and with a B-FRI
/// re-measurement it takes B-FRI's prove times from it and says so.
#[test]
fn stir_markdown_has_three_way_headlines() {
    let mut a = Vec::new();
    let mut fri = Vec::new();
    let mut stir = Vec::new();
    for statement in ["ZKTransfer", "PoL"] {
        for regime in ["proven-UDR", "proven-JB", "conjectured"] {
            a.push(synthetic("a", statement, regime, 100_000.0, 1000.0));
            fri.push(synthetic("b-fri", statement, regime, 80_000.0, 800.0));
            stir.push(synthetic("b-stir", statement, regime, 60_000.0, 600.0));
        }
    }
    let doc = pq_bench::report_stir::markdown(&stir, &a, &fri);
    for needle in [
        "zero knowledge by our own combination (HAK, ePrint 2024/1037, with Aurora's masking codeword, ePrint 2018/828), proof owed",
        "calculator v2's composed levels",
        "random-words analogue of Lemma 5.4",
        "(Diamond and Gruen, ePrint 2025/2010, §1.5)",
        "3 s (PoL) or 15 s (ZKTransfer)",
        "i9-13980HX",
        "(`2026-12-10-prover-a-fast.csv`) and B-FRI's of its own (`2026-12-11-prover-b-fri.csv`)",
    ] {
        assert!(doc.contains(needle), "{needle}");
    }
    let headline = doc
        .split("### Per suite and extension")
        .next()
        .expect("the headline");
    let tables: Vec<Vec<&str>> = headline
        .split("**Smallest")
        .skip(1)
        .map(|t| t.lines().filter(|l| l.starts_with("| ")).collect())
        .collect();
    assert_eq!(tables.len(), 3);
    for (i, t) in tables.iter().enumerate() {
        let head: Vec<&str> = t[0].trim_matches('|').split(" | ").map(str::trim).collect();
        // A | B-FRI | B-STIR, then STIR's ratios.
        let at = |col: &str| {
            head.iter()
                .position(|h| *h == col)
                .unwrap_or_else(|| panic!("{col}"))
        };
        assert_eq!(
            ["prover A", "B-FRI", "B-STIR", "STIR / A", "STIR / FRI"].map(at),
            [2, 5, 8, 11, 12]
        );
        assert_eq!(t.len(), 1 + 6, "six statement and regime rows");
        for row in &t[1..] {
            let cells: Vec<&str> = row.trim_matches('|').split(" | ").map(str::trim).collect();
            assert!(
                cells[2].starts_with("kb-rpo KB⁵, ρ = 1/8, arity 16"),
                "{row}"
            );
            assert!(
                cells[8].starts_with("kb-rpo KB⁵, ρ = 1/8, folds 2 then 16"),
                "{row}"
            );
            assert!(cells[8].contains("queries 40/12/8"), "{row}");
            assert_eq!(cells[3], "**100 000**");
            assert_eq!(cells[6], "**80 000**");
            assert_eq!(cells[9], "**60 000**");
            assert_eq!(cells[4], "1 000 / 500 / 4 000");
            assert_eq!(cells[10], "600 / 300 / 2 400");
            assert_eq!((cells[11], cells[12]), ("0.60", "0.75"), "{row}");
            if i == 1 {
                assert_eq!((cells[13], cells[14]), ("0.60", "0.75"), "{row}");
            } else {
                assert_eq!(cells.len(), 13);
            }
        }
    }
    for word in ["recommend", "winner", "better"] {
        assert!(!doc.to_lowercase().contains(word), "{word}");
    }
    // A B-FRI re-measurement replaces B-FRI's prove times, and says so.
    let mut again = fri[0].clone();
    again.set("prove_ms_pool", "123");
    again.set("prove_ms_1t", "456");
    again.set("prove_ms_4t", "789");
    again.set("within_budget", "true");
    let doc = pq_bench::report_stir::markdown_with(
        &stir,
        Some(&committed_csv(Prover::A, &a)),
        &committed_csv(Prover::BFri, &fri),
        Some(&[again]),
        None,
    );
    assert!(doc.contains("For 1 of B-FRI's rows, re-measured in this run (the row of "));
    assert!(doc.contains("every other B-FRI figure are its committed CSV's"));
    assert!(!doc.contains("### First fold"));
    assert!(doc.contains("789 / 123 / 456"));
    assert!(!pq_bench::report_stir::markdown(&stir, &a, &fri).contains("re-measurement"));
}

/// STIR's CSV (`docs/benchmarks/<rows_stir::STIR_CSV_STEM>.csv`), once
/// committed with its document (skipped before). Calculator only, nothing
/// proven: every row sized again from its key to the same status and
/// calculator columns, no duplicate key; the main, PoQ, baseline, grinding
/// and model-check sections hold the binary's rows by count; every
/// measured row verified with a rebuilt key, reports the faster generator,
/// and is within 5 % of the size model; every measured row has four-thread
/// times or is skipped as over the budget, and is within budget exactly
/// when its time is under it.
#[test]
fn stir_csv_matches_the_calculator() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
        "../../docs/benchmarks/{}.csv",
        rows_stir::STIR_CSV_STEM
    ));
    if !path.exists() {
        eprintln!("{}: not committed yet, skipped", path.display());
        return;
    }
    let records = table::read(&path).expect("STIR's CSV");
    let instances = BInstances::build();
    let columns = table::columns_of(&records);
    assert_eq!(columns, table::columns_for("b-stir|"));
    let first_measured = columns
        .iter()
        .position(|c| *c == table::FIRST_MEASURED)
        .unwrap();
    let mut keys = BTreeSet::new();
    let mut per_section = std::collections::BTreeMap::<String, usize>::new();
    for rec in &records {
        let key = rec.get("key");
        assert!(keys.insert(key.clone()), "{key}: duplicate");
        let spec = Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}"));
        assert_eq!(spec.prover, Prover::BStir, "{key}");
        let row = rows_b::evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
        let fresh = row.record(None, None);
        let unbuildable = rec.get("status") == "unbuildable";
        if unbuildable {
            assert!(row.status.is_proven(), "{key}");
        }
        for c in &columns[..first_measured] {
            if unbuildable && (*c == "status" || *c == "reason") {
                continue;
            }
            assert_eq!(rec.get(c), fresh.get(c), "{key}: column {c}");
        }
        if !rec.get("bytes_mean").is_empty() {
            assert_eq!(rec.get("fresh_key_ok"), "true", "{key}");
            let fast = BulkRng::from_name(&rec.get("fast_rng"))
                .unwrap_or_else(|| panic!("{key}: fast_rng {:?}", rec.get("fast_rng")));
            let pool = |b: BulkRng| {
                rec.num(&format!("prove_ms_pool_{}", table::generator_suffix(b)))
                    .unwrap_or_else(|| panic!("{key}: {} pool time", b.name()))
            };
            for b in BulkRng::ALL {
                assert!(
                    pool(fast) <= pool(b),
                    "{key}: {} is not the faster",
                    fast.name()
                );
            }
            let err: f64 = rec.num("model_err_pct").expect("a model error");
            assert!(err.abs() < 5.0, "{key}: model error {err} %");
            if rec.get("measured_as").is_empty()
                && rec.get("within_budget") != table::SKIPPED_OVER_BUDGET
            {
                let budget = table::wallet_budget_ms(&rec.get("statement"));
                let four = rec
                    .num("prove_ms_4t")
                    .unwrap_or_else(|| panic!("{key}: no four-thread time"));
                match budget {
                    Some(b) => assert_eq!(rec.get("within_budget"), (four < b).to_string()),
                    None => assert_eq!(rec.get("within_budget"), ""),
                }
            }
        }
        *per_section.entry(rec.get("section")).or_default() += 1;
    }
    let main = rows_b::main_rows(&instances, Prover::BStir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let grinding = rows_b::grinding_rows(&instances, &main).len();
    let check = rows_stir::model_check_rows(&instances, DEFAULT).len();
    for (s, n) in [
        ("main", 240),
        ("poq", 9),
        ("baseline", 40),
        ("grinding", grinding),
        ("model-check", check),
    ] {
        assert_eq!(per_section.get(s).copied().unwrap_or(0), n, "{s}");
    }
    assert!(per_section["stir-shape"] >= 48 * rows::TOP);
    assert!(per_section["stir-extended"] >= 6 * rows::TOP);
}

/// A `--sections` value that the chosen prover's run does not build is an
/// error naming the prover's sections, in the library and in the binary
/// (which exits before sizing any row); the defaults pass.
#[test]
fn sections_must_belong_to_the_prover() {
    for prover in [Prover::A, Prover::BFri, Prover::BStir, Prover::BWhir] {
        assert_eq!(
            Section::check_for(prover, Section::of(prover).iter().copied()),
            Ok(())
        );
    }
    assert_eq!(Section::of(Prover::BStir), &Section::STIR);
    let e = Section::check_for(Prover::BStir, [Section::Main, Section::FriShape])
        .expect_err("fri-shape is not STIR's");
    assert_eq!(
        e,
        "--sections: fri-shape is not a section of prover b-stir (its sections: \
         main,poq,baseline,grinding,stir-shape,model-check,stir-extended)"
    );
    for (prover, section) in [
        (Prover::BFri, Section::StirShape),
        (Prover::BFri, Section::ModelCheck),
        (Prover::BStir, Section::FriExtended),
        (Prover::BStir, Section::AirOpt),
        (Prover::A, Section::StirExtended),
    ] {
        assert!(
            Section::check_for(prover, [section]).is_err(),
            "{prover:?} {section:?}"
        );
    }
    for (prover, sections) in [("b-stir", "main,fri-shape"), ("b-fri", "stir-shape")] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_matrix"))
            .args(["--prover", prover, "--sections", sections, "--dry-run"])
            .output()
            .expect("run the matrix binary");
        assert_eq!(out.status.code(), Some(2), "{prover} {sections}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("is not a section of prover") && err.contains("its sections: main,"),
            "{err}"
        );
        assert!(out.stdout.is_empty(), "nothing sized");
    }
}

/// The STIR document's first-fold table renders from size-model cells: per
/// sweep and regime, the smallest shape with `k_0` = 4, 8, 16 over the
/// smallest with `k_0 = 2`, "none" where no cell has such a shape (here a
/// first fold of 16 in proven-UDR on kb-rpo, refused by the leakage budget);
/// `markdown_with` prints it after the shape sweep. Cells of two shapes per
/// first fold keep the test quick; the binary ranks every shape
/// (`rows_stir::first_fold_cells`).
#[test]
fn stir_first_fold_table_renders() {
    use pq_bench::rows_b::{self, BInstances};
    let instances = BInstances::build();
    let main: Vec<_> = [(Regime::ProvenUdr, 4), (Regime::Conjectured, 5)]
        .into_iter()
        .map(|(regime, lb)| {
            rows_b::main_spec(
                Prover::BStir,
                Statement::Pol,
                SuiteExt::KbRpoKb5,
                regime,
                lb,
            )
        })
        .collect();
    let main = rows_b::evaluate_all(&instances, &main);
    let shapes: Vec<_> = pq_bench::rows_stir::STIR_LOG_FIRST_FOLDINGS
        .flat_map(|ff| {
            [
                (ff, 3, 6, true, Batching::Independent),
                (ff, 4, 6, true, Batching::Independent),
            ]
        })
        .collect();
    let cells = rows_b::shape_cells(&instances, &main, Section::StirShape, &shapes);
    assert_eq!(cells.len(), 2);
    let table = pq_bench::report_stir::first_fold_table(&cells, &[]);
    let lines: Vec<&str> = table.lines().collect();
    assert_eq!(
        lines[0],
        "| sweep | regime | cells | `k_0 = 4` | `k_0 = 8` | `k_0 = 16` |"
    );
    assert_eq!(lines.len(), 4, "{table}");
    let row = |regime: &str| -> Vec<String> {
        let line = lines
            .iter()
            .find(|l| l.starts_with(&format!("| shape | {regime} | 1 |")))
            .unwrap_or_else(|| panic!("{regime}: {table}"));
        line.trim_matches('|')
            .split(" | ")
            .map(|c| c.trim().to_string())
            .collect()
    };
    let ratio = |cell: &str| -> f64 {
        let (lo, hi) = cell.split_once('–').unwrap_or_else(|| panic!("{cell}"));
        assert_eq!(lo, hi, "one cell: {cell}");
        lo.parse().unwrap()
    };
    let conj = row("conjectured");
    let (r4, r8, r16) = (ratio(&conj[3]), ratio(&conj[4]), ratio(&conj[5]));
    assert!(1.0 < r4 && r4 < r8 && r8 < r16, "{table}");
    let udr = row("proven-UDR");
    assert!(ratio(&udr[3]) > 1.0, "{table}");
    assert_eq!(udr[5], "none", "{table}");
    let stir = vec![synthetic("b-stir", "PoL", "conjectured", 60_000.0, 600.0)];
    let doc = pq_bench::report_stir::markdown_with(
        &stir,
        Some(&committed_csv(Prover::A, &[])),
        &committed_csv(Prover::BFri, &[]),
        None,
        Some((&cells, &[])),
    );
    let at = |needle: &str| doc.find(needle).unwrap_or_else(|| panic!("{needle}"));
    assert!(at("## STIR shape sweep") < at("### First fold"));
    assert!(at("### First fold") < at("## Extended sweep and frontier"));
    assert!(doc.contains(lines[0]));
}

// ---------------------------------------------------------------------------
// Prover B with WHIR (`--prover b-whir`, `pq_bench::rows_whir`).

use pq_bench::rows_whir;
use pq_prover_b::iopp::whir::{self as whir_iopp, WhirParams};
use pq_security::prover_b_whir as calc_whir;

fn whir_main_spec(st: Statement, se: SuiteExt, regime: Regime, log_blowup: usize) -> Spec {
    Spec {
        prover: Prover::BWhir,
        batching: Batching::Independent,
        log_arity: 4,
        log_final: 6,
        coset_leaves: true,
        log_first_folding: 1,
        ..main_spec(st, se, regime, log_blowup)
    }
}

/// WHIR's commit-site grindings of `w` on an instance of tested degree
/// `2^log_degree` at log blowup `log_blowup`: `k_0 + Σ_{i≥1} (1 + k_i)`.
fn whir_commit_sites(log_degree: usize, log_blowup: usize, w: &WhirParams) -> usize {
    let rounds = whir_iopp::rounds(log_degree + log_blowup, log_degree, w);
    rounds[0].log_fold + rounds[1..].iter().map(|r| 1 + r.log_fold).sum::<usize>()
}

/// The checks every WHIR row must pass whatever its section.
fn check_whir_row(row: &BRow) {
    let spec = &row.spec;
    assert_eq!(spec.prover, Prover::BWhir);
    assert!(
        spec.coset_leaves,
        "WHIR's input leaves are cosets: {spec:?}"
    );
    assert!(spec.log_first_folding >= 1, "{spec:?}");
    assert!(row.fri().is_none() && row.stir().is_none(), "{spec:?}");
    match &row.status {
        Status::Feasible => {
            let regime = spec.regime.expect("a regime");
            let params = row.params.as_ref().expect("a configuration");
            let w = row.whir().expect("WHIR's parameters");
            let report = &row.reports[Regime::ALL.iter().position(|r| *r == regime).unwrap()];
            assert!(report.passes_128, "{spec:?}");
            assert!(report.composed_bits >= 128.0, "{spec:?}");
            assert!(
                report.zk.passes_128 && report.zk.salts_ok && report.zk.budget_ok,
                "{spec:?}"
            );
            assert_eq!(params.pow.query, spec.query_pow, "{spec:?}");
            let p = params.pow;
            assert!(
                [p.lookup, p.ood, p.batch, p.commit]
                    .iter()
                    .all(|&g| g <= spec.max_grinding),
                "{spec:?}"
            );
            assert_eq!(params.batching, spec.batching);
            assert_eq!(params.log_blowup, spec.log_blowup);
            assert_eq!(params.cap_height, spec.cap);
            assert_eq!(
                (w.log_first_folding, w.log_folding, w.log_final_len),
                (spec.log_first_folding, spec.log_arity, spec.log_final)
            );
            assert!(w.ood_samples >= 1, "{spec:?}");
            assert_eq!(params.num_queries, w.round_queries[0], "t_0: {spec:?}");
            let m = whir_iopp::rounds(row.log_degree + params.log_blowup, row.log_degree, w).len();
            assert_eq!(w.round_queries.len(), m, "{spec:?}");
            assert_eq!(
                row.fold_rounds,
                whir_commit_sites(row.log_degree, params.log_blowup, w),
                "{spec:?}"
            );
            if regime == Regime::ProvenJb {
                assert!(report.m.is_some(), "proven-JB carries its m");
                assert_eq!(report.round_m.len(), m - 1, "{spec:?}");
                assert!(report.bchks25_bits.is_some(), "{spec:?}");
            }
            assert!(row.model.is_some());
        }
        Status::Baseline => {
            assert!(spec.regime.is_none());
            assert!(row.whir().is_some());
        }
        Status::Infeasible(reason) => assert!(!reason.is_empty(), "{spec:?}"),
        Status::Unbuildable(_) => panic!("the calculator never marks a row unbuildable"),
    }
}

/// WHIR's main matrix: {ZKTransfer, PoL} × the eight suites and extensions
/// × the three regimes × blowups 2 to 32 at WHIR's main shape (a first fold
/// of one variable, later folds of four, final polynomial 64, the root as
/// the cap, independent batching, query proof of work 16, every other site
/// at most 16), keyed `b-whir|main|…`; B-FRI's and B-STIR's keys unchanged.
#[test]
fn whir_main_row_set_is_the_matrix() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BWhir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut expected = BTreeSet::new();
    for st in [Statement::ZkTransfer, Statement::Pol] {
        for se in SuiteExt::ALL {
            for regime in Regime::ALL {
                for lb in [1, 2, 3, 4, 5] {
                    expected.insert(whir_main_spec(st, se, regime, lb));
                }
            }
        }
    }
    assert_eq!(
        (rows_whir::WHIR_FIRST_MAIN, rows_whir::WHIR_MAIN),
        (1, (4, 6))
    );
    let got: BTreeSet<Spec> = main.iter().map(|r| r.spec).collect();
    assert_eq!(got.len(), main.len(), "no duplicate row");
    assert_eq!(got, expected);
    assert_eq!(main.len(), 240);
    assert_eq!(
        rows_whir::whir_main_specs(DEFAULT)
            .into_iter()
            .collect::<BTreeSet<_>>(),
        expected
    );
    for row in &main {
        check_whir_row(row);
        let key = row.spec.key();
        assert!(key.starts_with("b-whir|main|"), "{key}");
        assert!(key.ends_with("|independent|cl1|ff1"), "{key}");
        assert_eq!(Spec::from_key(&key), Some(row.spec));
    }
    let fri = b_main_spec(Statement::Pol, SuiteExt::KbP2Kb5, Regime::Conjectured, 3);
    assert_eq!(
        fri.key(),
        "b-fri|main|PoL|kb-p2|KB5|conjectured|lb3|a1|f0|c0|qp16|mg16|independent|cl0"
    );
    let stir = stir_main_spec(Statement::Pol, SuiteExt::KbP2Kb5, Regime::Conjectured, 3);
    assert_eq!(
        stir.key(),
        "b-stir|main|PoL|kb-p2|KB5|conjectured|lb3|a4|f6|c0|qp16|mg16|independent|cl1|ff1"
    );
    assert_eq!(Spec::from_key(&stir.key()), Some(stir));
    let feasible = main.iter().filter(|r| r.status == Status::Feasible).count();
    assert!(feasible >= 150, "{feasible} feasible main rows");
}

/// WHIR's other sections: PoQ's three roles at one configuration per
/// regime; the baseline of every statement; the grinding trade-off; the
/// WHIR shape sweep (first fold × later folds × final length × cap ×
/// batching, 1 280 shapes per cell, ranked by the size model); the extended
/// sweep (every first and later fold, widened while its smallest shape sits
/// at the edge) with its frontier; the model check (later folds of one or
/// two variables, final lengths 8 to 16, caps 3 and 4, every first fold);
/// and the calibration's 24 rows spread over them.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: thousands of calls of tune_whir"
)]
fn whir_sections_counts() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BWhir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let poq = rows_b::poq_rows(&instances, Prover::BWhir, DEFAULT);
    assert_eq!(poq.len(), 9);
    for regime in Regime::ALL {
        let of: Vec<&BRow> = poq
            .iter()
            .filter(|r| r.spec.regime == Some(regime))
            .collect();
        assert_eq!(of.len(), 3, "{regime:?}");
        let roles: BTreeSet<Statement> = of.iter().map(|r| r.spec.statement).collect();
        assert_eq!(roles, Statement::POQ.into_iter().collect());
        let shapes: BTreeSet<(SuiteExt, usize)> = of
            .iter()
            .map(|r| (r.spec.suite_ext, r.spec.log_blowup))
            .collect();
        assert_eq!(shapes.len(), 1, "one configuration per regime");
    }
    poq.iter().for_each(check_whir_row);
    let baseline = rows_b::baseline_rows(&instances, Prover::BWhir, DEFAULT);
    assert_eq!(baseline.len(), 5 * 8);
    baseline.iter().for_each(check_whir_row);
    let grinding = rows_b::grinding_rows(&instances, &main);
    assert!(grinding.len() == 6 * 36 || grinding.len() == 7 * 36);
    let budgets: BTreeSet<(usize, usize)> = grinding
        .iter()
        .map(|r| (r.spec.query_pow, r.spec.max_grinding))
        .collect();
    assert_eq!(budgets.len(), 36);
    grinding.iter().for_each(check_whir_row);

    let cells = rows_whir::whir_cells(&instances, &main);
    let with_main: BTreeSet<String> = main
        .iter()
        .filter(|r| r.status == Status::Feasible)
        .map(|r| format!("{:?}", (r.spec.statement, r.spec.suite_ext, r.spec.regime)))
        .collect();
    assert_eq!(cells.len(), with_main.len());
    assert_eq!(rows_whir::WHIR_SHAPES, 4 * 4 * 8 * 5 * 2);
    for cell in &cells {
        assert_eq!(cell.evaluated, rows_whir::WHIR_SHAPES, "{:?}", cell.base);
        assert!(!cell.ranked.is_empty(), "{:?}", cell.base);
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        for row in &cell.ranked {
            assert_eq!(row.status, Status::Feasible);
            assert_eq!(row.spec.section, Section::WhirShape);
            assert_eq!(row.spec.log_blowup, cell.base.log_blowup);
            assert!(rows_whir::WHIR_LOG_FIRST_FOLDINGS.contains(&row.spec.log_first_folding));
            assert!(rows_whir::WHIR_LOG_FOLDINGS.contains(&row.spec.log_arity));
            assert!(rows_whir::WHIR_LOG_FINALS.contains(&row.spec.log_final));
            check_whir_row(row);
        }
    }
    let extended = rows_whir::whir_extended_cells(&instances, &main, &cells);
    assert!(
        (6..=12).contains(&extended.len()),
        "{} extended cells",
        extended.len()
    );
    for cell in &extended {
        assert!(cell.evaluated >= 7 * 8 * 16 * 5, "{:?}", cell.base);
        let best = cell.ranked.first().expect("a feasible extended shape");
        for pair in cell.ranked.windows(2) {
            assert!(pair[0].model_bytes() <= pair[1].model_bytes());
        }
        assert!(cell.max_log_blowup >= 7 && cell.max_log_final >= 7);
        assert!(
            best.spec.log_blowup < cell.max_log_blowup
                || cell.max_log_blowup >= rows_b::EXTENDED_LOG_BLOWUP_LIMIT,
            "{:?}: smallest at the blowup edge",
            best.spec
        );
        assert!(
            best.spec.log_final < cell.max_log_final
                || cell.max_log_final >= rows_b::EXTENDED_LOG_FINAL_LIMIT,
            "{:?}: smallest at the final-length edge",
            best.spec
        );
        for row in &cell.ranked {
            assert_eq!(row.spec.section, Section::WhirExtended);
            check_whir_row(row);
        }
        assert_eq!(
            cell.frontier.iter().map(|r| r.spec).collect::<Vec<_>>(),
            rows_b::frontier(&cell.ranked)
                .iter()
                .map(|r| r.spec)
                .collect::<Vec<_>>()
        );
        assert!(!cell.frontier.is_empty(), "{:?}", cell.base);
    }
    let check = rows_whir::model_check_rows(&instances, DEFAULT);
    let first_folds: BTreeSet<usize> = check
        .iter()
        .filter(|r| r.status == Status::Feasible)
        .map(|r| r.spec.log_first_folding)
        .collect();
    assert_eq!(
        first_folds,
        rows_whir::WHIR_LOG_FIRST_FOLDINGS.collect(),
        "a feasible model-check row per first fold"
    );
    // The model check's shapes are ones the shape sweep's top ranks never
    // reach.
    let top_shapes: BTreeSet<(usize, usize, usize, usize)> = cells
        .iter()
        .flat_map(|c| c.ranked.iter().take(rows::TOP))
        .map(|r| {
            (
                r.spec.log_first_folding,
                r.spec.log_arity,
                r.spec.log_final,
                r.spec.cap,
            )
        })
        .collect();
    for row in &check {
        assert_eq!(row.spec.section, Section::ModelCheck);
        assert!((1..=2).contains(&row.spec.log_arity));
        assert!((3..=4).contains(&row.spec.log_final));
        assert!((3..=4).contains(&row.spec.cap));
        let shape = (
            row.spec.log_first_folding,
            row.spec.log_arity,
            row.spec.log_final,
            row.spec.cap,
        );
        assert!(!top_shapes.contains(&shape), "{shape:?} is a top shape");
        check_whir_row(row);
    }

    // The calibration: 24 proven rows over the sections, both statements,
    // both fields, low and high blowups.
    let top = |cells: &[rows_b::BFriCell]| -> Vec<BRow> {
        cells
            .iter()
            .flat_map(|c| c.ranked.iter().take(rows::TOP).cloned())
            .collect()
    };
    let mut all: Vec<BRow> = main.clone();
    all.extend(poq);
    all.extend(baseline);
    all.extend(grinding);
    all.extend(top(&cells));
    all.extend(check);
    all.extend(top(&extended));
    all.extend(extended.iter().flat_map(|c| c.frontier.clone()));
    let refs: Vec<&BRow> = all.iter().collect();
    let keys = rows_whir::calibration_keys(&refs);
    assert_eq!(keys.len(), rows_whir::CALIBRATION_ROWS);
    assert_eq!(keys.iter().collect::<BTreeSet<_>>().len(), keys.len());
    let specs: Vec<Spec> = keys
        .iter()
        .map(|k| Spec::from_key(k).expect("a key"))
        .collect();
    for spec in &specs {
        let row = all.iter().find(|r| r.spec == *spec).expect("a built row");
        assert!(row.status.is_proven(), "{spec:?}");
    }
    let sections: BTreeSet<Section> = specs.iter().map(|s| s.section).collect();
    assert_eq!(sections, Section::WHIR.into_iter().collect());
    let statements: BTreeSet<Statement> = specs.iter().map(|s| s.statement).collect();
    assert!(statements.contains(&Statement::ZkTransfer) && statements.contains(&Statement::Pol));
    for field in [BaseField::Goldilocks, BaseField::KoalaBear] {
        assert!(
            specs.iter().any(|s| s.suite_ext.ext().field == field),
            "{field:?}"
        );
    }
    assert!(specs.iter().any(|s| s.log_blowup <= 2));
    assert!(specs.iter().any(|s| s.log_blowup >= 5));
}

/// Every figure of a WHIR record is `pq-security`'s: compared with a fresh
/// `assess_whir` and `size_whir` of its configuration, on an instance
/// rebuilt from the prover; WHIR's own columns (first fold, `s`,
/// `t_1/…/t_{M−1}`, the proven-JB round multiplicities, the BCHKS25 level)
/// are its parameters and report's.
#[test]
fn every_whir_figure_comes_from_pq_security() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BWhir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut all = main.clone();
    all.extend(rows_b::baseline_rows(&instances, Prover::BWhir, DEFAULT));
    let mut fresh = std::collections::HashMap::new();
    let join = |v: &[usize]| {
        v.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("/")
    };
    let mut checked = 0;
    for row in &all {
        let rec: Record = row.record(None, None);
        assert_eq!(rec.get("key"), row.spec.key());
        assert_eq!(Spec::from_key(&rec.get("key")), Some(row.spec));
        assert_eq!(rec.get("status"), row.status.name());
        assert_eq!(rec.get("batching"), "independent");
        assert_eq!(rec.get("coset_leaves"), "true");
        assert_eq!(rec.get("log_first_folding"), "1");
        assert_eq!(rec.line().split(',').count(), table::WHIR_COLUMNS.len());
        let (Some(params), Some(w)) = (&row.params, row.whir()) else {
            assert_eq!(rec.get("queries"), "");
            assert_eq!(rec.get("round_queries"), "");
            continue;
        };
        let se = row.spec.suite_ext;
        let inst = fresh
            .entry((se, row.spec.statement.circuit()))
            .or_insert_with(|| fresh_b_instance(se, row.spec.statement))
            .clone();
        assert_eq!(&inst, instances.get(se, row.spec.statement));
        let ext = se.ext();
        let hash = fresh_hash(se);
        let reports = calc_whir::assess_whir(&inst, params, w, ext, &hash).expect("assess_whir");
        let model = prover_b_size::size_whir(&inst, params, w, ext, &hash).expect("size_whir");
        for (i, name) in ["udr", "jb", "conj"].iter().enumerate() {
            assert_eq!(
                rec.get(&format!("{name}_bits")),
                f2(reports[i].composed_bits)
            );
            assert_eq!(rec.get(&format!("{name}_binding")), reports[i].binding_term);
        }
        if let Some(regime) = row.spec.regime {
            let r = reports.iter().find(|r| r.regime == regime).unwrap();
            assert_eq!(rec.get("composed_bits"), f2(r.composed_bits));
            assert_eq!(rec.get("algebraic_bits"), f2(r.algebraic_bits));
        } else {
            assert_eq!(rec.get("composed_bits"), "");
        }
        assert_eq!(
            rec.get("jb_m"),
            reports[1].m.map_or(String::new(), |m| m.to_string())
        );
        assert_eq!(rec.get("round_m"), join(&reports[1].round_m));
        assert_eq!(
            rec.get("bchks25_bits"),
            reports[1].bchks25_bits.map_or(String::new(), f2)
        );
        assert_eq!(rec.get("ood_samples"), w.ood_samples.to_string());
        assert_eq!(rec.get("round_queries"), join(&w.round_queries[1..]));
        let p = params.pow;
        for (col, v) in [
            ("queries", params.num_queries),
            ("g_lookup", p.lookup),
            ("g_ood", p.ood),
            ("g_batch", p.batch),
            ("g_commit", p.commit),
            ("g_query", p.query),
        ] {
            assert_eq!(rec.get(col), v.to_string(), "{col}");
        }
        assert_eq!(params.num_queries, w.round_queries[0]);
        let zkt = &reports[0].zk;
        assert_eq!(rec.get("zk_total"), f2(zkt.total));
        assert_eq!(rec.get("log2_leaves"), f2(zkt.log2_leaves));
        assert_eq!(rec.get("salts_ok"), zkt.salts_ok.to_string());
        assert_eq!(rec.get("budget_ok"), zkt.budget_ok.to_string());
        assert_eq!(rec.get("model_bytes"), format!("{:.0}", model.total()));
        // WHIR grinds at the commit site once per folding challenge and once
        // per round's combination.
        let sites = whir_commit_sites(inst.log_degree(), params.log_blowup, w);
        assert_eq!(rec.get("fold_rounds"), sites.to_string());
        assert_eq!(
            rec.get("expected_hashes"),
            format!(
                "{:.0}",
                calc_b::grinding(&p).work(sites, inst.logup.is_some())
            )
        );
        checked += 1;
    }
    assert!(checked > 190, "{checked} rows with a configuration");
}

/// One WHIR row per suite, extension and regime that has a feasible main
/// row from blowup 8 up (the first such), ZKTransfer and PoL in turn, both
/// bulk generators in turn, proven and verified with a key rebuilt from the
/// circuit by a statement prepared afresh (inside `measure_b::measure`);
/// the decoded byte breakdown accounts for the proof (its out-of-domain
/// replies `s` per committing round and two sumcheck values per folding
/// challenge after the first fold), and the size model is within 6 % of it.
///
/// The size model is an expectation over the query positions, which each proof
/// draws afresh (operating-system entropy): the queries share more or fewer
/// Merkle nodes. Over 50 proofs of each of these 22 rows, the model's relative
/// error has a mean within 0.2 %, a standard deviation of 0.4 to 1.0 % and a
/// largest value of 3.2 %. The limit, 6 %, is five of the largest standard
/// deviations (5.0 %) rounded up to the next whole percent above it.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_whir_rows_verify_with_a_fresh_key() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, Prover::BWhir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let mut proven = 0;
    for (i, se) in SuiteExt::ALL.into_iter().enumerate() {
        for (j, regime) in Regime::ALL.into_iter().enumerate() {
            let st = if (i + j) % 2 == 0 {
                Statement::ZkTransfer
            } else {
                Statement::Pol
            };
            let Some(row) = (3..=5).find_map(|lb| {
                main.iter().find(|r| {
                    r.spec == whir_main_spec(st, se, regime, lb) && r.status == Status::Feasible
                })
            }) else {
                continue;
            };
            let w = row.whir().expect("WHIR's parameters");
            let bulk = BulkRng::ALL[(i + j) % 2];
            let m = pq_bench::measure_b::measure(row, 1, bulk)
                .unwrap_or_else(|e| panic!("{:?}: {e}", row.spec));
            assert!(m.fresh_key_ok, "{:?}", row.spec);
            assert_eq!(m.proofs.len(), 1);
            let b = &m.proofs[0].breakdown;
            assert!(
                b.other >= 0.0 && b.other < 0.01 * b.total,
                "{:?}: other {}",
                row.spec,
                b.other
            );
            let rounds = whir_iopp::rounds(row.log_degree + w_lb(row), row.log_degree, w);
            let later: usize = rounds[1..].iter().map(|r| r.log_fold).sum();
            let ee = se.ext().element_bytes();
            assert_eq!(
                b.iopp_ood,
                ((w.ood_samples * (rounds.len() - 1) + 2 * later) * ee) as f64,
                "{:?}",
                row.spec
            );
            assert!(b.fri_commits > 0.0 && b.fri_siblings > 0.0 && b.fri_salts > 0.0);
            let model = row.model_bytes();
            let err = (model - b.total) / b.total;
            assert!(
                err.abs() < 0.06,
                "{:?}: model {model}, measured {}",
                row.spec,
                b.total
            );
            let rec = row.record(Some(&m), None);
            assert_eq!(rec.get("b_iopp_ood"), format!("{:.0}", b.iopp_ood));
            assert_eq!(rec.get("b_iopp_commits"), format!("{:.0}", b.fri_commits));
            assert_eq!(
                rec.get("b_fri_commits"),
                "",
                "WHIR's record names them b_iopp_*"
            );
            assert!(rec.line().split(',').count() == table::columns_for("b-whir|").len());
            proven += 1;
        }
    }
    assert!(proven >= 18, "{proven} rows proven");
}

/// The log blowup of a row with a configuration.
fn w_lb(row: &BRow) -> usize {
    row.params.as_ref().expect("a configuration").log_blowup
}

/// WHIR's baseline: every statement, suite and extension at `ρ = 1/8`,
/// every query count A's 38 (`t_0 = … = t_{M−1}`), one out-of-domain
/// sample, WHIR's main shape, 16 bits at the commit and query sites and none
/// elsewhere, independent batching, no level claimed.
#[test]
fn whir_baseline_has_38_queries_per_round() {
    let instances = BInstances::build();
    let baseline = rows_b::baseline_rows(&instances, Prover::BWhir, DEFAULT);
    assert_eq!(baseline.len(), 5 * 8);
    let mut specs = BTreeSet::new();
    for row in &baseline {
        let spec = row.spec;
        specs.insert((spec.statement, spec.suite_ext));
        assert_eq!(row.status, Status::Baseline, "{spec:?}");
        assert_eq!(spec.section, Section::Baseline);
        assert_eq!(spec.regime, None);
        assert_eq!(
            (
                spec.log_blowup,
                spec.log_first_folding,
                spec.log_arity,
                spec.log_final,
                spec.cap
            ),
            (3, 1, 4, 6, 0),
            "{spec:?}"
        );
        assert_eq!((spec.query_pow, spec.max_grinding), (16, 16));
        assert!(spec.key().starts_with("b-whir|baseline|"));
        let params = row.params.as_ref().expect("parameters");
        let w = row.whir().expect("WHIR's parameters");
        let a = ZkParams::baseline(spec.suite_ext.ext().degree);
        assert_eq!(a.num_queries, 38);
        assert_eq!(params.log_blowup, 3);
        assert_eq!(params.num_queries, 38);
        let m = whir_iopp::rounds(row.log_degree + 3, row.log_degree, w).len();
        assert_eq!(w.round_queries, vec![38; m], "{w:?}");
        assert_eq!(w.ood_samples, 1);
        assert_eq!(
            (w.log_first_folding, w.log_folding, w.log_final_len),
            (1, 4, 6)
        );
        let p = params.pow;
        assert_eq!((p.commit, p.query), (16, 16));
        assert_eq!([p.lookup, p.ood, p.batch], [0; 3]);
        assert_eq!(params.batching, Batching::Independent);
        let rec = row.record(None, None);
        assert_eq!(rec.get("status"), "baseline");
        assert_eq!(rec.get("regime"), "baseline");
        assert_eq!(rec.get("composed_bits"), "");
        assert!(rec.get("model_bytes").parse::<f64>().is_ok());
    }
    assert_eq!(specs.len(), 40, "every statement, suite and extension");
}

/// A's, B-FRI's and B-STIR's committed CSVs still read by their own columns
/// (each record's key selects them), and writing their records back gives
/// each file byte for byte; their calculator checks are
/// `committed_fast_csv_matches_the_calculator`, `b_csv_matches_the_calculator`
/// and `stir_csv_matches_the_calculator`, unchanged. B-WHIR's columns are
/// B-STIR's with the BCHKS25 level after BCIKS20's.
#[test]
fn existing_csvs_read_unchanged() {
    for (stem, prefix) in [
        (pq_bench::fast_report::CSV_STEM, "main|"),
        (rows_b::CSV_STEM, "b-fri|"),
        (rows_stir::STIR_CSV_STEM, "b-stir|"),
    ] {
        let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../docs/benchmarks/{stem}.csv"));
        let original = std::fs::read_to_string(&path).expect("a committed CSV");
        let records = table::read(&path).expect("a committed CSV");
        assert!(records.len() > 100, "{stem}");
        assert_eq!(
            table::columns_of(&records),
            table::columns_for(prefix),
            "{stem}"
        );
        assert!(
            records.iter().all(|r| r.get("bchks25_bits").is_empty()),
            "{stem}"
        );
        let out = std::env::temp_dir().join(format!(
            "pq-bench-{}-{}.csv",
            prefix.trim_end_matches('|'),
            std::process::id()
        ));
        table::write(&out, &records).expect("write");
        let again = std::fs::read_to_string(&out).expect("read back");
        std::fs::remove_file(&out).ok();
        assert_eq!(again, original, "{stem} round-trips byte for byte");
    }
    let whir = table::columns_for("b-whir|main|x");
    let stir = table::columns_for("b-stir|main|x");
    assert_eq!(whir.len(), stir.len() + 1);
    let at = whir
        .iter()
        .position(|c| *c == "bchks25_bits")
        .expect("bchks25_bits");
    assert_eq!(whir[at - 1], "bciks20_bits");
    assert_eq!(
        whir.iter()
            .filter(|c| **c != "bchks25_bits")
            .collect::<Vec<_>>(),
        stir.iter().collect::<Vec<_>>()
    );
    assert!(!stir.contains(&"bchks25_bits"));
}

/// The progress log names the WHIR candidate: its phases are `b-whir
/// <section>`, and a WHIR shape row shows its first fold, later folds, final
/// length, cap and batching.
#[test]
fn whir_progress_lines_name_the_candidate() {
    use pq_bench::progress::{Done, Progress, phase_label};
    assert_eq!(phase_label(Prover::BWhir, "main"), "b-whir main");
    assert_eq!(
        phase_label(Prover::BWhir, Section::WhirShape.name()),
        "b-whir whir-shape"
    );
    let instances = BInstances::build();
    let spec = Spec {
        section: Section::WhirShape,
        log_first_folding: 2,
        log_arity: 3,
        ..whir_main_spec(Statement::Pol, SuiteExt::KbP2Kb5, Regime::Conjectured, 5)
    };
    let row = rows_b::evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
    assert_eq!(row.status, Status::Feasible, "{:?}", row.status);
    let rec = row.record(None, None);
    let mut p = Progress::open(None);
    p.phase(&phase_label(Prover::BWhir, "whir-shape"), 1);
    p.row(&rec, Done::Skipped);
    let line = p.line(&rec, Done::Skipped);
    assert!(
        line.starts_with("[b-whir whir-shape] 1/1 (100%) PoL kb-p2 KB5 conjectured b=32 q="),
        "{line}"
    );
    assert!(
        line.contains(" first=4 folding=8 final=64 cap=0 independent → "),
        "{line}"
    );
}

/// The WHIR document's headline: three tables (within A's search range,
/// within the budget with the like-for-like ratios, overall), each row the
/// four provers' cells A | B-FRI | B-STIR | B-WHIR with WHIR / A, WHIR / FRI
/// and WHIR / STIR; its header states the zero-knowledge basis (plain WHIR
/// with HAK's masking, not CFW26, proof owed) and the BCHKS25 label, and
/// with re-measurements of B-FRI and B-STIR it takes their prove times from
/// them and says so.
#[test]
fn whir_markdown_has_four_way_headlines() {
    let mut a = Vec::new();
    let mut fri = Vec::new();
    let mut stir = Vec::new();
    let mut whir = Vec::new();
    for statement in ["ZKTransfer", "PoL"] {
        for regime in ["proven-UDR", "proven-JB", "conjectured"] {
            a.push(synthetic("a", statement, regime, 100_000.0, 1000.0));
            fri.push(synthetic("b-fri", statement, regime, 80_000.0, 800.0));
            stir.push(synthetic("b-stir", statement, regime, 64_000.0, 640.0));
            let mut w = synthetic("b-whir", statement, regime, 48_000.0, 480.0);
            w.set("ood_samples", "1");
            w.set("round_queries", "12/8");
            w.set("bchks25_bits", "131.50");
            whir.push(w);
        }
    }
    let doc = pq_bench::report_whir::markdown(&whir, &a, &fri, &stir);
    for needle in [
        "plain WHIR with HAK's masking (ePrint 2024/1037, Lemma 2, Remark 3) and Aurora's masking codeword (ePrint 2018/828), not CFW26's masked WHIR (ePrint 2026/391",
        "our own combination, proof owed",
        "WHIR's round trees included",
        "ePrint 2024/1586, Theorem 5.2",
        "BCGM26's mutual correlated agreement up to the Johnson bound (ePrint 2025/2051, Theorem 9.2)",
        "labelled \"preprint, proof sketched\"",
        "(Diamond and Gruen, ePrint 2025/2010, §1.5)",
        "3 s (PoL) or 15 s (ZKTransfer)",
        "i9-13980HX",
        "(`2026-12-10-prover-a-fast.csv`), B-FRI's of its own (`2026-12-11-prover-b-fri.csv`) and B-STIR's of its own (`2026-12-13-prover-b-stir.csv`)",
    ] {
        assert!(doc.contains(needle), "{needle}");
    }
    let headline = doc
        .split("### Per suite and extension")
        .next()
        .expect("the headline");
    let tables: Vec<Vec<&str>> = headline
        .split("**Smallest")
        .skip(1)
        .map(|t| t.lines().filter(|l| l.starts_with("| ")).collect())
        .collect();
    assert_eq!(tables.len(), 3);
    for (i, t) in tables.iter().enumerate() {
        let head: Vec<&str> = t[0].trim_matches('|').split(" | ").map(str::trim).collect();
        let at = |col: &str| {
            head.iter()
                .position(|h| *h == col)
                .unwrap_or_else(|| panic!("{col}"))
        };
        assert_eq!(
            [
                "prover A",
                "B-FRI",
                "B-STIR",
                "B-WHIR",
                "WHIR / A",
                "WHIR / FRI",
                "WHIR / STIR"
            ]
            .map(at),
            [2, 5, 8, 11, 14, 15, 16]
        );
        assert_eq!(t.len(), 1 + 6, "six statement and regime rows");
        for row in &t[1..] {
            let cells: Vec<&str> = row.trim_matches('|').split(" | ").map(str::trim).collect();
            assert!(
                cells[11].starts_with("kb-rpo KB⁵, ρ = 1/8, folds 2 then 16"),
                "{row}"
            );
            assert!(cells[11].contains("queries 40/12/8, s = 1"), "{row}");
            assert_eq!(
                cells[11].contains("(BCHKS25, preprint, proof sketched: 131.50 bits)"),
                cells[1] == "proven-JB",
                "{row}"
            );
            assert_eq!(cells[3], "**100 000**");
            assert_eq!(cells[6], "**80 000**");
            assert_eq!(cells[9], "**64 000**");
            assert_eq!(cells[12], "**48 000**");
            assert_eq!(cells[13], "480 / 240 / 1 920");
            assert_eq!(
                (cells[14], cells[15], cells[16]),
                ("0.48", "0.60", "0.75"),
                "{row}"
            );
            if i == 1 {
                assert_eq!(
                    (cells[17], cells[18], cells[19]),
                    ("0.48", "0.60", "0.75"),
                    "{row}"
                );
            } else {
                assert_eq!(cells.len(), 17);
            }
        }
    }
    for word in ["recommend", "winner", "better"] {
        assert!(!doc.to_lowercase().contains(word), "{word}");
    }
    // Re-measurements replace B-FRI's and B-STIR's prove times, and say so.
    let again = |r: &Record| {
        let mut r = r.clone();
        r.set("prove_ms_pool", "123");
        r.set("prove_ms_1t", "456");
        r.set("prove_ms_4t", "789");
        r.set("within_budget", "true");
        r
    };
    let doc = pq_bench::report_whir::markdown_with(
        &whir,
        Some(&committed_csv(Prover::A, &a)),
        &committed_csv(Prover::BFri, &fri),
        &committed_csv(Prover::BStir, &stir),
        Some(&[again(&fri[0])]),
        Some(&[again(&stir[1])]),
        None,
    );
    assert!(doc.contains("For 1 of B-FRI's rows, re-measured in this run (the row of "));
    assert!(doc.contains("For 1 of B-STIR's rows, re-measured in this run (the row of "));
    assert!(doc.contains("every other B-STIR figure are its committed CSV's"));
    assert!(!doc.contains("### First fold"));
    assert!(doc.contains("789 / 123 / 456"));
    assert!(!pq_bench::report_whir::markdown(&whir, &a, &fri, &stir).contains("re-measurement"));
}

/// WHIR's CSV (`docs/benchmarks/<rows_whir::WHIR_CSV_STEM>.csv`), once
/// committed with its document (skipped before). Calculator only, nothing
/// proven: every row sized again from its key to the same status and
/// calculator columns, no duplicate key; the main, PoQ, baseline, grinding
/// and model-check sections hold the binary's rows by count; every measured
/// row verified with a rebuilt key, reports the faster generator, and is
/// within 5 % of the size model; every measured row has four-thread times
/// or is skipped as over the budget, and is within budget exactly when its
/// time is under it.
#[test]
fn whir_csv_matches_the_calculator() {
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
        "../../docs/benchmarks/{}.csv",
        rows_whir::WHIR_CSV_STEM
    ));
    if !path.exists() {
        eprintln!("{}: not committed yet, skipped", path.display());
        return;
    }
    let records = table::read(&path).expect("WHIR's CSV");
    let instances = BInstances::build();
    let columns = table::columns_of(&records);
    assert_eq!(columns, table::columns_for("b-whir|"));
    let first_measured = columns
        .iter()
        .position(|c| *c == table::FIRST_MEASURED)
        .unwrap();
    let mut keys = BTreeSet::new();
    let mut per_section = std::collections::BTreeMap::<String, usize>::new();
    for rec in &records {
        let key = rec.get("key");
        assert!(keys.insert(key.clone()), "{key}: duplicate");
        let spec = Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}"));
        assert_eq!(spec.prover, Prover::BWhir, "{key}");
        let row = rows_b::evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
        let fresh = row.record(None, None);
        let unbuildable = rec.get("status") == "unbuildable";
        if unbuildable {
            assert!(row.status.is_proven(), "{key}");
        }
        for c in &columns[..first_measured] {
            if unbuildable && (*c == "status" || *c == "reason") {
                continue;
            }
            assert_eq!(rec.get(c), fresh.get(c), "{key}: column {c}");
        }
        if !rec.get("bytes_mean").is_empty() {
            assert_eq!(rec.get("fresh_key_ok"), "true", "{key}");
            let fast = BulkRng::from_name(&rec.get("fast_rng"))
                .unwrap_or_else(|| panic!("{key}: fast_rng {:?}", rec.get("fast_rng")));
            let pool = |b: BulkRng| {
                rec.num(&format!("prove_ms_pool_{}", table::generator_suffix(b)))
                    .unwrap_or_else(|| panic!("{key}: {} pool time", b.name()))
            };
            for b in BulkRng::ALL {
                assert!(
                    pool(fast) <= pool(b),
                    "{key}: {} is not the faster",
                    fast.name()
                );
            }
            let err: f64 = rec.num("model_err_pct").expect("a model error");
            assert!(err.abs() < 5.0, "{key}: model error {err} %");
            if rec.get("measured_as").is_empty()
                && rec.get("within_budget") != table::SKIPPED_OVER_BUDGET
            {
                let budget = table::wallet_budget_ms(&rec.get("statement"));
                let four = rec
                    .num("prove_ms_4t")
                    .unwrap_or_else(|| panic!("{key}: no four-thread time"));
                match budget {
                    Some(b) => assert_eq!(rec.get("within_budget"), (four < b).to_string()),
                    None => assert_eq!(rec.get("within_budget"), ""),
                }
            }
        }
        *per_section.entry(rec.get("section")).or_default() += 1;
    }
    let main = rows_b::main_rows(&instances, Prover::BWhir, DEFAULT, QUERY_POW, MAX_GRINDING);
    let grinding = rows_b::grinding_rows(&instances, &main).len();
    let check = rows_whir::model_check_rows(&instances, DEFAULT).len();
    for (s, n) in [
        ("main", 240),
        ("poq", 9),
        ("baseline", 40),
        ("grinding", grinding),
        ("model-check", check),
    ] {
        assert_eq!(per_section.get(s).copied().unwrap_or(0), n, "{s}");
    }
    assert!(per_section["whir-shape"] >= 40 * rows::TOP);
    assert!(per_section["whir-extended"] >= 6 * rows::TOP);
}

/// `--sections` for B-WHIR: its own sections pass, B-FRI's and B-STIR's own
/// are refused (and WHIR's are refused to them), in the library and in the
/// binary.
#[test]
fn whir_sections_must_belong_to_the_prover() {
    assert_eq!(Section::of(Prover::BWhir), &Section::WHIR);
    assert_eq!(
        Section::check_for(Prover::BWhir, Section::WHIR.iter().copied()),
        Ok(())
    );
    let e = Section::check_for(Prover::BWhir, [Section::Main, Section::StirShape])
        .expect_err("stir-shape is not WHIR's");
    assert_eq!(
        e,
        "--sections: stir-shape is not a section of prover b-whir (its sections: \
         main,poq,baseline,grinding,whir-shape,model-check,whir-extended)"
    );
    for (prover, section) in [
        (Prover::BWhir, Section::FriShape),
        (Prover::BWhir, Section::StirExtended),
        (Prover::BWhir, Section::AirOpt),
        (Prover::BStir, Section::WhirShape),
        (Prover::BFri, Section::WhirExtended),
        (Prover::A, Section::WhirShape),
    ] {
        assert!(
            Section::check_for(prover, [section]).is_err(),
            "{prover:?} {section:?}"
        );
    }
    assert_eq!(Section::from_name("whir-shape"), Some(Section::WhirShape));
    assert_eq!(
        Section::from_name("whir-extended"),
        Some(Section::WhirExtended)
    );
    for (prover, sections) in [("b-whir", "main,stir-shape"), ("b-stir", "whir-shape")] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_matrix"))
            .args(["--prover", prover, "--sections", sections, "--dry-run"])
            .output()
            .expect("run the matrix binary");
        assert_eq!(out.status.code(), Some(2), "{prover} {sections}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("is not a section of prover") && err.contains("its sections: main,"),
            "{err}"
        );
        assert!(out.stdout.is_empty(), "nothing sized");
    }
}

/// The WHIR document's first-fold table renders from size-model cells: per
/// sweep and regime, the smallest shape with `k_0` = 2, 3, 4 over the
/// smallest with `k_0 = 1`; `markdown_with` prints it after the shape sweep.
/// Cells of two shapes per first fold keep the test quick; the binary ranks
/// every shape (`rows_whir::first_fold_cells`).
#[test]
fn whir_first_fold_table_renders() {
    let instances = BInstances::build();
    let main = rows_b::evaluate_all(
        &instances,
        &[rows_b::main_spec(
            Prover::BWhir,
            Statement::Pol,
            SuiteExt::GlP2Gl3,
            Regime::Conjectured,
            5,
        )],
    );
    let shapes: Vec<_> = rows_whir::WHIR_LOG_FIRST_FOLDINGS
        .flat_map(|ff| {
            [
                (ff, 3, 6, true, Batching::Independent),
                (ff, 4, 6, true, Batching::Independent),
            ]
        })
        .collect();
    let cells = rows_b::shape_cells(&instances, &main, Section::WhirShape, &shapes);
    assert_eq!(cells.len(), 1);
    let table = pq_bench::report_whir::first_fold_table(&cells, &[]);
    let lines: Vec<&str> = table.lines().collect();
    assert_eq!(
        lines[0],
        "| sweep | regime | cells | `k_0 = 2` | `k_0 = 3` | `k_0 = 4` |"
    );
    assert_eq!(lines.len(), 3, "{table}");
    assert!(
        lines[2].starts_with("| shape | conjectured | 1 |"),
        "{table}"
    );
    let whir = vec![synthetic("b-whir", "PoL", "conjectured", 48_000.0, 480.0)];
    let [a, fri, stir] = [Prover::A, Prover::BFri, Prover::BStir].map(|p| committed_csv(p, &[]));
    let first_fold = Some((&cells[..], &[][..]));
    let doc =
        pq_bench::report_whir::markdown_with(&whir, Some(&a), &fri, &stir, None, None, first_fold);
    let at = |needle: &str| doc.find(needle).unwrap_or_else(|| panic!("{needle}"));
    assert!(at("## WHIR shape sweep") < at("### First fold"));
    assert!(at("### First fold") < at("## Extended sweep and frontier"));
    assert!(doc.contains(lines[0]));
}

// ---------------------------------------------------------------------------
// Prover C (`--prover c`, `pq_bench::rows_c`), sized by its calculator, which
// is not reviewed yet: these tests check the harness against the calculator,
// not the calculator's figures.

use pq_bench::measure_c;
use pq_bench::report_c;
use pq_bench::rows_c::{self, CCircuits, CRow};
use pq_security::prover_c::{self as calc_c, CShape};
use pq_security::prover_c_size;

/// The suites and extensions of C's tests that size whole sections: one in
/// debug builds, where the tuner is slow, the four suites' eight in release.
fn c_suites() -> &'static [SuiteExt] {
    if cfg!(debug_assertions) {
        &[SuiteExt::GlP2Gl3]
    } else {
        DEFAULT
    }
}

/// The checks every row of C must pass whatever its section.
fn check_c_row(row: &CRow) {
    let spec = &row.spec;
    assert_eq!(spec.prover, Prover::C);
    assert_eq!(Spec::from_key(&spec.key()), Some(*spec), "{}", spec.key());
    let hash = spec.suite_ext.hash();
    assert!(hash.hash_term().expect("a hash term").bits >= TARGET_BITS);
    match &row.status {
        Status::Feasible => {
            let regime = spec.regime.expect("a regime");
            let params = row.params.as_ref().expect("a configuration");
            let report = &row.reports[Regime::ALL.iter().position(|r| *r == regime).unwrap()];
            assert!(
                report.passes_128 && report.composed_bits >= TARGET_BITS,
                "{spec:?}"
            );
            assert!(report.zk.passes_128 && report.zk.salts_ok, "{spec:?}");
            assert_eq!(rows_c::check_level(&row.reports, regime), Ok(()));
            assert_eq!(params.log_blowup, spec.log_blowup);
            assert_eq!(params.pow.query, calc_c::TUNE_QUERY_POW);
            let p = params.pow;
            assert!(
                [p.zero, p.ood, p.batch]
                    .iter()
                    .all(|&g| g <= calc_c::TUNE_MAX_GRINDING),
                "{spec:?}"
            );
            assert!(row.model.is_some() && row.dims.is_some(), "{spec:?}");
        }
        Status::Infeasible(reason) => assert!(!reason.is_empty(), "{spec:?}"),
        s => panic!("{spec:?}: the calculator never marks a row of C {s:?}"),
    }
}

/// C's main matrix: ZKTransfer and PoL × suite and extension × regime ×
/// blowups 2 to 32, keyed `c|main|…`; its PoQ section: per regime, PoQ's
/// three roles at the main matrix's suite, extension and blowup with the
/// fewest expected PoQ bytes (one configuration for the three, their
/// circuit being one), keyed `c|poq|…`, as the other provers'; its extended
/// section: ZKTransfer and PoL × the same suites × regime × blowups 64 and
/// 128 on every suite, keyed `c|c-extended|…`.
#[test]
fn c_row_sets_are_the_matrix() {
    let circuits = CCircuits::new();
    let suites = c_suites();
    let main = rows_c::main_rows(&circuits, suites);
    let poq = rows_c::poq_rows(&circuits, suites);
    let extended = rows_c::extended_rows(&circuits, suites);
    let mut expected = BTreeSet::new();
    for st in [Statement::ZkTransfer, Statement::Pol] {
        for &se in suites {
            for regime in Regime::ALL {
                for lb in [1, 2, 3, 4, 5] {
                    expected.insert(Spec::of_c(Section::Main, st, se, regime, lb));
                }
                for lb in [6, 7] {
                    expected.insert(Spec::of_c(Section::CExtended, st, se, regime, lb));
                }
            }
        }
    }
    let rows: Vec<&CRow> = main.iter().chain(&extended).collect();
    let got: BTreeSet<Spec> = rows.iter().map(|r| r.spec).collect();
    assert_eq!(got.len(), rows.len(), "no duplicate row");
    assert_eq!(got, expected);
    assert_eq!(main.len(), 30 * suites.len());
    assert_eq!(extended.len(), 12 * suites.len());
    // PoQ: per regime, the smallest PoQ configuration among the main
    // matrix's, sized here at every suite and blowup.
    assert_eq!(poq.len(), 9);
    for (regime, roles) in Regime::ALL.into_iter().zip(poq.chunks(3)) {
        let candidates: Vec<CRow> = suites
            .iter()
            .flat_map(|&se| {
                (1..=5).map(move |lb| Spec::of_c(Section::Poq, Statement::PoqCore, se, regime, lb))
            })
            .map(|s| rows_c::evaluate(&s, circuits.get(s.suite_ext, s.statement)))
            .filter(|r| r.status == Status::Feasible)
            .collect();
        let least = candidates
            .iter()
            .map(|r| r.model.expect("a model").total())
            .fold(f64::INFINITY, f64::min);
        for (row, role) in roles.iter().zip(Statement::POQ) {
            assert_eq!(row.spec.section, Section::Poq);
            assert_eq!((row.spec.statement, row.spec.regime), (role, Some(regime)));
            assert_eq!(row.params, roles[0].params, "{:?}", row.spec);
            assert_eq!(
                (row.spec.suite_ext, row.spec.log_blowup),
                (roles[0].spec.suite_ext, roles[0].spec.log_blowup)
            );
            assert_eq!(row.model.expect("a model").total(), least, "{:?}", row.spec);
            check_c_row(row);
            assert!(row.spec.key().starts_with("c|poq|"), "{}", row.spec.key());
        }
    }
    for row in &rows {
        check_c_row(row);
        let prefix = format!("c|{}|", row.spec.section.name());
        assert!(row.spec.key().starts_with(&prefix), "{}", row.spec.key());
    }
    let key = Spec::of_c(
        Section::CExtended,
        Statement::PoqLeader,
        SuiteExt::KbRpoP2Kb6,
        Regime::ProvenJb,
        7,
    )
    .key();
    assert_eq!(key, "c|c-extended|PoQ Leader|kb-rpo-p2|KB6|proven-JB|lb7");
    // A key of a section that is not C's is none.
    assert_eq!(
        Spec::from_key("c|fri-shape|PoL|kb-p2|KB5|conjectured|lb3"),
        None
    );
    let feasible = rows.iter().filter(|r| r.status == Status::Feasible).count();
    assert!(
        feasible * 2 > rows.len(),
        "{feasible} feasible rows of {}",
        rows.len()
    );
}

/// Every figure of a record of C is its calculator's: compared with a fresh
/// `prover_c::evaluate`, `prover_c::dims_for` and `prover_c_size::size` of
/// the row's configuration on a shape rebuilt here from the circuit, and
/// with a fresh `prover_c::tune`.
#[test]
fn every_c_figure_comes_from_pq_security() {
    fn shape<S: pq_air::AirSuite>(st: Statement) -> (CShape, usize, HashConfig) {
        use pq_circuit::statements::{
            pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit,
        };
        let r1cs = match st {
            Statement::ZkTransfer => transfer_circuit::<S>().r1cs(),
            Statement::Pol => pol_circuit::<S>().r1cs(),
            _ => poq_circuit::<S>().r1cs(),
        };
        (
            CShape::from_r1cs(&r1cs),
            r1cs.num_witness(),
            HashConfig::of_suite::<S>(),
        )
    }
    use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
    let circuits = CCircuits::new();
    let mut checked = 0;
    for &se in c_suites() {
        for (i, regime) in Regime::ALL.into_iter().enumerate() {
            let st = Statement::ALL[i + usize::from(se.ext().field == BaseField::KoalaBear)];
            let spec = Spec::of_c(Section::Main, st, se, regime, 3);
            let row = rows_c::evaluate(&spec, circuits.get(se, st));
            check_c_row(&row);
            let (fresh, num_witness, hash) = match se.suite() {
                "gl-p2" => shape::<GlP2>(st),
                "gl-rpo" => shape::<GlRpo>(st),
                "kb-p2" => shape::<KbP2>(st),
                _ => shape::<KbRpo>(st),
            };
            assert_eq!(row.circuit.shape, fresh);
            let rec = row.record(None, None);
            assert_eq!(rec.get("num_witness"), num_witness.to_string());
            assert_eq!(rec.get("log_witness"), fresh.log_witness.to_string());
            assert_eq!(
                rec.get("num_constraints"),
                fresh.num_constraints.to_string()
            );
            let tuned = calc_c::tune(&fresh, &hash, se.ext(), regime, 3);
            assert_eq!(row.params, tuned, "{spec:?}");
            let Some(params) = tuned else {
                assert_eq!(rec.get("status"), "infeasible");
                continue;
            };
            let reports = calc_c::evaluate(&fresh, &params, se.ext(), &hash).expect("evaluate");
            let report = reports
                .iter()
                .find(|r| r.regime == regime)
                .expect("a report");
            assert_eq!(rec.get("composed_bits"), f2(report.composed_bits));
            assert_eq!(rec.get("algebraic_bits"), f2(report.algebraic_bits));
            assert_eq!(rec.get("passes_128"), "true");
            assert_eq!(rec.get("zk_total"), f2(report.zk.total));
            for (r, name) in reports.iter().zip(["udr", "jb", "conj"]) {
                assert_eq!(rec.get(&format!("{name}_bits")), f2(r.composed_bits));
            }
            let dims = calc_c::dims_for(&fresh, &params, se.ext(), &hash).expect("dims");
            let model = prover_c_size::expected_bytes(&dims);
            assert_eq!(rec.get("model_bytes"), format!("{model:.0}"));
            let slashed = |v: Vec<usize>| {
                v.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("/")
            };
            assert_eq!(rec.get("queries"), slashed(params.queries.clone()));
            assert_eq!(rec.get("foldings"), slashed(params.foldings.clone()));
            assert_eq!(
                rec.get("log_domains"),
                slashed(dims.stages.iter().map(|s| s.log_domain).collect())
            );
            assert_eq!(rec.get("g_query"), params.pow.query.to_string());
            assert_eq!(rec.get("g_fold"), params.pow.fold.to_string());
            assert_eq!(rec.get("cap"), params.cap_height.to_string());
            checked += 1;
        }
    }
    assert!(checked > 0);
}

/// The 128-bit refusal: neither C's prover nor its verifier checks the
/// level (spec §14.6, *Security level*), so the harness refuses a row of C
/// below 128.00 composed bits wherever it would publish it. A feasible row
/// with one query fewer at every stage, still given as feasible: its level
/// is refused (`check_level`), it is not proven (`measure_c::measure`), its
/// record is infeasible with the refusal and without its measurement, and a
/// CSV holding it as feasible (or at 127.99 bits recorded as passing) is not
/// printed (`report_c::markdown`).
#[test]
fn c_rows_below_128_are_refused() {
    use pq_bench::{Breakdown, Measured, ProofStats};
    let circuits = CCircuits::new();
    let (st, se, regime) = (Statement::Pol, SuiteExt::KbP2Kb5, Regime::Conjectured);
    let spec = Spec::of_c(Section::Main, st, se, regime, 3);
    let honest = rows_c::evaluate(&spec, circuits.get(se, st));
    assert_eq!(honest.status, Status::Feasible);
    assert_eq!(honest.check_level(), Ok(()));
    let mut weak = honest.clone();
    let params = weak.params.as_mut().expect("a configuration");
    for t in &mut params.queries {
        *t -= 1;
    }
    let shape = weak.circuit.shape;
    let dims = calc_c::dims_for(&shape, params, se.ext(), &se.hash()).expect("dims");
    weak.reports = calc_c::evaluate(&shape, params, se.ext(), &se.hash()).expect("evaluate");
    weak.model = Some(prover_c_size::size(&dims));
    weak.dims = Some(dims);
    let report = weak.reports.iter().find(|r| r.regime == regime).unwrap();
    assert!(!report.passes_128 && report.composed_bits < TARGET_BITS);
    assert_eq!(weak.status, Status::Feasible, "given as feasible");

    let refusal = weak.check_level().expect_err("below 128 bits");
    assert!(refusal.starts_with("below 128.00 bits"), "{refusal}");
    let e = measure_c::measure(&weak, 1, BulkRng::ChaCha12).expect_err("not proven");
    assert!(e.starts_with("refused: below 128.00 bits"), "{e}");

    let measured = Measured {
        setup_ms: 1.0,
        proofs: vec![ProofStats {
            bytes: 1000,
            prove_ms: 1.0,
            attempts: 1,
            breakdown: Breakdown::default(),
        }],
        verify_ms: vec![1.0],
        verify_read_ms: vec![1.0],
        fresh_key_ok: true,
        ..Measured::default()
    };
    let rec = weak.record(Some(&measured), Some(&measured));
    assert_eq!(rec.get("status"), "infeasible");
    assert!(
        rec.get("reason").starts_with("refused: below 128.00 bits"),
        "{rec:?}"
    );
    assert_eq!(rec.get("passes_128"), "false");
    assert_eq!(rec.get("bytes_mean"), "", "the measurement dropped");
    // The honest row keeps its status and measurement.
    let honest_rec = honest.record(Some(&measured), Some(&measured));
    assert_eq!(honest_rec.get("status"), "feasible");
    assert_eq!(honest_rec.get("bytes_mean"), "1000");

    let csv = |records: Vec<Record>| Csv {
        file: "c.csv".into(),
        records,
    };
    assert!(report_c::markdown(&csv(vec![honest_rec.clone()]), &[]).is_ok());
    let mut forged = rec.clone();
    forged.set("status", "feasible");
    let e = report_c::markdown(&csv(vec![honest_rec.clone(), forged]), &[])
        .expect_err("a feasible row below 128 bits");
    assert!(e.contains(&spec.key()), "{e}");
    let mut rounded = honest_rec.clone();
    rounded.set("composed_bits", "127.99");
    assert!(report_c::markdown(&csv(vec![rounded]), &[]).is_err());
    let mut unmarked = honest_rec;
    unmarked.set("passes_128", "");
    assert!(report_c::markdown(&csv(vec![unmarked]), &[]).is_err());
}

/// The lengths C's configuration derives (`CConfig::new`) are those the
/// calculator gave the row it sizes: a row whose calculator lengths differ
/// from the prover's in any stage is unbuildable (an `Err` of
/// `measure_c::measure`, before any proof), never proven under the
/// calculator's level. The row's own lengths are changed one at a time, at
/// one stage, the configuration the prover is given unchanged.
#[test]
fn c_rows_whose_lengths_differ_are_unbuildable() {
    let circuits = CCircuits::new();
    let (st, se, regime) = (Statement::Pol, SuiteExt::GlP2Gl3, Regime::Conjectured);
    let honest = (1..=5)
        .map(|lb| {
            rows_c::evaluate(
                &Spec::of_c(Section::Main, st, se, regime, lb),
                circuits.get(se, st),
            )
        })
        .find(|r| r.status == Status::Feasible)
        .expect("a feasible row");
    let n = honest.dims.as_ref().expect("lengths").stages.len();
    assert!(n >= 2, "two stages at least");
    type Change = fn(&mut calc_c::CStage);
    let changes: [(&str, Change); 6] = [
        ("main", |s| s.main += 1),
        ("aux", |s| s.aux += 1),
        ("mask", |s| s.mask += 1),
        ("seed", |s| s.seed += 1),
        ("pad", |s| s.pad += 1),
        ("cap", |s| s.cap_height ^= 1),
    ];
    for (what, change) in changes {
        let mut row = honest.clone();
        change(&mut row.dims.as_mut().expect("lengths").stages[n - 1]);
        assert_eq!(
            measure_c::prover_params(row.params.as_ref().unwrap(), row.dims.as_ref().unwrap()),
            measure_c::prover_params(
                honest.params.as_ref().unwrap(),
                honest.dims.as_ref().unwrap()
            ),
            "{what}: the prover's configuration unchanged"
        );
        let e = measure_c::measure(&row, 1, BulkRng::ChaCha12).expect_err(what);
        assert!(e.starts_with("lengths: stage "), "{what}: {e}");
    }
}

/// One small row per statement (the smallest feasible blowup, each on
/// another suite and extension, a mixed suite and KB⁶ among them, the
/// regimes in turn, both bulk generators in turn) and one ZKTransfer row at
/// blowup 16, proven, verified by a configuration built afresh from the
/// circuit (inside `measure_c::measure`, which records the configuration,
/// the whole verification and its scan of the constraint system); the
/// decoded parts account for the proof, those the size model gives exactly
/// for the shape are equal to it, and the model, an expectation over the
/// query positions, is within 3 % of the proofs in mean absolute error.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_c_rows_verify() {
    let circuits = CCircuits::new();
    let suites = [
        SuiteExt::GlP2Gl3,
        SuiteExt::KbP2Kb5,
        SuiteExt::GlRpoP2Gl5,
        SuiteExt::KbRpoKb8,
        SuiteExt::KbP2Kb6,
    ];
    let mut errors = Vec::new();
    let mut rows: Vec<CRow> = Statement::ALL
        .into_iter()
        .zip(suites)
        .enumerate()
        .map(|(i, (st, se))| {
            let regime = [Regime::Conjectured, Regime::ProvenUdr, Regime::ProvenJb][i % 3];
            (1..=5)
                .map(|lb| {
                    let spec = Spec::of_c(Section::Main, st, se, regime, lb);
                    rows_c::evaluate(&spec, circuits.get(se, st))
                })
                .find(|r| r.status == Status::Feasible)
                .unwrap_or_else(|| panic!("a feasible {st:?} {se:?} {regime:?} row"))
        })
        .collect();
    let (st, se) = (Statement::ZkTransfer, SuiteExt::KbRpoKb5);
    let spec = Spec::of_c(Section::Main, st, se, Regime::Conjectured, 4);
    rows.push(rows_c::evaluate(&spec, circuits.get(se, st)));
    assert_eq!(rows[5].status, Status::Feasible);
    for (i, row) in rows.iter().enumerate() {
        let bulk = BulkRng::ALL[i % 2];
        let m = measure_c::measure(row, 1, bulk).unwrap_or_else(|e| panic!("{:?}: {e}", row.spec));
        assert!(m.fresh_key_ok, "{:?}", row.spec);
        assert_eq!((m.proofs.len(), m.c_parts.len()), (1, 1));
        assert_eq!(
            (
                m.verify_ms.len(),
                m.verify_read_ms.len(),
                m.verify_config_ms.len()
            ),
            (1, 1, 1)
        );
        assert!(m.verify_read_ms[0] > 0.0 && m.verify_config_ms[0] > 0.0);
        let p = m.c_parts[0];
        assert_eq!(p.total, m.proofs[0].bytes as f64);
        // Only the multi-openings' LEB128 counts are left: two to four bytes
        // a stage.
        let n = row.params.as_ref().unwrap().stages() as f64;
        assert!(
            p.other >= 2.0 * n && p.other <= 4.0 * n,
            "{:?}: other {}",
            row.spec,
            p.other
        );
        let model = row.model.expect("a model");
        for (got, want, what) in [
            (p.caps, model.caps, "caps"),
            (p.pow, model.pow, "proof of work"),
            (p.reduction, model.reduction, "reduction"),
            (p.stage_messages, model.stage_messages, "stage messages"),
            (p.disclosure, model.disclosure, "disclosure"),
        ] {
            assert_eq!(got, want, "{:?}: {what}", row.spec);
        }
        let rec = row.record(Some(&m), Some(&m));
        assert_eq!(rec.get("status"), "feasible");
        for c in ["verify_ms_1t", "verify_read_ms_1t", "verify_config_ms_1t"] {
            assert!(rec.num(c).is_some(), "{c}: {rec:?}");
        }
        errors.push((model.total() - p.total) / p.total);
    }
    let mean_abs = errors.iter().map(|e| e.abs()).sum::<f64>() / errors.len() as f64;
    assert!(mean_abs <= 0.03, "{errors:?}");
    assert!(errors.iter().all(|e| e.abs() < 0.1), "{errors:?}");
}

/// C's tables pair rows by statement, suite, extension and regime: C's
/// smallest measured proof of a cell next to each other candidate's in the
/// same cell, whatever their sections but at the tuned rows' grinding
/// (queries at 16 bits, every other site at most 16: a grinding trade-off
/// row of larger budgets is never chosen, on either side, even when it is
/// smaller), each figure with its rate; a cell a peer does not hold, or a
/// peer whose CSV is missing, prints "—". The tables say C's figures are
/// provisional, and name every source.
#[test]
fn c_tables_pair_rows_by_cell() {
    let at = |mut r: Record, query_pow: &str, max_grinding: &str| {
        r.set("query_pow_budget", query_pow);
        r.set("max_grinding", max_grinding);
        r
    };
    let mut c = at(
        synthetic("c", "PoL", "conjectured", 30_000.0, 300.0),
        "16",
        "16",
    );
    c.set("key", "c|main|PoL|kb-rpo|KB5|conjectured|lb3");
    c.set("section", "main");
    c.set("passes_128", "true");
    c.set("composed_bits", "128.00");
    let mut c_jb = c.clone();
    c_jb.set("key", "c|main|PoL|kb-rpo|KB5|proven-JB|lb3");
    c_jb.set("regime", "proven-JB");
    let mut c_other = c.clone();
    c_other.set("key", "c|main|PoL|gl-p2|GL3|conjectured|lb3");
    c_other.set("suite", "gl-p2");
    c_other.set("ext", "GL3");
    // A row of C at other budgets, smaller: not chosen.
    let mut c_ground = at(c.clone(), "20", "16");
    c_ground.set("key", "c|main|PoL|kb-rpo|KB5|conjectured|lb4");
    c_ground.set("bytes_mean", "20000");
    let fri = at(
        synthetic("b-fri", "PoL", "conjectured", 60_000.0, 600.0),
        "16",
        "16",
    );
    let mut fri_sweep = fri.clone();
    fri_sweep.set("section", "fri-extended");
    fri_sweep.set("log_blowup", "5");
    fri_sweep.set("bytes_mean", "55000");
    // The grinding trade-off's row at 24 bits, smaller than both: not chosen.
    let mut fri_ground = at(fri.clone(), "24", "24");
    fri_ground.set("section", "grinding");
    fri_ground.set("bytes_mean", "50000");
    // At 16 / 12 bits, within the rule: chosen in its cell.
    let mut fri_jb = at(fri.clone(), "16", "12");
    fri_jb.set("section", "grinding");
    fri_jb.set("regime", "proven-JB");
    fri_jb.set("bytes_mean", "70000");
    let csv = Csv {
        file: "c.csv".into(),
        records: vec![c, c_jb, c_other, c_ground],
    };
    let peers = [
        pq_bench::report_a2::Peer {
            prover: Prover::A,
            csv: Err("`a.csv` does not exist".into()),
        },
        pq_bench::report_a2::Peer {
            prover: Prover::BFri,
            csv: Ok(Csv {
                file: "fri.csv".into(),
                records: vec![fri, fri_sweep, fri_ground, fri_jb],
            }),
        },
    ];
    let doc = report_c::markdown(&csv, &peers).expect("tables");
    assert!(doc.starts_with(report_c::PROVISIONAL), "{doc}");
    assert!(
        doc.contains(
            "Sources: C, `c.csv`; prover A, missing (`a.csv` does not exist); B-FRI, `fri.csv`."
        ),
        "{doc}"
    );
    let table = report_c::next_to(&csv.records, &peers);
    let lines: Vec<&str> = table.lines().collect();
    assert_eq!(
        lines[0],
        "| Statement | Suite | Regime | C | prover A | B-FRI |"
    );
    assert_eq!(
        &lines[2..],
        [
            "| PoL | gl-p2 GL³ | conjectured | 30 000 (ρ 1/8) | — | — |",
            "| PoL | kb-rpo KB⁵ | proven-JB | 30 000 (ρ 1/8) | — | 70 000 (ρ 1/8) |",
            "| PoL | kb-rpo KB⁵ | conjectured | 30 000 (ρ 1/8) | — | 55 000 (ρ 1/32) |",
        ]
    );
    // The committed B-WHIR CSV: its smallest PoL kb-rpo KB⁵ proven-JB row
    // over every section is the grinding trade-off's at 24 bits; next to C
    // stands its smallest at the tuned rows' grinding.
    let whir = Csv::read(
        &std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
            "../../docs/benchmarks/{}.csv",
            Prover::BWhir.csv_stem()
        )),
    )
    .expect("B-WHIR's committed CSV");
    let cell = |r: &Record| {
        r.get("statement") == "PoL"
            && r.get("suite") == "kb-rpo"
            && r.get("ext") == "KB5"
            && r.get("regime") == "proven-JB"
            && r.get("status") == "feasible"
            && !r.get("bytes_mean").is_empty()
    };
    let least = |keep: &dyn Fn(&Record) -> bool| {
        whir.records
            .iter()
            .filter(|r| cell(r) && keep(r))
            .min_by(|a, b| {
                a.num("bytes_mean")
                    .unwrap()
                    .total_cmp(&b.num("bytes_mean").unwrap())
            })
            .expect("a row of the cell")
            .clone()
    };
    let overall = least(&|_| true);
    assert_eq!(overall.get("section"), "grinding");
    assert!(overall.num("max_grinding").unwrap() > 16.0);
    let tuned = least(&|r: &Record| report_c::at_tuned_grinding(r));
    let table = report_c::next_to(
        &csv.records[1..2],
        &[pq_bench::report_a2::Peer {
            prover: Prover::BWhir,
            csv: Ok(whir.clone()),
        }],
    );
    let row = table.lines().nth(2).expect("the cell");
    let figure = |r: &Record| {
        format!(
            "{} (ρ 1/{})",
            pq_bench::report::group(r.num("bytes_mean").unwrap()),
            1u64 << r.get("log_blowup").parse::<u32>().unwrap()
        )
    };
    assert!(row.ends_with(&format!("| {} |", figure(&tuned))), "{row}");
    assert!(!row.contains(&figure(&overall)), "{row}");
}
