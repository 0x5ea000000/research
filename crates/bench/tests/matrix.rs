//! The benchmark matrix's row sets and figures.
//!
//! - The row set is the benchmark matrix less security review §4.7's
//!   forbidden rows, by construction: every axis value is listed here, and
//!   none of the forbidden configurations can be expressed (no GL² or KB⁴, no
//!   other proof hash than the suite's own, grinding per site).
//! - Every reported figure is `pq-security`'s: each row's CSV record is
//!   compared with a fresh `assess` of its configuration.
//! - A proof of one row per suite, extension and regime verifies with a key
//!   rebuilt from the circuit (release only: it proves).

use std::collections::BTreeSet;

use pq_bench::rows::{self, GRINDING_BUDGETS, LOG_BLOWUPS, MAX_GRINDING, QUERY_POW};
use pq_bench::spec::Prover;
use pq_bench::table::{self, Record};
use pq_bench::{Instances, Row, Section, Spec, Statement, Status, SuiteExt, measure};
use pq_prover::{BulkRng, ZkParams};
use pq_prover_b::Batching;
use pq_security::size::size;
use pq_security::{
    BaseField, Extension, FriShape, HashConfig, Instance, Regime, TARGET_BITS, ZkShape, assess,
};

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
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);

    // PoQ: the three roles at one configuration per regime, the smallest of
    // the main matrix's shape for the PoQ circuit.
    let poq = rows::poq_rows(&instances);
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
    let baseline = rows::baseline_rows(&instances);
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
    let check = rows::model_check_rows(&instances);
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
    use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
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
        _ => of!(KbRpo),
    }
}

fn fresh_hash(se: SuiteExt) -> HashConfig {
    use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
    match se.suite() {
        "gl-p2" => HashConfig::of_suite::<GlP2>(),
        "gl-rpo" => HashConfig::of_suite::<GlRpo>(),
        "kb-p2" => HashConfig::of_suite::<KbP2>(),
        _ => HashConfig::of_suite::<KbRpo>(),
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
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);
    let mut all = main.clone();
    all.extend(rows::poq_rows(&instances));
    all.extend(rows::baseline_rows(&instances));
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
    let rows = rows::baseline_rows(&instances);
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
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_rows_verify_with_a_fresh_key() {
    let instances = Instances::build();
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
                err.abs() < 0.05,
                "{:?}: model {model}, measured {}",
                row.spec,
                b.total
            );
            proven += 1;
        }
    }
    assert_eq!(proven, 24);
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
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
    let row = rows::baseline_rows(&instances)[0].clone();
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
    let mut copy = table::record(&rows::baseline_rows(&instances)[1], None, None);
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
            let fri = row.fri.expect("FRI's parameters");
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
    let main = rows_b::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
        let main = rows_b::main_rows(&instances, query_pow, max_grinding);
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
    let main = rows_b::main_rows(&instances, QUERY_POW, MAX_GRINDING);
    let poq = rows_b::poq_rows(&instances);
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
    let baseline = rows_b::baseline_rows(&instances);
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
    use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb8};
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
    use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
    match se {
        SuiteExt::GlP2Gl3 => shape::<GlP2, Gl3>(st),
        SuiteExt::GlP2Gl5 => shape::<GlP2, Gl5>(st),
        SuiteExt::GlRpoGl3 => shape::<GlRpo, Gl3>(st),
        SuiteExt::GlRpoGl5 => shape::<GlRpo, Gl5>(st),
        SuiteExt::KbP2Kb5 => shape::<KbP2, Kb5>(st),
        SuiteExt::KbP2Kb8 => shape::<KbP2, Kb8>(st),
        SuiteExt::KbRpoKb5 => shape::<KbRpo, Kb5>(st),
        SuiteExt::KbRpoKb8 => shape::<KbRpo, Kb8>(st),
    }
}

/// Every figure of a prover-B record is `pq-security`'s: compared with a
/// fresh `assess_fri` and `prover_b_size::size` of its configuration, on an
/// instance rebuilt from the prover.
#[test]
fn every_b_figure_comes_from_pq_security() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, QUERY_POW, MAX_GRINDING);
    let mut all = main.clone();
    all.extend(rows_b::baseline_rows(&instances));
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
        let (Some(params), Some(fri)) = (&row.params, row.fri) else {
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
/// within 5 % of it.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves in zero knowledge")]
fn sampled_b_rows_verify_with_a_fresh_key() {
    let instances = BInstances::build();
    let main = rows_b::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
                err.abs() < 0.05,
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
    let main = rows_b::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
    let main = rows_b::main_rows(&instances, QUERY_POW, MAX_GRINDING);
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
