//! C's lengths and refusals (spec §14.6, *The stage layout*, *Refusals*):
//! against the recurrences written out here, against the calculator's
//! (`pq_security::prover_c::dims_for`), and each refusal alone with the
//! order of §14.6's list; the configuration list of §14.2.

mod common;

use common::params;
use p3_field::extension::BinomialExtensionField;
use p3_field::{ExtensionField, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_primitives::{GlP2, KbP2, Suite};
use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_c::config::{CParams, Dims, Refusal};
use pq_security::prover_c::{self as calculator, CPow, CShape};
use pq_security::{Extension, HashConfig};

/// GL³, `log_witness = 10`, foldings 3, 2, 2, queries 7, 5, 4, by hand:
/// `ℓ = 128, 32, 8`; `a_1 = ⌈3·63/8⌉ = 24`; `24 + 6 + 7 + 1 = 38`, so `a_2 =
/// 10` and a pad of 3; `10 + 2 + 5 + 1 = 18`, so `a_3 = 5` and a pad of 3.
#[test]
fn lengths_by_hand() {
    let p = params::<Goldilocks>(3, 10, &[3, 2, 2], &[7, 5, 4], 1);
    let d = Dims::new::<Goldilocks, Gl3>(10, &p).expect("legal");
    let rows: Vec<[usize; 6]> = d
        .stages
        .iter()
        .map(|s| {
            let r = s.row;
            [r.main, r.aux, r.mask, r.seed, s.pad, s.log_domain]
        })
        .collect();
    assert_eq!(
        rows,
        [
            [128, 24, 6, 7, 3, 9],
            [32, 10, 2, 5, 3, 7],
            [8, 5, 2, 4, 0, 6]
        ]
    );
    assert_eq!(d.stages[0].row.degree(), 165);
    // A longer a_1 is the configuration's choice, and moves the next stages.
    let longer = CParams { aux: 30, ..p };
    let d = Dims::new::<Goldilocks, Gl3>(10, &longer).expect("legal");
    assert_eq!((d.stages[1].row.aux, d.stages[1].row.main), (11, 32));
    assert_eq!(d.stages[0].pad, 1);
}

fn compare<S: Suite, EF: ExtensionField<S::F>>(ext: Extension)
where
    S::F: TwoAdicField,
{
    let hash = HashConfig::of_suite::<S>();
    let salt = calculator::salt_elems(ext.field);
    let mut compared = 0;
    for log_witness in [6, 10, 17, 18] {
        for foldings in [&[2][..], &[1, 1], &[4, 2], &[3, 2, 1], &[6, 5, 4, 2]] {
            for t in [1usize, 9, 40, 200] {
                for log_blowup in [1, 4, 9] {
                    let queries: Vec<usize> =
                        (0..foldings.len()).map(|i| t.div_ceil(i + 1)).collect();
                    let theirs = calculator::dims_for(
                        &CShape {
                            log_witness,
                            num_constraints: 1,
                            num_public: 1,
                        },
                        &calculator::CParams {
                            log_blowup,
                            foldings: foldings.to_vec(),
                            queries: queries.clone(),
                            pow: CPow::default(),
                            cap_height: 2,
                            salt,
                        },
                        ext,
                        &hash,
                    );
                    let p = params::<S::F>(ext.degree, log_witness, foldings, &queries, log_blowup);
                    let ours = Dims::new::<S::F, EF>(log_witness, &p);
                    let what = format!("{ext:?} {log_witness} {foldings:?} {t} {log_blowup}");
                    match (ours, theirs) {
                        (Ok(a), Ok(b)) => {
                            assert_eq!(a.stages.len(), b.stages.len(), "{what}");
                            for (x, y) in a.stages.iter().zip(&b.stages) {
                                assert_eq!(
                                    (
                                        [x.row.main, x.row.aux, x.row.mask, x.row.seed],
                                        [x.pad, x.log_domain, x.row.degree()],
                                        [x.log_fold, x.cap_height],
                                    ),
                                    (
                                        [y.main, y.aux, y.mask, y.seed],
                                        [y.pad, y.log_domain, y.degree],
                                        [y.log_fold, y.cap_height],
                                    ),
                                    "{what}"
                                );
                                assert_eq!(x.row.seed, y.queries, "{what}");
                            }
                            compared += 1;
                        }
                        (Err(a), Err(b)) => {
                            assert_eq!(name(&a), calculator_name(&b), "{what}: {a}, {b}");
                        }
                        (a, b) => panic!("{what}: C {a:?}, calculator {b:?}"),
                    }
                }
            }
        }
    }
    assert!(compared > 50, "{compared} configurations compared");
}

fn name(r: &Refusal) -> &'static str {
    match r {
        Refusal::ConfigValue { .. } => "value",
        Refusal::Extension { .. } => "extension",
        Refusal::Stages { .. } => "stages",
        Refusal::Folding { .. } => "folding",
        Refusal::FoldingSum { .. } => "folding sum",
        Refusal::Queries { .. } => "queries",
        Refusal::Salt { .. } => "salt",
        Refusal::Grinding { .. } => "grinding",
        Refusal::AuxBlock { .. } => "auxiliary block",
        Refusal::OodPad { .. } => "pad",
        Refusal::Degree { .. } => "degree",
        Refusal::Domain { .. } => "domain",
        Refusal::SaltRule { .. } => "salt rule",
    }
}

fn calculator_name(r: &calculator::Refusal) -> &'static str {
    use calculator::Refusal as R;
    match r {
        R::ConfigValue { .. } => "value",
        R::Extension { .. } => "extension",
        R::Stages { .. } => "stages",
        R::Folding { .. } => "folding",
        R::FoldingSum { .. } => "folding sum",
        R::Queries { .. } => "queries",
        R::Salt { .. } => "salt",
        R::Grinding { .. } => "grinding",
        R::AuxBlock { .. } => "auxiliary block",
        R::OodPad { .. } => "pad",
        R::Domain { .. } => "domain",
        R::SaltRule { .. } => "salt rule",
        R::Shape { .. } => "shape",
    }
}

#[test]
fn lengths_and_refusals_equal_the_calculators() {
    compare::<GlP2, Gl3>(Extension::GL3);
    compare::<GlP2, Gl5>(Extension::GL5);
    compare::<KbP2, Kb5>(Extension::KB5);
    compare::<KbP2, Kb6>(Extension::KB6);
    compare::<KbP2, Kb8>(Extension::KB8);
}

/// Each refusal a calculator's configuration can also express, from one
/// legal configuration with one or two values changed: both refuse for the
/// same reason.
#[test]
fn single_refusals_equal_the_calculators() {
    type Change = (&'static str, fn(&mut CParams));
    let changes: [Change; 10] = [
        ("value", |p| p.cap_height = KoalaBear::ORDER_U64 as usize),
        ("stages", |p| p.queries.truncate(1)),
        ("folding", |p| p.foldings[1] = 0),
        ("folding sum", |p| p.foldings[1] = 9),
        ("queries", |p| p.queries[1] = 0),
        ("salt", |p| p.salt_elems = 4),
        ("grinding", |p| p.pow.batch = 25),
        ("grinding", |p| p.pow.fold = 25),
        // Two at once: the first of §14.6's list is reported.
        ("folding", |p| {
            p.foldings[0] = 0;
            p.queries[0] = 0;
            p.salt_elems = 4;
        }),
        ("salt", |p| {
            p.salt_elems = 4;
            p.pow.zero = 25;
        }),
    ];
    let good = params::<KoalaBear>(5, 10, &[3, 2], &[7, 5], 1);
    let shape = CShape {
        log_witness: 10,
        num_constraints: 1,
        num_public: 1,
    };
    for (want, change) in changes {
        let mut p = good.clone();
        change(&mut p);
        let ours = Dims::new::<KoalaBear, Kb5>(10, &p).expect_err(want);
        let theirs = calculator::dims_for(
            &shape,
            &calculator::CParams {
                log_blowup: 1,
                foldings: p.foldings.clone(),
                queries: p.queries.clone(),
                pow: CPow {
                    zero: p.pow.zero,
                    ood: p.pow.ood,
                    batch: p.pow.batch,
                    query: p.pow.query,
                    fold: p.pow.fold,
                },
                cap_height: p.cap_height,
                salt: p.salt_elems,
            },
            Extension::KB5,
            &HashConfig::of_suite::<KbP2>(),
        )
        .expect_err(want);
        assert_eq!(name(&ours), want);
        assert_eq!(calculator_name(&theirs), want);
    }
}

/// The refusals of values the calculator derives (`a_1`, `log_m_i`), the
/// extensions, and sizes that overflow.
#[test]
fn refusals_of_explicit_values() {
    let good = params::<KoalaBear>(5, 10, &[3, 2], &[7, 5], 1);
    let at = |p: &CParams| Dims::new::<KoalaBear, Kb5>(10, p).map(|_| ());
    assert_eq!(at(&good), Ok(()));
    let change = |f: fn(&mut CParams)| {
        let mut p = good.clone();
        f(&mut p);
        at(&p).expect_err("refused")
    };
    // 2^3·a_1 ≥ 5·(5·10 + 13) = 315: a_1 = 40 is the least.
    assert_eq!(good.aux, 40);
    assert_eq!(
        change(|p| p.aux = 39),
        Refusal::AuxBlock {
            block: 312,
            needed: 315
        }
    );
    // deg_1 = 128 + 40 + 10 + 7 = 185 needs m_1 ≥ 2^8.
    assert_eq!(
        change(|p| p.log_domains[0] = 7),
        Refusal::Degree {
            stage: 1,
            log_domain: 7,
            degree: 185
        }
    );
    assert_eq!(
        change(|p| p.log_domains[1] = 25),
        Refusal::Domain {
            stage: 2,
            log_domain: 25,
            limit: 24
        }
    );
    // Every m_i ≥ deg_i is checked before any two-adicity.
    assert_eq!(
        name(&change(|p| {
            p.log_domains[0] = 25;
            p.log_domains[1] = 1;
        })),
        "degree"
    );
    assert_eq!(name(&change(|p| p.log_domains.truncate(1))), "stages");
    assert_eq!(name(&change(|p| p.aux = usize::MAX)), "value");
    // Goldilocks: values below p that overflow the lengths.
    let mut huge = params::<Goldilocks>(3, 10, &[3, 2], &[7, 5], 1);
    huge.aux = 1 << 62;
    assert!(Dims::new::<Goldilocks, Gl3>(10, &huge).is_err());
    huge.aux = 40;
    huge.log_domains[0] = 1 << 40;
    assert_eq!(
        name(&Dims::new::<Goldilocks, Gl3>(10, &huge).expect_err("refused")),
        "domain"
    );
    huge.log_domains[0] = 9;
    assert!(Dims::new::<Goldilocks, Gl3>(usize::MAX, &huge).is_err());
    // GL² and KB⁴.
    let p = params::<Goldilocks>(2, 10, &[3, 2], &[7, 5], 1);
    assert_eq!(
        name(
            &Dims::new::<Goldilocks, BinomialExtensionField<Goldilocks, 2>>(10, &p)
                .expect_err("refused")
        ),
        "extension"
    );
    let p = params::<KoalaBear>(4, 10, &[3, 2], &[7, 5], 1);
    assert_eq!(
        name(
            &Dims::new::<KoalaBear, BinomialExtensionField<KoalaBear, 4>>(10, &p)
                .expect_err("refused")
        ),
        "extension"
    );
}

/// The salt rule at its boundary: KoalaBear's 5 elements hold 154 bits, so
/// `L ≤ 2^26`; four trees of `2^24` leaves pass, a fifth does not.
#[test]
fn the_salt_rule_counts_every_tree() {
    let with = |n: usize| {
        let mut p = params::<KoalaBear>(5, 10, &vec![1; n], &vec![3; n], 1);
        p.log_domains = vec![24; n];
        Dims::new::<KoalaBear, Kb5>(10, &p)
    };
    assert_eq!(with(4).expect("2^26 leaves").private_leaves, 1 << 26);
    assert_eq!(name(&with(5).expect_err("more")), "salt rule");
}

/// §14.2's list carries `pow_fold` after `pow_query`: `12 + 3·n` values after
/// their count in the binding, `pow_fold` the twelfth. (No decoder reads the
/// list back: a list of the earlier `11 + 3·n` values is never produced.)
#[test]
fn config_list_carries_pow_fold() {
    use p3_field::PrimeCharacteristicRing;
    use pq_primitives::Digest;
    use pq_prover::StatementId;
    use pq_prover_c::config::PowSites;

    let mut p = params::<KoalaBear>(5, 10, &[3, 2], &[7, 5], 1);
    p.pow = PowSites {
        zero: 1,
        ood: 2,
        batch: 3,
        query: 4,
        fold: 9,
    };
    let list = p.config_list(5);
    assert_eq!(list.len(), 12 + 3 * 2);
    assert_eq!(list[7..12], [1, 2, 3, 4, 9]);
    assert_eq!(
        list[12..],
        [&p.foldings[..], &p.log_domains, &p.queries].concat()
    );

    let f = |x: usize| KoalaBear::from_u64(x as u64);
    let digest = Digest((0..KbP2::DIGEST_LEN).map(f).collect());
    let statement = StatementId::new("logos-pq/test/list/v1", &[]);
    let binding = pq_prover_c::transcript::binding::<KbP2>(&statement, &list, &digest, &[])
        .expect("no byte input");
    // The list, its count before it, then the digest's count and the digest.
    let tail = KbP2::DIGEST_LEN + 1;
    let at = binding.len() - tail - list.len() - 1;
    assert_eq!(binding[at], f(12 + 3 * 2));
    let sent = &binding[at + 1..binding.len() - tail];
    assert_eq!(sent, list.iter().map(|&x| f(x)).collect::<Vec<_>>());
    assert_eq!(sent[11], f(9), "pow_fold");
}

/// `pow_fold` has the cap of every site: 24 bits on KoalaBear, 57 on
/// Goldilocks.
#[test]
fn pow_fold_above_the_cap_is_refused() {
    let mut p = params::<KoalaBear>(5, 10, &[3, 2], &[7, 5], 1);
    p.pow.fold = 24;
    assert!(Dims::new::<KoalaBear, Kb5>(10, &p).is_ok());
    p.pow.fold = 25;
    assert_eq!(
        Dims::new::<KoalaBear, Kb5>(10, &p),
        Err(Refusal::Grinding {
            site: "pow_fold",
            bits: 25,
            cap: 24
        })
    );
    let mut p = params::<Goldilocks>(3, 10, &[3, 2], &[7, 5], 1);
    p.pow.fold = 57;
    assert!(Dims::new::<Goldilocks, Gl3>(10, &p).is_ok());
    p.pow.fold = 58;
    assert_eq!(
        Dims::new::<Goldilocks, Gl3>(10, &p),
        Err(Refusal::Grinding {
            site: "pow_fold",
            bits: 58,
            cap: 57
        })
    );
}
