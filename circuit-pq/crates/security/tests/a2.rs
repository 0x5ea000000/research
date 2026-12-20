//! Prover A2's calculator (`pq_security::prover_a2`) and size model
//! (`pq_security::prover_a2_size`), spec §13.
//!
//! - `a2_refuses_salt_rule_and_budget`: the refusals of §13.6 in their
//!   order: `|K|` and the quotient domain beyond the two-adicity, KoalaBear's
//!   24-bit query indices, the leakage budget `2·(k + n_D) ≤ |H|` at its
//!   boundary, the salt rule with too few salt elements, and the
//!   configuration values.
//! - `a2_salt_rule_at_its_limit`: the suites' salts hold up to `log2 L = 26`
//!   on KoalaBear, which the largest accepted `|K|` stays under.
//! - `a2_refuses_goldilocks_domains`: `|K|` and the quotient domain beyond
//!   Goldilocks' two-adicity.
//! - `a2_refuses_logup_multiplicities`: `|H|·Σ_i w_i ≥ p`, on both fields, at
//!   the boundary.
//! - `a2_batch_count_is_plonky3s`: the DEEP batch counts one term per
//!   committed base column and opening point (the randomizer's `k` columns at
//!   `ζ` only), for every statement, suite and extension; the size model's
//!   opened values are those terms.
//! - `a2_alpha_retry_term_counted`: `α` in a proper subfield is an event of
//!   the abort term (§13.5), with `ζ ∈ {0} ∪ H′ ∪ K` and a zero LogUp
//!   fingerprint.
//! - `a2_model_parts_equal_b_on_shared_parts`: at identical shapes the caps,
//!   the input trees' and FRI layers' sibling digests, the final polynomial
//!   and the proof-of-work witnesses equal prover B's model; the opened rows
//!   and salts are B's per opened leaf, A2 repeating a row per query.
//! - `a2_model_sample_cells`: three cells against an estimate made from
//!   prover A's measured rows.
//! - `a2_tune_confirms`: a tuned configuration composes to 128 bits, one
//!   query fewer does not.

use pq_air::AirSuite;
use pq_circuit::Circuit;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover_b::Batching;
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::stark::{BParams, PowSites};
use pq_security::prover_a2::{self, A2LogUp, A2Params, A2Shape, A2Tuned, MAX_ATTEMPTS, Refusal};
use pq_security::prover_a2_size::model_bytes;
use pq_security::prover_b::{self, Instance};
use pq_security::zk::salt_check;
use pq_security::{BaseField, Extension, Grinding, Regime, TuneTarget, prover_b_size};

/// `SALT_ELEMS`: 3 on Goldilocks, 5 on KoalaBear.
fn salt(field: BaseField) -> usize {
    match field {
        BaseField::Goldilocks => 3,
        BaseField::KoalaBear => 5,
    }
}

fn params(ext: Extension, log_blowup: usize, num_queries: usize) -> A2Params {
    A2Params {
        ext,
        log_blowup,
        num_queries,
        grinding: Grinding::NONE,
        log_arity: 3,
        log_final_len: 2,
        cap_height: 0,
        salt_elems: salt(ext.field),
    }
}

fn shapes<S: AirSuite>() -> Vec<(&'static str, A2Shape)> {
    let of = |c: Circuit<S>| A2Shape::from_circuit(&c);
    vec![
        ("transfer", of(transfer_circuit::<S>())),
        ("pol", of(pol_circuit::<S>())),
        ("poq", of(poq_circuit::<S>())),
    ]
}

fn rel(a: f64, b: f64) -> f64 {
    (a - b).abs() / b.abs().max(1e-300)
}

// ---------------------------------------------------------------------------
// Refusals.

#[test]
fn a2_refuses_salt_rule_and_budget() {
    let shape = A2Shape::from_circuit(&pol_circuit::<KbRpo>());
    let ext = Extension::KB5;
    let k = ext.degree;
    let h = 1usize << shape.log_h;
    let log_t = shape.log_h + 1;

    // |K| beyond KoalaBear's two-adicity (2^24): refused (before the
    // query-index rule, which it implies on KoalaBear).
    let too_big = params(ext, 25 - log_t, 1);
    assert_eq!(
        prover_a2::dims_for(&shape, &too_big),
        Err(Refusal::Domain {
            what: "the LDE coset K",
            log_size: 25,
            two_adicity: 24
        })
    );
    // |K| = 2^24 is accepted: 3·2^24 input leaves and FRI's layers give
    // log2 L ≈ 25.66 ≤ ⌊5·log2 p⌋ − 128 = 26, so the salt rule holds at
    // KoalaBear's largest coset.
    let at_24 = params(ext, 24 - log_t, 1);
    let d = prover_a2::dims_for(&shape, &at_24).expect("|K| = 2^24 is within every rule");
    assert_eq!(d.log_lde, 24);
    assert!((d.private_leaves as f64).log2() <= 26.0);
    // The quotient domain, at least K_q + |H| ≈ D_C·|H| points, beyond the
    // two-adicity while |K| = 2T is not (a trace of 2^22 rows, blowup 2).
    let tall = A2Shape {
        log_h: 22,
        ..shape.clone()
    };
    assert_eq!(
        prover_a2::dims_for(&tall, &params(ext, 1, 1)),
        Err(Refusal::Domain {
            what: "the quotient domain",
            log_size: 25,
            two_adicity: 24
        })
    );

    // The leakage budget at its boundary: 2·(k + n_D) = |H| passes,
    // one query more is refused.
    let max_q = h / 2 - k;
    let at_budget = params(ext, 2, max_q);
    let d = prover_a2::dims_for(&shape, &at_budget).expect("2(k + n_D) = |H| is within");
    assert_eq!(d.trace_mask, h);
    assert_eq!(d.quotient_mask, k + max_q);
    assert_eq!(d.revealed, max_q);
    let over = params(ext, 2, max_q + 1);
    assert!(matches!(
        prover_a2::dims_for(&shape, &over),
        Err(Refusal::LeakageBudget { .. })
    ));

    // The salt rule: ⌊SALT_ELEMS·log2 p⌋ ≥ 128 + log2 L. Four KoalaBear
    // elements (123 bits) and two Goldilocks elements (127 bits) never pass;
    // the suites' 5 and 3 do at these sizes.
    let few = A2Params {
        salt_elems: 4,
        ..params(ext, 2, 20)
    };
    assert!(matches!(
        prover_a2::dims_for(&shape, &few),
        Err(Refusal::SaltRule { .. })
    ));
    let gl = A2Shape::from_circuit(&pol_circuit::<GlRpo>());
    let two = A2Params {
        salt_elems: 2,
        ..params(Extension::GL3, 2, 20)
    };
    assert!(matches!(
        prover_a2::dims_for(&gl, &two),
        Err(Refusal::SaltRule { .. })
    ));
    assert!(prover_a2::dims_for(&gl, &params(Extension::GL3, 2, 20)).is_ok());
    // More elements than the suites' satisfy the rule and are refused too.
    for (shape, ext, expected) in [(&gl, Extension::GL3, 3), (&shape, ext, 5)] {
        let more = A2Params {
            salt_elems: expected + 1,
            ..params(ext, 2, 20)
        };
        assert_eq!(
            prover_a2::dims_for(shape, &more),
            Err(Refusal::SaltElems {
                salt_elems: expected + 1,
                expected
            })
        );
    }

    // The salt rule's leaf count: the main, LogUp and quotient trees, |K|
    // leaves each, and every FRI layer at its folded height.
    let p = params(ext, 2, 20);
    let d = prover_a2::dims_for(&shape, &p).expect("accepted");
    let trees = 2 + u64::from(shape.logup.is_some());
    let mut leaves = trees << d.log_lde;
    let mut height = d.log_lde;
    for r in &d.fold_schedule {
        height -= r;
        leaves += 1u64 << height;
    }
    assert_eq!(d.private_leaves, leaves);

    // The order of §13.6: a value not below p before the extension, the
    // extension before the blowup, the blowup before no query, no query
    // before the grinding, the grinding before the fold arity.
    let mut bad = params(Extension::KB4, 0, 1);
    bad.grinding.query = 25;
    bad.log_arity = 0;
    bad.cap_height = BaseField::KoalaBear.order() as usize;
    assert!(matches!(
        prover_a2::dims_for(&shape, &bad),
        Err(Refusal::ConfigValue { index: 10, .. })
    ));
    bad.cap_height = 0;
    assert!(matches!(
        prover_a2::dims_for(&shape, &bad),
        Err(Refusal::Extension { .. })
    ));
    bad.ext = Extension::KB5;
    assert_eq!(prover_a2::dims_for(&shape, &bad), Err(Refusal::Blowup));
    bad.log_blowup = 2;
    bad.num_queries = 0;
    assert_eq!(prover_a2::dims_for(&shape, &bad), Err(Refusal::NoQueries));
    bad.num_queries = 1;
    assert!(matches!(
        prover_a2::dims_for(&shape, &bad),
        Err(Refusal::Grinding {
            site: "query",
            bits: 25,
            cap: 24
        })
    ));
    bad.grinding.query = 24;
    assert!(matches!(
        prover_a2::dims_for(&shape, &bad),
        Err(Refusal::Arity { .. })
    ));
    bad.log_arity = 3;
    bad.log_final_len = log_t;
    assert!(matches!(
        prover_a2::dims_for(&shape, &bad),
        Err(Refusal::FinalLength { .. })
    ));
    bad.log_final_len = 2;
    assert!(prover_a2::dims_for(&shape, &bad).is_ok());
    // GL³ over a KoalaBear suite is another field's extension.
    assert!(matches!(
        prover_a2::dims_for(&shape, &params(Extension::GL3, 2, 1)),
        Err(Refusal::Extension { .. })
    ));
    // KB⁶ is prover B's alone, although it is the suite's own field: A2
    // takes GL³, GL⁵, KB⁵ and KB⁸, and says so.
    let kb6 = prover_a2::dims_for(&shape, &params(Extension::KB6, 2, 1));
    assert!(matches!(kb6, Err(Refusal::Extension { .. })), "{kb6:?}");
    assert_eq!(
        kb6.unwrap_err().to_string(),
        "A2 takes GL³, GL⁵, KB⁵ and KB⁸ over the suite's field (KoalaBear), not KoalaBear of \
         degree 6"
    );

    // `evaluate` refuses exactly what `dims_for` refuses.
    assert!(prover_a2::evaluate(&shape, &over).is_err());
    assert!(prover_a2::evaluate(&shape, &few).is_err());
    assert!(prover_a2::evaluate(&shape, &p).is_ok());
}

/// The salt rule at its limit on KoalaBear: 154 salt bits hold for
/// `L = 2^26` leaves and not for one more. No accepted configuration gets
/// there: the largest `|K| = 2^24`, folded in halves down to a constant, has
/// `2^26 − 2` leaves.
#[test]
fn a2_salt_rule_at_its_limit() {
    let field = BaseField::KoalaBear;
    let holds = |leaves: u64| salt_check(field, salt(field), (leaves as f64).log2()).ok;
    assert!(holds(1 << 26));
    assert!(!holds((1 << 26) + 1));
    let largest = A2Shape {
        log_h: 22,
        degree: 3,
        ..A2Shape::from_circuit(&pol_circuit::<KbRpo>())
    };
    let halves = A2Params {
        log_arity: 1,
        log_final_len: 0,
        ..params(Extension::KB5, 1, 1)
    };
    let d = prover_a2::dims_for(&largest, &halves).expect("within every rule");
    assert_eq!(d.log_lde, 24);
    assert_eq!(d.private_leaves, (1 << 26) - 2);
}

/// Goldilocks' two-adicity is 32: `|K| = 2^32` is accepted and `2^33`
/// refused, as is a quotient domain of `2^33` points under `|K| = 2^32`.
#[test]
fn a2_refuses_goldilocks_domains() {
    let shape = A2Shape::from_circuit(&pol_circuit::<GlRpo>());
    let log_t = shape.log_h + 1;
    let refusal = |what| {
        Err(Refusal::Domain {
            what,
            log_size: 33,
            two_adicity: 32,
        })
    };
    let at = |log_lde: usize| params(Extension::GL3, log_lde - log_t, 1);
    let d = prover_a2::dims_for(&shape, &at(32)).expect("|K| = 2^32 is within every rule");
    assert_eq!(d.log_lde, 32);
    assert_eq!(
        prover_a2::dims_for(&shape, &at(33)),
        refusal("the LDE coset K")
    );
    let tall = A2Shape {
        log_h: 30,
        ..shape.clone()
    };
    assert_eq!(
        prover_a2::dims_for(&tall, &params(Extension::GL3, 1, 1)),
        refusal("the quotient domain")
    );
}

/// The LogUp multiplicities: the largest `Σ_i w_i` with `|H|·Σ_i w_i < p`
/// is accepted, one more is refused, and so is a product beyond 64 bits.
#[test]
fn a2_refuses_logup_multiplicities() {
    for (shape, ext) in [
        (
            A2Shape::from_circuit(&pol_circuit::<GlRpo>()),
            Extension::GL3,
        ),
        (
            A2Shape::from_circuit(&pol_circuit::<KbRpo>()),
            Extension::KB5,
        ),
    ] {
        let rows = 1usize << shape.log_h;
        let dims = |count_weight: u64| {
            let logup = shape.logup.map(|l| A2LogUp { count_weight, ..l });
            let shape = A2Shape {
                logup,
                ..shape.clone()
            };
            prover_a2::dims_for(&shape, &params(ext, 2, 20))
        };
        let largest = (ext.field.order() - 1) / rows as u64;
        assert!(dims(largest).is_ok(), "{ext:?}");
        for count_weight in [largest + 1, u64::MAX] {
            assert_eq!(
                dims(count_weight),
                Err(Refusal::LogUpMultiplicities { rows, count_weight }),
                "{ext:?}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// The DEEP batch.

fn check_batch<S: AirSuite>(exts: &[Extension]) {
    for (name, shape) in shapes::<S>() {
        let c = match name {
            "transfer" => transfer_circuit::<S>(),
            "pol" => pol_circuit::<S>(),
            _ => poq_circuit::<S>(),
        };
        let cs = c.constraint_shape(true);
        let sh = c.shape();
        assert_eq!(shape.main_width, sh.main, "{name}");
        assert_eq!(shape.prep_width, sh.prep, "{name}");
        assert_eq!(shape.prep_next, cs.preprocessed_next, "{name}");
        assert_eq!(shape.degree, cs.max_degree, "{name}");
        assert_eq!(shape.n_constraints, cs.constraints, "{name}");
        assert_eq!(shape.logup.map_or(0, |l| l.lookups), cs.lookups, "{name}");
        for &ext in exts {
            let k = ext.degree;
            let p = params(ext, 3, 20);
            let d = prover_a2::dims_for(&shape, &p).expect("accepted");
            // One term per committed base column and point: the preprocessed
            // tree at ζ (and ζ·g if read), main and LogUp at ζ and ζ·g, the
            // quotient tree [q̂_0 … q̂_{d−1} ‖ R] at ζ.
            let n_p = if cs.preprocessed_next { 2 } else { 1 };
            let logup = if cs.lookups > 0 {
                2 * k * (cs.lookups + 1)
            } else {
                0
            };
            let expected = sh.prep * n_p + 2 * sh.main + logup + (d.chunks + 1) * k;
            assert_eq!(d.n_batched, expected, "{name} {ext:?}");
            assert_eq!(d.quotient_width, (d.chunks + 1) * k);

            // The size model opens exactly these terms, one EF value each;
            // the randomizer's k columns once, at ζ.
            let s = model_bytes(&d, &p);
            let ee = ext.element_bytes() as f64;
            let ood = s.ood_main + s.ood_prep + s.ood_perm + s.ood_quotient + s.ood_random;
            assert_eq!(ood, d.n_batched as f64 * ee, "{name} {ext:?}");
            assert_eq!(s.ood_random, k as f64 * ee);
            assert_eq!(s.ood_quotient, (d.chunks * k) as f64 * ee);
        }
    }
}

#[test]
fn a2_batch_count_is_plonky3s() {
    check_batch::<GlP2>(&[Extension::GL3, Extension::GL5]);
    check_batch::<GlRpo>(&[Extension::GL3, Extension::GL5]);
    check_batch::<GlRpoP2>(&[Extension::GL3]);
    check_batch::<KbP2>(&[Extension::KB5, Extension::KB8]);
    check_batch::<KbRpo>(&[Extension::KB5, Extension::KB8]);
    check_batch::<KbRpoP2>(&[Extension::KB5]);
}

// ---------------------------------------------------------------------------
// Zero knowledge: the α retry in the abort term.

/// `−log2(Σ 2^−b)`.
fn sum_bits(bits: &[f64]) -> f64 {
    -bits.iter().map(|b| (-b).exp2()).sum::<f64>().log2()
}

#[test]
fn a2_alpha_retry_term_counted() {
    let cases = [
        (
            Extension::GL3,
            A2Shape::from_circuit(&pol_circuit::<GlRpo>()),
        ),
        (
            Extension::GL5,
            A2Shape::from_circuit(&pol_circuit::<GlRpo>()),
        ),
        (
            Extension::KB5,
            A2Shape::from_circuit(&pol_circuit::<KbRpo>()),
        ),
        (
            Extension::KB8,
            A2Shape::from_circuit(&pol_circuit::<KbRpo>()),
        ),
    ];
    for (ext, shape) in cases {
        let p = params(ext, 3, 30);
        let d = prover_a2::dims_for(&shape, &p).expect("accepted");
        let reports = prover_a2::evaluate(&shape, &p).expect("assessed");
        let zk = &reports[0].zk;
        assert!(
            reports.iter().all(|r| r.zk == *zk),
            "the same in every regime"
        );

        // α in a proper subfield: Σ over the primes q | k of p^{k/q}/p^k;
        // GL³, GL⁵, KB⁵ have F alone, KB⁸ the degree-4 subfield.
        let lp = ext.field.log2_order();
        let alpha = match ext.degree {
            8 => 4.0 * lp,
            k => (k - 1) as f64 * lp,
        };
        assert!((zk.alpha_subfield - alpha).abs() < 1e-9, "{ext:?}");
        assert!(zk.alpha_subfield.is_finite());
        assert!(zk.retry_mitigated);

        // ζ ∈ {0} ∪ H′ ∪ K, on the floored log2 |EF|.
        let t = (d.log_degree as f64).exp2();
        let lde = (d.log_lde as f64).exp2();
        let zeta = ext.modulus_bits() as f64 - (1.0 + t + lde).log2();
        assert!((zk.zeta_domain - zeta).abs() < 1e-9);

        // A zero fingerprint: |H|·I/|EF|.
        let l = shape.logup.expect("PoL has a bus");
        let logup = ext.exact_bits() - shape.log_h as f64 - (l.interactions as f64).log2();
        assert!((zk.logup_zero_denominator - logup).abs() < 1e-9);

        // The abort: Pr[bad]^8, Pr[bad] the sum of the three events.
        let bad = sum_bits(&[alpha, zeta, logup]);
        assert_eq!(MAX_ATTEMPTS, 8);
        assert!((zk.abort - MAX_ATTEMPTS as f64 * bad).abs() < 1e-6);
        // ε_HVZK is 0 within the budget; the total is the salt term, the
        // zero fingerprint and the abort.
        assert_eq!(zk.hvzk, f64::INFINITY);
        let total = sum_bits(&[zk.salts, zk.abort, logup]);
        assert!((zk.total - total).abs() < 1e-9);
        assert!(zk.budget_ok && zk.salts_ok);
        assert_eq!(zk.chacha12_keys, 0, "no ChaCha12 key inside a PCS");
    }
}

// ---------------------------------------------------------------------------
// The size model against B's.

/// The expected distinct leaves of `q` uniform indices into `2^log_leaves`.
fn distinct(log_leaves: usize, q: usize) -> f64 {
    let l = (log_leaves as f64).exp2();
    l * (1.0 - (1.0 - 1.0 / l).powf(q as f64))
}

#[test]
fn a2_model_parts_equal_b_on_shared_parts() {
    // One shape for both provers: PoL's on kb-rpo, LogUp with B's column
    // count, so that the input trees have equal total widths (B's round 1
    // holds the randomizer, A2's quotient tree does).
    let a2 = A2Shape::from_circuit(&pol_circuit::<KbRpo>());
    let logup = a2.logup.expect("PoL has a bus");
    let b = Instance {
        log_h: a2.log_h,
        degree: a2.degree,
        n_constraints: a2.n_constraints,
        prep_width: a2.prep_width,
        main_width: a2.main_width,
        aux_ext_cols: logup.lookups + 1,
        next_openings: 0,
        logup: Some(prover_b::LogUp {
            interactions: logup.interactions,
            max_message_width: logup.max_message_width,
            row0_interactions: logup.row0_interactions,
            count_weight: logup.count_weight,
        }),
    };
    let ext = Extension::KB5;
    let e = ext.field.element_bytes() as f64;
    for (lb, q, cap, log_final) in [(4, 123, 0, 7), (7, 17, 0, 6), (3, 40, 2, 3), (2, 61, 4, 0)] {
        let p = A2Params {
            cap_height: cap,
            log_final_len: log_final,
            ..params(ext, lb, q)
        };
        let d = prover_a2::dims_for(&a2, &p).expect("accepted");
        let bp = BParams {
            log_blowup: lb,
            num_queries: q,
            pow: PowSites::default(),
            batching: Batching::Powers,
            cap_height: cap,
            salt_elems: p.salt_elems,
        };
        let fri = FriParams {
            log_arity: p.log_arity,
            log_final_len: log_final,
            input_coset_leaves: false,
        };
        let bd = b.dims(&bp, &fri, ext).expect("B accepts");
        assert_eq!(bd.chunks, d.chunks, "equal chunk counts at this shape");
        assert_eq!(bd.log_leaves, d.log_lde);
        let s = model_bytes(&d, &p);
        let sb = prover_b_size::size(&b, &bp, &fri, ext, &a2.hash).expect("B's size");

        let same = |a: f64, b: f64, what: &str| {
            assert!(rel(a, b) < 1e-12, "{what}: A2 {a} B {b} (lb {lb}, q {q})");
        };
        // Caps of the three private input trees, FRI's layer caps, the
        // final polynomial, a witness at every site.
        same(s.commitments, sb.caps, "input caps");
        same(s.fri_commits, sb.fri_caps, "layer caps");
        same(s.final_poly, sb.final_poly, "final polynomial");
        same(s.pow, sb.pow, "proof of work");
        // The pruned multi-openings' sibling digests: the same four input
        // trees and FRI layers, the same formula.
        same(s.input_merkle, sb.input_merkle, "input siblings");
        same(s.fri_merkle, sb.fri_merkle, "layer siblings");
        same(
            s.input_digests + s.fri_digests,
            sb.merkle_digests,
            "digest counts",
        );
        // Opened rows and salts: B's per distinct leaf, A2's per query.
        let per_query = q as f64 / distinct(d.log_lde, q);
        let rows = s.q_main + s.q_prep + s.q_perm + s.q_quotient + s.q_random;
        same(rows, sb.input_values * per_query, "opened rows");
        // A2 also sends the preprocessed tree's public salts (§13.4).
        let public = (q * p.salt_elems) as f64 * e;
        same(
            s.input_salts,
            sb.input_salts * per_query + public,
            "input salts",
        );
    }
}

// ---------------------------------------------------------------------------
// Sample cells.

/// A cell: its shape, extension, blowup, final length, queries, the
/// estimate it is checked against.
struct Cell {
    name: &'static str,
    shape: A2Shape,
    ext: Extension,
    log_blowup: usize,
    log_final_len: usize,
    queries: usize,
    estimate: f64,
}

#[test]
fn a2_model_sample_cells() {
    // Estimates from prover A's measured proofs (4 per row) with A's
    // mechanisms replaced part by part by A2's: one tree fewer, no random
    // codewords, the quotient in one masked matrix, one salt per tree,
    // A2's encoding; the randomizer's k columns opened at ζ only. The
    // model gives 70 586 / 131 030 / 310 346 B (−1.4 / +0.1 / +0.5 %), d = 2
    // in each cell; the differences are almost all the sibling digests of
    // the measured proofs against the expected count (input trees −665 /
    // +1 279 B, FRI layers −264 / +363 B in the first / third cell) and
    // the measured FRI sibling values' length prefixes (−36 / −248 B).
    let cells = [
        Cell {
            name: "ZKTransfer kb-rpo KB⁵ conjectured",
            shape: A2Shape::from_circuit(&transfer_circuit::<KbRpo>()),
            ext: Extension::KB5,
            log_blowup: 7,
            log_final_len: 6,
            queries: 17,
            estimate: 71_571.0,
        },
        Cell {
            name: "PoL gl-rpo GL³ proven-JB",
            shape: A2Shape::from_circuit(&pol_circuit::<GlRpo>()),
            ext: Extension::GL3,
            log_blowup: 7,
            log_final_len: 7,
            queries: 34,
            estimate: 130_917.0,
        },
        Cell {
            name: "PoL kb-rpo KB⁵ proven-UDR",
            shape: A2Shape::from_circuit(&pol_circuit::<KbRpo>()),
            ext: Extension::KB5,
            log_blowup: 4,
            log_final_len: 7,
            queries: 123,
            estimate: 308_853.0,
        },
    ];
    for c in cells {
        let p = A2Params {
            log_final_len: c.log_final_len,
            ..params(c.ext, c.log_blowup, c.queries)
        };
        let d = prover_a2::dims_for(&c.shape, &p).expect("accepted");
        let total = model_bytes(&d, &p).total();
        assert!(
            rel(total, c.estimate) < 0.03,
            "{}: model {total:.0} B, estimate {:.0} B",
            c.name,
            c.estimate
        );
    }
}

// ---------------------------------------------------------------------------
// The parameter search.

#[test]
fn a2_tune_confirms() {
    let shape = A2Shape::from_circuit(&pol_circuit::<KbRpo>());
    for regime in Regime::ALL {
        let target = TuneTarget {
            regime,
            log_blowup: 4,
            log_folding_factor: 3,
            log_final_poly_len: 5,
            cap_height: 0,
            query_pow: 16,
            max_grinding: 24,
        };
        let A2Tuned::Feasible { params, report } =
            prover_a2::tune(&shape, &target, Extension::KB5, 5).expect("tuned")
        else {
            panic!("{regime:?}: infeasible");
        };
        assert!(report.passes_128 && report.zk.passes_128, "{regime:?}");
        assert_eq!(report.regime, regime);
        assert!(params.grinding.max() <= 24);
        // One query fewer, the same grinding, fails the target regime.
        let fewer = A2Params {
            num_queries: params.num_queries - 1,
            ..params
        };
        let r = prover_a2::evaluate(&shape, &fewer)
            .expect("assessed")
            .into_iter()
            .find(|r| r.regime == regime)
            .expect("a report");
        assert!(
            !r.passes_128,
            "{regime:?}: {} queries suffice",
            fewer.num_queries
        );
    }
}

#[test]
fn a2_logup_shape_reads_the_circuit() {
    let c = transfer_circuit::<KbRpo>();
    let shape = A2Shape::from_circuit(&c);
    let cs = c.constraint_shape(true);
    assert_eq!(
        shape.logup,
        Some(A2LogUp {
            lookups: cs.lookups,
            interactions: cs.interactions,
            max_message_width: cs.max_message_width,
            row0_interactions: c.row0_tuples(),
            count_weight: c.logup_count_weight(),
        })
    );
    assert_eq!(1usize << shape.log_h, c.shape().rows);
}
