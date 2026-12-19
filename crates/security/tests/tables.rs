//! The calculator against the security review's parameter targets (§4.2–§4.6),
//! Plonky3's own composite reports, and the zero-knowledge target D4.
//!
//! The reference instance of security review §4.1: trace 2^16, 512 batched codewords,
//! 1024 constraints, degree 3 (8 quotient chunks with ZK), two opening points,
//! one committed height, FRI arity 2.

use p3_field::PrimeField64;
use p3_security::fri::FriRegime;
use p3_security::grinding::GrindingSites;
use p3_security::report::COLLISION_LABEL;
use p3_security::shape::{InstanceShape, StarkAirParams};
use p3_security::stark::{conjectured_security_report, proven_security_report};
use pq_circuit::statements::pol::pol_circuit;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::retry::MAX_ATTEMPTS;
use pq_prover::{ZkParams, salt_elems};
use pq_security::{
    ALI_LABEL, BaseField, Columns, Error, Extension, FriShape, Grinding, HashConfig, Instance,
    QUANTUM_LABEL, Regime, Report, TuneTarget, Tuned, ZkShape, assess, composition, pow, quantum,
    tune, zk,
};

const EXTENSIONS: [Extension; 4] = [
    Extension::GL3,
    Extension::GL5,
    Extension::KB5,
    Extension::KB8,
];

/// Two bit counts equal up to floating-point rounding.
fn close(a: f64, b: f64) -> bool {
    (a - b).abs() < 1e-9
}

/// Security review §4.1's reference instance at trace `2^log_trace`.
fn reference(log_trace: usize) -> Instance {
    Instance {
        log_trace,
        n_constraints: 1024,
        degree: 3,
        quotient_chunks: 8,
        opening_points: 2,
        heights: vec![log_trace],
        lookups: None,
        columns: Columns::Batched(512),
    }
}

/// The design hash configuration of a field.
fn design_hash(ext: Extension) -> HashConfig {
    match ext.field {
        BaseField::Goldilocks => HashConfig::of_suite::<GlP2>(),
        BaseField::KoalaBear => HashConfig::of_suite::<KbP2>(),
    }
}

fn zk_shape(ext: Extension) -> ZkShape {
    ZkShape {
        salt_elems: match ext.field {
            BaseField::Goldilocks => 3,
            BaseField::KoalaBear => 5,
        },
        num_random_codewords: ext.degree,
        retry_mitigated: true,
    }
}

fn fri(log_blowup: usize, num_queries: usize, grinding: Grinding) -> FriShape {
    FriShape {
        log_blowup,
        num_queries,
        log_folding_factor: 1,
        log_final_poly_len: 0,
        cap_height: 0,
        grinding,
    }
}

fn query_only(query: usize) -> Grinding {
    Grinding {
        query,
        ..Grinding::NONE
    }
}

fn report(reports: &[Report], regime: Regime) -> &Report {
    reports
        .iter()
        .find(|r| r.regime == regime)
        .expect("one report per regime")
}

fn target(regime: Regime, log_blowup: usize, query_pow: usize, max_grinding: usize) -> TuneTarget {
    TuneTarget {
        regime,
        log_blowup,
        log_folding_factor: 1,
        log_final_poly_len: 0,
        cap_height: 0,
        query_pow,
        max_grinding,
    }
}

fn tuned(instance: &Instance, t: TuneTarget, ext: Extension) -> (FriShape, Report) {
    match tune(instance, &t, ext, &design_hash(ext), &zk_shape(ext)).expect("tune") {
        Tuned::Feasible { fri, report } => (fri, *report),
        Tuned::Infeasible { reason } => panic!("{ext:?} {t:?} infeasible: {reason}"),
    }
}

// ---------------------------------------------------------------------------
// Security review §4.3: queries per blowup.

/// ρ = 1/8, query PoW 16 at trace 2^16: conjectured 38, proven-UDR 135,
/// proven-JB 75 (KB⁸) and 80 (KB⁵, with batch 16 and commit 7).
///
/// The review prints 76 for KB⁸: its driver kept the smallest `m` reaching
/// the g = 0 minimum (m = 62) and reused it at g = 16. The true minimum over
/// every admissible `m` is one query lower (Plonky3's composite: 128.45 bits
/// at 75 queries, m = 1000); 76 passes as well.
///
/// Calculator v2 moves four counts:
/// - Goldilocks composes the hash term additively and so tunes to
///   about 129 algebraic bits: conjectured GL³ 38 → 39 (GL⁵ keeps 38),
///   proven-UDR 135 → 137 on GL³ and GL⁵;
/// - proven-JB GL⁵ 75 → 76, the same composed target;
/// - proven-JB GL³ is charged the BCIKS20 Johnson curve bound: 78
///   queries at m = 14, with 15 bits of batch and 6 of commit grinding;
/// - proven-JB KB⁵ keeps 80 queries but takes 2 bits of out-of-domain
///   grinding, DEEP charged `L²`.
#[test]
fn queries_at_rho_one_eighth() {
    let inst = reference(16);
    for (ext, conjectured, udr) in [
        (Extension::GL3, 39, 137),
        (Extension::GL5, 38, 137),
        (Extension::KB5, 38, 135),
        (Extension::KB8, 38, 135),
    ] {
        let (f, r) = tuned(&inst, target(Regime::Conjectured, 3, 16, 16), ext);
        assert_eq!(f.num_queries, conjectured, "{ext:?} conjectured");
        assert!(r.passes_128);
        let (f, r) = tuned(&inst, target(Regime::ProvenUdr, 3, 16, 16), ext);
        assert_eq!(f.num_queries, udr, "{ext:?} UDR");
        assert!(r.passes_128);
    }
    for (ext, queries) in [(Extension::GL5, 76), (Extension::KB8, 75)] {
        let (f, r) = tuned(&inst, target(Regime::ProvenJb, 3, 16, 16), ext);
        assert_eq!(f.num_queries, queries, "{ext:?} JB");
        assert_eq!(f.grinding, query_only(16), "{ext:?}: no other grinding");
        assert!(r.passes_128 && r.m.is_some());
        // One query fewer fails.
        let rs = assess(
            &inst,
            &fri(3, queries - 1, query_only(16)),
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("assess");
        assert!(!report(&rs, Regime::ProvenJb).passes_128, "{ext:?}");
    }
    // The review's 76 passes on KB⁸ too, and 74 does not.
    for (q, passes) in [(76, true), (74, false)] {
        let ext = Extension::KB8;
        let rs = assess(
            &inst,
            &fri(3, q, query_only(16)),
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("assess");
        assert_eq!(
            report(&rs, Regime::ProvenJb).passes_128,
            passes,
            "KB⁸ JB at {q}"
        );
    }
    let (f, r) = tuned(&inst, target(Regime::ProvenJb, 3, 16, 16), Extension::GL3);
    assert_eq!((f.num_queries, r.m), (78, Some(14)));
    assert_eq!(r.jb_bound, Some(pq_security::JbBound::Bciks20Curves));
    assert_eq!(
        f.grinding,
        Grinding {
            batch: 15,
            commit_per_round: 6,
            query: 16,
            ..Grinding::NONE
        }
    );
    assert!(r.passes_128);
    let (f, r) = tuned(&inst, target(Regime::ProvenJb, 3, 16, 16), Extension::KB5);
    assert_eq!(f.num_queries, 80);
    assert_eq!(
        f.grinding,
        Grinding {
            ood: 2,
            batch: 16,
            commit_per_round: 7,
            query: 16,
            ..Grinding::NONE
        }
    );
    assert!(r.passes_128);
}

/// The rest of the §4.3 table, to ±1 query, where calculator v2 leaves it.
///
/// It moves two Goldilocks blocks,
/// pinned exactly here:
/// - proven-UDR on GL³ and GL⁵, 1 to 3 queries more: the hash term composes
///   additively, so the queries reach about 129 algebraic bits;
/// - proven-JB on GL³, the BCIKS20 Johnson curve bound, with batch
///   and commit grinding within the 16-bit cap.
#[test]
fn queries_table_within_one() {
    let inst = reference(16);
    // (regime, query PoW, [ρ = 1/2, 1/4, 1/8, 1/16, 1/32]).
    let conjectured: [(usize, [usize; 5]); 4] = [
        (0, [131, 66, 44, 33, 26]),
        (16, [115, 57, 38, 29, 23]),
        (20, [111, 55, 37, 28, 22]),
        (24, [107, 53, 36, 27, 22]),
    ];
    let udr: [(usize, [usize; 5]); 3] = [
        (0, [309, 189, 155, 141, 134]),
        (16, [270, 166, 135, 123, 118]),
        (20, [261, 160, 131, 119, 114]),
    ];
    let udr_goldilocks: [(usize, [usize; 5]); 3] = [
        (0, [311, 191, 156, 142, 135]),
        (16, [273, 167, 137, 124, 119]),
        (20, [263, 161, 132, 120, 115]),
    ];
    let jb: [(usize, [usize; 5]); 3] = [
        (0, [258, 129, 86, 65, 52]),
        (16, [226, 113, 76, 57, 46]),
        (20, [218, 109, 73, 55, 44]),
    ];
    let jb_kb5: [(usize, [usize; 5]); 3] = [
        (0, [274, 135, 91, 69, 57]),
        (16, [240, 118, 80, 61, 50]),
        (20, [231, 114, 77, 58, 48]),
    ];
    let jb_gl3: [(usize, [usize; 5]); 3] = [
        (0, [271, 134, 89, 67, 54]),
        (16, [237, 117, 78, 59, 48]),
        (20, [229, 113, 76, 57, 46]),
    ];
    let check = |regime, g, row: [usize; 5], ext, slack: usize| {
        for (i, expected) in row.into_iter().enumerate() {
            let (f, _) = tuned(&inst, target(regime, i + 1, g, 16), ext);
            assert!(
                f.num_queries.abs_diff(expected) <= slack,
                "{ext:?} {regime:?} g={g} ρ=1/{}: {} vs {expected}",
                1 << (i + 1),
                f.num_queries
            );
        }
    };
    for ext in EXTENSIONS {
        for (g, row) in conjectured {
            check(Regime::Conjectured, g, row, ext, 1);
        }
    }
    for ext in [Extension::KB5, Extension::KB8] {
        for (g, row) in udr {
            check(Regime::ProvenUdr, g, row, ext, 1);
        }
    }
    for ext in [Extension::GL3, Extension::GL5] {
        for (g, row) in udr_goldilocks {
            check(Regime::ProvenUdr, g, row, ext, 0);
        }
    }
    for ext in [Extension::GL5, Extension::KB8] {
        for (g, row) in jb {
            check(Regime::ProvenJb, g, row, ext, 1);
        }
    }
    for (g, row) in jb_kb5 {
        check(Regime::ProvenJb, g, row, Extension::KB5, 1);
    }
    for (g, row) in jb_gl3 {
        check(Regime::ProvenJb, g, row, Extension::GL3, 0);
    }
}

// ---------------------------------------------------------------------------
// Security review §4.5: the hash term, derived from the configuration.

#[test]
fn hash_terms() {
    // Birthday bound (log2 N + 1) / 2 on the digest and the capacities.
    let gl = HashConfig::of_suite::<GlP2>().hash_term().expect("GL");
    assert!(
        (gl.generic_bits - 128.5).abs() < 1e-6,
        "{}",
        gl.generic_bits
    );
    assert!(close(gl.bits, 128.0), "{}", gl.bits);
    // The suites of a field share the proof hash; only the permutations'
    // design notes differ (kb-rpo's is a design-level claim).
    let same_hash = |a: HashConfig, b: HashConfig| {
        HashConfig {
            design_note: b.design_note,
            ..a
        } == b
    };
    assert!(same_hash(
        HashConfig::of_suite::<GlRpo>(),
        HashConfig::of_suite::<GlP2>()
    ));
    let kb = HashConfig::of_suite::<KbP2>().hash_term().expect("KB");
    assert!(
        (kb.generic_bits - 139.949).abs() < 1e-3,
        "{}",
        kb.generic_bits
    );
    // The permutations' design level (128) caps the reported figure.
    assert!(close(kb.bits, 128.0), "{}", kb.bits);
    assert!(same_hash(
        HashConfig::of_suite::<KbRpo>(),
        HashConfig::of_suite::<KbP2>()
    ));
    // Plonky3's KoalaBear example: digest 8, capacity 8, W = 2D.
    let p3 = HashConfig::plonky3_koalabear_example();
    let t = p3.hash_term().expect("p3 example");
    assert!((t.bits - 124.455).abs() < 1e-3, "{}", t.bits);
    assert!(t.bits < 128.0);
    let inst = reference(16);
    let reports = assess(
        &inst,
        &fri(3, 135, query_only(16)),
        Extension::KB8,
        &p3,
        &zk_shape(Extension::KB8),
    )
    .expect("assess");
    // The hash term binds, and composes below its own 124.455: the algebraic
    // terms add to it.
    for r in &reports {
        assert!(!r.passes_128, "{:?}", r.regime);
        assert_eq!(r.binding_term, COLLISION_LABEL);
        assert!(
            r.composed_bits < t.bits,
            "{} against {}",
            r.composed_bits,
            t.bits
        );
        assert!(close(
            r.composed_bits,
            composition::composed_bits(r.algebraic_bits, &t)
        ));
    }
}

// ---------------------------------------------------------------------------
// Security review §4.2: GL² and KB⁴ fail every regime on the ungrindable ALI term.

/// The ALI term has no grinding site and is below 128 at every `m`, so no
/// grinding rescues GL² or KB⁴. Calculator v2 caps KoalaBear grinding at 24
/// bits (formerly 30: an honest one-element witness must exist), and
/// proven-JB on GL² is charged the BCIKS20 curve bound: its binding
/// term is the opening batch (88.44 at m = 3), below the ALI term (113.69).
#[test]
fn small_extensions_fail_every_regime() {
    assert_eq!(Extension::GL2.modulus_bits(), 127);
    assert_eq!(Extension::KB4.modulus_bits(), 123);
    assert_eq!(Extension::GL3.modulus_bits(), 191);
    assert_eq!(Extension::KB5.modulus_bits(), 154);
    let inst = reference(16);
    // 24 bits on every grindable site (KoalaBear's cap).
    let g24 = Grinding {
        lookup: 24,
        ood: 24,
        batch: 24,
        commit_per_round: 24,
        query: 16,
    };
    for (ext, conjectured, jb_ali, jb_bits) in [
        (Extension::GL2, 117.0, 113.69, 88.44),
        (Extension::KB4, 113.0, 109.69, 109.15),
    ] {
        let reports = assess(
            &inst,
            &fri(3, 76, g24),
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("assess");
        for r in &reports {
            assert!(
                !r.passes_128 && r.composed_bits < 128.0,
                "{ext:?} {:?}",
                r.regime
            );
            assert!(term(r, ALI_LABEL) < 128.0, "{ext:?} {:?}", r.regime);
        }
        let c = report(&reports, Regime::Conjectured);
        assert_eq!(c.binding_term, ALI_LABEL);
        assert!(
            (c.algebraic_bits - conjectured).abs() < 1e-9,
            "{}",
            c.algebraic_bits
        );
        assert!(c.composed_bits <= c.algebraic_bits);
        let jb = report(&reports, Regime::ProvenJb);
        assert_eq!(jb.m, Some(3));
        assert!(
            (term(jb, ALI_LABEL) - jb_ali).abs() < 0.01,
            "{}",
            term(jb, ALI_LABEL)
        );
        assert!(
            (jb.algebraic_bits - jb_bits).abs() < 0.01,
            "{}",
            jb.algebraic_bits
        );
        for regime in [Regime::Conjectured, Regime::ProvenUdr, Regime::ProvenJb] {
            let t = tune(
                &inst,
                &target(regime, 3, 16, 24),
                ext,
                &design_hash(ext),
                &zk_shape(ext),
            )
            .expect("tune");
            assert!(matches!(t, Tuned::Infeasible { .. }), "{ext:?} {regime:?}");
        }
    }
}

// ---------------------------------------------------------------------------
// Security review §4.6: the quantum metric.

#[test]
fn quantum_example() {
    // With its two limitations: random-oracle hashing, no design level.
    assert_eq!(
        QUANTUM_LABEL,
        "QROM-style estimate (CMS19 exponents, constants dropped; heuristic for \
         permutation-based hashing: CMS19 covers random-oracle hashing, not sponges over a \
         public permutation, and the permutations' design level is left out)"
    );
    // KB⁵, 112 algebraic + 16 grinding bits: 64, not the withdrawn 120.
    let kb = HashConfig::of_suite::<KbP2>().hash_term().expect("KB");
    let q = quantum::quantum_bits([112.0 + 16.0], &kb);
    assert!(close(q, 64.0), "{q}");
    // The hash terms do not bind: d/3 is 85.3 (GL) and 93.0 (KB).
    let gl = HashConfig::of_suite::<GlP2>().hash_term().expect("GL");
    assert!((gl.digest_bits / 3.0 - 85.33).abs() < 0.01);
    assert!((kb.digest_bits / 3.0 - 92.97).abs() < 0.01);
    // A 128-bit configuration is about 64 quantum bits.
    let inst = reference(16);
    let (_, r) = tuned(&inst, target(Regime::ProvenJb, 3, 16, 16), Extension::KB5);
    assert!(
        r.quantum_bits >= 64.0 && r.quantum_bits < 65.0,
        "{}",
        r.quantum_bits
    );
}

// ---------------------------------------------------------------------------
// Security review §4.4: KB⁵ proven-JB, one configuration at two trace sizes.

/// Calculator v2 charges DEEP `L²` (2024/1553 Thm 2):
/// the 2^16 configuration takes 2 bits of out-of-domain grinding
/// ([`queries_at_rho_one_eighth`]), and at 2^20 DEEP binds at 124.91 (125.48
/// before). Arity 16 is unchanged: its fold term binds.
#[test]
fn kb5_jb_is_not_rounded_up_at_2_20() {
    let g = Grinding {
        ood: 2,
        batch: 16,
        commit_per_round: 7,
        query: 16,
        ..Grinding::NONE
    };
    let ext = Extension::KB5;
    for (log_trace, expected, passes) in [(16, None, true), (20, Some(124.91), false)] {
        let reports = assess(
            &reference(log_trace),
            &fri(3, 80, g),
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("assess");
        let jb = report(&reports, Regime::ProvenJb);
        assert_eq!(jb.passes_128, passes, "2^{log_trace}: {}", jb.composed_bits);
        assert!(jb.m.is_some(), "a proven-JB report states its m");
        if let Some(e) = expected {
            assert!((jb.composed_bits - e).abs() < 0.005, "{}", jb.composed_bits);
            assert!(jb.composed_bits < 128.0);
        }
    }
    // Arity 16 at 2^16: 125.58 (security review §4.4), the fold term charged at
    // `log2(a − 1)`.
    let arity16 = FriShape {
        log_folding_factor: 4,
        ..fri(3, 80, g)
    };
    let reports = assess(
        &reference(16),
        &arity16,
        ext,
        &design_hash(ext),
        &zk_shape(ext),
    )
    .expect("assess");
    let jb = report(&reports, Regime::ProvenJb);
    assert!(
        (jb.composed_bits - 125.58).abs() < 0.005,
        "{}",
        jb.composed_bits
    );
    assert!(!jb.passes_128);
}

// ---------------------------------------------------------------------------
// Our own terms: the multi-height penalty and LogUp's list size.

fn term(r: &Report, label: &str) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label)
        .unwrap_or_else(|| panic!("no {label} term"))
        .bits
}

#[test]
fn multi_height_penalty() {
    let ext = Extension::GL3;
    for (log_arity, penalty) in [(1, 1.0), (2, (4.0f64 / 3.0).log2())] {
        let f = FriShape {
            log_folding_factor: log_arity,
            ..fri(3, 76, query_only(16))
        };
        let one = assess(&reference(16), &f, ext, &design_hash(ext), &zk_shape(ext)).expect("one");
        let two = assess(
            &Instance {
                heights: vec![16, 15],
                ..reference(16)
            },
            &f,
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("two");
        for regime in Regime::ALL {
            let a = term(report(&one, regime), pq_security::LDT_COMMIT_LABEL);
            let b = term(report(&two, regime), pq_security::LDT_COMMIT_LABEL);
            assert!(
                (a - b - penalty).abs() < 1e-9,
                "{regime:?} arity 2^{log_arity}: {a} {b}"
            );
        }
    }
}

/// LogUp at the tight count: the
/// row-0 tuples once, the per-row tuples on the `h = 2^13` rows before the
/// ZK doubling; charged `L` in proven-JB.
#[test]
fn logup_is_charged_the_list_size_in_jb() {
    let ext = Extension::KB5;
    let inst = Instance {
        lookups: Some(pq_security::LogUp {
            columns: 4,
            interactions: 81,
            max_message_width: 2,
            row0_interactions: 73,
            count_weight: 173,
        }),
        ..reference(14)
    };
    let f = fri(
        3,
        80,
        Grinding {
            lookup: 3,
            ..query_only(16)
        },
    );
    let reports = assess(&inst, &f, ext, &design_hash(ext), &zk_shape(ext)).expect("assess");
    // N·(W + 2) = ((81 − 73)·2^13 + 73)·4 denominators-times-width over a
    // 154-bit field (81·2^14·4 before v2).
    let fingerprint = 154.0 - ((8.0f64 * 8192.0 + 73.0) * 4.0).log2();
    let conj = term(
        report(&reports, Regime::Conjectured),
        pq_security::LOGUP_LABEL,
    );
    let credit = pow::credit_bits(BaseField::KoalaBear, 3);
    assert!((conj - fingerprint - credit).abs() < 1e-9, "{conj}");
    let jb = report(&reports, Regime::ProvenJb);
    let m = jb.m.expect("m") as f64;
    let list = (m + 0.5) * 8f64.sqrt();
    assert!(
        (term(jb, pq_security::LOGUP_LABEL) - (fingerprint - list.log2() + credit)).abs() < 1e-9
    );
}

// ---------------------------------------------------------------------------
// Plonky3's own composites: the same bits on the reference instance, up to
// calculator v2's changes.

/// Proven-UDR and conjectured match Plonky3's composites up to the exact
/// grinding credit (at most 0.0113 bits short of `g` on KoalaBear,
/// `10^-14` on Goldilocks). Proven-JB is never above Plonky3's: v2 charges
/// DEEP `L²` and, on Goldilocks, the BCIKS20 curve bound.
#[test]
fn matches_plonky3_composites() {
    for log_trace in [10, 16, 20] {
        let inst = reference(log_trace);
        for ext in [
            Extension::GL3,
            Extension::KB5,
            Extension::KB8,
            Extension::GL2,
        ] {
            for (lb, q, g) in [
                (
                    3,
                    80,
                    Grinding {
                        batch: 16,
                        commit_per_round: 7,
                        query: 16,
                        ..Grinding::NONE
                    },
                ),
                (
                    1,
                    240,
                    Grinding {
                        ood: 3,
                        batch: 5,
                        query: 20,
                        ..Grinding::NONE
                    },
                ),
                (4, 40, query_only(16)),
            ] {
                let f = fri(lb, q, g);
                let reports =
                    assess(&inst, &f, ext, &design_hash(ext), &zk_shape(ext)).expect("assess");
                let regime = FriRegime {
                    log_blowup: lb,
                    num_queries: q,
                    log_final_poly_len: 0,
                    max_log_arity: 1,
                    commit_pow_bits: g.commit_per_round,
                    query_pow_bits: g.query,
                };
                let air = StarkAirParams {
                    num_constraints: 1024,
                    max_constraint_degree: 3,
                    num_quotient_chunks: 8,
                    max_combo: 2,
                };
                let shape = InstanceShape {
                    log_trace_length: log_trace,
                    modulus_bits: ext.modulus_bits(),
                    collision_resistance: 10_000,
                    num_batched_functions: 512,
                };
                let sites = GrindingSites {
                    out_of_domain: g.ood,
                    batch_combination: g.batch,
                    lookup_challenge: 0,
                };
                let proven = proven_security_report(&regime, &air, &shape, &[], &sites);
                let conj = conjectured_security_report(&regime, &air, &shape, &[], &sites);
                let algebraic = |regime| report(&reports, regime).algebraic_bits;
                let shortfall = [g.ood, g.batch, g.commit_per_round, g.query]
                    .into_iter()
                    .map(|g| g as f64 - pow::credit_bits(ext.field, g))
                    .fold(0.0, f64::max);
                let within_credit = |ours: f64, theirs: f64| {
                    ours <= theirs + 1e-9 && theirs - ours <= shortfall + 1e-9
                };
                assert!(within_credit(
                    algebraic(Regime::ProvenUdr),
                    proven.udr.security_bits()
                ));
                assert!(within_credit(
                    algebraic(Regime::Conjectured),
                    conj.security_bits()
                ));
                // Proven-JB: never above Plonky3's (DEEP charged L², the
                // credit below g, BCIKS20 on Goldilocks).
                let ldr = proven.ldr.as_ref().expect("ldr");
                let ours = algebraic(Regime::ProvenJb);
                let theirs = ldr.security_bits();
                assert!(
                    ours <= theirs + 1e-9,
                    "{ext:?} 2^{log_trace}: {ours} > {theirs}"
                );
                // On KoalaBear the terms are Plonky3's (DKT26) but DEEP, charged
                // L² instead of L: at Plonky3's own m, every term is within the
                // credit shortfall of Plonky3's and DEEP loses log2 L more, so
                // our best m is at most that below. On Goldilocks the batch and
                // fold terms are BCIKS20's, not Plonky3's, so no lower bound
                // follows from Plonky3: those are pinned two-sided against the
                // independently computed figures in `tests/v2.rs`
                // (`gl3_jb_headline_bciks20`, `gl3_jb_retuned_holds_composed`).
                if ext.field == BaseField::KoalaBear {
                    let p3_security::report::Regime::ListDecoding { m } = ldr.regime else {
                        panic!("a list-decoding regime");
                    };
                    let log2_list = ((m as f64 + 0.5) / (-(lb as f64) / 2.0).exp2()).log2();
                    assert!(
                        ours >= theirs - log2_list - shortfall - 1e-9,
                        "{ext:?} 2^{log_trace} lb{lb}: {ours} < {theirs} − {log2_list} − {shortfall}"
                    );
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// D4: salts s ≥ 128 + log2 L at the measured leaf count of a ZK PoL proof.

fn pol_instance<S: pq_air::AirSuite>() -> Instance {
    Instance::from_circuit(&pol_circuit::<S>(), true)
}

#[test]
fn salts_cover_the_leaf_count() {
    let baseline = |d| FriShape::from(&ZkParams::baseline(d));
    // Goldilocks: 3 elements pass (191 bits, floored), 2 fail.
    let inst = pol_instance::<GlP2>();
    let f = baseline(3);
    assert_eq!(salt_elems::<GlP2>(), 3);
    let leaves = zk::log2_leaves(&inst, &f);
    assert!(leaves > 19.0 && leaves < 20.0, "{leaves}");
    for (salt, ok) in [(3, true), (2, false)] {
        let check = zk::salt_check(BaseField::Goldilocks, salt, leaves);
        assert_eq!(check.ok, ok, "GL {salt}: {check:?}");
    }
    // KoalaBear: 5 elements pass (154 bits), 4 fail.
    let inst = pol_instance::<KbP2>();
    let leaves = zk::log2_leaves(&inst, &baseline(5));
    assert_eq!(salt_elems::<KbP2>(), 5);
    for (salt, ok) in [(5, true), (4, false)] {
        let check = zk::salt_check(BaseField::KoalaBear, salt, leaves);
        assert_eq!(check.ok, ok, "KB {salt}: {check:?}");
    }
    // The terms of a whole assessment.
    let ext = Extension::KB5;
    let reports =
        assess(&inst, &baseline(5), ext, &design_hash(ext), &zk_shape(ext)).expect("assess");
    let z = &reports[0].zk;
    assert!(z.salts_ok && z.budget_ok && z.passes_128, "{z:?}");
    assert!((z.alpha_subfield - 4.0 * BaseField::KoalaBear.log2_order()).abs() < 1e-9);
    assert!(z.zeta_domain > 128.0, "{}", z.zeta_domain);
    // The domain event on the floored `log2 |EF|`:
    // `⌊5·log2 p⌋ − log2(1 + |H′| + |K|)`.
    let (lt, lb) = (inst.log_trace as f64, baseline(5).log_blowup as f64);
    let domains = (1.0 + lt.exp2() + (lt + lb).exp2()).log2();
    assert!(close(z.zeta_domain + domains, ext.modulus_bits() as f64));
    assert!(z.retry_mitigated && z.hvzk.is_infinite());
    // The abort after MAX_ATTEMPTS rejected attempts: Pr[bad]^8, about
    // 2^-990, in the total; at this precision the total is the salt term and
    // the LogUp zero denominator.
    let bad = -((-z.alpha_subfield).exp2() + (-z.zeta_domain).exp2()).log2();
    assert!(close(z.abort, MAX_ATTEMPTS as f64 * bad), "{}", z.abort);
    assert!(z.abort > 990.0 && z.abort < 992.0, "{}", z.abort);
    let salts_and_logup = -((-z.salts).exp2() + (-z.logup_zero_denominator).exp2()).log2();
    assert!(
        close(z.total, salts_and_logup),
        "{} against {salts_and_logup}",
        z.total
    );
    assert!(z.chacha12.contains("ChaCha12"));
    // Not mitigated by the retry, the subfield event is in the statistical
    // total and KB⁵ fails D4.
    let no_retry = ZkShape {
        retry_mitigated: false,
        ..zk_shape(ext)
    };
    let reports = assess(&inst, &baseline(5), ext, &design_hash(ext), &no_retry).expect("assess");
    assert!(!reports[0].zk.passes_128 && reports[0].zk.total < 128.0);
    assert!(reports[0].zk.abort.is_infinite());
}

// ---------------------------------------------------------------------------
// Fail closed: unknown fields and extensions, configurations without a hash term.

/// KB⁶, prover B's fifth extension: `⌊6·log2 p⌋ = 185` bits, 24 bytes an
/// element, and the degree-3 subfield the largest proper one (the only
/// permitted extension of composite degree besides KB⁸, whose largest is 4).
#[test]
fn kb6_sizes() {
    let kb6 = Extension::KB6;
    assert_eq!((kb6.field, kb6.degree), (BaseField::KoalaBear, 6));
    assert_eq!(kb6.modulus_bits(), 185);
    assert!(close(
        kb6.exact_bits(),
        6.0 * BaseField::KoalaBear.log2_order()
    ));
    assert_eq!(kb6.element_bytes(), 24);
    assert_eq!(kb6.largest_proper_subfield(), 3);
    // The odd degrees have the base field alone; KB⁸ has the degree-4 one.
    assert_eq!(Extension::KB5.largest_proper_subfield(), 1);
    assert_eq!(Extension::KB8.largest_proper_subfield(), 4);
}

#[test]
fn unknown_inputs_are_errors() {
    assert!(matches!(
        Extension::new(BaseField::Goldilocks, 4),
        Err(Error::UnknownExtension { .. })
    ));
    assert!(matches!(
        Extension::new(BaseField::KoalaBear, 7),
        Err(Error::UnknownExtension { .. })
    ));
    assert!(matches!(
        Extension::new(BaseField::Goldilocks, 6),
        Err(Error::UnknownExtension { .. })
    ));
    assert_eq!(Extension::new(BaseField::KoalaBear, 5), Ok(Extension::KB5));
    assert_eq!(Extension::new(BaseField::KoalaBear, 6), Ok(Extension::KB6));
    assert!(matches!(
        BaseField::from_order(7),
        Err(Error::UnknownField { .. })
    ));
    assert_eq!(
        BaseField::from_order(<<KbP2 as Suite>::F as PrimeField64>::ORDER_U64),
        Ok(BaseField::KoalaBear)
    );
    let inst = reference(16);
    let ext = Extension::GL3;
    for broken in [
        HashConfig {
            sponge_capacity: 0,
            ..design_hash(ext)
        },
        HashConfig {
            digest: 0,
            ..design_hash(ext)
        },
        HashConfig {
            width: 6,
            ..design_hash(ext)
        },
    ] {
        assert!(
            matches!(broken.hash_term(), Err(Error::NoHashTerm(_))),
            "{broken:?}"
        );
        assert!(matches!(
            assess(
                &inst,
                &fri(3, 38, query_only(16)),
                ext,
                &broken,
                &zk_shape(ext)
            ),
            Err(Error::NoHashTerm(_))
        ));
    }
    // A grinding site above the field's proof-of-work cap is not buildable.
    let over = Grinding {
        batch: 31,
        query: 16,
        ..Grinding::NONE
    };
    let kb = Extension::KB5;
    assert!(matches!(
        assess(
            &inst,
            &fri(3, 80, over),
            kb,
            &design_hash(kb),
            &zk_shape(kb)
        ),
        Err(Error::InvalidShape(_))
    ));
}
