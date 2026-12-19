//! Calculator v2's changes against an independent computation of the same
//! figures (soundness and zero knowledge), on the current circuits (the
//! air-opt instances) and the air-opt CSV's configurations.

use p3_field::extension::{CubicTrinomialExtensionField, QuinticTrinomialExtensionField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_air::AirSuite;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover::{GlZkConfig, KbZkConfig, StatementId, ZkParams, salt_elems};
use pq_security::composition::{COMPOSITION_LABEL, composed_bits, required_algebraic_bits};
use pq_security::{
    BATCH_LABEL, BaseField, Columns, DEEP_LABEL, Error, Extension, FriShape, Grinding, HashConfig,
    Instance, JbBound, QUANTUM_LABEL, Regime, Report, TuneTarget, Tuned, ZkShape, assess,
    assess_jb_at_m, pow, tune, zk,
};

fn near(x: f64, expected: f64, tol: f64) -> bool {
    (x - expected).abs() <= tol
}

fn transfer<S: AirSuite>() -> Instance {
    Instance::from_circuit(&transfer_circuit::<S>(), true)
}

fn pol<S: AirSuite>() -> Instance {
    Instance::from_circuit(&pol_circuit::<S>(), true)
}

fn zk_shape<S: AirSuite>(ext: Extension) -> ZkShape {
    ZkShape {
        salt_elems: salt_elems::<S>(),
        num_random_codewords: ext.degree,
        retry_mitigated: true,
    }
}

/// An air-opt configuration: arity 8, final length 128, cap 0.
fn air_opt(log_blowup: usize, num_queries: usize, g: [usize; 5]) -> FriShape {
    FriShape {
        log_blowup,
        num_queries,
        log_folding_factor: 3,
        log_final_poly_len: 7,
        cap_height: 0,
        grinding: Grinding {
            lookup: g[0],
            ood: g[1],
            batch: g[2],
            commit_per_round: g[3],
            query: g[4],
        },
    }
}

fn air_opt_target(regime: Regime, log_blowup: usize) -> TuneTarget {
    TuneTarget {
        regime,
        log_blowup,
        log_folding_factor: 3,
        log_final_poly_len: 7,
        cap_height: 0,
        query_pow: 16,
        max_grinding: 16,
    }
}

fn jb(reports: &[Report]) -> &Report {
    reports
        .iter()
        .find(|r| r.regime == Regime::ProvenJb)
        .expect("a proven-JB report")
}

fn term(r: &Report, label: &str) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label)
        .unwrap_or_else(|| panic!("no {label} term"))
        .bits
}

fn gl_rpo_hash() -> pq_security::HashTerm {
    HashConfig::of_suite::<GlRpo>()
        .hash_term()
        .expect("a hash term")
}

fn kb_rpo_hash() -> pq_security::HashTerm {
    HashConfig::of_suite::<KbRpo>()
        .hash_term()
        .expect("a hash term")
}

// ---------------------------------------------------------------------------
// The hash term composes additively.

#[test]
fn composed_level_goldilocks() {
    let gl = gl_rpo_hash();
    let c = composed_bits(129.0, &gl);
    assert!((127.99..=128.01).contains(&c), "{c}");
    // The GL³ proven-JB headline: 131.41 algebraic composes to 128.40,
    // above the permutations' design level, which caps it.
    assert_eq!(composed_bits(131.411, &gl), 128.0);
    assert!(composed_bits(128.9, &gl) < 128.0);
    let r = required_algebraic_bits(&gl);
    assert!((128.99..=129.01).contains(&r), "{r}");
    // The target composes to 128, never below it.
    assert!(composed_bits(r, &gl) >= 128.0);
    // Never above the algebraic level.
    assert!(composed_bits(120.0, &gl) <= 120.0);
}

#[test]
fn composed_level_koalabear_is_capped() {
    let kb = kb_rpo_hash();
    // The 128 design cap is a minimum: the conjectured kb-rpo headline.
    assert_eq!(composed_bits(128.53, &kb), 128.0);
    let r = required_algebraic_bits(&kb);
    assert!((128.0..128.01).contains(&r), "{r}");
    assert!(composed_bits(r, &kb) >= 128.0);
}

// ---------------------------------------------------------------------------
// Proven-JB on Goldilocks under the BCIKS20 Johnson curve bound: the
// headline rows, and what restores 128 bits.

#[test]
fn gl3_jb_headline_bciks20() {
    let (inst, ext, hash) = (
        transfer::<GlRpo>(),
        Extension::GL3,
        HashConfig::of_suite::<GlRpo>(),
    );
    let zk = zk_shape::<GlRpo>(ext);
    let published =
        assess(&inst, &air_opt(7, 33, [0, 0, 0, 0, 16]), ext, &hash, &zk).expect("assess");
    let r = jb(&published);
    assert_eq!(r.jb_bound, Some(JbBound::Bciks20Curves));
    assert_eq!(
        r.bciks20_bits, None,
        "BCIKS20 is the regime itself on Goldilocks"
    );
    assert_eq!(r.m, Some(3));
    assert!(near(r.algebraic_bits, 123.45, 0.01), "{}", r.algebraic_bits);
    assert_eq!(r.binding_term, BATCH_LABEL);
    assert!(!r.passes_128);
    // The retune that adds grinding but no byte holds algebraically, not
    // composed.
    let retuned =
        assess(&inst, &air_opt(7, 33, [0, 0, 13, 8, 16]), ext, &hash, &zk).expect("assess");
    let r = jb(&retuned);
    assert!(near(r.algebraic_bits, 128.22, 0.01), "{}", r.algebraic_bits);
    assert!(near(r.composed_bits, 127.67, 0.01), "{}", r.composed_bits);
    assert!(!r.passes_128);
}

#[test]
fn gl3_jb_retuned_holds_composed() {
    let (inst, ext, hash) = (
        transfer::<GlRpo>(),
        Extension::GL3,
        HashConfig::of_suite::<GlRpo>(),
    );
    let zk = zk_shape::<GlRpo>(ext);
    let Tuned::Feasible { fri, report } =
        tune(&inst, &air_opt_target(Regime::ProvenJb, 7), ext, &hash, &zk).expect("tune")
    else {
        panic!("gl-rpo GL³ proven-JB ρ = 1/128 is feasible");
    };
    assert!(report.composed_bits >= 128.0, "{report:?}");
    assert!(
        report.algebraic_bits >= required_algebraic_bits(&gl_rpo_hash()),
        "{report:?}"
    );
    assert!(report.passes_128);
    // q = 34 at 0/0/9/3/16 (128.03 composed).
    assert_eq!(fri.num_queries, 34, "{fri:?}");
}

// ---------------------------------------------------------------------------
// KoalaBear proven-JB: BCIKS20 reported next to DKT26, and DEEP charged `L²`.

#[test]
fn kb5_jb_reports_bciks20_next_to_dkt26() {
    let (inst, ext, hash) = (
        transfer::<KbRpo>(),
        Extension::KB5,
        HashConfig::of_suite::<KbRpo>(),
    );
    let zk = zk_shape::<KbRpo>(ext);
    let reports =
        assess(&inst, &air_opt(6, 39, [1, 0, 16, 11, 16]), ext, &hash, &zk).expect("assess");
    let r = jb(&reports);
    assert_eq!(r.jb_bound, Some(JbBound::Dkt26CurveExtension));
    let bciks20 = r
        .bciks20_bits
        .expect("the BCIKS20 figure on a KoalaBear JB row");
    assert!(near(bciks20, 105.47, 0.01), "{bciks20}");
    // Not on the other regimes.
    for other in reports.iter().filter(|r| r.regime != Regime::ProvenJb) {
        assert_eq!((other.jb_bound, other.bciks20_bits), (None, None));
    }
}

#[test]
fn deep_is_charged_l_squared() {
    let (inst, ext, hash) = (
        transfer::<KbRpo>(),
        Extension::KB5,
        HashConfig::of_suite::<KbRpo>(),
    );
    let zk = zk_shape::<KbRpo>(ext);
    let published = air_opt(6, 39, [1, 0, 16, 11, 16]);
    let at6 = assess_jb_at_m(&inst, &published, ext, &hash, &zk, 6).expect("assess at m = 6");
    assert_eq!(at6.m, Some(6));
    assert!(
        near(term(&at6, DEEP_LABEL), 127.43, 0.01),
        "{}",
        term(&at6, DEEP_LABEL)
    );
    // `L²` against `L`: the DEEP term loses `log2 L = log2(6.5·8)` more.
    let best = jb(&assess(&inst, &published, ext, &hash, &zk).expect("assess")).clone();
    assert!(!best.passes_128, "{}", best.composed_bits);
    let Tuned::Feasible { fri, report } =
        tune(&inst, &air_opt_target(Regime::ProvenJb, 6), ext, &hash, &zk).expect("tune")
    else {
        panic!("kb-rpo KB⁵ proven-JB ρ = 1/64 is feasible");
    };
    assert!(fri.grinding.ood >= 1, "{fri:?}");
    assert!(report.passes_128);
}

// ---------------------------------------------------------------------------
// The exact proof-of-work credit, and the cap.

#[test]
fn exact_pow_credit() {
    let kb16 = pow::credit_bits(BaseField::KoalaBear, 16);
    assert!(near(kb16, 16.0 - 4.4e-5, 1e-6), "{kb16}");
    let kb24 = pow::credit_bits(BaseField::KoalaBear, 24);
    assert!(near(kb24, 23.9887, 1e-4), "{kb24}");
    let gl16 = pow::credit_bits(BaseField::Goldilocks, 16);
    assert!((16.0 - gl16).abs() < 1e-9, "{gl16}");
    for field in [BaseField::Goldilocks, BaseField::KoalaBear] {
        assert_eq!(pow::credit_bits(field, 0), 0.0);
    }
    // Every ground term takes the exact credit: the batch site on KB⁵.
    let inst = Instance {
        log_trace: 16,
        n_constraints: 1024,
        degree: 3,
        quotient_chunks: 8,
        opening_points: 2,
        heights: vec![16],
        lookups: None,
        columns: Columns::Batched(512),
    };
    let ext = Extension::KB5;
    let hash = HashConfig::of_suite::<KbP2>();
    let zk = zk_shape::<KbP2>(ext);
    let batch = |g: usize| {
        let reports = assess(
            &inst,
            &FriShape {
                log_folding_factor: 1,
                log_final_poly_len: 0,
                ..air_opt(3, 80, [0, 0, g, 0, 16])
            },
            ext,
            &hash,
            &zk,
        )
        .expect("assess");
        term(&reports[0], BATCH_LABEL)
    };
    assert!(near(batch(16) - batch(0), kb16, 1e-9));
}

#[test]
fn pow_cap() {
    assert_eq!(pow::max_pow_bits(BaseField::KoalaBear), 24);
    assert_eq!(pow::max_pow_bits(BaseField::Goldilocks), 57);
    assert_eq!(BaseField::KoalaBear.max_pow_bits(), 24);
    assert_eq!(BaseField::Goldilocks.max_pow_bits(), 57);
    // The provers' caps are the calculator's.
    assert_eq!(pq_prover::max_pow_bits::<KoalaBear>(), 24);
    assert_eq!(pq_prover::max_pow_bits::<Goldilocks>(), 57);
    let (inst, ext, hash) = (
        pol::<KbP2>(),
        Extension::KB5,
        HashConfig::of_suite::<KbP2>(),
    );
    let zk = zk_shape::<KbP2>(ext);
    for site in 0..5 {
        let mut g = [0, 0, 0, 0, 16];
        g[site] = 25;
        assert!(
            matches!(
                assess(&inst, &air_opt(3, 80, g), ext, &hash, &zk),
                Err(Error::InvalidShape(_))
            ),
            "25 bits at site {site}"
        );
        g[site] = 24;
        assert!(assess(&inst, &air_opt(3, 80, g), ext, &hash, &zk).is_ok());
    }
}

// ---------------------------------------------------------------------------
// Prover A's configuration checks and its named minimum.

/// Prover A and the calculator give the same verdict on every shape around
/// the limits: the blowup, the queries and the arity at zero, the final
/// polynomial against the committed height, the LDE coset against the
/// two-adicity, the salt rule (the calculator reports it, `salts_ok`) and
/// the proof-of-work cap at each site.
macro_rules! prover_a_agrees {
    ($suite:ty, $config:ident, $ef:ty, $ext:expr) => {{
        let ext: Extension = $ext;
        let circuit = pol_circuit::<$suite>();
        let inst = Instance::from_circuit(&circuit, true);
        let (hash, zk) = (HashConfig::of_suite::<$suite>(), zk_shape::<$suite>(ext));
        let verdicts = |p: ZkParams| {
            let prover =
                std::panic::catch_unwind(|| <$config<$suite, $ef>>::new(StatementId::POL, p))
                    .is_ok_and(|config| config.check_circuit(&circuit).is_ok());
            let calculator = assess(&inst, &FriShape::from(&p), ext, &hash, &zk)
                .is_ok_and(|reports| reports[0].zk.salts_ok);
            (prover, calculator)
        };
        let base = ZkParams::baseline(ext.degree);
        let cap = ext.field.max_pow_bits();
        let mut shapes = vec![ZkParams {
            num_queries: 0,
            ..base
        }];
        shapes.extend((0..=40).map(|log_blowup| ZkParams { log_blowup, ..base }));
        shapes.extend((0..=3).map(|max_log_arity| ZkParams {
            max_log_arity,
            ..base
        }));
        for log_final_poly_len in 0..=inst.log_trace + 2 {
            for log_blowup in [1, ext.field.two_adicity() - inst.log_trace] {
                shapes.push(ZkParams {
                    log_final_poly_len,
                    log_blowup,
                    ..base
                });
            }
        }
        for g in [cap, cap + 1] {
            shapes.extend([
                ZkParams {
                    lookup_pow_bits: g,
                    ..base
                },
                ZkParams {
                    ood_pow_bits: g,
                    ..base
                },
                ZkParams {
                    batch_pow_bits: g,
                    ..base
                },
                ZkParams {
                    commit_pow_bits: g,
                    ..base
                },
                ZkParams {
                    query_pow_bits: g,
                    ..base
                },
            ]);
        }
        let mut counts = [0; 2];
        for p in shapes {
            let (prover, calculator) = verdicts(p);
            assert_eq!(prover, calculator, "{} {p:?}", <$suite>::NAME);
            counts[usize::from(prover)] += 1;
        }
        assert!(counts.iter().all(|n| *n > 10), "{counts:?}");
    }};
}

#[test]
fn prover_a_refuses_as_the_calculator() {
    prover_a_agrees!(
        GlP2,
        GlZkConfig,
        CubicTrinomialExtensionField<Goldilocks>,
        Extension::GL3
    );
    prover_a_agrees!(
        KbRpo,
        KbZkConfig,
        QuinticTrinomialExtensionField<KoalaBear>,
        Extension::KB5
    );
}

/// `ZkParams::minimum` reaches 128 bits composed in the proven
/// unique-decoding regime and passes the zero-knowledge accounting for every
/// statement, suite and extension; with one query fewer it does not.
#[test]
fn named_minimum_reaches_128() {
    fn check<S: AirSuite>(exts: [Extension; 2]) {
        let hash = HashConfig::of_suite::<S>();
        for (statement, circuit) in [
            ("ZKTransfer", transfer_circuit::<S>()),
            ("PoL", pol_circuit::<S>()),
            ("PoQ", poq_circuit::<S>()),
        ] {
            let inst = Instance::from_circuit(&circuit, true);
            for ext in exts {
                let params = ZkParams::minimum::<S::F>(ext.degree);
                let report = |fri: &FriShape| {
                    let zk = ZkShape::of::<S>(&params);
                    let reports = assess(&inst, fri, ext, &hash, &zk).expect("assess");
                    assert_eq!(reports[0].regime, Regime::ProvenUdr);
                    reports[0].clone()
                };
                let what = format!("{statement} {} {ext:?}", S::NAME);
                let fri = FriShape::from(&params);
                let r = report(&fri);
                assert!(r.passes_128 && r.zk.passes_128, "{what}: {r:?}");
                let fewer = FriShape {
                    num_queries: fri.num_queries - 1,
                    ..fri
                };
                assert!(!report(&fewer).passes_128, "{what}: not the least");
            }
        }
    }
    let (gl, kb) = (
        [Extension::GL3, Extension::GL5],
        [Extension::KB5, Extension::KB8],
    );
    check::<GlP2>(gl);
    check::<GlRpo>(gl);
    check::<GlRpoP2>(gl);
    check::<KbP2>(kb);
    check::<KbRpo>(kb);
    check::<KbRpoP2>(kb);
}

// ---------------------------------------------------------------------------
// Zero knowledge: the LogUp zero denominator, the masking budget's factor 2.

#[test]
fn zk_logup_zero_denominator() {
    let lb6 = air_opt(6, 39, [0, 0, 0, 0, 16]);
    let z = |inst: &Instance, ext: Extension, salt: usize| {
        zk::terms(
            inst,
            &lb6,
            ext,
            &ZkShape {
                salt_elems: salt,
                num_random_codewords: ext.degree,
                retry_mitigated: true,
            },
        )
        .expect("zk terms")
    };
    // `h·w_LogUp/|EF|`, h before the ZK doubling, w the LogUp count weight.
    let kb_p2 = z(&transfer::<KbP2>(), Extension::KB5, 5);
    assert!(
        near(kb_p2.logup_zero_denominator, 132.68, 0.05),
        "{kb_p2:?}"
    );
    // Z's 133.67 is the AIR-v1 kb-rpo circuit (h = 4096, weight 617, checked
    // in pq-bench); the current one has h = 2048 and weight 626.
    let kb_rpo = z(&transfer::<KbRpo>(), Extension::KB5, 5);
    assert!(
        near(kb_rpo.logup_zero_denominator, 134.65, 0.05),
        "{kb_rpo:?}"
    );
    let kb_pol = z(&pol::<KbP2>(), Extension::KB5, 5);
    assert!(
        near(kb_pol.logup_zero_denominator, 134.51, 0.05),
        "{kb_pol:?}"
    );
    let gl = z(&transfer::<GlP2>(), Extension::GL3, 3);
    assert!(near(gl.logup_zero_denominator, 170.7, 0.05), "{gl:?}");
    // In the total: the largest KoalaBear salt term (log2 L = 22.05) and
    // kb-p2 ZKTransfer's zero denominator.
    assert!(
        near(kb_p2.log2_leaves, 22.05, 0.01),
        "{}",
        kb_p2.log2_leaves
    );
    assert!(near(kb_p2.total, 131.27, 0.05), "{kb_p2:?}");
    assert!(kb_p2.passes_128);
    // No lookups, no term.
    let none = Instance {
        lookups: None,
        ..transfer::<KbP2>()
    };
    assert!(
        z(&none, Extension::KB5, 5)
            .logup_zero_denominator
            .is_infinite()
    );
}

/// A pin, expected to pass before v2 too: Plonky3's masking budget
/// `h ≥ 2(q + D·points)` keeps its factor 2 (the unmasked quotient chunks
/// read the trace at `x·g`).
#[test]
fn masking_budget_factor_two() {
    let inst = pol::<KbP2>();
    let ext = Extension::KB5;
    let h = 1usize << (inst.log_trace - 1);
    let q = h / 2 - ext.degree * inst.opening_points;
    for (queries, ok) in [(q, true), (q + 1, false)] {
        let t = zk::terms(
            &inst,
            &air_opt(3, queries, [0, 0, 0, 0, 16]),
            ext,
            &zk_shape::<KbP2>(ext),
        )
        .expect("zk terms");
        assert_eq!(t.budget_ok, ok, "q = {queries}");
    }
}

// ---------------------------------------------------------------------------
// What each figure rests on: peer-reviewed or not, the bound, the
// permutations' design level, the quantum estimate's limits.

#[test]
fn labels_name_their_basis() {
    const UDR: &str = "proven-UDR (BCIKS20 unique-decoding proximity gaps, peer-reviewed; \
                       RBR composition per 2024/1553 / ethSTARK; hash term additive)";
    const JB_GL: &str = "proven-JB (BCIKS20 Johnson curve bound, peer-reviewed; DEEP charged L²)";
    const JB_KB: &str = "proven-JB (DKT26 line count, ePrint 2026/2056 preprint, extended to \
                         powers-batching curves by a derivation in p3-security, unreviewed; \
                         DEEP charged L²)";
    for field in [BaseField::Goldilocks, BaseField::KoalaBear] {
        assert_eq!(Regime::ProvenUdr.label_for(field), UDR);
        assert_eq!(
            Regime::Conjectured.label_for(field),
            Regime::Conjectured.label()
        );
    }
    assert_eq!(Regime::ProvenUdr.label(), UDR);
    assert_eq!(Regime::ProvenJb.label_for(BaseField::Goldilocks), JB_GL);
    assert_eq!(Regime::ProvenJb.label_for(BaseField::KoalaBear), JB_KB);
    assert!(JB_KB.contains("unreviewed"));
    assert_eq!(
        JbBound::for_field(BaseField::Goldilocks),
        JbBound::Bciks20Curves
    );
    assert_eq!(
        JbBound::for_field(BaseField::KoalaBear),
        JbBound::Dkt26CurveExtension
    );
    // Every report carries its field's label.
    for (inst, ext, hash, zk, jb_label) in [
        (
            transfer::<GlRpo>(),
            Extension::GL3,
            HashConfig::of_suite::<GlRpo>(),
            zk_shape::<GlRpo>(Extension::GL3),
            JB_GL,
        ),
        (
            transfer::<KbRpo>(),
            Extension::KB5,
            HashConfig::of_suite::<KbRpo>(),
            zk_shape::<KbRpo>(Extension::KB5),
            JB_KB,
        ),
    ] {
        let reports =
            assess(&inst, &air_opt(6, 39, [0, 0, 16, 11, 16]), ext, &hash, &zk).expect("assess");
        assert_eq!(reports[0].label, UDR);
        assert_eq!(reports[1].label, jb_label);
        assert_eq!(reports[2].label, Regime::Conjectured.label());
    }
    // The birthday events counted as one term.
    assert!(COMPOSITION_LABEL.contains("additive"));
    assert!(COMPOSITION_LABEL.contains("counted once at the smallest"));
    // The kb-rpo design level.
    const KB_RPO_NOTE: &str = "kb-rpo: 128 by the generic Rescue-Prime round formula, no \
                               third-party analysis (spec §1.1)";
    let kb_rpo = HashConfig::of_suite::<KbRpo>();
    assert_eq!(kb_rpo.design_note, KB_RPO_NOTE);
    assert!(kb_rpo.design_note.contains("no third-party analysis"));
    assert_eq!(kb_rpo_hash().design_note, KB_RPO_NOTE);
    for note in [
        HashConfig::of_suite::<GlP2>().design_note,
        HashConfig::of_suite::<GlRpo>().design_note,
        HashConfig::of_suite::<KbP2>().design_note,
    ] {
        assert!(
            note.contains("spec §1.1") && !note.contains("no third-party"),
            "{note}"
        );
    }
    // The quantum estimate's two limitations.
    assert!(QUANTUM_LABEL.contains("not sponges over a public permutation"));
    assert!(QUANTUM_LABEL.contains("design level"));
}

/// The hash term of a mixed suite is its proof hash's, Poseidon2's: every
/// generic term, the cap and the binding term equal those of `gl-p2` /
/// `kb-p2` (the same sizes, read from the prover's types), and the design
/// note gives that suite's Poseidon2 claim first, then the statement hash's
/// (RPO, `gl-rpo` / `kb-rpo`).
#[test]
fn mixed_suite_hash_term_is_poseidon2s() {
    fn check<M: Suite, P2: Suite, R: Suite>() {
        let (m, p2, r) = (
            HashConfig::of_suite::<M>(),
            HashConfig::of_suite::<P2>(),
            HashConfig::of_suite::<R>(),
        );
        assert_eq!(
            HashConfig {
                design_note: p2.design_note,
                ..m
            },
            p2,
            "{}",
            M::NAME
        );
        let (tm, tp2) = (m.hash_term().unwrap(), p2.hash_term().unwrap());
        assert_eq!(
            (tm.generic_bits, tm.bits, tm.binding, tm.terms),
            (tp2.generic_bits, tp2.bits, tp2.binding, tp2.terms),
            "{}",
            M::NAME
        );
        assert_eq!(tm.design_note, m.design_note);
        let note = m.design_note;
        let claim = |n: &'static str| n.split_once(": ").expect("a named note").1;
        let proof = note
            .find(claim(p2.design_note))
            .expect("the Poseidon2 claim");
        let statement = note.find(claim(r.design_note)).expect("the RPO claim");
        assert!(note.starts_with(M::NAME) && proof < statement, "{note}");
        assert!(note.contains("proof hash Poseidon2") && note.contains("statement hash RPO"));
    }
    check::<GlRpoP2, GlP2, GlRpo>();
    check::<KbRpoP2, KbP2, KbRpo>();
}
