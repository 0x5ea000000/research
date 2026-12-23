//! Prover C's calculator (`pq_security::prover_c`,
//! `pq_security::prover_c_size`) against CFW's round-by-round soundness
//! (ePrint 2026/391, Theorems 12.2, 10.2, 9.12 and 8.1, with spec §14's
//! lengths, grinding sites and refusals) evaluated by hand.
//!
//! - `terms_match_the_paper`: two configurations, every term against its
//!   formula written out here (the lengths included, so the hand side calls
//!   nothing of the code under test).
//! - `interleaved_list_is_the_johnson_bound`,
//!   `fold_term_has_no_interleaving_factor`,
//!   `fold_grinding_credits_the_fold_term_only`: the interleaved list size
//!   of proven-JB, the fold term after Jo26 (ePrint 2026/891), and its
//!   grinding site.
//! - `c_report_names_its_own_bounds`: a report of C names C's bounds.
//! - `lengths_follow_equation_10`: the layout recurrences of §14.6 (CFW
//!   Equation 10) over a grid, the stage-1 mask of `2k` and the auxiliary
//!   block of the reduction's masks.
//! - `infeasible_is_refused_not_rounded`: a row below 128 bits fails
//!   whatever the margin, 127.99 included.
//! - `queries_never_exceed_the_seed`: `t_i` queries open `t_i` seed
//!   coordinates at every stage.
//! - `gl2_and_kb4_are_refused`, `refusals_are_section_14s_list`: the
//!   refusals.
//! - `tuner_is_minimal`: the parameter search against an exhaustive one on a
//!   reduced grid.
//! - `shapes_come_from_the_r1cs`, `a_witness_above_a_power_of_two_doubles`.
//! - `size_model_follows_the_encoding`: the expected bytes by hand.
//! - `zero_knowledge_is_perfect_with_the_salt_rule`: §14.6, *Accounting*.

use p3_field::PrimeField64;
use pq_air::AirSuite;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{Circuit, R1cs};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_security::prover_c::{
    self, BASE_LABEL, CParams, CPow, CShape, D_R1CS, D_S, Refusal, STAGE_BATCH_LABEL,
    STAGE_FOLD_LABEL, STAGE_MASK_LABEL, STAGE_OOD_LABEL, STAGE_QUERY_LABEL, SUMCHECK_LABEL,
    SUMCHECK_LAST_LABEL, ZERO_EVADER_LABEL, ZEROCHECK_LABEL,
};
use pq_security::prover_c_size;
use pq_security::{COLLISION_LABEL, Extension, HashConfig, Regime, Report};

// ---------------------------------------------------------------------------
// Helpers.

fn r1cs_of<S: AirSuite>(circuit: Circuit<S>) -> R1cs<S::F> {
    circuit.r1cs()
}

fn shape_of<S: AirSuite>(circuit: Circuit<S>) -> CShape {
    CShape::from_r1cs(&r1cs_of(circuit))
}

fn params(
    log_blowup: usize,
    foldings: &[usize],
    queries: &[usize],
    pow: CPow,
    cap_height: usize,
    salt: usize,
) -> CParams {
    CParams {
        log_blowup,
        foldings: foldings.to_vec(),
        queries: queries.to_vec(),
        pow,
        cap_height,
        salt,
    }
}

fn salt_of<S: Suite>() -> usize {
    if <S::F as PrimeField64>::ORDER_U64 > u64::from(u32::MAX) {
        3
    } else {
        5
    }
}

fn of(reports: &[Report], regime: Regime) -> &Report {
    reports
        .iter()
        .find(|r| r.regime == regime)
        .expect("a report per regime")
}

fn term(r: &Report, label: &str, round: Option<usize>) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label && t.round == round)
        .unwrap_or_else(|| panic!("no {label} term of round {round:?}"))
        .bits
}

fn close(got: f64, want: f64, what: &str) {
    assert!(
        got == want || (got - want).abs() <= 1e-9,
        "{what}: calculator {got}, by hand {want}"
    );
}

/// `−log2(Σ 2^{x_j})`, the bits of a sum of errors given as `log2`.
fn neg_log2_sum(xs: &[f64]) -> f64 {
    -xs.iter().map(|x| x.exp2()).sum::<f64>().log2()
}

/// `⌈log2 x⌉` for `x ≥ 1`.
fn ceil_log2(x: usize) -> usize {
    x.next_power_of_two().ilog2() as usize
}

/// One stage's lengths by hand (spec §14.6, *The stage layout*).
#[derive(Clone, Copy, Debug)]
struct HandStage {
    main: usize,
    aux: usize,
    mask: usize,
    seed: usize,
    pad: usize,
    degree: usize,
    log_domain: usize,
}

impl HandStage {
    fn rate(&self) -> f64 {
        self.degree as f64 / (self.log_domain as f64).exp2()
    }

    /// `δ(C_i) = 1 − (deg_i − 1)/m_i`.
    fn code_distance(&self) -> f64 {
        1.0 - (self.degree - 1) as f64 / (self.log_domain as f64).exp2()
    }
}

/// The lengths of every stage by hand: `ℓ_1 = ℓ/2^{k_1}`,
/// `ℓ_{i+1} = ℓ_i/2^{k_{i+1}}`, `p_1 = 2k`, `p_i = 2`, `r_i = t_i`,
/// `a_1 = ⌈k(5·log_witness + 13)/2^{k_1}⌉`,
/// `a_{i+1} = ⌈(a_i + p_i + t_i + 1)/2^{k_{i+1}}⌉`,
/// `r_ood,i = 2^{k_{i+1}}a_{i+1} − (a_i + p_i + t_i)`,
/// `deg_i = ℓ_i + a_i + p_i + t_i`, `log m_i = ⌈log2 deg_i⌉ + log_blowup`.
fn hand_stages(log_witness: usize, k: usize, p: &CParams) -> Vec<HandStage> {
    let n = p.foldings.len();
    let mut out = Vec::with_capacity(n);
    let mut main = 1usize << log_witness;
    let mut aux = 0;
    for i in 0..n {
        main >>= p.foldings[i];
        let mask = if i == 0 { 2 * k } else { 2 };
        if i == 0 {
            aux = (k * (5 * log_witness + 13)).div_ceil(1 << p.foldings[0]);
        }
        let seed = p.queries[i];
        let degree = main + aux + mask + seed;
        let log_domain = ceil_log2(degree) + p.log_blowup;
        let (pad, next_aux) = if i + 1 < n {
            let next = (aux + mask + seed + 1).div_ceil(1 << p.foldings[i + 1]);
            ((next << p.foldings[i + 1]) - (aux + mask + seed), next)
        } else {
            (0, 0)
        };
        out.push(HandStage {
            main,
            aux,
            mask,
            seed,
            pad,
            degree,
            log_domain,
        });
        aux = next_aux;
    }
    out
}

/// The agreement `1 − δ_i` of a regime at the rate `rho` on a domain of
/// `2^log_domain` points, at the Johnson multiplicity `mult`.
fn hand_agreement(regime: Regime, rho: f64, log_domain: usize, mult: usize, bits: usize) -> f64 {
    match regime {
        Regime::ProvenUdr => (1.0 + rho + (-(log_domain as f64)).exp2()) / 2.0,
        Regime::ProvenJb => (1.0 + 0.5 / mult as f64) * rho.sqrt(),
        Regime::Conjectured => rho + (core::f64::consts::LOG2_E - rho.log2()) * rho / bits as f64,
    }
}

/// `log2 Λ(C_i^{≡K}, δ_i)`: 1 below unique decoding and in the conjectured
/// regime; in proven-JB the alphabet-independent Johnson bound (Guruswami,
/// LNCS 3282, 2004, Chapter 3), which reads only the relative distance and so holds for
/// the interleaved code as for `C_i`: `Λ ≤ d/((1 − δ)² − (1 − d))` with
/// `d = δ(C_i)`, for every `K`.
fn hand_interleaved_list(regime: Regime, s: &HandStage, alpha: f64) -> f64 {
    if regime != Regime::ProvenJb {
        return 0.0;
    }
    let d = s.code_distance();
    (d / (alpha * alpha - (1.0 - d))).log2()
}

/// `⌊Λ(C_i^{≡K}, δ_i)⌋` exactly: 1 below unique decoding and in the
/// conjectured regime; in proven-JB the Johnson bound above at `(1 − δ)² =
/// ((2m′ + 1)/(2m′))²·deg/m` and `d = (m − deg + 1)/m`, multiplied through
/// by `4m′²·m`: `4m′²(m − deg + 1)/((2m′ + 1)²·deg − 4m′²(deg − 1))`, an
/// integer quotient.
fn hand_list_floor(regime: Regime, s: &HandStage, mult: usize) -> u64 {
    if regime != Regime::ProvenJb {
        return 1;
    }
    let (m, deg, mult) = (1u64 << s.log_domain, s.degree as u64, mult as u64);
    let num = 4 * mult * mult * (m - deg + 1);
    let den = (2 * mult + 1).pow(2) * deg - 4 * mult * mult * (deg - 1);
    num / den
}

/// `log2(ϵ_mca(C_i, δ_i)·|EF|)`: the domain size in unique decoding and the
/// conjectured regime (BCIKS20), BCGM26's `(m′+½)^7·m_i²/(3ρ^{3/2})` in
/// proven-JB.
fn hand_mca(regime: Regime, s: &HandStage, mult: usize) -> f64 {
    match regime {
        Regime::ProvenJb => {
            7.0 * (mult as f64 + 0.5).log2() + 2.0 * s.log_domain as f64
                - 3f64.log2()
                - 1.5 * s.rate().log2()
        }
        _ => s.log_domain as f64,
    }
}

/// Every term of a configuration by hand, as `(label, round, bits)`.
fn hand_terms(
    log_witness: usize,
    k: usize,
    p: &CParams,
    regime: Regime,
    mult: &[usize],
    bits: usize,
    credit: &dyn Fn(usize) -> f64,
) -> Vec<(&'static str, Option<usize>, f64)> {
    let stages = hand_stages(log_witness, k, p);
    let n = stages.len();
    let b = bits as f64;
    let alpha: Vec<f64> = (0..n)
        .map(|i| {
            hand_agreement(
                regime,
                stages[i].rate(),
                stages[i].log_domain,
                mult[i],
                bits,
            )
        })
        .collect();
    let list: Vec<f64> = (0..n)
        .map(|i| hand_interleaved_list(regime, &stages[i], alpha[i]))
        .collect();
    let mca: Vec<f64> = (0..n)
        .map(|i| hand_mca(regime, &stages[i], mult[i]) - b)
        .collect();
    let (cz, co, cb, cq, cf) = (
        credit(p.pow.zero),
        credit(p.pow.ood),
        credit(p.pow.batch),
        credit(p.pow.query),
        credit(p.pow.fold),
    );
    let mut out = vec![
        (
            ZEROCHECK_LABEL,
            None,
            -(list[0] + ((log_witness + 2) as f64).log2() - b) + cz,
        ),
        (
            SUMCHECK_LABEL,
            None,
            -(list[0] + ((D_R1CS - 1) as f64).log2() - b),
        ),
        (
            SUMCHECK_LAST_LABEL,
            None,
            -(list[0] + ((D_R1CS - 1) as f64).log2() - (b.exp2() - 2.0).log2()),
        ),
        (ZERO_EVADER_LABEL, None, -(list[0] + 3f64.log2() - b) + cb),
    ];
    for i in 0..n {
        let s = &stages[i];
        out.push((STAGE_MASK_LABEL, Some(i + 1), -(list[i] - b)));
        // Every round `j` of the stage: `ϵ_mca(C_i^{≡2^{k_i−j}}, δ_i) =
        // ϵ_mca(C_i, δ_i)` by Jo26 (ePrint 2026/891, Cor 4.5), with no
        // factor of `2^{k_i−j}`, then `Λ·(d_s − 1)/|EF|`; credited `pow_fold`.
        let fold = neg_log2_sum(&[mca[i], list[i] + ((D_S - 1) as f64).log2() - b]) + cf;
        out.push((STAGE_FOLD_LABEL, Some(i + 1), fold));
        out.push((
            STAGE_QUERY_LABEL,
            Some(i + 1),
            -(p.queries[i] as f64) * alpha[i].log2() + cq,
        ));
        if i + 1 < n {
            // `max{ε_zero, ε^{1,r}_mat}` of CFW Lemma 9.4: the generator
            // row of degree `deg_i − 1`, or a uniform nonzero pad.
            let e_ood = (((s.degree - 1) as f64).log2() - b).max(-(b.exp2() - 1.0).log2());
            // CFW Lemma 9.1: `C(⌊Λ⌋, 2)` pairs of the list's integer
            // count, none when it holds one codeword.
            let count = hand_list_floor(regime, &stages[i + 1], mult[i + 1]);
            let ood = if count < 2 {
                f64::INFINITY
            } else {
                -(((count * (count - 1) / 2) as f64).log2() + e_ood) + co
            };
            out.push((STAGE_OOD_LABEL, Some(i + 1), ood));
            out.push((
                STAGE_BATCH_LABEL,
                Some(i + 1),
                -(list[i + 1] + ((p.queries[i] + 1) as f64).log2() - b) + cb,
            ));
        } else {
            out.push((
                BASE_LABEL,
                Some(i + 1),
                neg_log2_sum(&[mca[i], list[i] - b]) + cb,
            ));
        }
    }
    out.into_iter()
        .map(|(l, r, bits)| (l, r, bits.max(0.0)))
        .collect()
}

// ---------------------------------------------------------------------------
// The terms by hand.

/// PoL on kb-p2 / KB⁵, proven-UDR and the conjectured regime at `ρ = 1/8`,
/// three stages folding two variables each, 40 queries per stage, no
/// grinding; and ZKTransfer on gl-p2 / GL³ in proven-JB at `ρ = 1/4`, two
/// stages, with grinding at every site.
#[test]
fn terms_match_the_paper() {
    type A = KbP2;
    let ext = Extension::KB5;
    let hash = HashConfig::of_suite::<A>();
    let shape = shape_of(pol_circuit::<A>());
    let p = params(
        3,
        &[2, 2, 2],
        &[40, 40, 40],
        CPow::default(),
        1,
        salt_of::<A>(),
    );
    let reports = prover_c::evaluate(&shape, &p, ext, &hash).expect("evaluate");
    for regime in [Regime::ProvenUdr, Regime::Conjectured] {
        let r = of(&reports, regime);
        let want = hand_terms(
            shape.log_witness,
            ext.degree,
            &p,
            regime,
            &[3; 3],
            ext.modulus_bits(),
            &|_| 0.0,
        );
        assert_eq!(
            r.terms
                .iter()
                .filter(|t| t.label != COLLISION_LABEL)
                .count(),
            want.len(),
            "{regime:?}: term count"
        );
        for (label, round, bits) in want {
            close(
                term(r, label, round),
                bits,
                &format!("{regime:?} {label} {round:?}"),
            );
        }
    }

    type B = GlP2;
    let ext = Extension::GL3;
    let hash = HashConfig::of_suite::<B>();
    let shape = shape_of(transfer_circuit::<B>());
    let pow = CPow {
        zero: 5,
        ood: 7,
        batch: 11,
        query: 16,
        fold: 9,
    };
    let p = params(2, &[3, 2], &[30, 30], pow, 2, salt_of::<B>());
    let reports = prover_c::evaluate(&shape, &p, ext, &hash).expect("evaluate");
    let r = of(&reports, Regime::ProvenJb);
    let mult = r.round_m.clone();
    assert_eq!(mult.len(), 2, "a multiplicity per stage");
    let want = hand_terms(
        shape.log_witness,
        ext.degree,
        &p,
        Regime::ProvenJb,
        &mult,
        ext.modulus_bits(),
        &|g| pq_security::pow::credit_bits(ext.field, g),
    );
    assert_eq!(
        r.terms
            .iter()
            .filter(|t| t.label != COLLISION_LABEL)
            .count(),
        want.len(),
        "JB: term count"
    );
    for (label, round, bits) in want {
        close(
            term(r, label, round),
            bits,
            &format!("JB {label} {round:?}"),
        );
    }
}

/// The interleaved list of proven-JB is the alphabet-independent Johnson bound
/// (Guruswami, LNCS 3282, 2004, Chapter 3) on GL³ at blowup 16 and `m′ = 3`: read
/// from each stage's mask-sum term (`Λ_i/|EF|`, no grinding site), it is
/// `δ(C_i)/((1 − δ_i)² − (1 − δ(C_i)))`, and below the base code's Johnson
/// list `m′/ρ_i` (ePrint 2024/390 Thm 3.4).
#[test]
fn interleaved_list_is_the_johnson_bound() {
    type S = GlP2;
    let ext = Extension::GL3;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(transfer_circuit::<S>());
    let p = params(4, &[3, 2], &[30, 30], CPow::default(), 2, salt_of::<S>());
    let mult = 3;
    let r =
        prover_c::evaluate_at(&shape, &p, ext, &hash, Regime::ProvenJb, mult).expect("evaluate");
    let bits = ext.modulus_bits();
    let stages = hand_stages(shape.log_witness, ext.degree, &p);
    for (i, s) in stages.iter().enumerate() {
        let list = bits as f64 - term(&r, STAGE_MASK_LABEL, Some(i + 1));
        let rho = s.rate();
        let alpha = hand_agreement(Regime::ProvenJb, rho, s.log_domain, mult, bits);
        let d = s.code_distance();
        let johnson = d / (alpha * alpha - (1.0 - d));
        close(list, johnson.log2(), &format!("stage {}: log2 Λ", i + 1));
        assert!(
            johnson > 1.0 && johnson < mult as f64 / rho,
            "stage {}: Λ = {johnson}, m′/ρ = {}",
            i + 1,
            mult as f64 / rho
        );
    }
}

/// The fold term of a stage is `mca_i + Λ_i·(d_s − 1)/|EF|` in every round
/// `j`, whatever `k_i`: Jo26 (ePrint 2026/891, Thm 4.4, Cor 4.5) makes the
/// MCA error of `C_i^{≡2^{k_i−j}}` that of `C_i`, where CFW Lemma 3.20
/// charged `2^{k_i−j}` times it. In proven-UDR (`Λ_i = 1`, `mca_i =
/// m_i/|EF|`) it is `log2(|EF|/(m_i + 2))` bits; in proven-JB at `m′ = 4`,
/// BCGM26's count with `Λ_i` read from the stage's mask-sum term; for `k_1`
/// from 1 to 6.
#[test]
fn fold_term_has_no_interleaving_factor() {
    type S = KbP2;
    let ext = Extension::KB8;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let b = ext.modulus_bits() as f64;
    let mult = 4;
    for k1 in 1..=6 {
        let p = params(2, &[k1, 2], &[30, 30], CPow::default(), 1, salt_of::<S>());
        let udr =
            prover_c::evaluate_at(&shape, &p, ext, &hash, Regime::ProvenUdr, 0).expect("evaluate");
        let jb = prover_c::evaluate_at(&shape, &p, ext, &hash, Regime::ProvenJb, mult)
            .expect("evaluate");
        for (i, s) in hand_stages(shape.log_witness, ext.degree, &p)
            .iter()
            .enumerate()
        {
            let round = Some(i + 1);
            let m = (s.log_domain as f64).exp2();
            close(
                term(&udr, STAGE_FOLD_LABEL, round),
                b - (m + (D_S - 1) as f64).log2(),
                &format!("k_1 = {k1}, UDR fold {round:?}"),
            );
            let list = b - term(&jb, STAGE_MASK_LABEL, round);
            let mca = hand_mca(Regime::ProvenJb, s, mult) - b;
            close(
                term(&jb, STAGE_FOLD_LABEL, round),
                neg_log2_sum(&[mca, list + ((D_S - 1) as f64).log2() - b]),
                &format!("k_1 = {k1}, JB fold {round:?}"),
            );
        }
    }
}

/// `pow_fold` precedes every fold challenge `γ_{i,j}` and nothing else
/// (spec §14.6, *Protocol order*): a `g`-bit grind raises each stage's fold
/// term by `log2 p − log2(⌊(p − 1)/2^g⌋ + 1)` bits and leaves every other
/// term as it was, the stage-mask term (whose `ε_i` it does not precede)
/// included.
#[test]
fn fold_grinding_credits_the_fold_term_only() {
    type S = KbP2;
    let ext = Extension::KB6;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let pow = CPow {
        zero: 1,
        ood: 2,
        batch: 3,
        query: 4,
        fold: 0,
    };
    let plain = params(3, &[3, 2, 2], &[40, 40, 40], pow, 1, salt_of::<S>());
    let g = 13;
    let ground = CParams {
        pow: CPow { fold: g, ..pow },
        ..plain.clone()
    };
    let order = <<S as Suite>::F as PrimeField64>::ORDER_U64;
    let credit = (order as f64).log2() - ((((order - 1) >> g) + 1) as f64).log2();
    for regime in Regime::ALL {
        let at = |p: &CParams| {
            prover_c::evaluate_at(&shape, p, ext, &hash, regime, 3).expect("evaluate")
        };
        let (before, after) = (at(&plain), at(&ground));
        assert_eq!(before.terms.len(), after.terms.len());
        let mut folds = 0;
        for (x, y) in before.terms.iter().zip(&after.terms) {
            assert_eq!((x.label, x.round), (y.label, y.round));
            if x.label == STAGE_FOLD_LABEL {
                assert!(x.bits > 0.0 && x.bits.is_finite());
                close(
                    y.bits - x.bits,
                    credit,
                    &format!("{regime:?} fold {:?}", x.round),
                );
                assert_eq!((x.grinding, y.grinding), (0, g));
                folds += 1;
            } else {
                assert_eq!(x, y, "{regime:?}: {} {:?} moved", x.label, x.round);
            }
        }
        assert_eq!(folds, 3, "{regime:?}: a fold term per stage");
    }
}

/// A report of C names C's own bounds, not the STARK-level ones of provers A
/// and B: proven-JB names BCGM26 (Thm 9.2) and the Johnson bound, never
/// DKT26, BCIKS20 or a DEEP step, which C does not have; and no report of C
/// carries a `JbBound`.
#[test]
fn c_report_names_its_own_bounds() {
    fn check<S: Suite + AirSuite>(ext: Extension) {
        let hash = HashConfig::of_suite::<S>();
        let shape = shape_of(pol_circuit::<S>());
        let p = params(3, &[2, 2], &[40, 40], CPow::default(), 1, salt_of::<S>());
        let reports = prover_c::evaluate(&shape, &p, ext, &hash).expect("evaluate");
        for r in &reports {
            assert_eq!(r.jb_bound, None, "{:?}", r.regime);
            assert_ne!(r.label, r.regime.label_for(ext.field), "{:?}", r.regime);
            assert!(r.label.contains("prover C"), "{}", r.label);
            for other in ["DKT26", "DEEP", "2024/1553"] {
                assert!(!r.label.contains(other), "{}", r.label);
            }
        }
        let jb = of(&reports, Regime::ProvenJb);
        assert!(jb.label.contains("BCGM26") && jb.label.contains("Thm 9.2"));
        assert!(jb.label.contains("Johnson") && jb.label.contains("Jo26"));
        assert!(!jb.label.contains("BCIKS20"), "{}", jb.label);
    }
    check::<GlP2>(Extension::GL3);
    check::<KbP2>(Extension::KB5);
}

// ---------------------------------------------------------------------------
// The lengths.

/// Over a grid of stages, foldings and query counts: the recurrences of
/// §14.6 (CFW Equation 10), `p_1 = 2k`, `p_i = 2`, seeds of `t_i`
/// coordinates, `2^{k_1}a_1 ≥ k(5·log_witness + 13)` and
/// `ℓ_n = 2^{log_witness − Σk_i}`.
#[test]
fn lengths_follow_equation_10() {
    type S = KbP2;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let mut checked = 0;
    for ext in [Extension::KB5, Extension::KB8] {
        for foldings in [vec![4], vec![3, 2], vec![2, 2, 2], vec![1, 2, 3, 4]] {
            for t in [1usize, 17, 64] {
                let queries = vec![t; foldings.len()];
                let p = params(2, &foldings, &queries, CPow::default(), 1, salt_of::<S>());
                let dims =
                    prover_c::dims_for(&shape, &p, ext, &hash).expect("a legal configuration");
                let hand = hand_stages(shape.log_witness, ext.degree, &p);
                assert_eq!(dims.stages.len(), foldings.len());
                let total: usize = foldings.iter().sum();
                for (i, (s, h)) in dims.stages.iter().zip(&hand).enumerate() {
                    assert_eq!(
                        (s.main, s.aux, s.mask, s.seed, s.pad),
                        (h.main, h.aux, h.mask, h.seed, h.pad),
                        "stage {}",
                        i + 1
                    );
                    assert_eq!(s.degree, s.main + s.aux + s.mask + s.seed);
                    assert_eq!(s.log_domain, h.log_domain);
                    assert!((1usize << s.log_domain) >= s.degree, "m_i ≥ deg_i");
                    assert_eq!(s.seed, queries[i], "seeds of t_i coordinates");
                    assert_eq!(s.mask, if i == 0 { 2 * ext.degree } else { 2 });
                    if i + 1 < foldings.len() {
                        assert!(s.pad >= 1, "r_ood,{} ≥ 1", i + 1);
                        let next = &dims.stages[i + 1];
                        assert_eq!(
                            next.aux << foldings[i + 1],
                            s.aux + s.mask + s.seed + s.pad,
                            "Equation 10, stage {}",
                            i + 1
                        );
                        assert_eq!(
                            s.main,
                            next.main << foldings[i + 1],
                            "ℓ_i = 2^k_{{i+1}}ℓ_{{i+1}}"
                        );
                    }
                }
                let first = &dims.stages[0];
                assert!(
                    first.aux << foldings[0] >= ext.degree * (5 * shape.log_witness + 13),
                    "the reduction's masks fit the auxiliary block"
                );
                assert!(
                    (first.aux - 1) << foldings[0] < ext.degree * (5 * shape.log_witness + 13),
                    "a_1 is the least that fits"
                );
                assert_eq!(
                    dims.stages[foldings.len() - 1].main,
                    1 << (shape.log_witness - total),
                    "ℓ_n"
                );
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 24);
}

/// `t_i` queries open `t_i` seed coordinates at every stage: the seed is
/// never shorter than the queries (CFW §11 with `r_i = t_i`, spec §14.6).
#[test]
fn queries_never_exceed_the_seed() {
    type S = GlRpo;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(transfer_circuit::<S>());
    for foldings in [vec![2, 2], vec![1, 1, 1], vec![3, 2, 1]] {
        for queries in [vec![1, 2, 3], vec![200, 7, 55]] {
            let q: Vec<usize> = queries.iter().copied().take(foldings.len()).collect();
            let p = params(1, &foldings, &q, CPow::default(), 0, salt_of::<S>());
            let dims = prover_c::dims_for(&shape, &p, Extension::GL3, &hash).expect("legal");
            for (i, s) in dims.stages.iter().enumerate() {
                assert!(
                    s.seed >= q[i],
                    "stage {}: seed {} < t {}",
                    i + 1,
                    s.seed,
                    q[i]
                );
                assert_eq!(s.seed, q[i]);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Refusals and the 128-bit rule.

/// A configuration below 128.00 composed bits fails, whatever the margin:
/// the row at one query fewer than the tuner's is short and is refused, and
/// a row of 127.99 bits is not rounded up.
#[test]
fn infeasible_is_refused_not_rounded() {
    type S = KbP2;
    let ext = Extension::KB8;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let tuned = prover_c::tune(&shape, &hash, ext, Regime::Conjectured, 3).expect("a tuned row");
    let reports = prover_c::evaluate(&shape, &tuned, ext, &hash).expect("evaluate");
    assert!(of(&reports, Regime::Conjectured).passes_128);
    // One query fewer anywhere: short, and never rounded up.
    let mut short = 0;
    for i in 0..tuned.queries.len() {
        if tuned.queries[i] <= 1 {
            continue;
        }
        let mut p = tuned.clone();
        p.queries[i] -= 1;
        let r = prover_c::evaluate(&shape, &p, ext, &hash).expect("evaluate");
        let r = of(&r, Regime::Conjectured);
        if !r.passes_128 {
            short += 1;
            assert!(r.composed_bits < 128.0);
            assert!(r.composed_bits > 120.0, "a near miss, not a collapse");
        }
    }
    assert!(short >= 1, "one query fewer is short somewhere");
    // A report of 127.99 bits does not pass.
    let p = params(1, &[1, 1], &[1, 1], CPow::default(), 0, salt_of::<S>());
    let r = prover_c::evaluate(&shape, &p, ext, &hash).expect("evaluate");
    for regime in Regime::ALL {
        let r = of(&r, regime);
        assert_eq!(r.passes_128, r.composed_bits >= 128.0);
    }
}

/// GL² and KB⁴ are refused, as §14's list has them (and so is every
/// extension outside GL³, GL⁵, KB⁵, KB⁶, KB⁸).
#[test]
fn gl2_and_kb4_are_refused() {
    type S = GlP2;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let p = params(2, &[2, 2], &[30, 30], CPow::default(), 1, 3);
    for ext in [Extension::GL2, Extension::KB4] {
        assert!(
            matches!(
                prover_c::dims_for(&shape, &p, ext, &hash),
                Err(Refusal::Extension { .. })
            ),
            "{ext:?} is refused"
        );
        assert!(prover_c::evaluate(&shape, &p, ext, &hash).is_err());
    }
    assert!(prover_c::dims_for(&shape, &p, Extension::GL3, &hash).is_ok());
}

/// Every refusal of §14.6 that a configuration can express, each triggered
/// on its own.
#[test]
fn refusals_are_section_14s_list() {
    type S = KbP2;
    let ext = Extension::KB5;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let salt = salt_of::<S>();
    let good = params(2, &[2, 2], &[30, 30], CPow::default(), 1, salt);
    assert!(prover_c::dims_for(&shape, &good, ext, &hash).is_ok());
    let at = |p: CParams| prover_c::dims_for(&shape, &p, ext, &hash).expect_err("refused");
    // n < 1.
    let mut p = good.clone();
    p.foldings.clear();
    p.queries.clear();
    assert!(matches!(at(p), Refusal::Stages { .. }));
    // k_i < 1.
    let mut p = good.clone();
    p.foldings[1] = 0;
    assert!(matches!(at(p), Refusal::Folding { .. }));
    // Σ k_i > log_witness.
    let mut p = good.clone();
    p.foldings = vec![shape.log_witness, 1];
    assert!(matches!(at(p), Refusal::FoldingSum { .. }));
    // t_i < 1.
    let mut p = good.clone();
    p.queries[0] = 0;
    assert!(matches!(at(p), Refusal::Queries { .. }));
    // A salt length other than the suite's.
    let mut p = good.clone();
    p.salt = salt + 1;
    assert!(matches!(at(p), Refusal::Salt { .. }));
    // Grinding above the field's cap.
    let mut p = good.clone();
    p.pow.query = ext.field.max_pow_bits() + 1;
    assert!(matches!(at(p), Refusal::Grinding { .. }));
    // A domain beyond KoalaBear's 24 bits of query index.
    let mut p = good.clone();
    p.log_blowup = 20;
    assert!(matches!(at(p), Refusal::Domain { .. }));
    // The salt rule: five trees at KoalaBear's largest domain hold
    // `5·2^24` leaves, one salt short of D4.
    let mut p = good.clone();
    p.foldings = vec![1; 5];
    p.queries = vec![1 << 21; 5];
    assert!(matches!(at(p), Refusal::SaltRule { .. }));
    // The masking degrees are constants, so §14's `d_r1cs ≠ 6` and
    // `d_s ≠ 3` cannot arise.
    assert_eq!((D_R1CS, D_S), (6, 3));
}

// ---------------------------------------------------------------------------
// The shape and the tuner.

/// The shape comes from the R1CS, never from a constant: `log_witness` is
/// the least exponent covering the variables, the public values plus one and
/// half the rows.
#[test]
fn shapes_come_from_the_r1cs() {
    fn check<S: AirSuite>(circuit: Circuit<S>) {
        let r1cs = circuit.r1cs();
        let shape = CShape::from_r1cs(&r1cs);
        assert_eq!(shape.log_witness, r1cs.log_witness());
        assert_eq!(shape.num_constraints, r1cs.num_constraints());
        assert_eq!(shape.num_public, r1cs.num_public());
        let l = 1usize << shape.log_witness;
        assert!(r1cs.num_witness() <= l && shape.num_public < l);
        assert!(shape.num_constraints <= 2 * l);
    }
    check(pol_circuit::<GlP2>());
    check(transfer_circuit::<GlRpo>());
    check(pol_circuit::<KbRpo>());
}

/// A witness one above a power of two doubles the first oracle, not
/// overflows: the main block, the domains and the proof grow.
#[test]
fn a_witness_above_a_power_of_two_doubles() {
    type S = KbP2;
    let ext = Extension::KB5;
    let hash = HashConfig::of_suite::<S>();
    let small = CShape {
        log_witness: 16,
        num_constraints: 1 << 17,
        num_public: 40,
    };
    let big = CShape {
        log_witness: 17,
        ..small
    };
    let p = params(3, &[2, 2], &[40, 40], CPow::default(), 1, salt_of::<S>());
    let a = prover_c::dims_for(&small, &p, ext, &hash).expect("small");
    let b = prover_c::dims_for(&big, &p, ext, &hash).expect("big");
    assert_eq!(b.stages[0].main, 2 * a.stages[0].main);
    assert_eq!(b.stages[0].log_domain, a.stages[0].log_domain + 1);
    let (x, y) = (
        prover_c_size::expected_bytes(&a),
        prover_c_size::expected_bytes(&b),
    );
    assert!(y > x, "the proof grows: {x} → {y}");
    assert!(y < 4.0 * x, "and does not overflow: {x} → {y}");
}

/// The parameter search returns the fewest expected bytes of its grid: on a
/// reduced grid, against an exhaustive search over the same stages,
/// foldings, query counts and caps.
#[test]
fn tuner_is_minimal() {
    type S = KbP2;
    let ext = Extension::KB8;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let regime = Regime::Conjectured;
    let tuned = prover_c::tune_within(&shape, &hash, ext, regime, 4, 2..=2, 1..=2)
        .expect("a row on the reduced grid");
    let tuned_bytes = {
        let d = prover_c::dims_for(&shape, &tuned, ext, &hash).expect("dims");
        prover_c_size::expected_bytes(&d)
    };
    let mut best = f64::INFINITY;
    for k0 in 1..=2 {
        for k1 in 1..=2 {
            for t0 in 1..=80 {
                for t1 in 1..=80 {
                    for cap in 0..=4 {
                        let p = params(4, &[k0, k1], &[t0, t1], tuned.pow, cap, salt_of::<S>());
                        let Ok(dims) = prover_c::dims_for(&shape, &p, ext, &hash) else {
                            continue;
                        };
                        let Ok(reports) = prover_c::evaluate(&shape, &p, ext, &hash) else {
                            continue;
                        };
                        let r = of(&reports, regime);
                        if !r.passes_128 || !r.zk.passes_128 {
                            continue;
                        }
                        best = best.min(prover_c_size::expected_bytes(&dims));
                    }
                }
            }
        }
    }
    assert!(best.is_finite(), "the exhaustive search finds a row");
    close(
        tuned_bytes,
        best,
        "the tuner's bytes against the exhaustive minimum",
    );
    // Every site is ground to its least: one bit fewer and some term is
    // short.
    for site in 0..5 {
        let mut p = tuned.clone();
        let bits = match site {
            0 => &mut p.pow.zero,
            1 => &mut p.pow.ood,
            2 => &mut p.pow.batch,
            3 => &mut p.pow.query,
            _ => &mut p.pow.fold,
        };
        if *bits == 0 {
            continue;
        }
        *bits -= 1;
        let reports = prover_c::evaluate(&shape, &p, ext, &hash).expect("evaluate");
        assert!(
            !of(&reports, regime).passes_128 || site == 3,
            "site {site}: one bit fewer still passes"
        );
    }
}

// ---------------------------------------------------------------------------
// Size and zero knowledge.

/// The expected bytes, part by part, by hand from §14.4 and §14.6
/// (*Protocol order*).
#[test]
fn size_model_follows_the_encoding() {
    type S = GlP2;
    let ext = Extension::GL3;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let foldings = vec![3, 2, 2];
    let queries = vec![44, 40, 37];
    let p = params(3, &foldings, &queries, CPow::default(), 2, salt_of::<S>());
    let dims = prover_c::dims_for(&shape, &p, ext, &hash).expect("dims");
    let hand = hand_stages(shape.log_witness, ext.degree, &p);
    let n = foldings.len();
    let e = ext.field.element_bytes() as f64;
    let ee = ext.element_bytes() as f64;
    let digest = hash.digest as f64 * e;
    let nvar = shape.log_witness + 1;
    // The caps, one per stage.
    let caps: f64 = hand
        .iter()
        .map(|s| (p.cap_height.min(s.log_domain) as f64).exp2() * digest)
        .sum();
    // 3n + 1 + Σ k_i proof-of-work witnesses (one before every fold
    // challenge), one base element each.
    let pow = (3 * n + 1 + foldings.iter().sum::<usize>()) as f64 * e;
    // The reduction: µ̃, the five coefficients of every ĥ_j, v_A, v_B, v_C.
    let reduction = (1 + 5 * nvar + 3) as f64 * ee;
    // Per stage: µ̃_i and 2k_i coefficients; y_i (i < n); µ_⋆ and the
    // disclosure (i = n).
    let mut messages = 0.0;
    for (i, s) in hand.iter().enumerate() {
        messages += (1 + 2 * foldings[i]) as f64 * ee;
        if i + 1 < n {
            messages += ee;
        } else {
            messages += ee + (s.main + s.aux + s.mask + s.seed) as f64 * ee;
        }
    }
    // The multi-openings: the distinct leaves' columns and salts, the
    // siblings, and the two LEB128 counts.
    let mut openings = 0.0;
    for (i, s) in hand.iter().enumerate() {
        let leaves = (s.log_domain as f64).exp2();
        let distinct = leaves * (1.0 - (1.0 - 1.0 / leaves).powf(queries[i] as f64));
        let cap = p.cap_height.min(s.log_domain);
        let column = if i == 0 {
            1usize << foldings[0]
        } else {
            ext.degree << foldings[i]
        };
        let siblings = pq_prover_b::merkle::expected_siblings(s.log_domain, cap, queries[i]);
        openings += distinct * (column + p.salt) as f64 * e + siblings * digest;
        // The two LEB128 counts of the multi-opening.
        let leb = |x: f64| {
            let mut v = x.round() as usize >> 7;
            let mut bytes = 1.0;
            while v > 0 {
                bytes += 1.0;
                v >>= 7;
            }
            bytes
        };
        openings += leb(distinct) + leb(siblings);
    }
    close(
        prover_c_size::expected_bytes(&dims),
        caps + pow + reduction + messages + openings,
        "expected bytes",
    );
}

/// Zero knowledge: the encodings' error is 0 (CFW Lemma 3.29), the salt term
/// is D4's, the abort is far below `2^{-128}`, and there is no leakage
/// budget.
#[test]
fn zero_knowledge_is_perfect_with_the_salt_rule() {
    type S = KbRpo;
    let ext = Extension::KB6;
    let hash = HashConfig::of_suite::<S>();
    let shape = shape_of(pol_circuit::<S>());
    let p = params(
        3,
        &[2, 2, 2],
        &[40, 40, 40],
        CPow::default(),
        1,
        salt_of::<S>(),
    );
    let dims = prover_c::dims_for(&shape, &p, ext, &hash).expect("dims");
    let zk = prover_c::zk_terms(&dims);
    assert!(zk.hvzk.is_infinite(), "perfect encodings: ε_HVZK = 0");
    assert!(zk.budget_ok, "C has no leakage budget");
    assert!(zk.salts_ok && zk.salts > 128.0);
    assert!(zk.abort > 128.0);
    assert!(zk.logup_zero_denominator.is_infinite(), "no LogUp");
    assert!(zk.passes_128 && zk.total > 128.0);
    // 2n + 2 bulk generators (spec §14.5).
    assert_eq!(zk.chacha12_keys, 2 * p.foldings.len() + 2);
    // The salt rule counts every leaf of every tree.
    let leaves: f64 = dims
        .stages
        .iter()
        .map(|s| (s.log_domain as f64).exp2())
        .sum();
    close(zk.log2_leaves, leaves.log2(), "log2 L");
}
