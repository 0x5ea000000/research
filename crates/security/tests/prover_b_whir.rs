//! Prover B's calculator with WHIR (`pq_security::prover_b_whir`,
//! `pq_security::prover_b::dims_for`, `pq_security::prover_b_size::size_whir`)
//! against WHIR's round-by-round soundness (ePrint 2024/1586, Thm 5.2, with
//! spec §12.9's out-of-domain and shift terms for `s ≥ 1`) evaluated by hand,
//! and against prover B itself.
//!
//! - `whir_udr_terms_by_hand`, `whir_jb_terms_by_hand`: each WHIR term
//!   against its formula written out here (Corollary 4.11; BCGM26, ePrint
//!   2025/2051, Thm 9.2), the out-of-domain and shift terms included, and
//!   the BCHKS25 level (ePrint 2025/2055, Thm 4.6) next to proven-JB.
//! - `whir_spec_example_by_hand`: spec §12.9's example, `2^{57.1}` (BCGM26)
//!   and `2^{38.9}` (BCHKS25) over `|F|`.
//! - `whir_grinding_sites`: the commit grinding credits the fold and shift
//!   terms, the query grinding the final term, none the out-of-domain term.
//! - `whir_conjectured_and_udr_have_no_ood_term`, `whir_kb_jb_reports_both`:
//!   the regime rules.
//! - `whir_refusals_agree_with_prover`, `whir_zk_budget_agrees_with_prover`:
//!   the calculator refuses what the prover refuses (and accepts `t_{i−1} +
//!   s ≥ 2^{m_i}` in every round, as WHIR does), and derives its sizes.
//! - `a_and_existing_b_figures_unchanged`: prover A's, B-FRI's and B-STIR's
//!   figures, pinned before WHIR was added.
//! - `whir_tuner_meets_128` (release): the parameter search on the main
//!   matrix.
//! - `whir_size_model_within_1_5_percent` (release): the size model against
//!   real PoL proofs on gl-p2 GL³, kb-p2 KB⁵ and kb-p2 KB⁶.

use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{Circuit, CircuitBuilder};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::StatementId;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::iopp::stir::StirParams;
use pq_prover_b::iopp::whir::{self, WhirParams};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::statements::BPol;
use pq_prover_b::{Batching, ConfigError, Fri, Prepared, ProofShape, Whir};
use pq_security::composition::{composed_bits, required_algebraic_bits};
use pq_security::pow::credit_bits;
use pq_security::prover_b::{self, BTuneTarget, BTuned, Instance, IoppChoice, ZkShape};
use pq_security::prover_b_stir::{self, BStirTuneTarget, BTunedStir};
use pq_security::prover_b_whir::{
    self, BTunedWhir, BWhirTuneTarget, WHIR_FINAL_LABEL, WHIR_FOLD_LABEL, WHIR_OOD_LABEL,
    WHIR_SHIFT_LABEL,
};
use pq_security::{
    COLLISION_LABEL, Extension, FriShape, Grinding, HashConfig, JbBound, Regime, Report,
    TuneTarget, assess, prover_b_size,
};

const GATE: StatementId = StatementId::new("logos-pq/test/gate/v1", &[]);

fn ext_of<S: Suite, EF: BExt<S::F>>() -> Extension {
    use p3_field::{BasedVectorSpace, PrimeField64};
    Extension::of(
        <S::F as PrimeField64>::ORDER_U64,
        <EF as BasedVectorSpace<S::F>>::DIMENSION,
    )
    .expect("a known extension")
}

fn salt<S: Suite>() -> usize {
    pq_prover_b::zk::salt_elems::<S::F>()
}

fn params<S: Suite>(batching: Batching, log_blowup: usize, num_queries: usize) -> BParams {
    BParams {
        log_blowup,
        num_queries,
        pow: PowSites::default(),
        batching,
        cap_height: 2,
        salt_elems: salt::<S>(),
    }
}

/// WHIR's parameters with the given counts.
fn whir_params(k0: usize, k: usize, lfl: usize, s: usize, t: &[usize]) -> WhirParams {
    WhirParams {
        log_first_folding: k0,
        log_folding: k,
        log_final_len: lfl,
        ood_samples: s,
        round_queries: t.to_vec(),
    }
}

/// `t_0, …, t_{M−1}`, each `t` but, when `fit`, `t_{i−1} ≤ 2^{m_i} − s − 1`
/// in the rounds that commit (`i < M`), and at least 1.
fn fit_queries(log_degree: usize, lb: usize, p: &WhirParams, t: usize, fit: bool) -> Vec<usize> {
    let r = whir::rounds(log_degree + lb, log_degree, p);
    (0..r.len())
        .map(|j| match r.get(j + 1) {
            Some(next) if fit => t
                .min((1usize << next.log_degree).saturating_sub(p.ood_samples + 1))
                .max(1),
            _ => t,
        })
        .collect()
}

/// The gate circuit: `c = a·b`, `d = c + 5` (a tiny AIR).
fn gate_circuit<S: AirSuite>() -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let a = b.witness();
    let c = b.mul(a, publics[0]);
    let d = b.lin(&[(S::F::ONE, c)], S::F::from_u64(5));
    b.assert_eq(d, publics[1]);
    b.build()
}

/// The instance of `circuit`, from the prover's shape at a baseline FRI
/// configuration (the instance does not depend on the configuration).
fn instance<S, EF>(id: StatementId, circuit: Circuit<S>) -> Instance
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let p = Prepared::<S, EF, Fri>::new(
        id,
        circuit,
        params::<S>(Batching::Powers, 1, 1),
        FriParams {
            log_arity: 1,
            log_final_len: 0,
            input_coset_leaves: false,
        },
    )
    .expect("the baseline configuration");
    Instance::from_shape(&ProofShape::of(&p))
}

fn of(reports: &[Report], regime: Regime) -> &Report {
    reports
        .iter()
        .find(|r| r.regime == regime)
        .expect("a report per regime")
}

/// The WHIR term `label` of round `round`.
fn whir_term(r: &Report, label: &str, round: usize) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label && t.round == Some(round))
        .unwrap_or_else(|| panic!("no {label} term of round {round}"))
        .bits
}

fn close(got: f64, want: f64, what: &str) {
    assert!(
        (got == want) || (got - want).abs() <= 1e-9,
        "{what}: calculator {got}, by hand {want}"
    );
}

/// `−log2(Σ 2^{x_j})`.
fn neg_log2_sum(xs: &[f64]) -> f64 {
    -xs.iter().map(|x| x.exp2()).sum::<f64>().log2()
}

/// The folds of `p` for `inst` at `log_blowup`: `(log2|L_i|, k_i, m_i)`.
fn folds(inst: &Instance, log_blowup: usize, p: &WhirParams) -> Vec<(f64, usize, f64)> {
    let ld = inst.log_degree();
    whir::rounds(ld + log_blowup, ld, p)
        .iter()
        .map(|r| (r.log_domain as f64, r.log_fold, r.log_degree as f64))
        .collect()
}

/// `log2` of BCGM26's error count `(m + ½)^7·n²/(3ρ^{3/2})` for the code of
/// `2^log_n` points at `ρ = 2^{−lir}` (2025/2051 Thm 9.2, `d = 1`).
fn bcgm26(m: usize, log_n: f64, lir: f64) -> f64 {
    7.0 * (m as f64 + 0.5).log2() + 2.0 * log_n - 3f64.log2() + 1.5 * lir
}

/// `log2 |E|` of BCHKS25 Thm 4.6 for one line: `n = 2^log_n` points,
/// `k = 2^log_d − 1`, `ρ = k/n`, radius `gamma`.
fn bchks25(log_n: f64, log_d: f64, gamma: f64) -> f64 {
    let n = log_n.exp2();
    let rho = (log_d.exp2() - 1.0) / n;
    let sr = rho.sqrt();
    let mu = (sr / (1.0 - sr - gamma)).ceil().max(3.0);
    let a = mu + 0.5;
    ((2.0 * a.powi(5) + 3.0 * a * gamma * rho) / (3.0 * rho.powf(1.5)) * n + a / sr).log2()
}

// ---------------------------------------------------------------------------
// WHIR's terms by hand.

/// The proven-UDR terms of PoL on KB⁵ at `ρ = 1/8`, `k_0 = 1`, `k = 4`,
/// final length 64, `s = 1`, no grinding: Thm 5.2 with Corollary 4.11's
/// `err⋆ = (|L_i|/2^s)/|F|`, `ℓ = 1`, `δ_0` FRI's and `δ_i = (1 − ρ_i −
/// 1/|L_i|)/2`.
#[test]
fn whir_udr_terms_by_hand() {
    type S = KbP2;
    let ext = Extension::KB5;
    let inst = instance::<S, Kb5>(StatementId::POL, pol_circuit::<S>());
    let lb = 3;
    let shape = whir_params(1, 4, 6, 1, &[]);
    let f = folds(&inst, lb, &shape);
    let m = f.len();
    assert!(m >= 3, "{m} folds");
    let t = fit_queries(inst.log_degree(), lb, &shape, 40, true);
    let p = whir_params(1, 4, 6, 1, &t);
    let b = params::<S>(Batching::Independent, lb, t[0]);
    let reports = prover_b_whir::assess_whir(&inst, &b, &p, ext, &HashConfig::of_suite::<S>())
        .expect("assess");
    let r = of(&reports, Regime::ProvenUdr);
    assert_eq!(
        (r.m, r.round_m.clone(), r.bchks25_bits),
        (None, vec![], None)
    );
    let bits = ext.modulus_bits() as f64;
    // Fold 0: d⋆ = 1, ℓ = 1, the largest error at s = 1: (1 + |L_0|/2)/|F|.
    let (n0, _, d0) = f[0];
    close(
        whir_term(r, WHIR_FOLD_LABEL, 0),
        neg_log2_sum(&[-bits, n0 - 1.0 - bits]),
        "ε_fold_0",
    );
    // FRI's input agreement (1 + ρ⁺)/2, ρ⁺ = (T + 2)/|K| (ζ and ζ·g).
    let mut alpha = (1.0 + (d0.exp2() + 2.0) / n0.exp2()) / 2.0;
    for i in 1..m {
        let (n, _, d) = f[i];
        assert_eq!(whir_term(r, WHIR_OOD_LABEL, i), f64::INFINITY, "ε_out_{i}");
        close(
            whir_term(r, WHIR_SHIFT_LABEL, i),
            neg_log2_sum(&[
                t[i - 1] as f64 * alpha.log2(),
                ((t[i - 1] + 1) as f64).log2() - bits,
            ]),
            &format!("ε_shift_{i}"),
        );
        close(
            whir_term(r, WHIR_FOLD_LABEL, i),
            neg_log2_sum(&[3f64.log2() - bits, n - 1.0 - bits]),
            &format!("ε_fold_{i}"),
        );
        alpha = (1.0 + (d - n).exp2() + (-n).exp2()) / 2.0;
    }
    close(
        whir_term(r, WHIR_FINAL_LABEL, m),
        -(t[m - 1] as f64) * alpha.log2(),
        "ε_fin",
    );
    // Every WHIR term is there, once.
    let count = |l: &str| r.terms.iter().filter(|t| t.label == l).count();
    assert_eq!(
        (
            count(WHIR_FOLD_LABEL),
            count(WHIR_OOD_LABEL),
            count(WHIR_SHIFT_LABEL),
            count(WHIR_FINAL_LABEL)
        ),
        (m, m - 1, m - 1, 1)
    );
}

/// Goldilocks' proven-JB at `m_0 = 4`, `m_i = 6`, `s = 2`: BCGM26's count
/// for every fold, `ℓ_i = m_i/ρ_i`, `1 − δ = (1 + 1/2m)·√ρ`; the
/// out-of-domain term `C(ℓ, 2)·(2^{m_i}/(|F| − |L_i| − |L_{i−1}|/2^{k_{i−1}}
/// − s))^s` and the shift term `(1 − δ_{i−1})^t + ℓ·(t + s)/|F|` (spec
/// §12.9, *Out-of-domain samples*); and the BCHKS25 level next to it.
#[test]
fn whir_jb_terms_by_hand() {
    type S = GlP2;
    let ext = Extension::GL3;
    let inst = instance::<S, Gl3>(StatementId::POL, pol_circuit::<S>());
    let hash = HashConfig::of_suite::<S>();
    let lb = 3;
    let s = 2usize;
    let shape = whir_params(2, 4, 2, s, &[]);
    let f = folds(&inst, lb, &shape);
    let m = f.len();
    assert!(m >= 3, "{m} folds");
    let t = fit_queries(inst.log_degree(), lb, &shape, 30, true);
    let p = whir_params(2, 4, 2, s, &t);
    let b = params::<S>(Batching::Independent, lb, t[0]);
    let (m0, mi) = (4usize, 6usize);
    let r = prover_b_whir::assess_whir_jb_at(&inst, &b, &p, ext, &hash, m0, &vec![mi; m - 1])
        .expect("assess at m");
    assert_eq!((r.m, r.round_m.clone()), (Some(m0), vec![mi; m - 1]));
    assert_eq!(r.jb_bound, Some(JbBound::Bciks20Curves));
    let bits = ext.modulus_bits() as f64;
    // The fold terms with `count(m, log_n, lir)` as the error, d the
    // sumcheck's degree: the largest over s.
    let fold = |count: &dyn Fn(usize) -> f64, d: f64, list: f64, k: usize| {
        (1..=k)
            .map(|s| neg_log2_sum(&[d.log2() + list.log2() - bits, count(s) - bits]))
            .fold(f64::INFINITY, f64::min)
    };
    let (n0, k0, d0) = f[0];
    let alpha0 = (1.0 + 1.0 / (2.0 * m0 as f64)) * (-(lb as f64) / 2.0).exp2();
    let list0 = m0 as f64 * (lb as f64).exp2();
    let mut by_hand = vec![(
        WHIR_FOLD_LABEL,
        0,
        fold(&|s| bcgm26(m0, n0 - s as f64, lb as f64), 1.0, list0, k0),
        fold(
            &|s| bchks25(n0 - s as f64, d0 - s as f64, 1.0 - alpha0),
            1.0,
            list0,
            k0,
        ),
    )];
    let mut alpha = alpha0;
    for i in 1..m {
        let (n, k, d) = f[i];
        let (np, kp, _) = f[i - 1];
        let lir = n - d;
        let list = mi as f64 * lir.exp2();
        let denominator = (bits.exp2() - n.exp2() - (np - kp as f64).exp2() - s as f64).log2();
        let ood = s as f64 * (denominator - d) - (list * (list - 1.0) / 2.0).log2();
        by_hand.push((WHIR_OOD_LABEL, i, ood, ood));
        let shift = neg_log2_sum(&[
            t[i - 1] as f64 * alpha.log2(),
            list.log2() + ((t[i - 1] + s) as f64).log2() - bits,
        ]);
        by_hand.push((WHIR_SHIFT_LABEL, i, shift, shift));
        alpha = (1.0 + 1.0 / (2.0 * mi as f64)) * (-lir / 2.0).exp2();
        by_hand.push((
            WHIR_FOLD_LABEL,
            i,
            fold(&|s| bcgm26(mi, n - s as f64, lir), 3.0, list, k),
            fold(
                &|s| bchks25(n - s as f64, d - s as f64, 1.0 - alpha),
                3.0,
                list,
                k,
            ),
        ));
    }
    let fin = -(t[m - 1] as f64) * alpha.log2();
    by_hand.push((WHIR_FINAL_LABEL, m, fin, fin));
    for &(label, i, want, _) in &by_hand {
        close(whir_term(&r, label, i), want, &format!("{label} {i}"));
    }
    // BCHKS25's level: the same terms with its folds, composed.
    let stark = r
        .terms
        .iter()
        .filter(|t| !t.label.starts_with("whir-") && t.label != COLLISION_LABEL)
        .map(|t| t.bits)
        .fold(f64::INFINITY, f64::min);
    let alongside = by_hand.iter().map(|x| x.3).fold(stark, f64::min);
    let hash_term = hash.hash_term().expect("a hash term");
    close(
        r.bchks25_bits.expect("BCHKS25's level"),
        composed_bits(alongside, &hash_term),
        "BCHKS25 level",
    );
    // BCHKS25's folds are the smaller errors here.
    for &(label, i, bcgm, bchks) in &by_hand {
        if label == WHIR_FOLD_LABEL {
            assert!(bchks > bcgm, "fold {i}: BCHKS25 {bchks} ≤ BCGM26 {bcgm}");
        }
    }
}

/// Spec §12.9's example: `|L_i| = 2^{21}`, `ρ_i = 2^{−4}`, `s = 1`, `m′ =
/// 3`: BCGM26's `err⋆ = 2^{57.1}/|F|`, BCHKS25's (`μ = 6`) `2^{38.9}/|F|`.
#[test]
fn whir_spec_example_by_hand() {
    let gamma = 1.0 - (1.0 + 1.0 / 6.0) * 0.25;
    let bcgm = bcgm26(3, 20.0, 4.0);
    let bchks = bchks25(20.0, 16.0, gamma);
    assert!((bcgm - 57.1).abs() < 0.05, "BCGM26 {bcgm}");
    assert!((bchks - 38.9).abs() < 0.05, "BCHKS25 {bchks}");
    let rho = (2f64.powi(16) - 1.0) / 2f64.powi(20);
    assert_eq!((rho.sqrt() / (1.0 - rho.sqrt() - gamma)).ceil(), 6.0, "μ");
}

/// The commit grinding credits every fold and shift term exactly, the query
/// grinding the final term, nothing the out-of-domain terms (spec §12.9,
/// *Grinding sites*).
#[test]
fn whir_grinding_sites() {
    type S = GlP2;
    let ext = Extension::GL3;
    let inst = instance::<S, Gl3>(StatementId::POL, pol_circuit::<S>());
    let hash = HashConfig::of_suite::<S>();
    let lb = 2;
    let shape = whir_params(1, 3, 3, 2, &[]);
    let t = fit_queries(inst.log_degree(), lb, &shape, 20, true);
    let p = whir_params(1, 3, 3, 2, &t);
    let raw = params::<S>(Batching::Independent, lb, t[0]);
    let (commit, query) = (7usize, 11usize);
    let ground = BParams {
        pow: PowSites {
            commit,
            query,
            ..PowSites::default()
        },
        ..raw.clone()
    };
    let at = |b: &BParams| {
        prover_b_whir::assess_whir_jb_at(&inst, b, &p, ext, &hash, 3, &vec![3; t.len() - 1])
            .expect("assess")
    };
    let (a, g) = (at(&raw), at(&ground));
    let (cc, cq) = (
        credit_bits(ext.field, commit),
        credit_bits(ext.field, query),
    );
    let mut seen = 0;
    for (x, y) in a.terms.iter().zip(&g.terms) {
        assert_eq!((x.label, x.round), (y.label, y.round));
        let (credit, site) = match x.label {
            WHIR_FOLD_LABEL | WHIR_SHIFT_LABEL => (cc, commit),
            WHIR_FINAL_LABEL => (cq, query),
            WHIR_OOD_LABEL => (0.0, 0),
            _ => continue,
        };
        seen += 1;
        assert_eq!(y.grinding, site, "{} {:?}", x.label, x.round);
        if x.bits.is_finite() && x.bits > 0.0 {
            close(
                y.bits - x.bits,
                credit,
                &format!("{} {:?}", x.label, x.round),
            );
        }
    }
    assert_eq!(seen, 3 * t.len() - 1, "M folds, M − 1 rounds, the final");
}

/// Proven-UDR and the conjectured regime have list size 1: every
/// out-of-domain term is `+∞`, and `s` enters only the shift term.
#[test]
fn whir_conjectured_and_udr_have_no_ood_term() {
    type S = KbP2;
    let ext = Extension::KB5;
    let inst = instance::<S, Kb5>(StatementId::POL, pol_circuit::<S>());
    let hash = HashConfig::of_suite::<S>();
    for s in [1, 3] {
        let shape = whir_params(1, 4, 6, s, &[]);
        let t = fit_queries(inst.log_degree(), 2, &shape, 30, true);
        let p = whir_params(1, 4, 6, s, &t);
        let b = params::<S>(Batching::Independent, 2, t[0]);
        let reports = prover_b_whir::assess_whir(&inst, &b, &p, ext, &hash).expect("assess");
        for regime in [Regime::ProvenUdr, Regime::Conjectured] {
            let r = of(&reports, regime);
            for term in r.terms.iter().filter(|t| t.label == WHIR_OOD_LABEL) {
                assert_eq!(term.bits, f64::INFINITY, "{regime:?} s {s}");
            }
            assert_eq!(r.bchks25_bits, None);
        }
        let jb = of(&reports, Regime::ProvenJb);
        assert!(
            jb.terms
                .iter()
                .any(|t| t.label == WHIR_OOD_LABEL && t.bits.is_finite())
        );
    }
}

/// KoalaBear's proven-JB keeps DKT26 for the STARK-level terms, with the
/// BCIKS20 level next to it, and reports the BCHKS25 level for WHIR's
/// folds; the batching does not change WHIR's terms.
#[test]
fn whir_kb_jb_reports_both() {
    fn check<S: AirSuite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        let ext = ext_of::<S, EF>();
        let inst = instance::<S, EF>(StatementId::POL, pol_circuit::<S>());
        let shape = whir_params(1, 4, 6, 2, &[]);
        let t = fit_queries(inst.log_degree(), 3, &shape, 30, true);
        let p = whir_params(1, 4, 6, 2, &t);
        let hash = HashConfig::of_suite::<S>();
        let at = |batching| {
            let b = params::<S>(batching, 3, t[0]);
            prover_b_whir::assess_whir(&inst, &b, &p, ext, &hash).expect("assess")
        };
        let (ind, pow) = (at(Batching::Independent), at(Batching::Powers));
        let r = of(&ind, Regime::ProvenJb);
        assert_eq!(r.jb_bound, Some(JbBound::for_field(ext.field)));
        assert!(r.bchks25_bits.is_some_and(f64::is_finite), "{}", S::NAME);
        assert_eq!(
            r.bciks20_bits.is_some(),
            JbBound::for_field(ext.field) == JbBound::Dkt26CurveExtension
        );
        for regime in Regime::ALL {
            let (a, b) = (of(&ind, regime), of(&pow, regime));
            let whir_terms = |r: &Report| {
                r.terms
                    .iter()
                    .filter(|t| t.label.starts_with("whir-"))
                    .map(|t| (t.label, t.round, t.bits.to_bits()))
                    .collect::<Vec<_>>()
            };
            if regime != Regime::ProvenJb || a.round_m == b.round_m && a.m == b.m {
                assert_eq!(whir_terms(a), whir_terms(b), "{} {regime:?}", S::NAME);
            }
        }
    }
    check::<GlP2, Gl3>();
    check::<KbP2, Kb5>();
    check::<KbRpo, Kb8>();
}

// ---------------------------------------------------------------------------
// The calculator refuses what the prover refuses.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Accepted,
    Budget,
    Salt,
    Other,
}

fn prover_verdict<S, EF>(
    id: StatementId,
    circuit: Circuit<S>,
    b: &BParams,
    p: &WhirParams,
) -> (Verdict, Option<ProofShape>)
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    match Prepared::<S, EF, Whir>::new(id, circuit, b.clone(), p.clone()) {
        Ok(p) => (Verdict::Accepted, Some(ProofShape::of(&p))),
        Err(ConfigError::LeakageBudget { .. }) => (Verdict::Budget, None),
        Err(ConfigError::Salt { .. }) => (Verdict::Salt, None),
        Err(_) => (Verdict::Other, None),
    }
}

fn calculator_verdict(inst: &Instance, b: &BParams, p: &WhirParams, ext: Extension) -> Verdict {
    match prover_b::zk_terms_for(inst, b, &IoppChoice::Whir(p.clone()), ext) {
        Err(_) => Verdict::Other,
        Ok(z) if !z.budget_ok => Verdict::Budget,
        Ok(z) if !z.salts_ok => Verdict::Salt,
        Ok(_) => Verdict::Accepted,
    }
}

/// The calculator's derived sizes equal the prover's.
fn same_dims(inst: &Instance, b: &BParams, p: &WhirParams, ext: Extension, shape: &ProofShape) {
    let d = inst
        .dims_for(b, &IoppChoice::Whir(p.clone()), ext)
        .expect("dims");
    assert_eq!(d.log_degree, shape.log_degree);
    assert_eq!(d.log_lde, shape.log_committed);
    assert_eq!(d.arity, shape.input_leaf_arity);
    assert_eq!(d.revealed, shape.revealed_functionals);
    assert_eq!(d.trace_mask, shape.trace_mask);
    assert_eq!(d.quotient_mask, shape.quotient_mask);
    assert_eq!(d.chunk_span, shape.chunk_span);
    assert_eq!(d.chunks, shape.quotient_chunks);
    assert_eq!(d.n_batched, shape.n_batched);
    assert_eq!(d.private_leaves, shape.private_leaves);
    assert!(d.layers.is_empty());
    assert_eq!(
        d.iopp_tree_leaves,
        whir::tree_leaves(b, p, shape.log_degree)
    );
}

/// The verdict of every named case of [`refusal_grid`], the same on every
/// suite and extension. No count is bounded by `2^{m_i}`: the cases whose
/// `t_{i−1} + s` reaches `2^{m_i}` are accepted, or refused by the leakage
/// budget alone (`t_0 = 2^{m_1} − 1` and `− 2` open `2·t_0` input points).
const NAMED_VERDICTS: [(&str, Verdict); 32] = [
    ("baseline", Verdict::Accepted),
    ("log_folding 0", Verdict::Other),
    ("log_first_folding 0", Verdict::Other),
    ("fold above the degree", Verdict::Other),
    ("fold of 64 bits", Verdict::Other),
    ("first fold of 64 bits", Verdict::Other),
    ("final length above the degree", Verdict::Other),
    (
        "first fold and final length above the degree",
        Verdict::Other,
    ),
    ("M = 1", Verdict::Accepted),
    ("M = 1, a count too many", Verdict::Other),
    ("one count short", Verdict::Other),
    ("one count too many", Verdict::Other),
    ("t_1 = 0", Verdict::Other),
    ("t_{M−1} above 2^24", Verdict::Other),
    ("t_{M−1} at 2^24", Verdict::Accepted),
    ("t_0 ≠ num_queries", Verdict::Other),
    ("t_0 = 2^{m_1} − 1, over the budget", Verdict::Budget),
    ("t_0 = 2^{m_1} − 2, over the budget", Verdict::Budget),
    ("s = 0", Verdict::Other),
    ("s = 2^{m_1}: t_0 + s above 2^{m_1}", Verdict::Accepted),
    ("s above 2^24", Verdict::Other),
    ("s overflowing", Verdict::Other),
    ("blowup 0", Verdict::Other),
    ("no salt", Verdict::Other),
    ("short salt", Verdict::Salt),
    ("commit pow at the cap", Verdict::Accepted),
    ("commit pow above", Verdict::Other),
    ("query pow above", Verdict::Other),
    ("cap above the trees", Verdict::Accepted),
    ("LDE beyond the two-adicity", Verdict::Other),
    ("over the budget", Verdict::Budget),
    ("t_{M−1} + s above 2^{m_{M−1}}", Verdict::Accepted),
];

/// Whether `p` has `t_{i−1} + s ≥ 2^{m_i}` in a round `i` that commits.
fn over_degree(p: &WhirParams, rounds: &[whir::RoundDims]) -> bool {
    (1..rounds.len()).any(|i| p.round_queries[i - 1] + p.ood_samples >= 1 << rounds[i].log_degree)
}

/// The refusal grid of one suite and extension on the gate circuit
/// (`log2 T = 9`): every WHIR check, the STARK layer's checks, the budget;
/// each named case with its verdict ([`NAMED_VERDICTS`]). `over` counts the
/// accepted configurations with `t_{i−1} + s ≥ 2^{m_i}` in a round that
/// commits.
fn refusal_grid<S, EF>(seen: &mut [usize; 4], over: &mut usize) -> usize
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let inst = instance::<S, EF>(GATE, gate_circuit::<S>());
    let hash = HashConfig::of_suite::<S>();
    let ld = inst.log_degree();
    let cap = pq_prover_b::zk::max_pow_bits::<S::F>();
    let two_adicity = S::F::TWO_ADICITY;
    let mut cases: Vec<(String, BParams, WhirParams, Option<Verdict>)> = Vec::new();
    // The configuration grid: folds, final lengths, samples, queries, with
    // and without fitting the counts to t_{i−1} + s < 2^{m_i} (WHIR accepts
    // both).
    for k0 in [1, 2, 4] {
        for k in [1, 2, 3, 4] {
            for lfl in [0, 1, 3, ld - k0] {
                for (s, t) in [(1, 4), (2, 13)] {
                    for fit in [true, false] {
                        let lb = 1 + (k + lfl) % 3;
                        let p0 = whir_params(k0, k, lfl, s, &[]);
                        let q = fit_queries(ld, lb, &p0, t, fit);
                        let p = whir_params(k0, k, lfl, s, &q);
                        let b = BParams {
                            batching: if s == 1 {
                                Batching::Powers
                            } else {
                                Batching::Independent
                            },
                            ..params::<S>(Batching::Powers, lb, q.first().copied().unwrap_or(1))
                        };
                        cases.push((
                            format!("k0 {k0} k {k} final {lfl} s {s} fit {fit}"),
                            b,
                            p,
                            None,
                        ));
                    }
                }
            }
        }
    }
    let base = {
        let p = whir_params(1, 2, 1, 1, &[]);
        whir_params(1, 2, 1, 1, &fit_queries(ld, 2, &p, 5, true))
    };
    let base_b = params::<S>(Batching::Independent, 2, base.round_queries[0]);
    let with_b = |f: &dyn Fn(&mut BParams)| {
        let mut b = base_b.clone();
        f(&mut b);
        b
    };
    let with_p = |f: &dyn Fn(&mut WhirParams)| {
        let mut p = base.clone();
        f(&mut p);
        p
    };
    let both = |f: &dyn Fn(&mut BParams, &mut WhirParams)| {
        let (mut b, mut p) = (base_b.clone(), base.clone());
        f(&mut b, &mut p);
        (b, p)
    };
    let m = base.round_queries.len();
    let d1 = 1usize << whir::rounds(ld + 2, ld, &base)[1].log_degree;
    let mut named: Vec<(&str, BParams, WhirParams)> = vec![
        ("baseline", base_b.clone(), base.clone()),
        (
            "log_folding 0",
            base_b.clone(),
            with_p(&|p| p.log_folding = 0),
        ),
        (
            "log_first_folding 0",
            base_b.clone(),
            with_p(&|p| p.log_first_folding = 0),
        ),
        (
            "fold above the degree",
            base_b.clone(),
            with_p(&|p| p.log_folding = ld + 1),
        ),
        (
            "fold of 64 bits",
            base_b.clone(),
            with_p(&|p| p.log_folding = 64),
        ),
        (
            "first fold of 64 bits",
            base_b.clone(),
            with_p(&|p| p.log_first_folding = 64),
        ),
        (
            "final length above the degree",
            base_b.clone(),
            with_p(&|p| p.log_final_len = ld + 1),
        ),
        (
            "first fold and final length above the degree",
            base_b.clone(),
            whir_params(4, 2, ld - 3, 1, &[base_b.num_queries]),
        ),
        (
            "M = 1",
            base_b.clone(),
            whir_params(3, 2, ld - 3, 1, &[base_b.num_queries]),
        ),
        (
            "M = 1, a count too many",
            base_b.clone(),
            whir_params(3, 2, ld - 3, 1, &[base_b.num_queries, 3]),
        ),
        (
            "one count short",
            base_b.clone(),
            with_p(&|p| {
                p.round_queries.pop();
            }),
        ),
        (
            "one count too many",
            base_b.clone(),
            with_p(&|p| p.round_queries.push(3)),
        ),
        (
            "t_1 = 0",
            base_b.clone(),
            with_p(&|p| p.round_queries[1] = 0),
        ),
        (
            "t_{M−1} above 2^24",
            base_b.clone(),
            with_p(&|p| p.round_queries[m - 1] = (1 << 24) + 1),
        ),
        (
            "t_{M−1} at 2^24",
            base_b.clone(),
            with_p(&|p| p.round_queries[m - 1] = 1 << 24),
        ),
        (
            "t_0 ≠ num_queries",
            with_b(&|b| b.num_queries += 1),
            base.clone(),
        ),
        {
            let (b, p) = both(&|b, p| {
                b.num_queries = d1 - 1;
                p.round_queries[0] = d1 - 1;
            });
            ("t_0 = 2^{m_1} − 1, over the budget", b, p)
        },
        {
            let (b, p) = both(&|b, p| {
                b.num_queries = d1 - 2;
                p.round_queries[0] = d1 - 2;
            });
            ("t_0 = 2^{m_1} − 2, over the budget", b, p)
        },
        ("s = 0", base_b.clone(), with_p(&|p| p.ood_samples = 0)),
        (
            "s = 2^{m_1}: t_0 + s above 2^{m_1}",
            base_b.clone(),
            with_p(&|p| p.ood_samples = d1),
        ),
        (
            "s above 2^24",
            base_b.clone(),
            with_p(&|p| p.ood_samples = (1 << 24) + 1),
        ),
        (
            "s overflowing",
            base_b.clone(),
            with_p(&|p| p.ood_samples = usize::MAX),
        ),
        ("blowup 0", with_b(&|b| b.log_blowup = 0), base.clone()),
        ("no salt", with_b(&|b| b.salt_elems = 0), base.clone()),
        ("short salt", with_b(&|b| b.salt_elems = 1), base.clone()),
        (
            "commit pow at the cap",
            with_b(&|b| b.pow.commit = cap),
            base.clone(),
        ),
        (
            "commit pow above",
            with_b(&|b| b.pow.commit = cap + 1),
            base.clone(),
        ),
        (
            "query pow above",
            with_b(&|b| b.pow.query = cap + 1),
            base.clone(),
        ),
        (
            "cap above the trees",
            with_b(&|b| b.cap_height = 40),
            base.clone(),
        ),
        (
            "LDE beyond the two-adicity",
            with_b(&|b| b.log_blowup = two_adicity - ld + 1),
            base.clone(),
        ),
        {
            let (b, p) = both(&|b, p| {
                b.num_queries = 64;
                p.round_queries[0] = 64;
            });
            ("over the budget", b, p)
        },
    ];
    // No count is bounded by 2^{m_i}: t_{M−1} + s ≥ 2^{m_{M−1}} too.
    let last_m = whir::rounds(ld + 2, ld, &base)[m - 1].log_degree;
    named.push((
        "t_{M−1} + s above 2^{m_{M−1}}",
        base_b.clone(),
        with_p(&|p| p.round_queries[m - 1] = 1 << last_m),
    ));
    let names: Vec<&str> = named.iter().map(|(what, ..)| *what).collect();
    let listed: Vec<&str> = NAMED_VERDICTS.iter().map(|(what, _)| *what).collect();
    assert_eq!(names, listed, "the named cases and their verdicts");
    for ((what, b, p), (_, verdict)) in named.into_iter().zip(NAMED_VERDICTS) {
        cases.push((what.to_string(), b, p, Some(verdict)));
    }
    for (what, b, p, verdict) in &cases {
        let (want, shape) = prover_verdict::<S, EF>(GATE, gate_circuit::<S>(), b, p);
        let got = calculator_verdict(&inst, b, p, ext);
        assert_eq!(
            got,
            want,
            "{} k={} {what}: {b:?} {p:?}",
            S::NAME,
            ext.degree
        );
        assert_eq!(
            prover_b_whir::assess_whir(&inst, b, p, ext, &hash).is_err(),
            want == Verdict::Other,
            "{} {what}: assess_whir",
            S::NAME
        );
        if let Some(shape) = shape {
            same_dims(&inst, b, p, ext, &shape);
        }
        if let Some(verdict) = verdict {
            assert_eq!(want, *verdict, "{} k={} {what}", S::NAME, ext.degree);
        }
        let r = whir::rounds(ld + b.log_blowup, ld, p);
        if what.contains("t_0 + s above") {
            assert!(over_degree(p, &r), "{} {what}: t + s", S::NAME);
        }
        seen[want as usize] += 1;
        if want == Verdict::Accepted {
            *over += usize::from(over_degree(p, &r));
        }
    }
    cases.len()
}

#[test]
fn whir_refusals_agree_with_prover() {
    let (mut seen, mut over) = ([0usize; 4], 0);
    let mut n = 0;
    n += refusal_grid::<GlP2, Gl3>(&mut seen, &mut over);
    n += refusal_grid::<GlP2, Gl5>(&mut seen, &mut over);
    n += refusal_grid::<GlRpo, Gl3>(&mut seen, &mut over);
    n += refusal_grid::<GlRpo, Gl5>(&mut seen, &mut over);
    n += refusal_grid::<KbP2, Kb5>(&mut seen, &mut over);
    n += refusal_grid::<KbP2, Kb8>(&mut seen, &mut over);
    n += refusal_grid::<KbRpo, Kb5>(&mut seen, &mut over);
    n += refusal_grid::<KbRpo, Kb8>(&mut seen, &mut over);
    println!(
        "{n} configurations: {seen:?} (accepted, budget, salt, other), {over} accepted with \
         t_(i-1) + s at or above 2^(m_i)"
    );
}

/// 25 configurations around the leakage budget `2·(k + t_0·2^{k_0}) ≤ |H|`
/// on the gate circuit (`|H| = 2^8`).
fn budget_grid<S, EF>(seen: &mut [usize; 4]) -> usize
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let inst = instance::<S, EF>(GATE, gate_circuit::<S>());
    let ld = inst.log_degree();
    let h = 1usize << inst.log_h;
    let mut count = 0;
    for (k0, k, lfl, s) in [
        (1, 2, 0, 1),
        (2, 2, 3, 1),
        (3, 2, 2, 2),
        (1, 4, 1, 1),
        (2, 1, 1, 3),
    ] {
        let a = 1usize << k0;
        let q_max = (h / 2 - ext.degree) / a;
        for offset in [-2i64, -1, 0, 1, 3] {
            let q = (q_max as i64 + offset).max(1) as usize;
            let lb = 1 + count % 3;
            let p0 = whir_params(k0, k, lfl, s, &[]);
            let mut t = fit_queries(ld, lb, &p0, 7, true);
            t[0] = q;
            let p = whir_params(k0, k, lfl, s, &t);
            let mut b = params::<S>(Batching::Independent, lb, q);
            b.cap_height = count % 4;
            let (want, shape) = prover_verdict::<S, EF>(GATE, gate_circuit::<S>(), &b, &p);
            let got = calculator_verdict(&inst, &b, &p, ext);
            assert_eq!(got, want, "{} k={} q={q} k_0={k0}", S::NAME, ext.degree);
            if let Some(shape) = shape {
                same_dims(&inst, &b, &p, ext, &shape);
            }
            seen[want as usize] += 1;
            count += 1;
        }
    }
    count
}

#[test]
fn whir_zk_budget_agrees_with_prover() {
    let mut seen = [0usize; 4];
    let mut n = 0;
    n += budget_grid::<GlP2, Gl3>(&mut seen);
    n += budget_grid::<GlP2, Gl5>(&mut seen);
    n += budget_grid::<GlRpo, Gl3>(&mut seen);
    n += budget_grid::<GlRpo, Gl5>(&mut seen);
    n += budget_grid::<KbP2, Kb5>(&mut seen);
    n += budget_grid::<KbP2, Kb8>(&mut seen);
    n += budget_grid::<KbRpo, Kb5>(&mut seen);
    n += budget_grid::<KbRpo, Kb8>(&mut seen);
    assert_eq!(n, 200);
    assert!(seen[Verdict::Accepted as usize] >= 50, "{seen:?}");
    assert!(seen[Verdict::Budget as usize] >= 50, "{seen:?}");
    // The salt term counts every round tree's leaves.
    let ext = Extension::KB5;
    let inst = instance::<KbP2, Kb5>(StatementId::POL, pol_circuit::<KbP2>());
    let shape = whir_params(2, 2, 2, 1, &[]);
    let mut t = fit_queries(inst.log_degree(), 2, &shape, 20, true);
    t[0] = 30;
    let p = whir_params(2, 2, 2, 1, &t);
    let b = params::<KbP2>(Batching::Independent, 2, 30);
    let z = prover_b::zk_terms_for(&inst, &b, &IoppChoice::Whir(p.clone()), ext).expect("terms");
    let d = inst
        .dims_for(&b, &IoppChoice::Whir(p.clone()), ext)
        .expect("dims");
    let input = 3u64 << d.log_leaves;
    let rounds: u64 = whir::tree_leaves(&b, &p, inst.log_degree())
        .iter()
        .map(|&l| l as u64)
        .sum();
    assert!(rounds > 0);
    assert_eq!(d.private_leaves, input + rounds);
    assert_eq!(z.log2_leaves, ((input + rounds) as f64).log2());
    assert_eq!(d.revealed, 30 * 4, "n_D = t_0·2^{{k_0}}");
    assert_eq!(d.arity, 4);
}

// ---------------------------------------------------------------------------
// Prover A's, B-FRI's and B-STIR's figures are unchanged.

/// A digest of every term of a report: label, exact bits, grinding.
fn digest(r: &Report) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for t in &r.terms {
        for b in t
            .label
            .bytes()
            .chain(t.bits.to_bits().to_le_bytes())
            .chain((t.grinding as u64).to_le_bytes())
        {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x100_0000_01b3);
        }
    }
    h
}

/// Prover A's PoL on KB⁵ and prover B's PoL on GL³ with FRI, as
/// `a_and_fri_figures_pinned` (`tests/prover_b_stir.rs`) pins them; prover
/// B's PoL on GL³ and KB⁵ with STIR in every regime, and a tuned STIR
/// ZKTransfer on KB⁸, pinned before WHIR was added.
#[test]
fn a_and_existing_b_figures_unchanged() {
    let a = pq_security::Instance::from_circuit(&pol_circuit::<KbP2>(), true);
    let fri = FriShape {
        log_blowup: 3,
        num_queries: 40,
        log_folding_factor: 3,
        log_final_poly_len: 7,
        cap_height: 0,
        grinding: Grinding {
            lookup: 0,
            ood: 8,
            batch: 8,
            commit_per_round: 4,
            query: 16,
        },
    };
    let zk = pq_security::ZkShape {
        salt_elems: pq_prover::salt_elems::<KbP2>(),
        num_random_codewords: 5,
        retry_mitigated: true,
    };
    let reports = assess(
        &a,
        &fri,
        Extension::KB5,
        &HashConfig::of_suite::<KbP2>(),
        &zk,
    )
    .expect("assess");
    let want = [
        (0x79c8_9fc4_f61f_40e2, 0x4048_99e0_cce4_7a96),
        (0x925d_f9b7_7ac3_0821, 0x4052_fe26_a619_b9ba),
        (0x6263_b1eb_dbe5_b61f, 0x4060_0000_0000_0000),
    ];
    for (r, (d, bits)) in reports.iter().zip(want) {
        assert_eq!(
            (digest(r), r.composed_bits.to_bits()),
            (d, bits),
            "A {:?}",
            r.regime
        );
    }

    let inst = instance::<GlP2, Gl3>(StatementId::POL, pol_circuit::<GlP2>());
    let b = BParams {
        log_blowup: 3,
        num_queries: 40,
        pow: PowSites {
            ood: 4,
            query: 16,
            ..PowSites::default()
        },
        batching: Batching::Independent,
        cap_height: 2,
        salt_elems: 3,
    };
    let f = FriParams {
        log_arity: 3,
        log_final_len: 3,
        input_coset_leaves: false,
    };
    let reports = prover_b::assess_fri(
        &inst,
        &b,
        &f,
        Extension::GL3,
        &HashConfig::of_suite::<GlP2>(),
    )
    .expect("assess_fri");
    let want = [
        (0x692e_cdae_df31_1f27, 0x4048_99e2_411e_7f63),
        (0xe033_aa74_e854_0850, 0x4052_fe27_6036_bc20),
        (0x0539_27d3_ba23_f765, 0x4060_0000_0000_0000),
    ];
    for (r, (d, bits)) in reports.iter().zip(want) {
        assert_eq!(
            (digest(r), r.composed_bits.to_bits()),
            (d, bits),
            "B-FRI {:?}",
            r.regime
        );
        assert_eq!(r.bchks25_bits, None);
    }

    // STIR on GL³ and KB⁵: every regime.
    let stir_for = |inst: &Instance| {
        let shape = StirParams {
            log_first_folding: 1,
            log_folding: 4,
            log_final_len: 6,
            ood_samples: 2,
            round_queries: Vec::new(),
        };
        let ld = inst.log_degree();
        let m = pq_prover_b::iopp::stir::rounds(ld + 3, ld, &shape).len() - 1;
        StirParams {
            round_queries: vec![12; m],
            ..shape
        }
    };
    let stir = stir_for(&inst);
    let gl = prover_b_stir::assess_stir(
        &inst,
        &BParams {
            pow: PowSites {
                commit: 6,
                query: 16,
                ..PowSites::default()
            },
            ..b.clone()
        },
        &stir,
        Extension::GL3,
        &HashConfig::of_suite::<GlP2>(),
    )
    .expect("assess_stir");
    let kb_inst = instance::<KbP2, Kb5>(StatementId::POL, pol_circuit::<KbP2>());
    let stir = stir_for(&kb_inst);
    let kb = prover_b_stir::assess_stir(
        &kb_inst,
        &BParams {
            salt_elems: 5,
            pow: PowSites {
                commit: 6,
                query: 16,
                ..PowSites::default()
            },
            ..b.clone()
        },
        &stir,
        Extension::KB5,
        &HashConfig::of_suite::<KbP2>(),
    )
    .expect("assess_stir");
    let got: Vec<(u64, u64)> = gl
        .iter()
        .chain(&kb)
        .map(|r| (digest(r), r.composed_bits.to_bits()))
        .collect();
    assert_eq!(got, STIR_PINNED);
    for r in gl.iter().chain(&kb) {
        assert_eq!(r.bchks25_bits, None);
    }

    let inst = instance::<KbRpo, Kb8>(StatementId::ZK_TRANSFER, transfer_circuit::<KbRpo>());
    let target = BStirTuneTarget {
        base: TuneTarget {
            regime: Regime::ProvenJb,
            log_blowup: 2,
            log_folding_factor: 4,
            log_final_poly_len: 6,
            cap_height: 0,
            query_pow: 16,
            max_grinding: 16,
        },
        log_first_folding: 1,
        batching: Batching::Independent,
    };
    let hash = HashConfig::of_suite::<KbRpo>();
    let BTunedStir::Feasible {
        params,
        stir,
        report,
    } = prover_b_stir::tune_stir(
        &inst,
        &target,
        Extension::KB8,
        &hash,
        &ZkShape { salt_elems: 5 },
    )
    .expect("tune")
    else {
        panic!("infeasible");
    };
    assert_eq!(
        (
            params.num_queries,
            stir.ood_samples,
            stir.round_queries.as_slice(),
            params.pow.commit,
            digest(&report),
        ),
        (113, 1, [113, 45].as_slice(), 16, 0x1bc0_ab10_945d_40a7)
    );

    // B-FRI's tuner, as `a_and_fri_figures_pinned`.
    let target = BTuneTarget {
        base: TuneTarget {
            regime: Regime::ProvenJb,
            log_blowup: 2,
            log_folding_factor: 1,
            log_final_poly_len: 0,
            cap_height: 0,
            query_pow: 16,
            max_grinding: 16,
        },
        batching: Batching::Independent,
        coset_leaves: false,
    };
    let BTuned::Feasible { params, report, .. } = prover_b::tune_fri(
        &inst,
        &target,
        Extension::KB8,
        &hash,
        &ZkShape { salt_elems: 5 },
    )
    .expect("tune") else {
        panic!("infeasible");
    };
    assert_eq!(params.num_queries, 113);
    assert_eq!(digest(&report), 0xb585_c33a_9949_86c5);
}

/// `assess_stir`'s `(digest, composed bits)` per report, GL³ then KB⁵.
const STIR_PINNED: [(u64, u64); 6] = [
    (0x0fcb_29fa_21ec_d0e8, 0x402f_ebfb_1520_c646),
    (0xd44c_5305_c913_8c07, 0x4035_54cf_7bb9_c70a),
    (0xbf02_23ac_1c59_6c04, 0x4044_cd0b_d603_839b),
    (0xd071_a7be_973e_5092, 0x402f_ebfb_13b2_5a48),
    (0x1b80_2857_c621_ab39, 0x4035_54cf_7b02_910c),
    (0xd726_436e_3bce_d723, 0x4044_c0fa_088d_e704),
];

// ---------------------------------------------------------------------------
// The parameter search on the main matrix: a first fold of 2, later folds of
// 16, final length 64, cap 0, independent batching, query proof of work 16,
// every other site at most 16.

fn main_target(regime: Regime, log_blowup: usize) -> BWhirTuneTarget {
    BWhirTuneTarget {
        log_first_folding: 1,
        base: TuneTarget {
            regime,
            log_blowup,
            log_folding_factor: 4,
            log_final_poly_len: 6,
            cap_height: 0,
            query_pow: 16,
            max_grinding: 16,
        },
        batching: Batching::Independent,
    }
}

/// A statement's name, ID and circuit.
type Named<S> = (&'static str, StatementId, fn() -> Circuit<S>);

fn tune_cells<S: AirSuite, EF: BExt<S::F>>(feasible: &mut usize, total: &mut usize)
where
    S::F: TwoAdicField + Ord,
{
    let ext = ext_of::<S, EF>();
    let hash = HashConfig::of_suite::<S>();
    let required = required_algebraic_bits(&hash.hash_term().expect("a hash term"));
    let zk = ZkShape {
        salt_elems: salt::<S>(),
    };
    let statements: [Named<S>; 2] = [
        (
            "ZKTransfer",
            StatementId::ZK_TRANSFER,
            transfer_circuit::<S>,
        ),
        ("PoL", StatementId::POL, pol_circuit::<S>),
    ];
    for (name, id, circuit) in statements {
        let inst = instance::<S, EF>(id, circuit());
        for regime in Regime::ALL {
            for log_blowup in 1..=5 {
                *total += 1;
                let at = format!(
                    "{name} {} k={} {regime:?} lb{log_blowup}",
                    S::NAME,
                    ext.degree
                );
                let outcome = prover_b_whir::tune_whir(
                    &inst,
                    &main_target(regime, log_blowup),
                    ext,
                    &hash,
                    &zk,
                )
                .expect("tune");
                match outcome {
                    BTunedWhir::Feasible {
                        params,
                        whir,
                        report,
                    } => {
                        *feasible += 1;
                        assert!(report.composed_bits >= 128.0 && report.passes_128, "{at}");
                        assert!(report.zk.passes_128, "{at}");
                        assert_eq!(report.regime, regime);
                        for t in report.terms.iter().filter(|t| t.label != COLLISION_LABEL) {
                            assert!(
                                t.bits >= required,
                                "{at}: {} {:?} {}",
                                t.label,
                                t.round,
                                t.bits
                            );
                        }
                        assert_eq!(params.pow.query, 16, "{at}");
                        assert!(prover_b::grinding(&params.pow).max() <= 16, "{at}");
                        assert_eq!(whir.round_queries[0], params.num_queries, "{at}");
                        assert!(whir.ood_samples >= 1, "{at}");
                        if regime != Regime::ProvenJb {
                            assert_eq!(whir.ood_samples, 1, "{at}");
                        } else {
                            assert!(report.bchks25_bits.is_some_and(|b| b >= 128.0), "{at}");
                        }
                        // The prover accepts it.
                        let (v, _) = prover_verdict::<S, EF>(id, circuit(), &params, &whir);
                        assert_eq!(v, Verdict::Accepted, "{at}");
                        let bytes = prover_b_size::size_whir(&inst, &params, &whir, ext, &hash)
                            .expect("size")
                            .total();
                        println!(
                            "TUNED {at}: {:.2} bits, s {}, t {:?}, pow {:?}, m {:?} {:?}, \
                             BCHKS25 {:?}, {bytes:.0} bytes",
                            report.composed_bits,
                            whir.ood_samples,
                            whir.round_queries,
                            params.pow,
                            report.m,
                            report.round_m,
                            report.bchks25_bits,
                        );
                    }
                    BTunedWhir::Infeasible { reason } => {
                        assert!(!reason.is_empty(), "{at}");
                        println!("TUNED {at}: infeasible: {reason}");
                    }
                }
            }
        }
    }
}

/// Every main-matrix cell is feasible, with every term at the required
/// algebraic level and 128 composed bits, the prover accepting it, or
/// refused with a reason.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: tunes 300 cells")]
fn whir_tuner_meets_128() {
    let (mut feasible, mut total) = (0, 0);
    tune_cells::<GlP2, Gl3>(&mut feasible, &mut total);
    tune_cells::<GlP2, Gl5>(&mut feasible, &mut total);
    tune_cells::<GlRpo, Gl3>(&mut feasible, &mut total);
    tune_cells::<GlRpo, Gl5>(&mut feasible, &mut total);
    tune_cells::<KbP2, Kb5>(&mut feasible, &mut total);
    tune_cells::<KbP2, Kb8>(&mut feasible, &mut total);
    tune_cells::<KbRpo, Kb5>(&mut feasible, &mut total);
    tune_cells::<KbRpo, Kb8>(&mut feasible, &mut total);
    tune_cells::<KbP2, Kb6>(&mut feasible, &mut total);
    tune_cells::<KbRpo, Kb6>(&mut feasible, &mut total);
    assert_eq!(total, 300);
    assert!(feasible >= 150, "{feasible} feasible cells");
}

/// Blowup 128 in the proven Johnson regime: with at most 16 bits of grinding
/// per site, KB⁵ has no configuration there and KB⁶ has one. The search is the
/// public entry point (`prover_b_whir::tune_whir`) on the same target, and the
/// size is `prover_b_size::size_whir` of what it returns.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: two tuned cells")]
fn whir_kb6_reaches_blowup_128_where_kb5_does_not() {
    type S = KbRpo;
    let hash = HashConfig::of_suite::<S>();
    let zk = ZkShape {
        salt_elems: salt::<S>(),
    };
    let target = main_target(Regime::ProvenJb, 7);
    assert_eq!((target.base.query_pow, target.base.max_grinding), (16, 16));

    let inst = instance::<S, Kb5>(StatementId::ZK_TRANSFER, transfer_circuit::<S>());
    let kb5 = prover_b_whir::tune_whir(&inst, &target, Extension::KB5, &hash, &zk).expect("tune");
    let BTunedWhir::Infeasible { reason } = &kb5 else {
        panic!("KB⁵ is feasible at blowup 128: {kb5:?}");
    };
    assert!(reason.contains(prover_b_whir::WHIR_FOLD_LABEL), "{reason}");
    println!("KB5 blowup 128 proven-JB: infeasible: {reason}");

    let inst = instance::<S, Kb6>(StatementId::ZK_TRANSFER, transfer_circuit::<S>());
    let BTunedWhir::Feasible {
        params,
        whir,
        report,
    } = prover_b_whir::tune_whir(&inst, &target, Extension::KB6, &hash, &zk).expect("tune")
    else {
        panic!("KB⁶ is infeasible at blowup 128");
    };
    assert_eq!(report.regime, Regime::ProvenJb);
    assert!(report.composed_bits >= 128.0 && report.passes_128);
    assert!(report.zk.passes_128);
    assert!(prover_b::grinding(&params.pow).max() <= 16);
    let bytes = prover_b_size::size_whir(&inst, &params, &whir, Extension::KB6, &hash)
        .expect("size")
        .total();
    println!(
        "KB6 blowup 128 proven-JB: {:.2} bits, t {:?}, pow {:?}, {bytes:.0} bytes",
        report.composed_bits, whir.round_queries, params.pow
    );
}

// ---------------------------------------------------------------------------
// The size model against real proofs.

fn measure<S, EF>(b: &BParams, p: &WhirParams) -> (f64, f64, usize, usize)
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let hash = HashConfig::of_suite::<S>();
    let pol = BPol::<S, EF, Whir>::new(b.clone(), p.clone()).expect("configuration");
    let inst = Instance::from_shape(&ProofShape::of(pol.prepared()));
    let model = prover_b_size::size_whir(&inst, b, p, ext, &hash)
        .expect("size")
        .total();
    let (_, public, witness) = mutations::pol::instance::<S>(1);
    let lens: Vec<usize> = (0..16)
        .map(|_| pol.prove(&public, &witness).expect("proof").0.len())
        .collect();
    let mean = lens.iter().sum::<usize>() as f64 / lens.len() as f64;
    (
        model,
        mean,
        *lens.iter().min().unwrap(),
        *lens.iter().max().unwrap(),
    )
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves PoL 336 times")]
fn whir_size_model_within_1_5_percent() {
    println!(
        "{:<8} {:>3} {:>3} {:>4} {:>3} {:>20} {:>10} {:>10} {:>8} {:>8} {:>7}",
        "suite", "k_0", "k", "cap", "s", "t", "model", "mean", "min", "max", "err %"
    );
    // (field, k_0, k, cap, s).
    let mut configs = Vec::new();
    for field in [0, 1, 2] {
        for k in [2, 3, 4] {
            for (cap, s) in [(0, 1), (2, 2)] {
                configs.push((field, k, k, cap, s));
            }
        }
    }
    configs.push((0, 1, 4, 0, 1));
    configs.push((1, 1, 4, 2, 2));
    configs.push((2, 1, 4, 2, 2));
    let mut worst = 0f64;
    for (field, k0, k, cap, s) in configs {
        let ld = 14;
        let p0 = whir_params(k0, k, 2, s, &[]);
        let mut t = fit_queries(ld, 2, &p0, 24, true);
        t[0] = 30;
        let p = whir_params(k0, k, 2, s, &t);
        let mut b = BParams {
            cap_height: cap,
            ..params::<GlP2>(Batching::Independent, 2, 30)
        };
        let (name, (model, mean, min, max)) = if field == 0 {
            ("gl-p2", measure::<GlP2, Gl3>(&b, &p))
        } else {
            b.salt_elems = salt::<KbP2>();
            if field == 1 {
                ("kb-p2 k5", measure::<KbP2, Kb5>(&b, &p))
            } else {
                ("kb-p2 k6", measure::<KbP2, Kb6>(&b, &p))
            }
        };
        let err = 100.0 * (model - mean) / mean;
        println!(
            "{name:<8} {:>3} {:>3} {cap:>4} {s:>3} {:>20} {model:>10.0} {mean:>10.1} {min:>8} \
             {max:>8} {err:>7.3}",
            1 << k0,
            1 << k,
            format!("{t:?}")
        );
        worst = worst.max(err.abs());
    }
    assert!(worst <= 1.5, "worst model error {worst:.3} %");
}
