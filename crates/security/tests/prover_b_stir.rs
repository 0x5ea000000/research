//! Prover B's calculator with STIR (`pq_security::prover_b_stir`,
//! `pq_security::prover_b::dims_for`, `pq_security::prover_b_size::size_stir`)
//! against STIR's round-by-round soundness (ePrint 2024/390, Lemma 5.4)
//! evaluated by hand, and against prover B itself.
//!
//! The split of the STARK-level terms from FRI's (`regimes::Ctx::stark_terms`)
//! leaves every figure of prover A and of prover B with FRI unchanged. Its
//! guard is these commands, run before and after any change to
//! `regimes.rs`:
//!
//! ```text
//! cargo test --release -p pq-security --test tables --test v2 --test prover_b
//! cargo test --release -p pq-bench --test matrix -- \
//!     committed_fast_csv_matches_the_calculator b_csv_matches_the_calculator
//! ```
//!
//! and `a_and_fri_figures_pinned` below, which pins three A and B-FRI
//! configurations' every term exactly.
//!
//! - `stir_terms_by_hand_udr`, `stir_terms_by_hand_jb_goldilocks`: each STIR
//!   term against Lemma 5.4's formula written out here.
//! - `stir_kb_jb_uses_dkt26_and_reports_bciks20`,
//!   `stir_conjectured_has_no_ood_term`, `stir_combination_charges_t_plus_s`,
//!   `stir_terms_independent_of_batching`: the regime and batching rules.
//! - `stir_refusals_agree_with_prover`, `stir_zk_budget_agrees_with_prover`,
//!   `stir_rounds_match_prover`: the calculator refuses what the prover
//!   refuses, and derives its sizes and rounds.
//! - `stir_first_fold_enters_fold_term_and_leaves`: `ε_fold`, the input
//!   leaf arity, `n_D` and the size model's input leaves follow
//!   `log_first_folding`, not `log_folding`.
//! - `stir_tunes_kb6_in_every_regime`: the parameter search finds a KB⁶
//!   configuration, which the prover accepts, on kb-p2 and kb-rpo.
//! - `stir_tuned_rows_reach_128`, `stir_tuner_takes_the_smallest_s`
//!   (release): the parameter search on the main matrix.
//! - `stir_size_model_within_1_5_percent` (release): the size model against
//!   real PoL proofs on gl-p2 GL³, kb-p2 KB⁵ and kb-p2 KB⁶, 21
//!   configurations (three with a first fold of 2), 16 proofs each.

use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use p3_koala_bear::KoalaBear;
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{Circuit, CircuitBuilder};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::StatementId;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::iopp::stir::{self, StirParams};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::statements::BPol;
use pq_prover_b::{Batching, ConfigError, Fri, Prepared, ProofShape, Stir};
use pq_security::composition::required_algebraic_bits;
use pq_security::prover_b::{self, BTuneTarget, BTuned, Instance, IoppChoice, ZkShape};
use pq_security::prover_b_stir::{
    self, BStirTuneTarget, BTunedStir, STIR_FINAL_LABEL, STIR_FOLD_LABEL, STIR_OOD_LABEL,
    STIR_ROUND_LABEL,
};
use pq_security::{
    BATCH_LABEL, Extension, FriShape, Grinding, HashConfig, JbBound, Regime, Report, TuneTarget,
    assess, prover_b_size,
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

/// STIR's parameters, the first fold equal to the later ones.
fn stir_params(log_folding: usize, log_final_len: usize, s: usize, t: &[usize]) -> StirParams {
    first_fold(log_folding, log_folding, log_final_len, s, t)
}

/// STIR's parameters with a first fold of `2^log_first_folding`.
fn first_fold(
    log_first_folding: usize,
    log_folding: usize,
    log_final_len: usize,
    s: usize,
    t: &[usize],
) -> StirParams {
    StirParams {
        log_first_folding,
        log_folding,
        log_final_len,
        ood_samples: s,
        round_queries: t.to_vec(),
    }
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

/// The STIR term `label` of round `round`.
fn stir_term(r: &Report, label: &str, round: usize) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label && t.round == Some(round))
        .unwrap_or_else(|| panic!("no {label} term of round {round}"))
        .bits
}

fn term(r: &Report, label: &str) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label)
        .unwrap_or_else(|| panic!("no {label} term"))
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

// ---------------------------------------------------------------------------
// The split leaves A and B-FRI unchanged.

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

/// Three configurations' every term, as computed before the STARK-level
/// terms were split from FRI's: prover A's PoL on KB⁵, prover B's PoL on
/// GL³ with FRI, and a tuned prover-B ZKTransfer on KB⁸.
#[test]
fn a_and_fri_figures_pinned() {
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
        assert_eq!(r.zk.total.to_bits(), 0x4065_6c31_7cf0_452e);
    }

    let inst = instance::<KbRpo, Kb8>(StatementId::ZK_TRANSFER, transfer_circuit::<KbRpo>());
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
    let zk = ZkShape { salt_elems: 5 };
    let hash = HashConfig::of_suite::<KbRpo>();
    let BTuned::Feasible { params, report, .. } =
        prover_b::tune_fri(&inst, &target, Extension::KB8, &hash, &zk).expect("tune")
    else {
        panic!("infeasible");
    };
    assert_eq!(params.num_queries, 113);
    assert_eq!(
        params.pow,
        PowSites {
            query: 16,
            ..PowSites::default()
        }
    );
    assert_eq!(digest(&report), 0xb585_c33a_9949_86c5);
    assert_eq!(report.m, Some(1000));
}

// ---------------------------------------------------------------------------
// STIR's terms by hand.

/// The folds of `stir` for `inst` at `log_blowup`: `(log2|L_i|, log2 k_i,
/// log2 d_i)`.
fn folds(inst: &Instance, log_blowup: usize, stir: &StirParams) -> Vec<(f64, f64, f64)> {
    let ld = inst.log_degree();
    stir::rounds(ld + log_blowup, ld, stir)
        .iter()
        .map(|r| (r.log_n as f64, r.log_fold as f64, r.log_degree as f64))
        .collect()
}

/// The proven-UDR terms of PoL on KB⁵ at `ρ = 1/8`, `k = 16`, final
/// length 64, `s = 0`, no grinding: Lemma 5.4 with `count = |L|` (Thm
/// 4.1's unique-decoding `err⋆`), `δ_0` FRI's and `δ_i = (1 − ρ_i)/2`.
#[test]
fn stir_terms_by_hand_udr() {
    type S = KbP2;
    let ext = Extension::KB5;
    let inst = instance::<S, Kb5>(StatementId::POL, pol_circuit::<S>());
    let lb = 3;
    let f = {
        let p = stir_params(4, 6, 0, &[]);
        folds(&inst, lb, &p)
    };
    let m = f.len() - 1;
    let t: Vec<usize> = [40, 20, 10, 10, 10][..=m].to_vec();
    let stir = stir_params(4, 6, 0, &t[1..]);
    let b = params::<S>(Batching::Independent, lb, t[0]);
    let reports = prover_b_stir::assess_stir(&inst, &b, &stir, ext, &HashConfig::of_suite::<S>())
        .expect("assess");
    let r = of(&reports, Regime::ProvenUdr);
    let bits = ext.modulus_bits() as f64;
    // Round 0: (k_0 − 1)·(|L_0|/k_0)/|F|.
    let (n0, r0, d0) = f[0];
    close(
        stir_term(r, STIR_FOLD_LABEL, 0),
        bits - (r0.exp2() - 1.0).log2() - (n0 - r0),
        "ε_fold",
    );
    // FRI's input agreement (1 + ρ⁺)/2, ρ⁺ = (T + 2)/|K| (ζ and ζ·g).
    let mut alpha = (1.0 + (d0.exp2() + 2.0) / n0.exp2()) / 2.0;
    for i in 1..=m {
        let (n, lk, d) = f[i];
        assert_eq!(stir_term(r, STIR_OOD_LABEL, i), f64::INFINITY, "ε_out_{i}");
        let want = neg_log2_sum(&[
            t[i - 1] as f64 * alpha.log2(),
            (t[i - 1] as f64).log2() + n - bits,
            (lk.exp2() - 1.0).log2() + (n - lk) - bits,
        ]);
        close(
            stir_term(r, STIR_ROUND_LABEL, i),
            want,
            &format!("ε_shift_{i}"),
        );
        alpha = (1.0 + (d - n).exp2()) / 2.0;
    }
    close(
        stir_term(r, STIR_FINAL_LABEL, m),
        -(t[m] as f64) * alpha.log2(),
        "ε_fin",
    );
}

/// Goldilocks' proven-JB at `m_0 = 4`, `m_i = 6`, `s = 1`: BCIKS20's
/// Johnson count `(m + ½)^7·n²/(3ρ^{3/2})` (2020/654 Thm 5.1), the list size
/// `ℓ_i = m_i/ρ_i` (2024/390 Thm 3.4 at `η_i = √ρ_i/(2m_i)`), `1 − δ =
/// (1 + 1/2m)·√ρ`.
#[test]
fn stir_terms_by_hand_jb_goldilocks() {
    type S = GlP2;
    let ext = Extension::GL3;
    let inst = instance::<S, Gl3>(StatementId::POL, pol_circuit::<S>());
    let lb = 3;
    let f = folds(&inst, lb, &stir_params(4, 2, 1, &[]));
    let m = f.len() - 1;
    assert_eq!(m, 2);
    // Round 1's combination dominates its sum, round 2's queries theirs.
    let t: Vec<usize> = vec![1000, 30, 10];
    let stir = stir_params(4, 2, 1, &t[1..]);
    let b = params::<S>(Batching::Independent, lb, t[0]);
    let hash = HashConfig::of_suite::<S>();
    let (m0, mi) = (4usize, 6usize);
    let r = prover_b_stir::assess_stir_jb_at(&inst, &b, &stir, ext, &hash, m0, &vec![mi; m])
        .expect("assess at m");
    assert_eq!((r.m, r.round_m.clone()), (Some(m0), vec![mi; m]));
    assert_eq!(r.jb_bound, Some(JbBound::Bciks20Curves));
    let bits = ext.modulus_bits() as f64;
    // log2 of BCIKS20's count for the code of 2^log_n points at 2^−lir.
    let count = |m: usize, log_n: f64, lir: f64| {
        7.0 * (m as f64 + 0.5).log2() + 2.0 * log_n - 3f64.log2() + 1.5 * lir
    };
    let (n0, r0, d0) = f[0];
    close(
        stir_term(&r, STIR_FOLD_LABEL, 0),
        bits - (r0.exp2() - 1.0).log2() - count(m0, n0 - r0, n0 - d0),
        "ε_fold",
    );
    let mut alpha = (1.0 + 1.0 / (2.0 * m0 as f64)) * (-(lb as f64) / 2.0).exp2();
    for i in 1..=m {
        let (n, lk, d) = f[i];
        let (np, lkp, _) = f[i - 1];
        let lir = n - d;
        let list = mi as f64 * lir.exp2();
        let denominator = (bits.exp2() - n.exp2() - (np - lkp).exp2() - 1.0).log2();
        close(
            stir_term(&r, STIR_OOD_LABEL, i),
            denominator - d - (list * (list - 1.0) / 2.0).log2(),
            &format!("ε_out_{i}"),
        );
        let want = neg_log2_sum(&[
            t[i - 1] as f64 * alpha.log2(),
            ((t[i - 1] + 1) as f64).log2() + count(mi, n, lir) - bits,
            (lk.exp2() - 1.0).log2() + count(mi, n - lk, lir) - bits,
        ]);
        close(
            stir_term(&r, STIR_ROUND_LABEL, i),
            want,
            &format!("ε_shift_{i}"),
        );
        alpha = (1.0 + 1.0 / (2.0 * mi as f64)) * (-lir / 2.0).exp2();
    }
    close(
        stir_term(&r, STIR_FINAL_LABEL, m),
        -(t[m] as f64) * alpha.log2(),
        "ε_fin",
    );
}

/// KoalaBear's proven-JB is charged DKT26's count `8n(m + ½)³/(3ρ⁻)`,
/// `ρ⁻ = (d − 1)/n`, and reports the BCIKS20 level next to it.
#[test]
fn stir_kb_jb_uses_dkt26_and_reports_bciks20() {
    fn check<S: AirSuite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        let ext = ext_of::<S, EF>();
        let inst = instance::<S, EF>(StatementId::POL, pol_circuit::<S>());
        let stir = stir_params(4, 6, 2, &[30]);
        let b = params::<S>(Batching::Independent, 3, 60);
        let hash = HashConfig::of_suite::<S>();
        let reports = prover_b_stir::assess_stir(&inst, &b, &stir, ext, &hash).expect("assess");
        let r = of(&reports, Regime::ProvenJb);
        assert_eq!(
            r.jb_bound,
            Some(JbBound::Dkt26CurveExtension),
            "{}",
            S::NAME
        );
        assert!(r.bciks20_bits.is_some_and(f64::is_finite), "{}", S::NAME);
        assert_eq!(r.round_m.len(), 1);
        let m0 = r.m.expect("a multiplicity");
        let f = folds(&inst, 3, &stir);
        let (n0, r0, d0) = f[0];
        let (log_n, log_d) = (n0 - r0, d0 - r0);
        let rho_minus = (log_d.exp2() - 1.0).log2() - log_n;
        let dkt26 = 3.0 + log_n + 3.0 * (m0 as f64 + 0.5).log2() - 3f64.log2() - rho_minus;
        close(
            stir_term(r, STIR_FOLD_LABEL, 0),
            (ext.modulus_bits() as f64 - (r0.exp2() - 1.0).log2() - dkt26).max(0.0),
            "ε_fold on DKT26's count",
        );
        for other in [Regime::ProvenUdr, Regime::Conjectured] {
            let o = of(&reports, other);
            assert_eq!((o.jb_bound, o.bciks20_bits, o.m), (None, None, None));
            assert!(o.round_m.is_empty());
        }
    }
    check::<KbP2, Kb5>();
    check::<KbRpo, Kb8>();
}

/// The conjectured regime (a random-words analogue of Lemma 5.4): no
/// out-of-domain term (list size 1), the unique-decoding counts, and each
/// query at `ρ′ + ρ′·log2(e/ρ′)/log2|F|`, `ρ′` the rate of the code queried.
#[test]
fn stir_conjectured_has_no_ood_term() {
    type S = KbRpo;
    let ext = Extension::KB8;
    let inst = instance::<S, Kb8>(StatementId::POL, pol_circuit::<S>());
    let lb = 2;
    let f = folds(&inst, lb, &stir_params(3, 3, 0, &[]));
    let m = f.len() - 1;
    let t: Vec<usize> = (0..=m).map(|i| 30 - i).collect();
    let stir = stir_params(3, 3, 0, &t[1..]);
    let b = params::<S>(Batching::Powers, lb, t[0]);
    let reports = prover_b_stir::assess_stir(&inst, &b, &stir, ext, &HashConfig::of_suite::<S>())
        .expect("assess");
    let r = of(&reports, Regime::Conjectured);
    let bits = ext.modulus_bits() as f64;
    let alpha = |lir: f64| {
        let rho = (-lir).exp2();
        rho + rho * (std::f64::consts::LOG2_E + lir) / bits
    };
    for i in 1..=m {
        let (n, lk, _) = f[i];
        let (np, _, dp) = f[i - 1];
        assert_eq!(stir_term(r, STIR_OOD_LABEL, i), f64::INFINITY, "ε_out_{i}");
        let want = neg_log2_sum(&[
            t[i - 1] as f64 * alpha(np - dp).log2(),
            (t[i - 1] as f64).log2() + n - bits,
            (lk.exp2() - 1.0).log2() + (n - lk) - bits,
        ]);
        close(
            stir_term(r, STIR_ROUND_LABEL, i),
            want,
            &format!("ε_shift_{i}"),
        );
    }
    let (n, _, d) = f[m];
    close(
        stir_term(r, STIR_FINAL_LABEL, m),
        -(t[m] as f64) * alpha(n - d).log2(),
        "ε_fin at ρ_M",
    );
    assert_eq!(r.label, Regime::Conjectured.label());
}

/// One more out-of-domain sample is one more count in each round's
/// combination: Lemma 4.13 charges `|G_i| ≤ t_{i−1} + s` counts.
#[test]
fn stir_combination_charges_t_plus_s() {
    type S = GlP2;
    let ext = Extension::GL3;
    let inst = instance::<S, Gl3>(StatementId::POL, pol_circuit::<S>());
    let hash = HashConfig::of_suite::<S>();
    let lb = 1;
    // Queries enough that the combination dominates each round's sum.
    let f = folds(&inst, lb, &stir_params(3, 6, 0, &[]));
    let m = f.len() - 1;
    assert_eq!(m, 2);
    let t: Vec<usize> = vec![1000, 250, 100];
    let b = params::<S>(Batching::Independent, lb, t[0]);
    let bits = ext.modulus_bits() as f64;
    let shifts = |s: usize, regime: Regime| -> Vec<f64> {
        let stir = stir_params(3, 6, s, &t[1..]);
        let r = match regime {
            Regime::ProvenJb => {
                prover_b_stir::assess_stir_jb_at(&inst, &b, &stir, ext, &hash, 3, &vec![3; m])
                    .expect("assess")
            }
            _ => of(
                &prover_b_stir::assess_stir(&inst, &b, &stir, ext, &hash).expect("assess"),
                regime,
            )
            .clone(),
        };
        (1..=m)
            .map(|i| (-stir_term(&r, STIR_ROUND_LABEL, i)).exp2())
            .collect()
    };
    for s in [0, 1, 3] {
        let (udr, udr1) = (
            shifts(s, Regime::ProvenUdr),
            shifts(s + 1, Regime::ProvenUdr),
        );
        let (jb, jb1) = (shifts(s, Regime::ProvenJb), shifts(s + 1, Regime::ProvenJb));
        for i in 1..=m {
            let (n, _, d) = f[i];
            let count = (n - bits).exp2();
            let rel = |got: f64, want: f64| ((got - want) / want).abs() < 1e-6;
            assert!(rel(udr1[i - 1] - udr[i - 1], count), "UDR s {s} round {i}");
            let bc = (7.0 * 3.5f64.log2() + 2.0 * n - 3f64.log2() + 1.5 * (n - d) - bits).exp2();
            assert!(rel(jb1[i - 1] - jb[i - 1], bc), "JB s {s} round {i}");
        }
    }
}

/// STIR's terms are the same under both batchings (its combinations are
/// univariate in one challenge); the DEEP batch is credited as FRI's.
#[test]
fn stir_terms_independent_of_batching() {
    fn check<S: AirSuite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        let ext = ext_of::<S, EF>();
        let inst = instance::<S, EF>(StatementId::POL, pol_circuit::<S>());
        let hash = HashConfig::of_suite::<S>();
        let stir = stir_params(4, 6, 1, &[30]);
        let at = |batching| {
            prover_b_stir::assess_stir(&inst, &params::<S>(batching, 2, 50), &stir, ext, &hash)
                .expect("assess")
        };
        // Proven-JB at fixed multiplicities: the STARK-level terms, and so
        // the m_0 chosen, depend on the batching.
        let jb_at = |batching| {
            let b = params::<S>(batching, 2, 50);
            prover_b_stir::assess_stir_jb_at(&inst, &b, &stir, ext, &hash, 5, &[4]).expect("at m")
        };
        let (p, i) = (at(Batching::Powers), at(Batching::Independent));
        let (mut p, mut i) = (p, i);
        p[1] = jb_at(Batching::Powers);
        i[1] = jb_at(Batching::Independent);
        let dims = inst
            .dims_for(
                &params::<S>(Batching::Powers, 2, 50),
                &IoppChoice::Stir(stir.clone()),
                ext,
            )
            .expect("dims");
        for regime in Regime::ALL {
            let (p, i) = (of(&p, regime), of(&i, regime));
            assert_eq!(
                (p.m, &p.round_m),
                (i.m, &i.round_m),
                "{} {regime:?}",
                S::NAME
            );
            let stir_terms = |r: &Report| {
                r.terms
                    .iter()
                    .filter(|t| t.label.starts_with("stir-"))
                    .copied()
                    .collect::<Vec<_>>()
            };
            assert_eq!(stir_terms(p), stir_terms(i), "{} {regime:?}", S::NAME);
            assert_eq!(stir_terms(p).len(), 4, "fold, out-of-domain, round, final");
        }
        let (p, i) = (of(&p, Regime::ProvenUdr), of(&i, Regime::ProvenUdr));
        close(
            term(i, BATCH_LABEL) - term(p, BATCH_LABEL),
            ((dims.n_batched - 1) as f64).log2(),
            "the batch gains log2(N − 1)",
        );
    }
    check::<GlP2, Gl3>();
    check::<KbP2, Kb5>();
}

// ---------------------------------------------------------------------------
// The prover's refusals, budget and rounds.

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
    p: &StirParams,
) -> (Verdict, Option<ProofShape>)
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    match Prepared::<S, EF, Stir>::new(id, circuit, b.clone(), p.clone()) {
        Ok(p) => (Verdict::Accepted, Some(ProofShape::of(&p))),
        Err(ConfigError::LeakageBudget { .. }) => (Verdict::Budget, None),
        Err(ConfigError::Salt { .. }) => (Verdict::Salt, None),
        Err(_) => (Verdict::Other, None),
    }
}

fn calculator_verdict(inst: &Instance, b: &BParams, p: &StirParams, ext: Extension) -> Verdict {
    match prover_b::zk_terms_for(inst, b, &IoppChoice::Stir(p.clone()), ext) {
        Err(_) => Verdict::Other,
        Ok(z) if !z.budget_ok => Verdict::Budget,
        Ok(z) if !z.salts_ok => Verdict::Salt,
        Ok(_) => Verdict::Accepted,
    }
}

/// The calculator's derived sizes equal the prover's.
fn same_dims(inst: &Instance, b: &BParams, p: &StirParams, ext: Extension, shape: &ProofShape) {
    let d = inst
        .dims_for(b, &IoppChoice::Stir(p.clone()), ext)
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
        stir::tree_leaves(b, p, shape.log_degree)
    );
}

/// `t_1, …, t_M` for the configuration, each `t` but within `t_{i−1} + s <
/// d_i` when `fit`.
fn round_queries(log_degree: usize, p: &StirParams, lb: usize, t: usize, fit: bool) -> Vec<usize> {
    let r = stir::rounds(log_degree + lb, log_degree, p);
    (1..r.len())
        .map(|i| match r.get(i + 1) {
            Some(next) if fit => t
                .min((1usize << next.log_degree).saturating_sub(p.ood_samples + 1))
                .max(1),
            _ => t,
        })
        .collect()
}

/// The refusal grid of one suite and extension on the gate circuit
/// (`log2 T = 9`): every STIR check, the STARK layer's checks, the budget.
fn refusal_grid<S, EF>(seen: &mut [usize; 4]) -> usize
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
    let mut cases: Vec<(String, BParams, StirParams)> = Vec::new();
    // The configuration grid: folds, final lengths, samples, queries.
    for log_folding in [1, 2, 3, 4] {
        for log_final_len in [0, 3, ld - 1, ld] {
            for (s, t0) in [(0, 4), (2, 13)] {
                let p0 = stir_params(log_folding, log_final_len, s, &[]);
                let lb = 1 + (log_folding + log_final_len) % 3;
                let mut p = p0.clone();
                p.round_queries = round_queries(ld, &p0, lb, 6, true);
                let b = BParams {
                    batching: if s == 0 {
                        Batching::Powers
                    } else {
                        Batching::Independent
                    },
                    ..params::<S>(Batching::Powers, lb, t0)
                };
                cases.push((format!("k {log_folding} final {log_final_len} s {s}"), b, p));
            }
        }
    }
    let base_b = params::<S>(Batching::Independent, 2, 4);
    let base = {
        let p = stir_params(2, 1, 1, &[]);
        stir_params(2, 1, 1, &round_queries(ld, &p, 2, 5, true))
    };
    let with_b = |f: &dyn Fn(&mut BParams)| {
        let mut b = base_b.clone();
        f(&mut b);
        b
    };
    let with_p = |f: &dyn Fn(&mut StirParams)| {
        let mut p = base.clone();
        f(&mut p);
        p
    };
    let m = base.round_queries.len();
    let d1 = 1usize << stir::rounds(ld + 2, ld, &base)[1].log_degree;
    let named: Vec<(&str, BParams, StirParams)> = vec![
        ("baseline", base_b.clone(), base.clone()),
        (
            "log_folding 1",
            base_b.clone(),
            with_p(&|p| p.log_folding = 1),
        ),
        (
            "log_folding 0",
            base_b.clone(),
            with_p(&|p| p.log_folding = 0),
        ),
        (
            "fold above the degree",
            base_b.clone(),
            with_p(&|p| p.log_folding = ld + 1),
        ),
        (
            "fold above the LDE",
            base_b.clone(),
            with_p(&|p| p.log_folding = ld + 3),
        ),
        (
            "fold of 64 bits",
            base_b.clone(),
            with_p(&|p| p.log_folding = 64),
        ),
        (
            "log_first_folding 0",
            base_b.clone(),
            with_p(&|p| p.log_first_folding = 0),
        ),
        (
            "first fold of 64 bits",
            base_b.clone(),
            with_p(&|p| p.log_first_folding = 64),
        ),
        (
            "first fold above the LDE",
            base_b.clone(),
            with_p(&|p| p.log_first_folding = ld + 3),
        ),
        (
            "first fold and final length at the degree",
            base_b.clone(),
            first_fold(ld - 1, 2, 1, 1, &[]),
        ),
        (
            "first fold and final length at the degree, a count",
            base_b.clone(),
            first_fold(ld - 1, 2, 1, 1, &[3]),
        ),
        (
            "first fold of 2",
            base_b.clone(),
            first_fold(
                1,
                2,
                1,
                1,
                &round_queries(ld, &first_fold(1, 2, 1, 1, &[]), 2, 5, true),
            ),
        ),
        (
            "first fold of 16, later folds of 4",
            base_b.clone(),
            first_fold(
                4,
                2,
                1,
                1,
                &round_queries(ld, &first_fold(4, 2, 1, 1, &[]), 2, 5, true),
            ),
        ),
        ("M = 0", base_b.clone(), stir_params(4, ld - 4, 0, &[])),
        (
            "M = 0 with a count",
            base_b.clone(),
            stir_params(4, ld - 4, 0, &[3]),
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
            with_p(&|p| p.round_queries[0] = 0),
        ),
        (
            "t_M above 2^24",
            base_b.clone(),
            with_p(&|p| p.round_queries[m - 1] = (1 << 24) + 1),
        ),
        (
            "t_M at 2^24",
            base_b.clone(),
            with_p(&|p| p.round_queries[m - 1] = 1 << 24),
        ),
        (
            "t_0 + s = d_1",
            with_b(&|b| b.num_queries = d1 - 1),
            base.clone(),
        ),
        (
            "t_0 + s = d_1 − 1",
            with_b(&|b| b.num_queries = d1 - 2),
            base.clone(),
        ),
        ("s = d_1", base_b.clone(), with_p(&|p| p.ood_samples = d1)),
        (
            "s overflowing",
            base_b.clone(),
            with_p(&|p| p.ood_samples = usize::MAX),
        ),
        ("no query", with_b(&|b| b.num_queries = 0), base.clone()),
        (
            "queries above 2^24",
            with_b(&|b| b.num_queries = (1 << 24) + 1),
            base.clone(),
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
        (
            "LDE at the two-adicity, t_0 + s ≥ d_1",
            with_b(&|b| {
                b.log_blowup = two_adicity - ld;
                b.num_queries = d1;
            }),
            base.clone(),
        ),
        (
            "LDE at the two-adicity, over the budget",
            with_b(&|b| {
                b.log_blowup = two_adicity - ld;
                b.num_queries = 64;
            }),
            base.clone(),
        ),
        (
            "over the budget",
            with_b(&|b| b.num_queries = 64),
            base.clone(),
        ),
    ];
    for (what, b, p) in named {
        // The prover's LDE at its two-adicity re-derives the folds' queries.
        let p = if b.log_blowup + ld == two_adicity && p == base {
            let mut q = p.clone();
            q.round_queries = round_queries(ld, &q, b.log_blowup, 5, true);
            q
        } else {
            p
        };
        cases.push((what.to_string(), b, p));
    }
    for (what, b, p) in &cases {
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
            prover_b_stir::assess_stir(&inst, b, p, ext, &hash).is_err(),
            want == Verdict::Other,
            "{} {what}: assess_stir",
            S::NAME
        );
        if let Some(shape) = shape {
            same_dims(&inst, b, p, ext, &shape);
        }
        seen[want as usize] += 1;
    }
    cases.len()
}

#[test]
fn stir_refusals_agree_with_prover() {
    let mut seen = [0usize; 4];
    let mut n = 0;
    n += refusal_grid::<GlP2, Gl3>(&mut seen);
    n += refusal_grid::<GlP2, Gl5>(&mut seen);
    n += refusal_grid::<GlRpo, Gl3>(&mut seen);
    n += refusal_grid::<GlRpo, Gl5>(&mut seen);
    n += refusal_grid::<KbP2, Kb5>(&mut seen);
    n += refusal_grid::<KbP2, Kb8>(&mut seen);
    n += refusal_grid::<KbRpo, Kb5>(&mut seen);
    n += refusal_grid::<KbRpo, Kb8>(&mut seen);
    println!("{n} configurations: {seen:?} (accepted, budget, salt, other)");
    assert!(n >= 300, "{n} configurations");
    assert!(seen[Verdict::Accepted as usize] >= 80, "{seen:?}");
    assert!(seen[Verdict::Other as usize] >= 150, "{seen:?}");
    assert!(seen[Verdict::Budget as usize] >= 16, "{seen:?}");
}

/// 25 configurations around the leakage budget `2·(k + t_0·k_0) ≤ |H|` on
/// the gate circuit (`|H| = 2^8`).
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
    for (log_folding, log_final_len, s) in [(2, 0, 0), (2, 3, 1), (3, 2, 2), (4, 0, 1), (2, 1, 3)] {
        let k0 = 1usize << log_folding;
        let q_max = (h / 2 - ext.degree) / k0;
        for offset in [-2i64, -1, 0, 1, 3] {
            let q = (q_max as i64 + offset).max(1) as usize;
            let lb = 1 + count % 3;
            let p0 = stir_params(log_folding, log_final_len, s, &[]);
            let p = stir_params(
                log_folding,
                log_final_len,
                s,
                &round_queries(ld, &p0, lb, 7, true),
            );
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
fn stir_zk_budget_agrees_with_prover() {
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
    let b = params::<KbP2>(Batching::Independent, 2, 30);
    let p = stir_params(
        2,
        2,
        1,
        &round_queries(inst.log_degree(), &stir_params(2, 2, 1, &[]), 2, 20, true),
    );
    let z = prover_b::zk_terms_for(&inst, &b, &IoppChoice::Stir(p.clone()), ext).expect("terms");
    let d = inst
        .dims_for(&b, &IoppChoice::Stir(p.clone()), ext)
        .expect("dims");
    let input = 3u64 << d.log_leaves;
    let rounds: u64 = stir::tree_leaves(&b, &p, inst.log_degree())
        .iter()
        .map(|&l| l as u64)
        .sum();
    assert_eq!(d.private_leaves, input + rounds);
    assert_eq!(z.log2_leaves, ((input + rounds) as f64).log2());
    assert_eq!(d.revealed, 30 * 4, "n_D = t_0·k_0");
}

/// The calculator's rounds are STIR's (`stir::rounds`): one out-of-domain
/// and one shift term per round `1, …, M`, a multiplicity per round in
/// proven-JB, the round trees' leaves.
#[test]
fn stir_rounds_match_prover() {
    type S = KbP2;
    let ext = Extension::KB5;
    let inst = instance::<S, Kb5>(StatementId::POL, pol_circuit::<S>());
    let hash = HashConfig::of_suite::<S>();
    let ld = inst.log_degree();
    for (log_folding, log_final_len) in [(2, 0), (2, 5), (3, 2), (3, 6), (4, 0), (4, 6)] {
        for lb in [1, 3] {
            let p0 = stir_params(log_folding, log_final_len, 1, &[]);
            let p = stir_params(
                log_folding,
                log_final_len,
                1,
                &round_queries(ld, &p0, lb, 9, true),
            );
            let b = params::<S>(Batching::Independent, lb, 20);
            let rounds = stir::rounds(ld + lb, ld, &p);
            let m = rounds.len() - 1;
            assert_eq!(p.round_queries.len(), m);
            let reports = prover_b_stir::assess_stir(&inst, &b, &p, ext, &hash).expect("assess");
            for r in &reports {
                let of_label = |label: &str| {
                    r.terms
                        .iter()
                        .filter(|t| t.label == label)
                        .map(|t| t.round.expect("a round"))
                        .collect::<Vec<_>>()
                };
                assert_eq!(of_label(STIR_ROUND_LABEL), (1..=m).collect::<Vec<_>>());
                assert_eq!(of_label(STIR_OOD_LABEL), (1..=m).collect::<Vec<_>>());
                assert_eq!(of_label(STIR_FOLD_LABEL), vec![0]);
                assert_eq!(of_label(STIR_FINAL_LABEL), vec![m]);
                let want_m = if r.regime == Regime::ProvenJb { m } else { 0 };
                assert_eq!(r.round_m.len(), want_m, "{:?}", r.regime);
            }
            let d = inst
                .dims_for(&b, &IoppChoice::Stir(p.clone()), ext)
                .expect("dims");
            assert_eq!(
                d.iopp_tree_leaves,
                rounds[1..]
                    .iter()
                    .map(|r| 1usize << r.log_leaves())
                    .collect::<Vec<_>>()
            );
            assert_eq!(d.arity, 1 << rounds[0].log_fold, "k_0");
        }
    }
}

/// The first fold is its own parameter: with later folds of 16 to 64
/// coefficients and first folds of 2, 4 and 16, `ε_fold` (proven-UDR, no
/// grinding) is `(k_0 − 1)·(|L_0|/k_0)/|F|` at `k_0 = 2^{log_first_folding}`,
/// the input leaf arity is `k_0`, `n_D = t_0·k_0`, and the size model's
/// input leaves hold `k_0` rows: its input contents divided by `k_0` times
/// the expected distinct leaves are the same for every `k_0`.
#[test]
fn stir_first_fold_enters_fold_term_and_leaves() {
    type S = KbP2;
    let ext = Extension::KB5;
    let inst = instance::<S, Kb5>(StatementId::POL, pol_circuit::<S>());
    let hash = HashConfig::of_suite::<S>();
    let ld = inst.log_degree();
    let (lb, t0) = (3, 40);
    let bits = ext.modulus_bits() as f64;
    let mut per_row = Vec::new();
    for first in [1, 2, 4] {
        let p0 = first_fold(first, 4, 6, 0, &[]);
        let p = first_fold(first, 4, 6, 0, &round_queries(ld, &p0, lb, 20, true));
        let b = params::<S>(Batching::Independent, lb, t0);
        let rounds = stir::rounds(ld + lb, ld, &p);
        assert_eq!(rounds[0].log_fold, first);
        assert!(rounds[1..].iter().all(|r| r.log_fold <= 4));
        let reports = prover_b_stir::assess_stir(&inst, &b, &p, ext, &hash).expect("assess");
        let r = of(&reports, Regime::ProvenUdr);
        let k0 = (1usize << first) as f64;
        close(
            stir_term(r, STIR_FOLD_LABEL, 0),
            bits - (k0 - 1.0).log2() - (ld + lb - first) as f64,
            &format!("ε_fold at k_0 = {k0}"),
        );
        let d = inst
            .dims_for(&b, &IoppChoice::Stir(p.clone()), ext)
            .expect("dims");
        assert_eq!(d.arity, 1 << first, "a = k_0");
        assert_eq!(d.revealed, t0 << first, "n_D = t_0·k_0");
        assert_eq!(d.log_leaves, ld + lb - first, "|K|/k_0 input leaves");
        let z = prover_b::zk_terms_for(&inst, &b, &IoppChoice::Stir(p.clone()), ext).expect("zk");
        assert!(z.budget_ok);
        let size = prover_b_size::size_stir(&inst, &b, &p, ext, &hash).expect("size");
        let leaves = (d.log_leaves as f64).exp2();
        let distinct = leaves * (1.0 - (1.0 - 1.0 / leaves).powi(t0 as i32));
        per_row.push(size.input_values / (distinct * k0));
    }
    for w in per_row.windows(2) {
        assert!((w[0] - w[1]).abs() <= 1e-9 * w[0], "{per_row:?}");
    }
}

// ---------------------------------------------------------------------------
// The parameter search on the main matrix: a first fold of 2, later folds of
// 16, final length 64, cap 0, independent batching, query proof of work 16,
// every other site at most 16.

fn main_target(regime: Regime, log_blowup: usize) -> BStirTuneTarget {
    BStirTuneTarget {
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

/// A tuned main-matrix cell.
struct Cell {
    name: String,
    regime: Regime,
    log_blowup: usize,
    outcome: BTunedStir,
    bytes: Option<f64>,
    required: f64,
}

fn tune_cells<S: AirSuite, EF: BExt<S::F>>(out: &mut Vec<Cell>)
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
                let outcome = prover_b_stir::tune_stir(
                    &inst,
                    &main_target(regime, log_blowup),
                    ext,
                    &hash,
                    &zk,
                )
                .expect("tune");
                let bytes = match &outcome {
                    BTunedStir::Feasible { params, stir, .. } => Some(
                        prover_b_size::size_stir(&inst, params, stir, ext, &hash)
                            .expect("size")
                            .total(),
                    ),
                    BTunedStir::Infeasible { .. } => None,
                };
                out.push(Cell {
                    name: format!("{name} {} k={}", S::NAME, ext.degree),
                    regime,
                    log_blowup,
                    outcome,
                    bytes,
                    required,
                });
            }
        }
    }
}

fn main_cells() -> Vec<Cell> {
    let mut cells = Vec::new();
    tune_cells::<GlP2, Gl3>(&mut cells);
    tune_cells::<GlP2, Gl5>(&mut cells);
    tune_cells::<GlRpo, Gl3>(&mut cells);
    tune_cells::<GlRpo, Gl5>(&mut cells);
    tune_cells::<KbP2, Kb5>(&mut cells);
    tune_cells::<KbP2, Kb8>(&mut cells);
    tune_cells::<KbRpo, Kb5>(&mut cells);
    tune_cells::<KbRpo, Kb8>(&mut cells);
    tune_cells::<KbP2, Kb6>(&mut cells);
    tune_cells::<KbRpo, Kb6>(&mut cells);
    cells
}

/// Every main-matrix cell is feasible, with every term at the required
/// algebraic level and 128 composed bits, or refused with a reason.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: tunes 300 cells")]
fn stir_tuned_rows_reach_128() {
    let cells = main_cells();
    assert_eq!(cells.len(), 300);
    let mut feasible = 0;
    for c in &cells {
        let at = format!("{} {:?} lb{}", c.name, c.regime, c.log_blowup);
        match &c.outcome {
            BTunedStir::Feasible {
                params,
                stir,
                report,
            } => {
                feasible += 1;
                assert!(report.composed_bits >= 128.0 && report.passes_128, "{at}");
                assert!(report.zk.passes_128, "{at}");
                assert_eq!(report.regime, c.regime);
                for t in report
                    .terms
                    .iter()
                    .filter(|t| t.label != pq_security::COLLISION_LABEL)
                {
                    assert!(
                        t.bits >= c.required,
                        "{at}: {} {:?} {}",
                        t.label,
                        t.round,
                        t.bits
                    );
                }
                assert_eq!(params.pow.query, 16, "{at}");
                assert!(prover_b::grinding(&params.pow).max() <= 16, "{at}");
                assert_eq!(
                    (
                        stir.log_first_folding,
                        stir.log_folding,
                        stir.log_final_len,
                        params.cap_height
                    ),
                    (1, 4, 6, 0)
                );
                println!(
                    "TUNED {at}: {:.2} bits, s {}, t {:?}, pow {:?}, m {:?} {:?}, {:.0} bytes",
                    report.composed_bits,
                    stir.ood_samples,
                    core::iter::once(params.num_queries)
                        .chain(stir.round_queries.iter().copied())
                        .collect::<Vec<_>>(),
                    params.pow,
                    report.m,
                    report.round_m,
                    c.bytes.expect("a size")
                );
            }
            BTunedStir::Infeasible { reason } => {
                assert!(!reason.is_empty(), "{at}");
                println!("TUNED {at}: infeasible: {reason}");
            }
        }
    }
    assert!(feasible >= 150, "{feasible} feasible cells");
}

/// KB⁶ has a configuration with STIR in every regime on both KoalaBear
/// suites, at blowup 16 (PoL): it composes to 128 bits and the prover
/// accepts it.
#[test]
fn stir_tunes_kb6_in_every_regime() {
    fn check<S>()
    where
        S: AirSuite<F = KoalaBear>,
    {
        let hash = HashConfig::of_suite::<S>();
        let zk = ZkShape {
            salt_elems: salt::<S>(),
        };
        let inst = instance::<S, Kb6>(StatementId::POL, pol_circuit::<S>());
        for regime in Regime::ALL {
            let at = format!("{} {regime:?}", S::NAME);
            let target = main_target(regime, 4);
            let (params, stir, report) =
                match prover_b_stir::tune_stir(&inst, &target, Extension::KB6, &hash, &zk)
                    .expect("tune")
                {
                    BTunedStir::Feasible {
                        params,
                        stir,
                        report,
                    } => (params, stir, report),
                    BTunedStir::Infeasible { reason } => panic!("{at}: infeasible: {reason}"),
                };
            assert_eq!(report.regime, regime, "{at}");
            assert!(report.passes_128 && report.zk.passes_128, "{at}");
            let (verdict, _) =
                prover_verdict::<S, Kb6>(StatementId::POL, pol_circuit::<S>(), &params, &stir);
            assert_eq!(verdict, Verdict::Accepted, "{at}");
        }
    }
    check::<KbP2>();
    check::<KbRpo>();
}

/// The search takes the smallest `s`: 0 in proven-UDR and the conjectured
/// regime (list size 1), at least 1 in proven-JB, where one sample fewer
/// leaves an out-of-domain term below the target.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: tunes 75 cells")]
fn stir_tuner_takes_the_smallest_s() {
    fn check<S: AirSuite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        let ext = ext_of::<S, EF>();
        let hash = HashConfig::of_suite::<S>();
        let required = required_algebraic_bits(&hash.hash_term().expect("a hash term"));
        let zk = ZkShape {
            salt_elems: salt::<S>(),
        };
        let inst = instance::<S, EF>(StatementId::POL, pol_circuit::<S>());
        for regime in Regime::ALL {
            for log_blowup in 1..=5 {
                let at = format!("{} k={} {regime:?} lb{log_blowup}", S::NAME, ext.degree);
                let BTunedStir::Feasible {
                    params,
                    stir,
                    report,
                } = prover_b_stir::tune_stir(
                    &inst,
                    &main_target(regime, log_blowup),
                    ext,
                    &hash,
                    &zk,
                )
                .expect("tune")
                else {
                    continue;
                };
                let s = stir.ood_samples;
                if regime != Regime::ProvenJb {
                    assert_eq!(s, 0, "{at}");
                    continue;
                }
                assert!(s >= 1, "{at}");
                let fewer = StirParams {
                    ood_samples: s - 1,
                    ..stir.clone()
                };
                let r = prover_b_stir::assess_stir_jb_at(
                    &inst,
                    &params,
                    &fewer,
                    ext,
                    &hash,
                    report.m.expect("m_0"),
                    &report.round_m,
                )
                .expect("assess");
                let ood = r
                    .terms
                    .iter()
                    .filter(|t| t.label == STIR_OOD_LABEL)
                    .map(|t| t.bits)
                    .fold(f64::INFINITY, f64::min);
                assert!(
                    ood < required,
                    "{at}: s − 1 = {} passes ({ood:.2} bits)",
                    s - 1
                );
            }
        }
    }
    check::<GlP2, Gl3>();
    check::<GlRpo, Gl5>();
    check::<KbP2, Kb5>();
    check::<KbRpo, Kb8>();
    check::<KbRpo, Kb6>();
}

// ---------------------------------------------------------------------------
// The size model against real proofs.

fn measure<S, EF>(b: &BParams, p: &StirParams) -> (f64, f64, usize, usize)
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let ext = ext_of::<S, EF>();
    let hash = HashConfig::of_suite::<S>();
    let pol = BPol::<S, EF, Stir>::new(b.clone(), p.clone()).expect("configuration");
    let inst = Instance::from_shape(&ProofShape::of(pol.prepared()));
    let model = prover_b_size::size_stir(&inst, b, p, ext, &hash)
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
fn stir_size_model_within_1_5_percent() {
    println!(
        "{:<8} {:>3} {:>3} {:>4} {:>3} {:>16} {:>10} {:>10} {:>8} {:>8} {:>7}",
        "suite", "k_0", "k", "cap", "s", "t", "model", "mean", "min", "max", "err %"
    );
    // (field, log_first_folding, log_folding, cap, s): every fold equal,
    // then three first folds of 2.
    let mut configs = Vec::new();
    for field in [0, 1, 2] {
        for log_folding in [2, 3, 4] {
            for (cap, s) in [(0, 0), (2, 2)] {
                configs.push((field, log_folding, log_folding, cap, s));
            }
        }
    }
    configs.push((0, 1, 4, 0, 0));
    configs.push((1, 1, 4, 2, 2));
    configs.push((2, 1, 4, 2, 2));
    let mut worst = 0f64;
    for (field, first, log_folding, cap, s) in configs {
        let ld = 14;
        let p0 = first_fold(first, log_folding, 2, s, &[]);
        let p = first_fold(
            first,
            log_folding,
            2,
            s,
            &round_queries(ld, &p0, 2, 24, true),
        );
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
        let t: Vec<usize> = core::iter::once(b.num_queries)
            .chain(p.round_queries.iter().copied())
            .collect();
        println!(
            "{name:<8} {:>3} {:>3} {cap:>4} {s:>3} {:>16} {model:>10.0} {mean:>10.1} {min:>8} \
             {max:>8} {err:>7.3}",
            1 << first,
            1 << log_folding,
            format!("{t:?}")
        );
        worst = worst.max(err.abs());
    }
    assert!(worst <= 1.5, "worst model error {worst:.3} %");
}
