//! The calculator of prover B with its third candidate, WHIR (`pq-prover-b`,
//! spec §12.9; Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586): round-by-round
//! soundness ([`assess_whir`]), the parameter search ([`tune_whir`]); the
//! zero-knowledge terms are [`crate::prover_b::zk_terms_for`] and the proof
//! size [`crate::prover_b_size::size_whir`].
//!
//! **Shape and zero knowledge** ([`Instance::dims_for`]): as STIR's, with the
//! input leaf arity `2^{k_0}`, `n_D = t_0·2^{k_0}` (round 1's `t_0` shift
//! queries each open the input trees at the `2^{k_0}` points of one leaf),
//! the salt rule over every private leaf, WHIR's round trees
//! (`|L_i|/2^{k_i}` leaves each) included, and WHIR's own checks
//! ([`pq_prover_b::iopp::whir::check`], so the calculator refuses exactly
//! what WHIR refuses).
//!
//! **STARK-level terms** (ALI, DEEP, the opening batch, LogUp) are FRI's and
//! STIR's ([`crate::regimes`], [`crate::prover_b_stir`]). WHIR's own
//! combinations, its folds and its shift combination, are the powers of one
//! challenge by construction, so their terms are the same under both
//! batchings.
//!
//! **WHIR's terms** (2024/1586 Thm 5.2). Fold `i` (`0 ≤ i < M`) folds `f_i`
//! on `L_i`, of `m_i` variables, rate `ρ_i = 2^{m_i}/|L_i|`, by `k_i`
//! variables ([`pq_prover_b::iopp::whir::rounds`]); its codes are
//! `C^{(i,s)} = RS[F, L_i^{(2^s)}, m_i − s]`, `s = 1, …, k_i`, of length
//! `|L_i|/2^s` and rate `ρ_i`. `ℓ_i` is the list size at `δ_i` (the same for
//! every `s` of the round, the rate being the same), `|F|` is
//! `2^{⌊log2 |EF|⌋}`, floored as every term.
//!
//! - `whir-fold`, round `i` (site `commit`, which grinds before each
//!   `α_{i,s}`): `ε^fold_{i,s} = d·ℓ_i/|F| + err⋆(C^{(i,s)}, 2, δ_i)` with
//!   `d = d⋆ = 1` at `i = 0` (`ŵ_0 = 0`) and `d = 3` after; the term is the
//!   largest over `s = 1, …, k_i`.
//! - `whir-out-of-domain`, round `i ≥ 1` (no site: met by `s` alone):
//!   `ε^out_i = C(⌊ℓ_i⌋, 2)·(2^{m_i}/(|F| − |L_i| − |L_{i−1}|/2^{k_{i−1}} −
//!   s))^s`, 0 when `ℓ_i = 1` (spec §12.9, *Out-of-domain samples*, from
//!   Lemma 4.25).
//! - `whir-shift`, round `i ≥ 1` (site `commit`, which grinds before `γ_i`
//!   and the shift indices): `ε^shift_i = (1 − δ_{i−1})^{t_{i−1}} +
//!   ℓ_i·(t_{i−1} + s)/|F|` (the same derivation, item 4).
//! - `whir-final` (site `query`, [`Term::round`] `M`): `ε^fin = (1 −
//!   δ_{M−1})^{t_{M−1}}`.
//!
//! The level is the minimum over every term, the STARK-level ones included,
//! composed with the hash term ([`crate::composition`]). Each grind is
//! credited exactly ([`crate::pow::credit_bits`]) to the terms of its own
//! site (spec §12.9, *Grinding sites*).
//!
//! **Radii per regime** (Thm 5.2 holds for any `δ_1, …, δ_{M−1}` in range):
//!
//! - **Proven-UDR** (Corollary 4.11: bound `B⋆ = (1 + ρ)/2`, error
//!   `err⋆ = (ℓ − 1)·2^m/(ρ·|F|)`, i.e. `|L_i|/2^s` over `|F|` for
//!   `C^{(i,s)}`). Corollary 4.11 needs `δ < (1 − ρ)/2`, an open bound:
//!   `δ_0` is FRI's, `1 − (1 + ρ⁺)/2`, below it; `δ_i = (1 − ρ_i −
//!   1/|L_i|)/2` for `i ≥ 1`. The list size is 1, so `ε^out_i = 0`.
//! - **Proven-JB** (BCGM26, ePrint 2025/2051, Thm 9.2 with Lemma 9.3 and Def
//!   9.1: mutual correlated agreement up to the Johnson bound, WHIR's
//!   Conjecture 4.12, item 1, proved). At multiplicity `m′ ≥ 3`, `err⋆ =
//!   (m′ + ½)^7·n²/(3ρ^{3/2})/|F|` for `δ ≤ 1 − (1 + 1/(2m′))·√ρ` (the
//!   generator `(1, α)` is Thm 9.2's `d = 1`), `n = |L_i|/2^s`: BCIKS20's
//!   Johnson count's expression. `δ_0` is FRI's at the STARK's `m_0`, `δ_i =
//!   1 − √ρ_i·(1 + 1/(2m_i))`, and `ℓ_i = m_i/ρ_i` (2024/390 Thm 3.4 at `η =
//!   √ρ_i/(2m_i)`, as STIR's). WHIR's folds take BCGM26 on both fields; the
//!   STARK-level terms keep their field's bound (BCIKS20 on Goldilocks, DKT26
//!   on KoalaBear, whose report also gives the BCIKS20 level,
//!   [`Report::bciks20_bits`]). The multiplicities are chosen as STIR's, in
//!   round order, each `m_i` the largest whose round-`i` terms (`ε^out_i`,
//!   `ε^shift_i`, `ε^fold_i`) reach the target ([`Report::m`],
//!   [`Report::round_m`]); [`assess_whir_jb_at`] evaluates given ones.
//!
//!   Next to it, [`Report::bchks25_bits`]: the level with BCHKS25 (ePrint
//!   2025/2055, Thm 4.6; preprint, proof sketched) in place of BCGM26 for
//!   WHIR's folds, at the same radii, list sizes and multiplicities: for the
//!   line `u_0 + z·u_1` (`M = 1` in its statement), `|E| ≤ (2(μ + ½)^5 +
//!   3(μ + ½)·γρ)/(3ρ^{3/2})·n + (μ + ½)/√ρ`, `μ = max(⌈√ρ/(1 − √ρ − γ)⌉,
//!   3)`, with `n = |L_i|/2^s`, `ρ = (2^{m_i − s} − 1)/n` (its code
//!   `RS_k[F, D, k]` has dimension `k + 1`) and `γ = δ_i`; `err⋆ = |E|/|F|`.
//!   Where it does not apply (`ρ = 0`, or `γ ≥ 1 − √ρ`) the term is 0 bits.
//! - **Conjectured**, a random-words analogue of Thm 5.2 derived as STIR's
//!   ([`crate::prover_b_stir`]), not WHIR's: WHIR's conjectured setting rests
//!   on its Conjecture 4.12 up to capacity, which this calculator does not
//!   admit. The list size is 1 (`ε^out_i = 0`), the fold terms take the
//!   unique-decoding errors, and each query, shift or final, takes the
//!   random-words error `ρ′ + ρ′·log2(e/ρ′)/log2|F|` (DG25, ePrint
//!   2025/2010, §1.5), `ρ′` the rate of the code it queries: `ρ_{i−1}` for
//!   round `i`'s shift queries (round 1's is FRI's conjectured query term),
//!   `ρ_{M−1}` for the final ones. The report carries the conjectured label.
//!
//! **Parameter search** ([`tune_whir`]): STIR's ([`crate::prover_b_stir`],
//! *Parameter search*), with WHIR's terms: `s = 1, 2, …` (WHIR draws at least
//! one sample; more only in proven-JB, where the list size exceeds 1), the
//! STARK-level sites ground as FRI's search grinds them, `m_0` over the
//! admissible multiplicities, then for each round `i = 1, …, M − 1` the pair
//! `(m_i, t_{i−1})`, `t_{i−1}` the fewest shift queries with round `i`'s terms
//! at the target, at most `2^24` (unlike STIR's, not bounded by the round's
//! degree: WHIR has no quotient), `m_i` (proven-JB) the one minimising
//! `t_{i−1}` plus the queries its agreement alone would need next, then the
//! fewest final queries `t_{M−1}` at the query proof of work. The commit
//! grinding takes the most the cap allows, then less while no query is
//! added. The configuration found is confirmed by [`assess_whir`].

use p3_security::proximity::LDR_M_CAP;
use pq_prover_b::iopp::whir::{self, RoundDims, WhirParams};
use pq_prover_b::stark::{BParams, PowSites};

use crate::bciks20;
use crate::composition::{composed_bits, required_algebraic_bits};
use crate::hash::{HashConfig, HashTerm};
use crate::prover_b::{self, Dims, Instance, IoppChoice};
use crate::regimes::{
    Ctx, Evaluation, NO_ADMISSIBLE_M_LABEL, Report, Term, random_words_alpha, validate_instance,
};
use crate::zk::ZkTerms;
use crate::{Error, Extension, FriShape, JbBound, Regime};

mod tune;

pub use tune::{BTunedWhir, BWhirTuneTarget, tune_whir};

/// Label of a round's fold terms, `max_s ε^fold_{i,s}` ([`Term::round`] `i`).
pub const WHIR_FOLD_LABEL: &str = "whir-fold";
/// Label of a round's out-of-domain term, `ε^out_i` ([`Term::round`] `i`).
pub const WHIR_OOD_LABEL: &str = "whir-out-of-domain";
/// Label of a round's shift term, `ε^shift_i` ([`Term::round`] `i`).
pub const WHIR_SHIFT_LABEL: &str = "whir-shift";
/// Label of the final queries' term, `ε^fin` ([`Term::round`] `M`).
pub const WHIR_FINAL_LABEL: &str = "whir-final";

/// The mutual-correlated-agreement bound of WHIR's folds in proven-JB.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FoldBound {
    /// BCGM26 (ePrint 2025/2051, Thm 9.2): the reported figure.
    Bcgm26,
    /// BCHKS25 (ePrint 2025/2055, Thm 4.6): reported alongside.
    Bchks25,
}

/// `log2(Σ 2^{x_j})`.
fn log2_sum(xs: &[f64]) -> f64 {
    let hi = xs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    if hi.is_infinite() {
        return hi;
    }
    hi + xs.iter().map(|x| (x - hi).exp2()).sum::<f64>().log2()
}

/// `log2 |E|` of BCHKS25 Thm 4.6 for one line (module documentation): the
/// code of `2^log_n` points and degree below `2^log_d` (dimension
/// `2^log_d`, its `k = 2^log_d − 1`), at the radius `gamma`; `+∞` where the
/// theorem does not apply.
pub(crate) fn bchks25_log2(log_n: usize, log_d: usize, gamma: f64) -> f64 {
    bchks25_log2_at((log_n as f64).exp2(), (log_d as f64).exp2(), gamma)
}

/// [`bchks25_log2`] at a real length and dimension: `n` points and a code of
/// dimension `d` (its `k = d − 1`), which prover C's stages have as real
/// numbers.
pub(crate) fn bchks25_log2_at(n: f64, d: f64, gamma: f64) -> f64 {
    let rho = (d - 1.0) / n;
    if rho <= 0.0 {
        return f64::INFINITY;
    }
    let sr = rho.sqrt();
    let slack = 1.0 - sr - gamma;
    if gamma.is_nan() || gamma <= 0.0 || slack <= 0.0 {
        return f64::INFINITY;
    }
    let mu = (sr / slack).ceil().max(3.0) + 0.5;
    let e = (2.0 * mu.powi(5) + 3.0 * mu * gamma * rho) / (3.0 * rho.powf(1.5)) * n + mu / sr;
    e.log2()
}

/// WHIR's folds over a challenge field of `bits` (floored) bits.
#[derive(Clone)]
struct Folds {
    rounds: Vec<RoundDims>,
    bits: usize,
}

impl Folds {
    /// `M`.
    fn m(&self) -> usize {
        self.rounds.len()
    }

    /// `log2(1/ρ_i)`.
    fn log_inv_rate(&self, i: usize) -> usize {
        self.rounds[i].log_domain - self.rounds[i].log_degree
    }

    /// `ℓ_i` at the multiplicity `m` (proven-JB), 1 otherwise.
    fn list(&self, regime: Regime, i: usize, m: Option<usize>) -> f64 {
        match (regime, m) {
            (Regime::ProvenJb, Some(m)) => m as f64 * (self.log_inv_rate(i) as f64).exp2(),
            (Regime::ProvenJb, None) => panic!("proven-JB list sizes at a multiplicity"),
            _ => 1.0,
        }
    }

    /// `1 − δ_i` (`i ≥ 1`).
    fn alpha(&self, regime: Regime, i: usize, m: Option<usize>) -> f64 {
        let lir = self.log_inv_rate(i);
        let rho = (-(lir as f64)).exp2();
        match (regime, m) {
            (Regime::ProvenJb, Some(m)) => rho.sqrt() * (1.0 + 0.5 / m as f64),
            (Regime::ProvenJb, None) => panic!("proven-JB radii at a multiplicity"),
            (Regime::ProvenUdr, _) => {
                (1.0 + rho + (-(self.rounds[i].log_domain as f64)).exp2()) / 2.0
            }
            (Regime::Conjectured, _) => random_words_alpha(lir, self.bits),
        }
    }

    /// `log2(err⋆(C^{(i,s)}, 2, δ_i)·|F|)`, `alpha` the agreement `1 − δ_i`.
    fn err_log2(
        &self,
        regime: Regime,
        bound: FoldBound,
        i: usize,
        s: usize,
        m: Option<usize>,
        alpha: f64,
    ) -> f64 {
        let r = &self.rounds[i];
        match (regime, m, bound) {
            (Regime::ProvenJb, Some(m), FoldBound::Bcgm26) => {
                bciks20::count_log2(r.log_degree - s, self.log_inv_rate(i), m)
            }
            (Regime::ProvenJb, Some(_), FoldBound::Bchks25) => {
                bchks25_log2(r.log_domain - s, r.log_degree - s, 1.0 - alpha)
            }
            (Regime::ProvenJb, None, _) => panic!("proven-JB errors at a multiplicity"),
            _ => (r.log_domain - s) as f64,
        }
    }

    /// `max_s ε^fold_{i,s}` in bits at the agreement `alpha = 1 − δ_i`,
    /// `credit` the commit grinding's.
    fn fold_bits(
        &self,
        regime: Regime,
        bound: FoldBound,
        i: usize,
        m: Option<usize>,
        alpha: f64,
        credit: f64,
    ) -> f64 {
        let bits = self.bits as f64;
        let d: f64 = if i == 0 { 1.0 } else { 3.0 };
        let sumcheck = d.log2() + self.list(regime, i, m).log2() - bits;
        let eps = (1..=self.rounds[i].log_fold)
            .map(|s| {
                log2_sum(&[
                    sumcheck,
                    self.err_log2(regime, bound, i, s, m, alpha) - bits,
                ])
            })
            .fold(f64::NEG_INFINITY, f64::max);
        (-eps).max(0.0) + credit
    }

    /// `ε^out_i` in bits (`+∞` at list size 1).
    fn ood_bits(&self, regime: Regime, i: usize, m: Option<usize>, s: usize) -> f64 {
        let list = self.list(regime, i, m);
        if list < 2.0 {
            return f64::INFINITY;
        }
        let (r, prev) = (&self.rounds[i], &self.rounds[i - 1]);
        let pairs = (list.floor() * (list.floor() - 1.0) / 2.0).log2();
        let excluded = (r.log_domain as f64).exp2() + (prev.log_leaves() as f64).exp2() + s as f64;
        let denominator =
            self.bits as f64 + (-excluded * (-(self.bits as f64)).exp2()).ln_1p() / 2f64.ln();
        (s as f64 * (denominator - r.log_degree as f64) - pairs).max(0.0)
    }

    /// `ε^shift_i` in bits for `t` shift queries at the agreement `alpha` of
    /// round `i − 1`.
    #[allow(clippy::too_many_arguments)]
    fn shift_bits(
        &self,
        regime: Regime,
        i: usize,
        alpha: f64,
        t: usize,
        s: usize,
        m: Option<usize>,
        credit: f64,
    ) -> f64 {
        if alpha.is_nan() || alpha >= 1.0 {
            return 0.0;
        }
        let eps = log2_sum(&[
            t as f64 * alpha.log2(),
            self.list(regime, i, m).log2() + ((t + s) as f64).log2() - self.bits as f64,
        ]);
        (-eps).max(0.0) + credit
    }

    /// The commit witnesses of a proof: `k_0`, then `1 + k_i` per round.
    fn commit_sites(&self) -> usize {
        self.rounds[0].log_fold
            + self.rounds[1..]
                .iter()
                .map(|r| 1 + r.log_fold)
                .sum::<usize>()
    }
}

/// `ε^fin` in bits: `t` final queries at the agreement `alpha`.
fn final_bits(alpha: f64, t: usize, credit: f64) -> f64 {
    if alpha.is_nan() || alpha >= 1.0 {
        return 0.0;
    }
    -(t as f64) * alpha.log2() + credit
}

fn term(label: &'static str, bits: f64, grinding: usize, round: usize) -> Term {
    Term {
        label,
        bits,
        grinding,
        round: Some(round),
    }
}

/// One configuration's soundness context: the STARK-level terms' and
/// WHIR's folds.
struct Config<'a> {
    ctx: Ctx,
    folds: Folds,
    /// `t_0, …, t_{M−1}`.
    t: Vec<usize>,
    s: usize,
    pow: &'a PowSites,
}

impl Config<'_> {
    /// Every term of `regime` at the multiplicities `m0` and `round_m`
    /// (proven-JB) on `bound`, WHIR's folds on `fold`.
    fn terms(
        &self,
        regime: Regime,
        bound: JbBound,
        fold: FoldBound,
        m0: Option<usize>,
        round_m: &[usize],
    ) -> Vec<Term> {
        let ctx = &self.ctx;
        let f = &self.folds;
        let m_of = |i: usize| (regime == Regime::ProvenJb).then(|| round_m[i - 1]);
        let (commit, query) = (ctx.credit(self.pow.commit), ctx.credit(self.pow.query));
        let mut terms = ctx.stark_terms(regime, m0, bound);
        let alpha0 = ctx.input_alpha(regime, m0);
        let fold0 = alpha0.map_or(0.0, |a| f.fold_bits(regime, fold, 0, m0, a, commit));
        terms.push(term(WHIR_FOLD_LABEL, fold0, self.pow.commit, 0));
        let mut alpha = alpha0.unwrap_or(1.0);
        for i in 1..f.m() {
            let m = m_of(i);
            terms.push(term(WHIR_OOD_LABEL, f.ood_bits(regime, i, m, self.s), 0, i));
            let shift = f.shift_bits(regime, i, alpha, self.t[i - 1], self.s, m, commit);
            terms.push(term(WHIR_SHIFT_LABEL, shift, self.pow.commit, i));
            alpha = f.alpha(regime, i, m);
            let fold_i = f.fold_bits(regime, fold, i, m, alpha, commit);
            terms.push(term(WHIR_FOLD_LABEL, fold_i, self.pow.commit, i));
        }
        let last = f.m();
        terms.push(term(
            WHIR_FINAL_LABEL,
            final_bits(alpha, self.t[last - 1], query),
            self.pow.query,
            last,
        ));
        terms
    }

    /// The proven-JB multiplicities on `bound`, in round order (module
    /// documentation): `None` when no `m_0` is admissible.
    fn pick(&self, bound: JbBound, required: f64) -> Option<(usize, Vec<usize>)> {
        let ctx = &self.ctx;
        let f = &self.folds;
        let regime = Regime::ProvenJb;
        let commit = ctx.credit(self.pow.commit);
        let candidates = ctx.jb_candidates();
        let ok0 = |m: usize| {
            ctx.input_alpha(regime, Some(m)).is_some_and(|a| {
                f.fold_bits(regime, FoldBound::Bcgm26, 0, Some(m), a, commit) >= required
            }) && ctx
                .stark_terms(regime, Some(m), bound)
                .iter()
                .all(|t| t.bits >= required)
        };
        if candidates.is_empty() {
            return None;
        }
        let m0 =
            largest(*candidates.start(), *candidates.end(), ok0).unwrap_or(*candidates.start());
        let mut alpha = ctx.input_alpha(regime, Some(m0)).unwrap_or(1.0);
        let mut round_m = Vec::with_capacity(f.m().saturating_sub(1));
        for i in 1..f.m() {
            let ok = |m: usize| {
                let next = f.alpha(regime, i, Some(m));
                f.ood_bits(regime, i, Some(m), self.s) >= required
                    && f.shift_bits(regime, i, alpha, self.t[i - 1], self.s, Some(m), commit)
                        >= required
                    && f.fold_bits(regime, FoldBound::Bcgm26, i, Some(m), next, commit) >= required
            };
            let m = largest(3, LDR_M_CAP, ok).unwrap_or(3);
            alpha = f.alpha(regime, i, Some(m));
            round_m.push(m);
        }
        Some((m0, round_m))
    }

    /// The minimum over the terms at the multiplicities [`Self::pick`]
    /// finds on `bound` (0 without an admissible `m_0`).
    fn best_jb_bits(&self, bound: JbBound, required: f64) -> f64 {
        self.pick(bound, required).map_or(0.0, |(m0, round_m)| {
            min_bits(&self.terms(
                Regime::ProvenJb,
                bound,
                FoldBound::Bcgm26,
                Some(m0),
                &round_m,
            ))
        })
    }
}

/// The largest `x ∈ [lo, hi]` with `ok(x)`, for an `ok` that holds on an
/// initial segment; `None` if `ok(lo)` fails (or the range is empty).
fn largest(lo: usize, hi: usize, ok: impl Fn(usize) -> bool) -> Option<usize> {
    if lo > hi || !ok(lo) {
        return None;
    }
    let (mut lo, mut hi) = (lo, hi);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if ok(mid) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    Some(lo)
}

fn min_bits(terms: &[Term]) -> f64 {
    terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min)
}

/// The soundness context of `params` and `whir` (checked by
/// [`Instance::dims_for`]), with the hash and ZK terms.
fn context<'a>(
    instance: &Instance,
    params: &'a BParams,
    whir: &WhirParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<(Config<'a>, HashTerm, ZkTerms), Error> {
    let hash_term = prover_b::hash_term(hash, ext)?;
    let dims = instance.dims_for(params, &IoppChoice::Whir(whir.clone()), ext)?;
    let zk = prover_b::zk_of(instance, &dims, params, ext);
    let shape = instance.shape(&dims);
    validate_instance(&shape)?;
    let config = Config {
        ctx: ctx_of(&shape, &dims, params, whir, ext),
        folds: Folds {
            rounds: whir::rounds(dims.log_lde, dims.log_degree, whir),
            bits: ext.modulus_bits(),
        },
        t: whir.round_queries.clone(),
        s: whir.ood_samples,
        pow: &params.pow,
    };
    Ok((config, hash_term, zk))
}

/// The shared calculator's context of the STARK-level terms (one height:
/// no multi-height penalty).
fn ctx_of(
    shape: &crate::Instance,
    dims: &Dims,
    params: &BParams,
    whir: &WhirParams,
    ext: Extension,
) -> Ctx {
    let fs = FriShape {
        log_blowup: params.log_blowup,
        num_queries: params.num_queries,
        log_folding_factor: whir.log_folding,
        log_final_poly_len: whir.log_final_len,
        cap_height: params.cap_height,
        grinding: prover_b::grinding(&params.pow),
    };
    Ctx::with(shape, &fs, ext, dims.n_batched, params.batching, true)
}

/// A report of `regime` at the given multiplicities.
fn report(
    c: &Config<'_>,
    regime: Regime,
    jb: Option<(usize, Vec<usize>)>,
    ext: Extension,
    hash: &HashTerm,
    zk: &ZkTerms,
) -> Report {
    let bound = JbBound::for_field(ext.field);
    let required = required_algebraic_bits(hash);
    let bciks20_bits = (regime == Regime::ProvenJb && bound == JbBound::Dkt26CurveExtension)
        .then(|| composed_bits(c.best_jb_bits(JbBound::Bciks20Curves, required), hash));
    let (m, round_m, terms, bchks25_bits) = match (regime, jb) {
        (Regime::ProvenJb, Some((m0, round_m))) => {
            let terms = c.terms(regime, bound, FoldBound::Bcgm26, Some(m0), &round_m);
            let alongside = c.terms(regime, bound, FoldBound::Bchks25, Some(m0), &round_m);
            let bchks25 = composed_bits(min_bits(&alongside), hash);
            (Some(m0), round_m, terms, Some(bchks25))
        }
        (Regime::ProvenJb, None) => (
            None,
            Vec::new(),
            vec![Term {
                label: NO_ADMISSIBLE_M_LABEL,
                bits: 0.0,
                grinding: 0,
                round: None,
            }],
            None,
        ),
        _ => (
            None,
            Vec::new(),
            c.terms(regime, bound, FoldBound::Bcgm26, None, &[]),
            None,
        ),
    };
    let at = Evaluation {
        regime,
        field: ext.field,
        m,
        bciks20_bits,
        round_m,
        bchks25_bits,
    };
    Report::new(at, terms, c.ctx.grinding(), hash, zk)
}

/// Assesses one configuration of prover B with WHIR: a [`Report`] per
/// regime, in [`Regime::ALL`]'s order, each with the zero-knowledge terms;
/// proven-JB at the multiplicities chosen in round order (module
/// documentation), with the BCHKS25 level alongside.
///
/// # Errors
///
/// [`Error::NoHashTerm`] as [`crate::assess`]; [`Error::InvalidShape`] for
/// a configuration the prover refuses ([`Instance::dims_for`]).
pub fn assess_whir(
    instance: &Instance,
    params: &BParams,
    whir: &WhirParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<Vec<Report>, Error> {
    let (c, hash_term, zk) = context(instance, params, whir, ext, hash)?;
    let required = required_algebraic_bits(&hash_term);
    Ok(Regime::ALL
        .into_iter()
        .map(|regime| {
            let jb = (regime == Regime::ProvenJb)
                .then(|| c.pick(JbBound::for_field(ext.field), required))
                .flatten();
            report(&c, regime, jb, ext, &hash_term, &zk)
        })
        .collect())
}

/// The proven-JB report of one configuration at the multiplicities `m0`
/// (the STARK's and fold 0's) and `round_m` (`m_1, …, m_{M−1}`), rather
/// than at the ones [`assess_whir`] chooses.
///
/// # Errors
///
/// As [`assess_whir`], and [`Error::InvalidShape`] for an `m0` outside the
/// admissible range, `round_m` not of length `M − 1` or an `m_i` outside
/// `[3, 1000]`.
pub fn assess_whir_jb_at(
    instance: &Instance,
    params: &BParams,
    whir: &WhirParams,
    ext: Extension,
    hash: &HashConfig,
    m0: usize,
    round_m: &[usize],
) -> Result<Report, Error> {
    let (c, hash_term, zk) = context(instance, params, whir, ext, hash)?;
    let fail = |why: String| Err(Error::InvalidShape(why));
    if !c.ctx.jb_candidates().contains(&m0) {
        return fail(format!(
            "multiplicity {m0} outside the admissible {:?}",
            c.ctx.jb_candidates()
        ));
    }
    let rounds = c.folds.m() - 1;
    if round_m.len() != rounds || round_m.iter().any(|m| !(3..=LDR_M_CAP).contains(m)) {
        return fail(format!(
            "round multiplicities {round_m:?}: {rounds} of them, each in [3, {LDR_M_CAP}]"
        ));
    }
    Ok(report(
        &c,
        Regime::ProvenJb,
        Some((m0, round_m.to_vec())),
        ext,
        &hash_term,
        &zk,
    ))
}
