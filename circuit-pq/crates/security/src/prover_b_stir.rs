//! The calculator of prover B with its second candidate, STIR (`pq-prover-b`,
//! spec §12.8; Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/390): round-by-round
//! soundness ([`assess_stir`]), the parameter search ([`tune_stir`]); the
//! zero-knowledge terms are [`crate::prover_b::zk_terms_for`] and the proof
//! size [`crate::prover_b_size::size_stir`].
//!
//! **Shape and zero knowledge** ([`Instance::dims_for`]): as FRI's, with the
//! input leaf arity `k_0 = 2^{log_first_folding}`, `n_D = t_0·k_0` (round
//! 1's `t_0` shift queries each open the input trees at the `k_0` points of
//! one leaf), the salt rule over every private leaf, STIR's round trees
//! (`|L_i|/k_i` leaves each) included, and STIR's own checks
//! ([`pq_prover_b::iopp::stir::check`], so the calculator refuses exactly
//! what STIR refuses).
//!
//! **STARK-level terms** (ALI, DEEP, the opening batch, LogUp) are FRI's
//! ([`crate::regimes`]): with independent batching the constraint
//! combination and the DEEP batch are credited by BCIKS20's correlated
//! agreement over affine spaces (ePrint 2020/654, Thm 1.6), except on
//! KoalaBear's proven-JB, where DKT26 counts lines and curves only. STIR's own
//! combinations, its folds (2024/390 Def 4.8) and its degree correction (Def
//! 4.12), are univariate in one challenge by construction, so Thm 1.6 does
//! not apply to them: their terms are the same under both batchings.
//!
//! **STIR's terms** (2024/390 Lemma 5.4). Fold `i` (`0 ≤ i ≤ M`) tests the
//! degree `d_i` on `L_i`, rate `ρ_i = d_i/|L_i|`, and folds by `k_i`
//! ([`pq_prover_b::iopp::stir::rounds`]). `count(d, ρ)` is
//! [`proximity_count_log2`]'s count for the code of degree `d` and rate
//! `ρ`, so that an `ℓ`-term combination costs `(ℓ − 1)·count/|F|` (2024/390
//! Thm 4.1's `err⋆`); `|F|` is `2^{⌊log2 |EF|⌋}`, floored as every term.
//!
//! - `stir-fold` (site `commit`): `ε_fold = (k_0 − 1)·count(d_0/k_0, ρ_0)/|F|`
//!   at `δ_0` (Lemma 4.9 with Thm 4.1: the folded code has degree
//!   `d_0/k_0` and rate `ρ_0`).
//! - `stir-out-of-domain`, round `i` (no site: met by `s` alone):
//!   `ε_out_i = C(⌊ℓ_i⌋, 2)·(d_i/(|F| − |L_i| − |L_{i−1}|/k_{i−1} − s))^s`,
//!   Lemma 4.5's first bound (0 when `ℓ_i = 1`). A sample in `L_i`, in
//!   `L_{i−1}^{k_{i−1}}` or equal to an earlier sample of the round is drawn
//!   again (spec §12.8), so each sample is uniform over at least that many
//!   points.
//! - `stir-round`, round `i` (site `commit`, which grinds before the round's
//!   message): `ε_shift_i = (1 − δ_{i−1})^{t_{i−1}} + (t_{i−1} + s)·count(d_i,
//!   ρ_i)/|F| + (k_i − 1)·count(d_i/k_i, ρ_i)/|F|`. The middle term charges
//!   `t_{i−1} + s` counts: the degree correction of the quotient by `G_i`,
//!   `|G_i| ≤ t_{i−1} + s`, combines `|G_i| + 1` functions (Lemma 4.13,
//!   `m·(d⋆ + 1) − Σ d_j`), one more than Lemma 5.4 as printed charges.
//! - `stir-final` (site `query`): `ε_fin = (1 − δ_M)^{t_M}`.
//!
//! The level is the minimum over every term, the STARK-level ones included,
//! composed with the hash term ([`crate::composition`]). Each grind is
//! credited exactly ([`crate::pow::credit_bits`]); `commit` credits
//! `ε_fold` and each whole `ε_shift_i`.
//!
//! **Radii per regime** (Lemma 5.4 holds for any `δ_1, …, δ_M` in range):
//!
//! - **Proven-UDR.** `δ_0` is FRI's, `1 − (1 + ρ⁺)/2`; `δ_i = (1 − ρ_i)/2`
//!   for `i ≥ 1`: Thm 4.1's first branch is closed at `(1 − ρ)/2`, and unique
//!   decoding holds below `(1 − ρ + 1/|L|)/2`, so `ℓ_i = 1` and `ε_out_i = 0`.
//!   `count = |L|` (Thm 4.1, unique decoding).
//! - **Proven-JB.** `δ_0` is FRI's at the STARK's multiplicity `m_0`
//!   (which also sets the STARK-level list size); `δ_i = 1 −
//!   √ρ_i·(1 + 1/(2m_i))`, and the list size is Thm 3.4's `1/(2η_i√ρ_i)` at
//!   `η_i = √ρ_i/(2m_i)`, i.e. `ℓ_i = m_i/ρ_i` (larger than BCIKS20's
//!   `(m + ½)/√ρ`, so conservative). `count` is BCIKS20's Johnson count
//!   (2020/654 Thm 5.1) on Goldilocks, DKT26's on KoalaBear, whose report
//!   also gives the BCIKS20 level ([`Report::bciks20_bits`]). The
//!   multiplicities are chosen in round order: `m_0` the largest admissible
//!   one whose STARK-level terms and `ε_fold` reach the target, then each
//!   `m_i ∈ [3, 1000]` the largest whose round-`i` terms (`ε_out_i`,
//!   `ε_shift_i`) reach it, which leaves the next round's queries the
//!   smallest agreement; where none reaches it, the smallest. The report
//!   gives them ([`Report::m`], [`Report::round_m`]);
//!   [`assess_stir_jb_at`] evaluates given ones.
//! - **Conjectured**, a random-words analogue of Lemma 5.4 derived by us,
//!   not STIR's: STIR's own conjectured setting rests on its Conjecture 5.6,
//!   a capacity-type list and proximity conjecture this calculator does not
//!   admit. Here the list size is 1 (`ε_out_i = 0`), the fold and
//!   combination terms take the unique-decoding counts, and each query, shift
//!   or final, takes the random-words error `ρ′ + ρ′·log2(e/ρ′)/log2|F|`
//!   (DG25, ePrint 2025/2010, §1.5), `ρ′` the rate of the code it queries:
//!   `ρ_{i−1}` for round `i`'s shift queries (round 1's is FRI's conjectured
//!   query term), `ρ_M` for the final ones. The report carries the conjectured label.
//!
//! **Parameter search** ([`tune_stir`]). The out-of-domain samples `s` are
//! the smallest that make every round pass: `s = 0, 1, 2, …`, and for each a
//! pass in round order. The STARK-level sites are ground as FRI's search
//! grinds them; `m_0` is searched over the admissible multiplicities; then
//! for each round `i` the pair `(m_i, t_{i−1})`, `t_{i−1}` the fewest shift
//! queries with round `i`'s terms at the target, `m_i` (proven-JB) the one
//! minimising `t_{i−1}` plus the queries its agreement alone would need next;
//! then the fewest final queries `t_M` at the query proof of work. The
//! commit site grinds before every shift-query phase, so, as the queries come
//! first, it takes the most grinding the cap allows, then less while no
//! query is added. At most 8 samples are tried, and no multiplicity beyond
//! the one whose agreement no longer saves a query. The configuration found
//! is confirmed by [`assess_stir`].

use p3_security::proximity::LDR_M_CAP;
use pq_prover_b::iopp::stir::{self, RoundDims, StirParams};
use pq_prover_b::stark::{BParams, PowSites};

use crate::composition::{composed_bits, required_algebraic_bits};
use crate::hash::{HashConfig, HashTerm};
use crate::prover_b::{self, Dims, Instance, IoppChoice};
use crate::regimes::{
    Ctx, Evaluation, NO_ADMISSIBLE_M_LABEL, Report, Term, proximity_count_log2, random_words_alpha,
    validate_instance,
};
use crate::zk::ZkTerms;
use crate::{Error, Extension, FriShape, JbBound, Regime};

mod tune;

pub use tune::{BStirTuneTarget, BTunedStir, tune_stir};

/// Label of STIR's initial fold term, `ε_fold`.
pub const STIR_FOLD_LABEL: &str = "stir-fold";
/// Label of a round's out-of-domain term, `ε_out_i` ([`Term::round`] `i`).
pub const STIR_OOD_LABEL: &str = "stir-out-of-domain";
/// Label of a round's shift term, `ε_shift_i` ([`Term::round`] `i`).
pub const STIR_ROUND_LABEL: &str = "stir-round";
/// Label of the final queries' term, `ε_fin` ([`Term::round`] `M`).
pub const STIR_FINAL_LABEL: &str = "stir-final";

/// `log2(Σ 2^{x_j})`.
fn log2_sum(xs: &[f64]) -> f64 {
    let hi = xs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    if hi.is_infinite() {
        return hi;
    }
    hi + xs.iter().map(|x| (x - hi).exp2()).sum::<f64>().log2()
}

/// STIR's folds over a challenge field of `bits` (floored) bits.
#[derive(Clone)]
struct Folds {
    folds: Vec<RoundDims>,
    bits: usize,
}

impl Folds {
    /// `M`.
    fn m(&self) -> usize {
        self.folds.len() - 1
    }

    /// `log2(1/ρ_i)`.
    fn log_inv_rate(&self, i: usize) -> usize {
        self.folds[i].log_n - self.folds[i].log_degree
    }

    /// `count(d_i, ρ_i)`, or `count(d_i/k_i, ρ_i)` when `folded`.
    fn count(
        &self,
        regime: Regime,
        bound: JbBound,
        i: usize,
        folded: bool,
        m: Option<usize>,
    ) -> f64 {
        let f = &self.folds[i];
        let log_d = f.log_degree - if folded { f.log_fold } else { 0 };
        proximity_count_log2(regime, bound, log_d, self.log_inv_rate(i), m)
    }

    /// `1 − δ_i` (`i ≥ 1`).
    fn alpha(&self, regime: Regime, i: usize, m: Option<usize>) -> f64 {
        let lir = self.log_inv_rate(i);
        let rho = (-(lir as f64)).exp2();
        match (regime, m) {
            (Regime::ProvenJb, Some(m)) => rho.sqrt() * (1.0 + 0.5 / m as f64),
            (Regime::ProvenJb, None) => panic!("proven-JB radii at a multiplicity"),
            (Regime::ProvenUdr, _) => (1.0 + rho) / 2.0,
            (Regime::Conjectured, _) => random_words_alpha(lir, self.bits),
        }
    }

    /// `ε_fold` in bits, `credit` the commit grinding's.
    fn fold_bits(&self, regime: Regime, bound: JbBound, m: Option<usize>, credit: f64) -> f64 {
        let k = (self.folds[0].log_fold as f64).exp2();
        let bits = self.bits as f64 - (k - 1.0).log2() - self.count(regime, bound, 0, true, m);
        bits.max(0.0) + credit
    }

    /// `ε_out_i` in bits (`+∞` at list size 1).
    fn ood_bits(&self, regime: Regime, i: usize, m: Option<usize>, s: usize) -> f64 {
        let list = match (regime, m) {
            (Regime::ProvenJb, Some(m)) => m as f64 * (self.log_inv_rate(i) as f64).exp2(),
            _ => 1.0,
        };
        if list < 2.0 {
            return f64::INFINITY;
        }
        let (f, prev) = (&self.folds[i], &self.folds[i - 1]);
        let pairs = (list * (list - 1.0) / 2.0).log2();
        let excluded = (f.log_n as f64).exp2() + (prev.log_leaves() as f64).exp2() + s as f64;
        let denominator =
            self.bits as f64 + (-excluded * (-(self.bits as f64)).exp2()).ln_1p() / 2f64.ln();
        (s as f64 * (denominator - f.log_degree as f64) - pairs).max(0.0)
    }

    /// `ε_shift_i` in bits for `t` shift queries at the agreement `alpha`
    /// of round `i − 1`.
    #[allow(clippy::too_many_arguments)]
    fn round_bits(
        &self,
        regime: Regime,
        bound: JbBound,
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
        let bits = self.bits as f64;
        let k = (self.folds[i].log_fold as f64).exp2();
        let eps = log2_sum(&[
            t as f64 * alpha.log2(),
            ((t + s) as f64).log2() + self.count(regime, bound, i, false, m) - bits,
            (k - 1.0).log2() + self.count(regime, bound, i, true, m) - bits,
        ]);
        (-eps).max(0.0) + credit
    }
}

/// `ε_fin` in bits: `t` final queries at the agreement `alpha`.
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
/// STIR's folds.
struct Config<'a> {
    ctx: Ctx,
    folds: Folds,
    /// `t_0, …, t_M`.
    t: Vec<usize>,
    s: usize,
    pow: &'a PowSites,
}

impl Config<'_> {
    /// Every term of `regime` at the multiplicities `m0` and `round_m`
    /// (proven-JB) on `bound`.
    fn terms(
        &self,
        regime: Regime,
        bound: JbBound,
        m0: Option<usize>,
        round_m: &[usize],
    ) -> Vec<Term> {
        let ctx = &self.ctx;
        let m_of = |i: usize| (regime == Regime::ProvenJb).then(|| round_m[i - 1]);
        let (commit, query) = (ctx.credit(self.pow.commit), ctx.credit(self.pow.query));
        let mut terms = ctx.stark_terms(regime, m0, bound);
        let alpha0 = ctx.input_alpha(regime, m0);
        let fold = alpha0.map_or(0.0, |_| self.folds.fold_bits(regime, bound, m0, commit));
        terms.push(term(STIR_FOLD_LABEL, fold, self.pow.commit, 0));
        let mut alpha = alpha0.unwrap_or(1.0);
        for i in 1..=self.folds.m() {
            let m = m_of(i);
            let ood = self.folds.ood_bits(regime, i, m, self.s);
            terms.push(term(STIR_OOD_LABEL, ood, 0, i));
            let shift =
                self.folds
                    .round_bits(regime, bound, i, alpha, self.t[i - 1], self.s, m, commit);
            terms.push(term(STIR_ROUND_LABEL, shift, self.pow.commit, i));
            alpha = self.folds.alpha(regime, i, m);
        }
        let m = self.folds.m();
        terms.push(term(
            STIR_FINAL_LABEL,
            final_bits(alpha, self.t[m], query),
            self.pow.query,
            m,
        ));
        terms
    }

    /// The proven-JB multiplicities on `bound`, in round order (module
    /// documentation): `None` when no `m_0` is admissible.
    fn pick(&self, bound: JbBound, required: f64) -> Option<(usize, Vec<usize>)> {
        let ctx = &self.ctx;
        let regime = Regime::ProvenJb;
        let commit = ctx.credit(self.pow.commit);
        let candidates = ctx.jb_candidates();
        let ok0 = |m: usize| {
            ctx.input_alpha(regime, Some(m)).is_some()
                && self.folds.fold_bits(regime, bound, Some(m), commit) >= required
                && ctx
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
        let mut round_m = Vec::with_capacity(self.folds.m());
        for i in 1..=self.folds.m() {
            let ok = |m: usize| {
                self.folds.ood_bits(regime, i, Some(m), self.s) >= required
                    && self.folds.round_bits(
                        regime,
                        bound,
                        i,
                        alpha,
                        self.t[i - 1],
                        self.s,
                        Some(m),
                        commit,
                    ) >= required
            };
            let m = largest(3, LDR_M_CAP, ok).unwrap_or(3);
            alpha = self.folds.alpha(regime, i, Some(m));
            round_m.push(m);
        }
        Some((m0, round_m))
    }

    /// The minimum over the terms at the multiplicities [`Self::pick`]
    /// finds on `bound` (0 without an admissible `m_0`).
    fn best_jb_bits(&self, bound: JbBound, required: f64) -> f64 {
        self.pick(bound, required).map_or(0.0, |(m0, round_m)| {
            min_bits(&self.terms(Regime::ProvenJb, bound, Some(m0), &round_m))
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

/// `t_0, …, t_M` of a configuration.
fn queries(params: &BParams, stir: &StirParams) -> Vec<usize> {
    core::iter::once(params.num_queries)
        .chain(stir.round_queries.iter().copied())
        .collect()
}

/// The soundness context of `params` and `stir` (checked by
/// [`Instance::dims_for`] into `dims`), with the hash and ZK terms.
fn context<'a>(
    instance: &Instance,
    params: &'a BParams,
    stir: &StirParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<(Config<'a>, HashTerm, ZkTerms), Error> {
    let hash_term = prover_b::hash_term(hash, ext)?;
    let dims = instance.dims_for(params, &IoppChoice::Stir(stir.clone()), ext)?;
    let zk = prover_b::zk_of(instance, &dims, params, ext);
    let shape = instance.shape(&dims);
    validate_instance(&shape)?;
    let stir_ctx = Config {
        ctx: ctx_of(&shape, &dims, params, stir, ext),
        folds: Folds {
            folds: stir::rounds(dims.log_lde, dims.log_degree, stir),
            bits: ext.modulus_bits(),
        },
        t: queries(params, stir),
        s: stir.ood_samples,
        pow: &params.pow,
    };
    Ok((stir_ctx, hash_term, zk))
}

/// The shared calculator's context of the STARK-level terms (one height:
/// no multi-height penalty).
fn ctx_of(
    shape: &crate::Instance,
    dims: &Dims,
    params: &BParams,
    stir: &StirParams,
    ext: Extension,
) -> Ctx {
    let fs = FriShape {
        log_blowup: params.log_blowup,
        num_queries: params.num_queries,
        log_folding_factor: stir.log_folding,
        log_final_poly_len: stir.log_final_len,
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
    let (m, round_m, terms) = match (regime, jb) {
        (Regime::ProvenJb, Some((m0, round_m))) => {
            let terms = c.terms(regime, bound, Some(m0), &round_m);
            (Some(m0), round_m, terms)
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
        ),
        _ => (None, Vec::new(), c.terms(regime, bound, None, &[])),
    };
    let at = Evaluation {
        regime,
        field: ext.field,
        m,
        bciks20_bits,
        round_m,
        bchks25_bits: None,
    };
    Report::new(at, terms, c.ctx.grinding(), hash, zk)
}

/// Assesses one configuration of prover B with STIR: a [`Report`] per
/// regime, in [`Regime::ALL`]'s order, each with the zero-knowledge terms;
/// proven-JB at the multiplicities chosen in round order (module
/// documentation).
///
/// # Errors
///
/// [`Error::NoHashTerm`] as [`crate::assess`]; [`Error::InvalidShape`] for
/// a configuration the prover refuses ([`Instance::dims_for`]).
pub fn assess_stir(
    instance: &Instance,
    params: &BParams,
    stir: &StirParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<Vec<Report>, Error> {
    let (c, hash_term, zk) = context(instance, params, stir, ext, hash)?;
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
/// (the STARK's and round 0's) and `round_m` (`m_1, …, m_M`), rather than
/// at the ones [`assess_stir`] chooses.
///
/// # Errors
///
/// As [`assess_stir`], and [`Error::InvalidShape`] for an `m0` outside the
/// admissible range, `round_m` not of length `M` or an `m_i` outside
/// `[3, 1000]`.
pub fn assess_stir_jb_at(
    instance: &Instance,
    params: &BParams,
    stir: &StirParams,
    ext: Extension,
    hash: &HashConfig,
    m0: usize,
    round_m: &[usize],
) -> Result<Report, Error> {
    let (c, hash_term, zk) = context(instance, params, stir, ext, hash)?;
    let fail = |why: String| Err(Error::InvalidShape(why));
    if !c.ctx.jb_candidates().contains(&m0) {
        return fail(format!(
            "multiplicity {m0} outside the admissible {:?}",
            c.ctx.jb_candidates()
        ));
    }
    if round_m.len() != c.folds.m() || round_m.iter().any(|m| !(3..=LDR_M_CAP).contains(m)) {
        return fail(format!(
            "round multiplicities {round_m:?}: {} of them, each in [3, {LDR_M_CAP}]",
            c.folds.m()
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
