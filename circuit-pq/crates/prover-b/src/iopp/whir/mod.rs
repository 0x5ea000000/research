//! WHIR, the third candidate of prover B (spec §12.9; Arnon, Chiesa, Fenzi,
//! Yogev, ePrint 2024/1586, Construction 5.1 on the unconstrained
//! Reed–Solomon code of Definition 4.5, `CRS[F, L, m, 0, 0] = RS[F, L, m]`).
//!
//! - [`WhirParams`]: the first fold's and the later folds' log-arity, the
//!   final polynomial's length, the out-of-domain samples and the query
//!   counts `t_0, …, t_{M−1}` (`iopp_params` of §12.2).
//! - [`rounds`]: each fold's domain, tested degree and arity: the first
//!   fold `k_0`, then FRI's [`fold_schedule`] of the rest; [`domain`]: the
//!   domain `L_i` of round `i`, half of `L_{i−1}` and disjoint from its
//!   fold.
//! - [`check`] and [`check_for`]: WHIR's configuration checks, which the
//!   calculator also calls.
//! - [`input_leaf_arity`], [`revealed_functionals`], [`tree_leaves`] and
//!   [`config_elems_u64`]: WHIR's side of the IOPP contract (§12.6).
//! - [`weight`]: the weight `W_i` and `pow`; [`sumcheck`]: the sumcheck
//!   rounds and the fold in coefficient form. The out-of-domain samples are
//!   STIR's sampler ([`crate::iopp::stir::ood`]) with WHIR's excluded set;
//!   the coset folds are `iopp::fold`'s, one challenge per binary fold.

use p3_field::{PrimeField64, TwoAdicField};
use p3_koala_bear::KoalaBear;

use crate::iopp::fri::fold_schedule;
use crate::stark::BParams;
use crate::transcript::KB_MAX_INDEX_BITS;
use crate::{ConfigError, Coset, ntt};

pub mod sumcheck;
pub mod weight;

/// WHIR's parameters (spec §12.9; `iopp_params` of §12.2, in this order:
/// [`config_elems_u64`]). `t_0` is also [`BParams::num_queries`], which
/// bounds the input trees' openings (§12.4); [`check`] refuses any other.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WhirParams {
    /// `k_0 ≥ 1`, the first fold's log-arity: the input trees' leaves hold
    /// `2^{k_0}` rows.
    pub log_first_folding: usize,
    /// `k ≥ 1`, the later folds' log-arity (the last fold may be smaller).
    pub log_folding: usize,
    /// `log2` of the final polynomial's coefficient count.
    pub log_final_len: usize,
    /// `s ≥ 1`, the out-of-domain samples of each round (Lemma 4.25).
    pub ood_samples: usize,
    /// `t_0, …, t_{M−1}`: `t_{i−1}` shift queries of round `i` (`i < M`),
    /// and `t_{M−1}` final queries.
    pub round_queries: Vec<usize>,
}

/// The WHIR candidate (spec §12.9).
#[derive(Clone, Copy, Debug, Default)]
pub struct Whir;

/// The largest query count `t_i` and out-of-domain count `s`: far below `p`
/// on both fields, so that no two configurations share a binding (spec
/// §12.2).
pub const MAX_QUERIES: usize = 1 << 24;

/// Fold `i` of a WHIR proof (`0 ≤ i < M`): its domain `L_i`, the degree
/// bound of the function it folds, and its log-arity `k_i`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RoundDims {
    /// `log2 |L_i| = log2 |K| − i`.
    pub log_domain: usize,
    /// `log2 d_i = log_degree − Σ_{j<i} k_j`: `m_i`, the variables of the
    /// round's multilinear view.
    pub log_degree: usize,
    /// `k_i`, the fold's log-arity (round `i`'s leaves hold `2^{k_i}` rows).
    pub log_fold: usize,
}

impl RoundDims {
    /// `log2` of round `i`'s leaf count, `|L_i|/2^{k_i}`: the bits of its
    /// query indices.
    pub const fn log_leaves(&self) -> usize {
        self.log_domain - self.log_fold
    }
}

/// The folds of `p` on an LDE coset of `2^log_lde` points for the tested
/// degree `2^log_degree` (spec §12.9, *Rounds*): `M` entries, entry `i` for
/// `L_i`. Fold 0 has `k_0 = log_first_folding`; folds `1, …, M − 1` are
/// FRI's [`fold_schedule`] of the remaining degree `2^{log_degree − k_0}`
/// down to `2^{log_final_len}` with `log_arity = log_folding`: full but
/// possibly the last. Empty if `log_first_folding = 0`, `log_folding = 0`,
/// `log_first_folding + log_final_len > log_degree` or `log_lde < M`
/// (configurations [`check`] refuses).
pub fn rounds(log_lde: usize, log_degree: usize, p: &WhirParams) -> Vec<RoundDims> {
    let fits = p
        .log_first_folding
        .checked_add(p.log_final_len)
        .is_some_and(|x| x <= log_degree);
    if p.log_first_folding == 0 || p.log_folding == 0 || !fits {
        return Vec::new();
    }
    let k0 = p.log_first_folding;
    let folds: Vec<usize> = core::iter::once(k0)
        .chain(fold_schedule(
            log_degree - k0,
            p.log_folding,
            p.log_final_len,
        ))
        .collect();
    if folds.len() > log_lde {
        return Vec::new();
    }
    let mut log_d = log_degree;
    folds
        .into_iter()
        .enumerate()
        .map(|(i, r)| {
            let dims = RoundDims {
                log_domain: log_lde - i,
                log_degree: log_d,
                log_fold: r,
            };
            log_d -= r;
            dims
        })
        .collect()
}

/// The domain `L_i` (spec §12.9, *Domains*): `L_0 = K`, the LDE coset of
/// `2^log_lde` points shifted by [`ntt::default_shift`]; for `i ≥ 1`, `L_i
/// = s_i·⟨ω_{N_i}⟩` with `N_i = N_{i−1}/2`, `ω_{N_i} = ω_{N_{i−1}}²` and
/// `s_i = s_{i−1}^{2^{k_{i−1}}}·ω_{N_{i−1}}`, disjoint from
/// `L_{i−1}^{2^{k_{i−1}}}`. STIR's domains (§12.8), with WHIR's folds.
///
/// # Panics
///
/// If `i ≥ 1` and `rounds` has no entry `i`.
pub fn domain<F: TwoAdicField>(log_lde: usize, i: usize, rounds: &[RoundDims]) -> Coset<F> {
    assert!(
        i == 0 || i < rounds.len(),
        "WHIR has no domain L_{i} with {} folds",
        rounds.len()
    );
    let shift = rounds[..i].iter().fold(ntt::default_shift::<F>(), |s, r| {
        s.exp_power_of_2(r.log_fold) * F::two_adic_generator(r.log_domain)
    });
    Coset::new(log_lde - i, shift)
}

/// `x < 2^log`, without overflow.
fn below_pow2(x: usize, log: usize) -> bool {
    log >= usize::BITS as usize || x < 1 << log
}

/// `2^log`, `None` if it does not fit.
fn pow2(log: usize) -> Option<usize> {
    u32::try_from(log).ok().and_then(|l| 1usize.checked_shl(l))
}

/// WHIR's own configuration checks (spec §12.9, *Parameters and refusals*)
/// for the tested degree `2^log_degree` on an LDE coset of `2^log_lde`
/// points, in this order: `k_0 ≥ 1`; `k ≥ 1`; `k ≤ log_degree`;
/// `log_final_len ≤ log_degree`; `k_0 + log_final_len ≤ log_degree` (the
/// first fold fits); `log_lde = log_degree + log_blowup` and `log_lde >
/// log_degree`; `1 ≤ s ≤ 2^24`; `M` query counts, each in `1..=2^24`; `t_0
/// = num_queries`; and `t_{i−1} + s < d_i` in every round `i = 1, …, M −
/// 1`. The checks that depend on the field are [`check_for`]'s.
///
/// # Errors
///
/// [`ConfigError::Iopp`] for the first check that fails.
pub fn check(
    b: &BParams,
    p: &WhirParams,
    log_degree: usize,
    log_lde: usize,
) -> Result<(), ConfigError> {
    if p.log_first_folding == 0 {
        return Err(ConfigError::Iopp(
            "WHIR's log_first_folding must be at least 1",
        ));
    }
    if p.log_folding == 0 {
        return Err(ConfigError::Iopp("WHIR's log_folding must be at least 1"));
    }
    if p.log_folding > log_degree {
        return Err(ConfigError::Iopp(
            "WHIR's fold arity exceeds the tested degree",
        ));
    }
    if p.log_final_len > log_degree {
        return Err(ConfigError::Iopp(
            "WHIR's final polynomial exceeds the tested degree",
        ));
    }
    // log_final_len ≤ log_degree: no underflow.
    if p.log_first_folding > log_degree - p.log_final_len {
        return Err(ConfigError::Iopp(
            "WHIR's first fold must fit: log_first_folding + log_final_len at most log_degree",
        ));
    }
    if log_degree.checked_add(b.log_blowup) != Some(log_lde) {
        return Err(ConfigError::Iopp(
            "WHIR's LDE coset must have 2^{log_degree + log_blowup} points",
        ));
    }
    if log_lde <= log_degree {
        return Err(ConfigError::Iopp(
            "WHIR's domains need an LDE coset larger than the tested degree",
        ));
    }
    if p.ood_samples == 0 {
        return Err(ConfigError::Iopp(
            "WHIR needs at least one out-of-domain sample per round",
        ));
    }
    if p.ood_samples > MAX_QUERIES {
        return Err(ConfigError::Iopp(
            "WHIR's out-of-domain samples must be at most 2^24",
        ));
    }
    let rounds = rounds(log_lde, log_degree, p);
    // M ≥ 1 after the checks above (every fold is at least 1 and M ≤
    // log_degree < log_lde); kept so that a change to them fails closed.
    let m = rounds.len();
    if m == 0 {
        return Err(ConfigError::Iopp("WHIR needs at least one fold"));
    }
    if p.round_queries.len() != m {
        return Err(ConfigError::Iopp(
            "WHIR's round_queries must hold one count per fold",
        ));
    }
    let t = &p.round_queries;
    if t.contains(&0) {
        return Err(ConfigError::Iopp("WHIR's query counts must be at least 1"));
    }
    if t.iter().any(|&t| t > MAX_QUERIES) {
        return Err(ConfigError::Iopp(
            "WHIR's query counts must be at most 2^24",
        ));
    }
    if t[0] != b.num_queries {
        return Err(ConfigError::Iopp(
            "WHIR's t_0 must equal num_queries, the input trees' opening bound",
        ));
    }
    for i in 1..m {
        // t, s ≤ 2^24: no overflow.
        if !below_pow2(t[i - 1] + p.ood_samples, rounds[i].log_degree) {
            return Err(ConfigError::Iopp(
                "WHIR needs t_{i-1} + s below d_i in every round",
            ));
        }
    }
    Ok(())
}

/// [`check`], then the checks that depend on the base field `F`: every
/// domain within `F`'s two-adicity, and on KoalaBear every tree's query
/// indices, the input trees' and the round trees', of at most 24 bits
/// (spec §12.6). Since KoalaBear's two-adicity is 24, the second follows
/// from the first; it is kept so that the rule stands alone.
///
/// # Errors
///
/// [`ConfigError::Iopp`] for [`check`]'s refusals, [`ConfigError::Domain`]
/// for the field's.
pub fn check_for<F: TwoAdicField + PrimeField64>(
    b: &BParams,
    p: &WhirParams,
    log_degree: usize,
    log_lde: usize,
) -> Result<(), ConfigError> {
    check(b, p, log_degree, log_lde)?;
    if log_lde > F::TWO_ADICITY {
        return Err(ConfigError::Domain {
            what: "LDE coset",
            log_size: log_lde,
            max: F::TWO_ADICITY,
        });
    }
    if F::ORDER_U64 == KoalaBear::ORDER_U64 {
        let bits = rounds(log_lde, log_degree, p)
            .iter()
            .map(RoundDims::log_leaves)
            .max()
            .unwrap_or(0);
        if bits > KB_MAX_INDEX_BITS {
            return Err(ConfigError::Domain {
                what: "query indices",
                log_size: bits,
                max: KB_MAX_INDEX_BITS,
            });
        }
    }
    Ok(())
}

/// The input leaf arity `a = 2^{k_0}` (spec §12.9, *The IOPP contract*).
/// `0` if it does not fit (refused by the STARK layer's configuration).
pub fn input_leaf_arity(p: &WhirParams) -> usize {
    pow2(p.log_first_folding).unwrap_or(0)
}

/// `n_D = t_0·2^{k_0}` (spec §12.6, §12.9): round 1's `t_0` shift queries
/// each open the input trees at the `2^{k_0}` points of one leaf, and no
/// other query reaches them. `t_0` is the larger of `round_queries[0]` and
/// `num_queries`, equal in every configuration [`check`] accepts, so that
/// the bound holds for any other too. Saturates at `usize::MAX`.
pub fn revealed_functionals(b: &BParams, p: &WhirParams, _log_degree: usize) -> usize {
    let t0 = p
        .round_queries
        .first()
        .map_or(b.num_queries, |&t| t.max(b.num_queries));
    pow2(p.log_first_folding).map_or(usize::MAX, |k| t0.saturating_mul(k))
}

/// The leaf count `|L_i|/2^{k_i}` of each round tree, `i = 1, …, M − 1`
/// (spec §12.9, *Commitments*; the salt rule D4 counts them).
pub fn tree_leaves(b: &BParams, p: &WhirParams, log_degree: usize) -> Vec<usize> {
    let Some(log_lde) = log_degree.checked_add(b.log_blowup) else {
        return Vec::new();
    };
    rounds(log_lde, log_degree, p)
        .iter()
        .skip(1)
        .map(|r| pow2(r.log_leaves()).unwrap_or(usize::MAX))
        .collect()
}

/// The configuration elements (`iopp_params` of §12.2): `[k_0, k,
/// log_final_len, s, t_0, …, t_{M−1}]`, `n_iopp = 4 + M`.
pub fn config_elems_u64(p: &WhirParams) -> Vec<u64> {
    [
        p.log_first_folding,
        p.log_folding,
        p.log_final_len,
        p.ood_samples,
    ]
    .into_iter()
    .chain(p.round_queries.iter().copied())
    .map(|x| x as u64)
    .collect()
}
