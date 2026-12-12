//! STIR, the second candidate of prover B (spec §12.8; Arnon, Chiesa,
//! Fenzi, Yogev, ePrint 2024/390, Construction 5.2 with Remark 5.3).
//!
//! - [`StirParams`]: the fold arity, the final polynomial's length, the
//!   out-of-domain samples and the query counts of rounds `1, …, M`
//!   (`iopp_params` of §12.2).
//! - [`rounds`]: each fold's domain size, arity and tested degree, from
//!   FRI's [`fold_schedule`]; [`domain`]: the domain `L_i` of round `i`.
//! - [`check`]: STIR's configuration checks, which the calculator also
//!   calls.
//! - [`input_leaf_arity`], [`revealed_functionals`], [`tree_leaves`] and
//!   [`config_elems_u64`]: STIR's side of the IOPP contract (§12.6).
//! - [`poly`]: the polynomial fold, quotient and degree correction, and the
//!   verifier's virtual value; [`ood`]: the out-of-domain samples. The coset
//!   fold is FRI's (`iopp::fold`).
//! - [`Stir`]: the candidate.

use p3_field::TwoAdicField;

use crate::iopp::fri::fold_schedule;
use crate::stark::BParams;
use crate::{ConfigError, Coset, ntt};

pub mod ood;
pub mod poly;

/// STIR's parameters (spec §12.8; `iopp_params` of §12.2, in this order:
/// [`config_elems_u64`]). `t_0`, round 1's shift queries, is
/// [`BParams::num_queries`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StirParams {
    /// `log2` of the full folds' arity `k` (at least 2).
    pub log_folding: usize,
    /// `log2` of the final polynomial's coefficient count.
    pub log_final_len: usize,
    /// `s`, the out-of-domain samples of each round.
    pub ood_samples: usize,
    /// `t_1, …, t_M`: `t_i` (`i < M`) shift queries of round `i + 1`, `t_M`
    /// final queries.
    pub round_queries: Vec<usize>,
}

/// The STIR candidate (spec §12.8).
#[derive(Clone, Copy, Debug, Default)]
pub struct Stir;

/// The largest query count `t_i`: far below `p` on both fields, so that no
/// two configurations share a binding (spec §12.2).
pub const MAX_QUERIES: usize = 1 << 24;

/// Fold `i` of a STIR proof (`0 ≤ i ≤ M`): its domain `L_i`, its arity
/// `k_i` and the degree `d_i` it tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RoundDims {
    /// `log2 |L_i| = log2 |K| − i`.
    pub log_n: usize,
    /// `r_i = log2 k_i`, the fold's log-arity (round `i`'s leaves' rows).
    pub log_fold: usize,
    /// `log2 d_i = log_degree − Σ_{j<i} r_j`.
    pub log_degree: usize,
}

impl RoundDims {
    /// `log2` of round `i`'s tree's leaves: `|L_i| / k_i` coset leaves.
    pub const fn log_leaves(&self) -> usize {
        self.log_n - self.log_fold
    }

    /// The tree's cap height `c'_i = min(c, log2(|L_i| / k_i))` for the
    /// configured `cap_height` `c` (spec §12.3).
    pub fn cap_height(&self, cap_height: usize) -> usize {
        cap_height.min(self.log_leaves())
    }
}

/// The folds of `p` on an LDE coset of `2^log_lde` points for the tested
/// degree `2^log_degree` (spec §12.8, *Rounds*): `M + 1` entries, entry `i`
/// for `L_i`, from FRI's [`fold_schedule`] with `log_arity = log_folding`.
/// Empty if `log_folding < 2` or `log_final_len ≥ log_degree`
/// (configurations [`check`] refuses).
///
/// # Panics
///
/// If `log_lde < M` (a configuration [`check`] refuses: it needs `log_lde >
/// log_degree`).
pub fn rounds(log_lde: usize, log_degree: usize, p: &StirParams) -> Vec<RoundDims> {
    if p.log_folding < 2 {
        return Vec::new();
    }
    let mut log_d = log_degree;
    fold_schedule(log_degree, p.log_folding, p.log_final_len)
        .into_iter()
        .enumerate()
        .map(|(i, r)| {
            let dims = RoundDims {
                log_n: log_lde - i,
                log_fold: r,
                log_degree: log_d,
            };
            log_d -= r;
            dims
        })
        .collect()
}

/// The domain `L_i` (spec §12.8, *Domains*): `L_0 = K`, the LDE coset of
/// `2^log_lde` points shifted by [`ntt::default_shift`]; for `i ≥ 1`, `L_i
/// = s_i·⟨ω_{N_i}⟩` with `N_i = N_{i−1}/2`, `ω_{N_i} = ω_{N_{i−1}}²` and
/// `s_i = s_{i−1}^{k_{i−1}}·ω_{N_{i−1}}`, disjoint from `L_{i−1}^{k_{i−1}}`.
///
/// # Panics
///
/// If `i ≥ 1` and `rounds` has no entry `i`.
pub fn domain<F: TwoAdicField>(log_lde: usize, i: usize, rounds: &[RoundDims]) -> Coset<F> {
    assert!(
        i == 0 || i < rounds.len(),
        "STIR has no domain L_{i} with {} folds",
        rounds.len()
    );
    let shift = rounds[..i].iter().fold(ntt::default_shift::<F>(), |s, r| {
        s.exp_power_of_2(r.log_fold) * F::two_adic_generator(r.log_n)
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

/// STIR's own configuration checks (spec §12.8, *Configuration checks*) for
/// the tested degree `2^log_degree` on an LDE coset of `2^log_lde` points:
/// `log_folding ≥ 2`; `log_folding ≤ log_degree`; `log_final_len <
/// log_degree`; `log_lde > log_degree`; at least one round; `M` round
/// queries; every `t_i` (`t_0` = `num_queries`) in `1..=2^24`; and
/// `t_{i−1} + s < d_i` for every round `i` (ePrint 2024/390, Lemma 4.4's
/// `|G_i| < d_i`). The calculator calls it.
///
/// # Errors
///
/// [`ConfigError::Iopp`] for the first check that fails.
pub fn check(
    b: &BParams,
    p: &StirParams,
    log_degree: usize,
    log_lde: usize,
) -> Result<(), ConfigError> {
    if p.log_folding < 2 {
        return Err(ConfigError::Iopp("STIR's log_folding must be at least 2"));
    }
    if p.log_folding > log_degree {
        return Err(ConfigError::Iopp(
            "STIR's fold arity exceeds the tested degree",
        ));
    }
    if p.log_final_len >= log_degree {
        return Err(ConfigError::Iopp(
            "STIR folds at least once: log_final_len below log_degree",
        ));
    }
    if log_lde <= log_degree {
        return Err(ConfigError::Iopp(
            "STIR's domains need an LDE coset larger than the tested degree",
        ));
    }
    let rounds = rounds(log_lde, log_degree, p);
    let m = rounds.len() - 1;
    if m == 0 {
        return Err(ConfigError::Iopp(
            "STIR needs at least one round: M = 0 is one FRI fold",
        ));
    }
    if p.round_queries.len() != m {
        return Err(ConfigError::Iopp(
            "STIR's round_queries must hold one count per round",
        ));
    }
    let t: Vec<usize> = core::iter::once(b.num_queries)
        .chain(p.round_queries.iter().copied())
        .collect();
    if t.contains(&0) {
        return Err(ConfigError::Iopp("STIR's query counts must be at least 1"));
    }
    if t.iter().any(|&t| t > MAX_QUERIES) {
        return Err(ConfigError::Iopp(
            "STIR's query counts must be at most 2^24",
        ));
    }
    for i in 1..=m {
        let g = t[i - 1].checked_add(p.ood_samples);
        if !g.is_some_and(|g| below_pow2(g, rounds[i].log_degree)) {
            return Err(ConfigError::Iopp(
                "STIR needs t_{i-1} + s below d_i in every round",
            ));
        }
    }
    Ok(())
}

/// The input leaf arity `a = k_0 = 2^{log_folding}` (spec §12.8, *The IOPP
/// contract*): every configuration [`check`] accepts has a full first fold.
/// `0` if it does not fit (refused by the STARK layer's configuration).
pub fn input_leaf_arity(p: &StirParams) -> usize {
    pow2(p.log_folding).unwrap_or(0)
}

/// `n_D = t_0·k_0` (spec §12.6, §12.8): round 1's `t_0` shift queries each
/// open the input trees at the `k_0` points of one leaf. Saturates at
/// `usize::MAX`.
pub fn revealed_functionals(b: &BParams, p: &StirParams, _log_degree: usize) -> usize {
    pow2(p.log_folding).map_or(usize::MAX, |k| b.num_queries.saturating_mul(k))
}

/// The leaf count `|L_i|/k_i` of each round tree, `i = 1, …, M` (spec §12.8,
/// *Commitments*; the salt rule D4 counts them).
pub fn tree_leaves(b: &BParams, p: &StirParams, log_degree: usize) -> Vec<usize> {
    rounds(log_degree + b.log_blowup, log_degree, p)
        .iter()
        .skip(1)
        .map(|r| 1 << r.log_leaves())
        .collect()
}

/// The configuration elements (`iopp_params` of §12.2): `[log_folding,
/// log_final_len, ood_samples, t_1, …, t_M]`, `n_iopp = 3 + M`.
pub fn config_elems_u64(p: &StirParams) -> Vec<u64> {
    [p.log_folding, p.log_final_len, p.ood_samples]
        .into_iter()
        .chain(p.round_queries.iter().copied())
        .map(|x| x as u64)
        .collect()
}
