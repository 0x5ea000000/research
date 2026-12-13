//! STIR, the second candidate of prover B (spec §12.8; Arnon, Chiesa,
//! Fenzi, Yogev, ePrint 2024/390, Construction 5.2 with Remark 5.3).
//!
//! - [`StirParams`]: the first fold's arity, the later folds' arity, the
//!   final polynomial's length, the out-of-domain samples and the query
//!   counts of rounds `1, …, M` (`iopp_params` of §12.2).
//! - [`rounds`]: each fold's domain size, arity and tested degree: the first
//!   fold, then FRI's [`fold_schedule`]; [`domain`]: the domain `L_i` of
//!   round `i`.
//! - [`check`]: STIR's configuration checks, which the calculator also
//!   calls.
//! - [`input_leaf_arity`], [`revealed_functionals`], [`tree_leaves`] and
//!   [`config_elems_u64`]: STIR's side of the IOPP contract (§12.6).
//! - [`poly`]: the polynomial fold, quotient and degree correction, and the
//!   verifier's virtual value; [`ood`]: the out-of-domain samples. The coset
//!   fold is FRI's (`iopp::fold`).
//! - [`Stir`]: the candidate, an [`Iopp`]: its prover (`prove.rs`), its
//!   verifier (`verify.rs`) and its proof [`StirProof`] with the encoding
//!   (`proof.rs`). Each round commits `g_i` on `L_i` in a salted tree of
//!   `k_i`-row coset leaves, salted from the IOPP's generator in round
//!   order; commit grinding precedes `r_0^fold` and each round's message,
//!   query grinding the final indices.

use p3_field::{ExtensionField, PrimeCharacteristicRing, TwoAdicField};
use pq_primitives::Suite;
use pq_prover::ProofRng;

use crate::encode::{DecodeError, Reader, Writer};
use crate::field::BExt;
use crate::iopp::fri::fold_schedule;
use crate::iopp::{Input, Iopp};
use crate::stark::{BParams, VerifyError};
use crate::{Candidate, ConfigError, Coset, Transcript, ntt};

pub mod ood;
pub mod poly;
mod proof;
mod prove;
mod verify;

pub use proof::{StirProof, StirRound};
#[cfg(feature = "test-config")]
pub use prove::StirCheat;
#[cfg(not(feature = "test-config"))]
use prove::StirCheat;

/// STIR's parameters (spec §12.8; `iopp_params` of §12.2, in this order:
/// [`config_elems_u64`]). `t_0`, round 1's shift queries, is
/// [`BParams::num_queries`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StirParams {
    /// `log2 k_0`, the first fold's arity (at least 1): the input trees'
    /// leaves hold `k_0` rows.
    pub log_first_folding: usize,
    /// `log2` of the later folds' arity `k` (at least 2).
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
/// for `L_i`. Fold 0 has `r_0 = min(log_first_folding, log_degree −
/// log_final_len)`; folds `1, …, M` are FRI's [`fold_schedule`] of the
/// remaining degree `2^{log_degree − r_0}` with `log_arity = log_folding`.
/// With `log_first_folding = log_folding` this is FRI's schedule of
/// `2^log_degree`. Empty if `log_first_folding = 0`, `log_folding < 2` or
/// `log_final_len ≥ log_degree` (configurations [`check`] refuses).
///
/// # Panics
///
/// If `log_lde < M` (a configuration [`check`] refuses: it needs `log_lde >
/// log_degree`).
pub fn rounds(log_lde: usize, log_degree: usize, p: &StirParams) -> Vec<RoundDims> {
    if p.log_first_folding == 0 || p.log_folding < 2 || p.log_final_len >= log_degree {
        return Vec::new();
    }
    let r0 = p.log_first_folding.min(log_degree - p.log_final_len);
    let mut log_d = log_degree;
    core::iter::once(r0)
        .chain(fold_schedule(
            log_degree - r0,
            p.log_folding,
            p.log_final_len,
        ))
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
/// `log_first_folding ≥ 1`; `log_folding ≥ 2`; `log_folding ≤ log_degree`;
/// `log_final_len < log_degree`; `log_first_folding + log_final_len <
/// log_degree` (at least one round); `log_lde = log_degree + log_blowup`
/// (the one LDE coset [`tree_leaves`] and the proofs use) and `log_lde >
/// log_degree`; `M` round queries; every `t_i` (`t_0` = `num_queries`) in
/// `1..=2^24`; and `t_{i−1} + s < d_i` for every round `i`, `d_1 = d_0/k_0`
/// (ePrint 2024/390, Lemma 4.4's `|G_i| < d_i`). The calculator calls it.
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
    if p.log_first_folding == 0 {
        return Err(ConfigError::Iopp(
            "STIR's log_first_folding must be at least 1",
        ));
    }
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
    // log_final_len < log_degree: no underflow.
    if p.log_first_folding >= log_degree - p.log_final_len {
        return Err(ConfigError::Iopp(
            "STIR needs at least one round: log_first_folding + log_final_len below log_degree",
        ));
    }
    if log_degree.checked_add(b.log_blowup) != Some(log_lde) {
        return Err(ConfigError::Iopp(
            "STIR's LDE coset must have 2^{log_degree + log_blowup} points",
        ));
    }
    if log_lde <= log_degree {
        return Err(ConfigError::Iopp(
            "STIR's domains need an LDE coset larger than the tested degree",
        ));
    }
    let rounds = rounds(log_lde, log_degree, p);
    // At least two folds after the checks above; kept so that a change to
    // them fails closed.
    let m = rounds.len().saturating_sub(1);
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

/// The input leaf arity `a = k_0 = 2^{log_first_folding}` (spec §12.8, *The
/// IOPP contract*): every configuration [`check`] accepts has `r_0 =
/// log_first_folding`. `0` if it does not fit (refused by the STARK layer's
/// configuration).
pub fn input_leaf_arity(p: &StirParams) -> usize {
    pow2(p.log_first_folding).unwrap_or(0)
}

/// `n_D = t_0·k_0` (spec §12.6, §12.8): round 1's `t_0` shift queries each
/// open the input trees at the `k_0` points of one leaf. Saturates at
/// `usize::MAX`.
pub fn revealed_functionals(b: &BParams, p: &StirParams, _log_degree: usize) -> usize {
    pow2(p.log_first_folding).map_or(usize::MAX, |k| b.num_queries.saturating_mul(k))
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

/// The configuration elements (`iopp_params` of §12.2):
/// `[log_first_folding, log_folding, log_final_len, ood_samples, t_1, …,
/// t_M]`, `n_iopp = 4 + M`.
pub fn config_elems_u64(p: &StirParams) -> Vec<u64> {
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

/// The geometry of a STIR proof (spec §12.8, *Rounds*, *Domains*): the folds,
/// each `L_i` and each `L_i^{k_i}`, for the prover and the verifier.
struct Geometry<F> {
    /// Folds `0, …, M`.
    rounds: Vec<RoundDims>,
    /// `L_0, …, L_M`.
    domains: Vec<Coset<F>>,
    /// `L_0^{k_0}, …, L_M^{k_M}`.
    folded: Vec<Coset<F>>,
}

impl<F: TwoAdicField> Geometry<F> {
    /// The geometry of `p` on an LDE coset of `2^log_lde` points for the
    /// tested degree `2^log_degree`, a configuration [`check`] accepts.
    fn new(log_lde: usize, log_degree: usize, p: &StirParams) -> Self {
        let rounds = rounds(log_lde, log_degree, p);
        let domains: Vec<Coset<F>> = (0..rounds.len())
            .map(|i| domain(log_lde, i, &rounds))
            .collect();
        let folded = domains
            .iter()
            .zip(&rounds)
            .map(|(l, r)| Coset::new(r.log_leaves(), l.shift().exp_power_of_2(r.log_fold)))
            .collect();
        Self {
            rounds,
            domains,
            folded,
        }
    }

    /// `M`, the round count.
    fn m(&self) -> usize {
        self.rounds.len().saturating_sub(1)
    }

    /// `t_0, …, t_M`.
    fn queries(&self, b: &BParams, p: &StirParams) -> Vec<usize> {
        core::iter::once(b.num_queries)
            .chain(p.round_queries.iter().copied())
            .collect()
    }

    /// Point `j` of `L_i`, `s_i·ω_{N_i}^j`.
    fn point(&self, i: usize, j: usize) -> F {
        self.domains[i].shift() * self.domains[i].generator().exp_u64(j as u64)
    }

    /// Point `j` of `L_i^{k_i}`, `s_i^{k_i}·ω_{N_i}^{k_i·j}`.
    fn folded_point(&self, i: usize, j: usize) -> F {
        self.folded[i].shift() * self.folded[i].generator().exp_u64(j as u64)
    }

    /// Whether an out-of-domain sample of round `i` is refused: a point of
    /// `L_i` or of `L_{i−1}^{k_{i−1}}` (§12.8, *Transcript*, step 2.2).
    fn excluded<EF: ExtensionField<F>>(&self, i: usize, x: EF) -> bool {
        self.domains[i].contains(x) || self.folded[i - 1].contains(x)
    }

    /// Round `i`'s shift points `y_j` of the distinct indices of `idx`, in
    /// increasing index order: points of `L_{i−1}^{k_{i−1}}` (a repeated
    /// index counts once, §12.8, *Prover*).
    fn shift_points<EF: ExtensionField<F>>(&self, i: usize, idx: &[usize]) -> Vec<EF> {
        let mut distinct = idx.to_vec();
        distinct.sort_unstable();
        distinct.dedup();
        distinct
            .into_iter()
            .map(|j| EF::from(self.folded_point(i - 1, j)))
            .collect()
    }
}

impl Stir {
    /// A cheating STIR prover (test entry point, feature `test-config`):
    /// [`Iopp::prove`] with `cheat`'s deviations (an out-of-domain reply off
    /// by one, a `g_i` folded at `r + 1`, the final polynomial's constant
    /// term off by one), each continuing the transcript consistently. With
    /// the default `cheat` it is the honest prover.
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn prove_cheating<S, EF>(
        b: &BParams,
        p: &StirParams,
        codeword: &[EF],
        log_degree: usize,
        transcript: &mut Transcript<S>,
        salts: &mut ProofRng<S>,
        cheat: &StirCheat,
    ) -> (StirProof<S, EF>, Vec<usize>)
    where
        S: Suite,
        S::F: TwoAdicField + Ord,
        EF: BExt<S::F>,
    {
        prove::prove(b, p, codeword, log_degree, transcript, salts, cheat)
    }
}

impl<S: Suite, EF: BExt<S::F>> Iopp<S, EF> for Stir
where
    S::F: TwoAdicField + Ord,
{
    type Params = StirParams;
    type Proof = StirProof<S, EF>;

    fn candidate() -> Candidate {
        Candidate::Stir
    }

    fn config_elems(p: &StirParams) -> Vec<S::F> {
        config_elems_u64(p)
            .into_iter()
            .map(S::F::from_u64)
            .collect()
    }

    fn input_leaf_arity(p: &StirParams) -> usize {
        input_leaf_arity(p)
    }

    fn check(
        b: &BParams,
        p: &StirParams,
        log_degree: usize,
        log_lde: usize,
    ) -> Result<(), ConfigError> {
        check(b, p, log_degree, log_lde)
    }

    fn revealed_functionals(b: &BParams, p: &StirParams, log_degree: usize) -> usize {
        revealed_functionals(b, p, log_degree)
    }

    fn tree_leaves(b: &BParams, p: &StirParams, log_degree: usize) -> Vec<usize> {
        tree_leaves(b, p, log_degree)
    }

    /// `T = 2^log_degree`: `ĝ_1`, of `T/k_0` coefficients, is the
    /// interpolant of `f`'s fold on the first `T/k_0` points of
    /// `L_0^{k_0}`, the folds of `f` on the first `T` points of `K` (prove.rs).
    fn codeword_len(_b: &BParams, _p: &StirParams, log_degree: usize) -> usize {
        1 << log_degree
    }

    fn prove(
        b: &BParams,
        p: &StirParams,
        codeword: &[EF],
        log_degree: usize,
        transcript: &mut Transcript<S>,
        salts: &mut ProofRng<S>,
    ) -> (StirProof<S, EF>, Vec<usize>) {
        prove::prove(
            b,
            p,
            codeword,
            log_degree,
            transcript,
            salts,
            &StirCheat::default(),
        )
    }

    fn verify(
        b: &BParams,
        p: &StirParams,
        proof: &StirProof<S, EF>,
        log_degree: usize,
        transcript: &mut Transcript<S>,
        input: &mut Input<'_, EF>,
    ) -> Result<(), VerifyError> {
        verify::verify(b, p, proof, log_degree, transcript, input)
    }

    fn encode(proof: &StirProof<S, EF>, w: &mut Writer<S>) {
        proof::encode(proof, w);
    }

    fn decode(
        b: &BParams,
        p: &StirParams,
        log_degree: usize,
        r: &mut Reader<'_, S>,
    ) -> Result<StirProof<S, EF>, DecodeError> {
        proof::decode(b, p, log_degree, r)
    }
}
