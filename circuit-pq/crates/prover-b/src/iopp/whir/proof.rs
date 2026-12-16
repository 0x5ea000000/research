//! WHIR's proof and its encoding (spec §12.9, *Openings and proof*; §12.4).
//!
//! The proof is, in order: the `k_0` commit witnesses of round 0; for each
//! iteration `i = 1, …, M − 1`, `f_i`'s cap, the out-of-domain replies
//! `y_{i,1..s}`, the commit witness before `γ_i` and the shift indices,
//! then for each sumcheck round `ℓ = 1, …, k_i` the values `ĥ_{i,ℓ}(0)`,
//! `ĥ_{i,ℓ}(2)` and the commit witness before `α_{i,ℓ}`; the final
//! polynomial's coefficients; the query witness; then the multi-openings of
//! `f_1`'s, …, `f_{M−1}`'s trees. The counts of rounds, caps, replies,
//! sumcheck values, witnesses and coefficients follow from the
//! configuration and are not encoded. The decoder bounds iteration `i`'s
//! multi-opening by `t_i` leaves and `t_i·(log2(|L_i|/2^{k_i}) − c'_i)`
//! siblings.

use core::fmt;

use p3_field::BasedVectorSpace;
use pq_primitives::Suite;

use super::{WhirParams, rounds};
use crate::encode::{DecodeError, Reader, Writer};
use crate::merkle::{Cap, MultiOpening};
use crate::stark::BParams;

/// Iteration `i` of a WHIR proof (`1 ≤ i ≤ M − 1`).
pub struct WhirRound<S: Suite, EF> {
    /// `f_i`'s cap (`2^{c'_i}` digests).
    pub cap: Cap<S>,
    /// `y_{i,1}, …, y_{i,s}`.
    pub ood_answers: Vec<EF>,
    /// The commit grinding witness before `γ_i` and the shift indices.
    pub pow: S::F,
    /// `(ĥ_{i,ℓ}(0), ĥ_{i,ℓ}(2))` for `ℓ = 1, …, k_i`.
    pub sumcheck: Vec<[EF; 2]>,
    /// The commit grinding witness before each `α_{i,ℓ}`.
    pub fold_pows: Vec<S::F>,
}

/// A WHIR proof (spec §12.9, *Openings and proof*).
pub struct WhirProof<S: Suite, EF> {
    /// The commit grinding witnesses before `α_{0,1}, …, α_{0,k_0}`.
    pub fold0_pows: Vec<S::F>,
    /// Iterations `1, …, M − 1`.
    pub rounds: Vec<WhirRound<S, EF>>,
    /// The final polynomial `f̂_M`'s `2^{log_final_len}` coefficients, in
    /// `f`'s univariate order, ascending.
    pub final_poly: Vec<EF>,
    /// The query grinding witness before the final indices.
    pub query_pow: S::F,
    /// The multi-openings of `f_1`'s, …, `f_{M−1}`'s trees.
    pub openings: Vec<MultiOpening<S>>,
}

// Clone, Debug and equality without bounds on the suite marker `S`.
impl<S: Suite, EF: Clone> Clone for WhirRound<S, EF> {
    fn clone(&self) -> Self {
        Self {
            cap: self.cap.clone(),
            ood_answers: self.ood_answers.clone(),
            pow: self.pow,
            sumcheck: self.sumcheck.clone(),
            fold_pows: self.fold_pows.clone(),
        }
    }
}

impl<S: Suite, EF: fmt::Debug> fmt::Debug for WhirRound<S, EF> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WhirRound")
            .field("cap", &self.cap)
            .field("ood_answers", &self.ood_answers)
            .field("pow", &self.pow)
            .field("sumcheck", &self.sumcheck)
            .field("fold_pows", &self.fold_pows)
            .finish()
    }
}

impl<S: Suite, EF: PartialEq> PartialEq for WhirRound<S, EF> {
    fn eq(&self, other: &Self) -> bool {
        self.cap == other.cap
            && self.ood_answers == other.ood_answers
            && self.pow == other.pow
            && self.sumcheck == other.sumcheck
            && self.fold_pows == other.fold_pows
    }
}

impl<S: Suite, EF: Eq> Eq for WhirRound<S, EF> {}

impl<S: Suite, EF: Clone> Clone for WhirProof<S, EF> {
    fn clone(&self) -> Self {
        Self {
            fold0_pows: self.fold0_pows.clone(),
            rounds: self.rounds.clone(),
            final_poly: self.final_poly.clone(),
            query_pow: self.query_pow,
            openings: self.openings.clone(),
        }
    }
}

impl<S: Suite, EF: fmt::Debug> fmt::Debug for WhirProof<S, EF> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WhirProof")
            .field("fold0_pows", &self.fold0_pows)
            .field("rounds", &self.rounds)
            .field("final_poly", &self.final_poly)
            .field("query_pow", &self.query_pow)
            .field("openings", &self.openings)
            .finish()
    }
}

impl<S: Suite, EF: PartialEq> PartialEq for WhirProof<S, EF> {
    fn eq(&self, other: &Self) -> bool {
        self.fold0_pows == other.fold0_pows
            && self.rounds == other.rounds
            && self.final_poly == other.final_poly
            && self.query_pow == other.query_pow
            && self.openings == other.openings
    }
}

impl<S: Suite, EF: Eq> Eq for WhirProof<S, EF> {}

/// Encodes `proof` (§12.4) in the order of the module documentation.
pub(super) fn encode<S: Suite, EF: BasedVectorSpace<S::F>>(
    proof: &WhirProof<S, EF>,
    w: &mut Writer<S>,
) {
    for &pow in &proof.fold0_pows {
        w.elem(pow);
    }
    for round in &proof.rounds {
        for digest in &round.cap {
            w.digest(digest);
        }
        for y in &round.ood_answers {
            w.ext(y);
        }
        w.elem(round.pow);
        for ([h0, h2], &pow) in round.sumcheck.iter().zip(&round.fold_pows) {
            w.ext(h0);
            w.ext(h2);
            w.elem(pow);
        }
    }
    for c in &proof.final_poly {
        w.ext(c);
    }
    w.elem(proof.query_pow);
    for o in &proof.openings {
        w.opening(o);
    }
}

/// Decodes a proof of the configuration `(b, p)` for the tested degree
/// `2^log_degree`: every count from the configuration, iteration `i`'s
/// multi-opening bounded by `t_i` leaves and `t_i·(log2(|L_i|/2^{k_i}) −
/// c'_i)` siblings.
///
/// The configuration must have passed [`check`](super::check) first, as
/// every caller's has: the STARK layer decodes only with a configuration
/// that `stark::configure` accepted, which runs it. Without it the round
/// schedule may be empty, and the decoder then reads no round.
pub(super) fn decode<S: Suite, EF: BasedVectorSpace<S::F>>(
    b: &BParams,
    p: &WhirParams,
    log_degree: usize,
    r: &mut Reader<'_, S>,
) -> Result<WhirProof<S, EF>, DecodeError> {
    let k = EF::DIMENSION;
    let dims = rounds(log_degree.saturating_add(b.log_blowup), log_degree, p);
    let k0 = dims.first().map_or(0, |d| d.log_fold);
    let fold0_pows = (0..k0).map(|_| r.elem()).collect::<Result<_, _>>()?;
    let mut rounds = Vec::with_capacity(dims.len().saturating_sub(1));
    for d in dims.iter().skip(1) {
        let cap = (0..1usize << d.cap_height(b.cap_height))
            .map(|_| r.digest())
            .collect::<Result<_, _>>()?;
        let ood_answers = (0..p.ood_samples)
            .map(|_| r.ext::<EF>())
            .collect::<Result<_, _>>()?;
        let pow = r.elem()?;
        let mut sumcheck = Vec::with_capacity(d.log_fold);
        let mut fold_pows = Vec::with_capacity(d.log_fold);
        for _ in 0..d.log_fold {
            sumcheck.push([r.ext::<EF>()?, r.ext::<EF>()?]);
            fold_pows.push(r.elem()?);
        }
        rounds.push(WhirRound {
            cap,
            ood_answers,
            pow,
            sumcheck,
            fold_pows,
        });
    }
    let final_poly = (0..1usize << p.log_final_len)
        .map(|_| r.ext::<EF>())
        .collect::<Result<_, _>>()?;
    let query_pow = r.elem()?;
    let mut openings = Vec::with_capacity(rounds.len());
    for (i, d) in dims.iter().enumerate().skip(1) {
        // t_i: iteration i + 1's shift queries, or the final queries (i =
        // M − 1).
        let t = p.round_queries.get(i).copied().unwrap_or(0);
        let height = d.log_leaves() - d.cap_height(b.cap_height);
        openings.push(r.opening(
            (1usize << d.log_fold).saturating_mul(k),
            b.salt_elems,
            t,
            t.saturating_mul(height),
        )?);
    }
    Ok(WhirProof {
        fold0_pows,
        rounds,
        final_poly,
        query_pow,
        openings,
    })
}
