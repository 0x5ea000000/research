//! STIR's proof and its encoding (spec §12.8, *Openings and proof*; §12.4).
//!
//! The proof is, in order: the first commit witness; for each round `i =
//! 1, …, M`, `g_i`'s cap, the out-of-domain replies `β_{i,1..s}` and the
//! round's commit witness; the final polynomial's coefficients; the query
//! witness; then the multi-openings of `g_1`'s, …, `g_M`'s trees. The counts
//! of rounds, caps, replies, witnesses and coefficients follow from the
//! configuration and are not encoded. The decoder bounds round `i`'s
//! multi-opening by `t_i` leaves and `t_i·(log2(|L_i|/k_i) − c'_i)`
//! siblings.

use core::fmt;

use p3_field::BasedVectorSpace;
use pq_primitives::Suite;

use super::{StirParams, rounds};
use crate::encode::{DecodeError, Reader, Writer};
use crate::merkle::{Cap, MultiOpening};
use crate::stark::BParams;

/// Round `i` of a STIR proof (`1 ≤ i ≤ M`): `g_i`'s cap, the out-of-domain
/// replies and the commit grinding witness before the round's message.
pub struct StirRound<S: Suite, EF> {
    /// `g_i`'s cap (`2^{c'_i}` digests).
    pub cap: Cap<S>,
    /// `β_{i,1}, …, β_{i,s}`.
    pub ood_answers: Vec<EF>,
    /// The commit grinding witness before `r_i^fold`, `r_i^comb` and the
    /// shift indices.
    pub pow: S::F,
}

/// A STIR proof (spec §12.8, *Openings and proof*).
pub struct StirProof<S: Suite, EF> {
    /// The commit grinding witness before `r_0^fold`.
    pub fold0_pow: S::F,
    /// Rounds `1, …, M`.
    pub rounds: Vec<StirRound<S, EF>>,
    /// The final polynomial `p̂`'s `2^{log_final_len}` coefficients,
    /// ascending.
    pub final_poly: Vec<EF>,
    /// The query grinding witness.
    pub query_pow: S::F,
    /// The multi-openings of `g_1`'s, …, `g_M`'s trees.
    pub openings: Vec<MultiOpening<S>>,
}

// Clone, Debug and equality without bounds on the suite marker `S`.
impl<S: Suite, EF: Clone> Clone for StirRound<S, EF> {
    fn clone(&self) -> Self {
        Self {
            cap: self.cap.clone(),
            ood_answers: self.ood_answers.clone(),
            pow: self.pow,
        }
    }
}

impl<S: Suite, EF: fmt::Debug> fmt::Debug for StirRound<S, EF> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StirRound")
            .field("cap", &self.cap)
            .field("ood_answers", &self.ood_answers)
            .field("pow", &self.pow)
            .finish()
    }
}

impl<S: Suite, EF: PartialEq> PartialEq for StirRound<S, EF> {
    fn eq(&self, other: &Self) -> bool {
        self.cap == other.cap && self.ood_answers == other.ood_answers && self.pow == other.pow
    }
}

impl<S: Suite, EF: Eq> Eq for StirRound<S, EF> {}

impl<S: Suite, EF: Clone> Clone for StirProof<S, EF> {
    fn clone(&self) -> Self {
        Self {
            fold0_pow: self.fold0_pow,
            rounds: self.rounds.clone(),
            final_poly: self.final_poly.clone(),
            query_pow: self.query_pow,
            openings: self.openings.clone(),
        }
    }
}

impl<S: Suite, EF: fmt::Debug> fmt::Debug for StirProof<S, EF> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StirProof")
            .field("fold0_pow", &self.fold0_pow)
            .field("rounds", &self.rounds)
            .field("final_poly", &self.final_poly)
            .field("query_pow", &self.query_pow)
            .field("openings", &self.openings)
            .finish()
    }
}

impl<S: Suite, EF: PartialEq> PartialEq for StirProof<S, EF> {
    fn eq(&self, other: &Self) -> bool {
        self.fold0_pow == other.fold0_pow
            && self.rounds == other.rounds
            && self.final_poly == other.final_poly
            && self.query_pow == other.query_pow
            && self.openings == other.openings
    }
}

impl<S: Suite, EF: Eq> Eq for StirProof<S, EF> {}

/// Encodes `proof` (§12.4) in the order of the module documentation.
pub(super) fn encode<S: Suite, EF: BasedVectorSpace<S::F>>(
    proof: &StirProof<S, EF>,
    w: &mut Writer<S>,
) {
    w.elem(proof.fold0_pow);
    for round in &proof.rounds {
        for digest in &round.cap {
            w.digest(digest);
        }
        for beta in &round.ood_answers {
            w.ext(beta);
        }
        w.elem(round.pow);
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
/// `2^log_degree`: every count from the configuration, round `i`'s
/// multi-opening bounded by `t_i` leaves and `t_i·(log2(|L_i|/k_i) − c'_i)`
/// siblings.
///
/// The configuration must have passed [`check`](super::check) first, as
/// every caller's has: the STARK layer decodes only with a configuration
/// that `stark::configure` accepted, which runs it. The round schedule and
/// the final polynomial's `2^log_final_len` coefficients are taken from it
/// unchecked here.
pub(super) fn decode<S: Suite, EF: BasedVectorSpace<S::F>>(
    b: &BParams,
    p: &StirParams,
    log_degree: usize,
    r: &mut Reader<'_, S>,
) -> Result<StirProof<S, EF>, DecodeError> {
    let k = EF::DIMENSION;
    let dims = rounds(log_degree.saturating_add(b.log_blowup), log_degree, p);
    let m = dims.len().saturating_sub(1);
    let fold0_pow = r.elem()?;
    let mut rounds = Vec::with_capacity(m);
    for d in dims.iter().skip(1) {
        let cap = (0..1usize << d.cap_height(b.cap_height))
            .map(|_| r.digest())
            .collect::<Result<_, _>>()?;
        let ood_answers = (0..p.ood_samples)
            .map(|_| r.ext::<EF>())
            .collect::<Result<_, _>>()?;
        rounds.push(StirRound {
            cap,
            ood_answers,
            pow: r.elem()?,
        });
    }
    let final_poly = (0..1usize << p.log_final_len)
        .map(|_| r.ext::<EF>())
        .collect::<Result<_, _>>()?;
    let query_pow = r.elem()?;
    let mut openings = Vec::with_capacity(m);
    for (i, d) in dims.iter().enumerate().skip(1) {
        // t_i: round i + 1's shift queries, or the final queries (i = M).
        let t = p.round_queries.get(i - 1).copied().unwrap_or(0);
        let height = d.log_leaves() - d.cap_height(b.cap_height);
        openings.push(r.opening(
            (1usize << d.log_fold).saturating_mul(k),
            b.salt_elems,
            t,
            t.saturating_mul(height),
        )?);
    }
    Ok(StirProof {
        fold0_pow,
        rounds,
        final_poly,
        query_pow,
        openings,
    })
}
