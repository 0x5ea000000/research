//! WHIR's verifier (spec §12.9, *Verifier*), on a decoded proof of any
//! content: the configuration is checked, the proof's shape is the
//! configuration's, the transcript is replayed with every grinding witness
//! checked, the STARK layer's input is asked for once (iteration 1's shift
//! positions, the final positions at `M = 1`), each round tree's
//! multi-opening is checked against its cap, the running claim is carried
//! through the shift values and the sumcheck rounds, then the final
//! polynomial is checked at the final points (check 3a) and against the
//! claim with the weight (check 3c). Every division is by a constant or by
//! a point of a domain (which never contains `0`).

use p3_field::TwoAdicField;
use pq_primitives::Suite;

use super::proof::WhirProof;
use super::sumcheck::{hypercube_evals, interpolate_quadratic};
use super::weight::Weight;
use super::{Geometry, WhirParams, check_for};
use crate::Transcript;
use crate::field::BExt;
use crate::iopp::Input;
use crate::iopp::fold::{eval_at, fold_coset_with, unflatten};
use crate::merkle::{self, MultiOpening};
use crate::stark::{BParams, VerifyError};

/// The sorted, distinct indices of `idx`.
fn distinct(idx: &[usize]) -> Vec<usize> {
    let mut s = idx.to_vec();
    s.sort_unstable();
    s.dedup();
    s
}

/// A round tree's opening, checked against its cap: its leaf indices
/// (sorted, distinct) and the opening.
struct Opened<'a, S: Suite> {
    leaves: Vec<usize>,
    opening: &'a MultiOpening<S>,
}

impl<S: Suite> Opened<'_, S> {
    /// Leaf `j`'s rows as `EF` values, in position order.
    fn leaf<EF: BExt<S::F>>(&self, j: usize) -> Result<Vec<EF>, VerifyError> {
        let row = self
            .leaves
            .binary_search(&j)
            .map_err(|_| VerifyError::Iopp("WHIR opening"))?;
        Ok(unflatten::<S::F, EF>(&self.opening.rows[row]))
    }
}

/// The values of leaf `j` of `f_i`'s tree (`i ≥ 1`), or of the input trees
/// (`i = 0`, the `q`-th position the input was asked for).
fn leaf_values<S: Suite, EF: BExt<S::F>>(
    i: usize,
    j: usize,
    q: usize,
    a: usize,
    input: &[EF],
    opened: &[Opened<'_, S>],
) -> Result<Vec<EF>, VerifyError> {
    if i == 0 {
        input
            .get(q * a..(q + 1) * a)
            .map(<[EF]>::to_vec)
            .ok_or(VerifyError::Iopp("WHIR input value count"))
    } else {
        opened
            .get(i - 1)
            .ok_or(VerifyError::Iopp("WHIR opening"))?
            .leaf(j)
    }
}

pub(super) fn verify<S, EF>(
    b: &BParams,
    p: &WhirParams,
    proof: &WhirProof<S, EF>,
    log_degree: usize,
    transcript: &mut Transcript<S>,
    input: &mut Input<'_, EF>,
) -> Result<(), VerifyError>
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let k = EF::DIMENSION;
    let log_lde = log_degree
        .checked_add(b.log_blowup)
        .ok_or(VerifyError::Iopp("WHIR configuration"))?;
    check_for::<S::F>(b, p, log_degree, log_lde)
        .map_err(|_| VerifyError::Iopp("WHIR configuration"))?;
    let geo = Geometry::<S::F>::new(log_lde, log_degree, p);
    let m = geo.rounds.len();
    let t = &p.round_queries;
    let s = p.ood_samples;
    let r = &geo.rounds;
    if proof.fold0_pows.len() != r[0].log_fold
        || proof.rounds.len() != m - 1
        || proof.openings.len() != m - 1
        || proof.final_poly.len() != 1 << p.log_final_len
        || proof.rounds.iter().zip(&r[1..]).any(|(round, d)| {
            // Each cap exactly 2^{c'_i} digests (§12.3), whatever produced
            // the proof, not only as the decoder reads it.
            round.cap.len() != 1 << d.cap_height(b.cap_height)
                || round.ood_answers.len() != s
                || round.sumcheck.len() != d.log_fold
                || round.fold_pows.len() != d.log_fold
        })
    {
        return Err(VerifyError::Iopp("WHIR proof shape"));
    }

    // The transcript. alphas[i]: α_{i,1}, …, α_{i,k_i}.
    let mut alphas: Vec<Vec<EF>> = Vec::with_capacity(m);
    let mut first = Vec::with_capacity(r[0].log_fold);
    for &pow in &proof.fold0_pows {
        if !transcript.check_pow(b.pow.commit, pow) {
            return Err(VerifyError::Pow("commit"));
        }
        first.push(transcript.sample_ext());
    }
    alphas.push(first);
    // Per iteration i: its out-of-domain points, γ_i and shift indices.
    let mut oods: Vec<Vec<EF>> = vec![Vec::new()];
    let mut gammas: Vec<EF> = vec![EF::ZERO];
    let mut shifts: Vec<Vec<usize>> = vec![Vec::new()];
    for (i, round) in (1..m).zip(&proof.rounds) {
        for digest in &round.cap {
            transcript.observe_digest(digest);
        }
        oods.push(super::ood::sample(
            || transcript.sample_ext::<EF>(),
            s,
            |x| geo.excluded(i, *x),
        ));
        for y in &round.ood_answers {
            transcript.observe_ext(y);
        }
        if !transcript.check_pow(b.pow.commit, round.pow) {
            return Err(VerifyError::Pow("commit"));
        }
        gammas.push(transcript.sample_ext());
        let log_leaves = r[i - 1].log_leaves();
        shifts.push(
            (0..t[i - 1])
                .map(|_| transcript.sample_index(log_leaves))
                .collect(),
        );
        let mut round_alphas = Vec::with_capacity(r[i].log_fold);
        for ([h0, h2], &pow) in round.sumcheck.iter().zip(&round.fold_pows) {
            transcript.observe_ext(h0);
            transcript.observe_ext(h2);
            if !transcript.check_pow(b.pow.commit, pow) {
                return Err(VerifyError::Pow("commit"));
            }
            round_alphas.push(transcript.sample_ext());
        }
        alphas.push(round_alphas);
    }
    for c in &proof.final_poly {
        transcript.observe_ext(c);
    }
    if !transcript.check_pow(b.pow.query, proof.query_pow) {
        return Err(VerifyError::Pow("query"));
    }
    let final_leaves = r[m - 1].log_leaves();
    let finals: Vec<usize> = (0..t[m - 1])
        .map(|_| transcript.sample_index(final_leaves))
        .collect();

    // f at the input positions, from the STARK layer (once).
    let a = 1usize << r[0].log_fold;
    let positions = if m > 1 { &shifts[1] } else { &finals };
    let values = input(positions)?;
    if values.len() != positions.len() * a {
        return Err(VerifyError::Iopp("WHIR input value count"));
    }

    // The round trees' openings: f_i's at iteration i + 1's shift indices,
    // f_{M−1}'s at the final indices.
    let mut opened = Vec::with_capacity(m - 1);
    for (i, (round, opening)) in (1..m).zip(proof.rounds.iter().zip(&proof.openings)) {
        let leaves = distinct(if i + 1 < m { &shifts[i + 1] } else { &finals });
        merkle::verify_opening::<S>(
            &round.cap,
            1 << r[i].log_domain,
            Some(1 << r[i].log_fold),
            &leaves,
            opening,
            &[k],
            b.salt_elems,
        )
        .map_err(|e| VerifyError::Merkle("WHIR round", e))?;
        opened.push(Opened { leaves, opening });
    }

    // The running claim (0 after round 0) and the weight W_i.
    let mut claim = EF::ZERO;
    let mut weight = Weight::<EF>::new(r[0].log_degree - r[0].log_fold);
    for i in 1..m {
        let round = &proof.rounds[i - 1];
        let gamma = gammas[i];
        // Check 2c: the out-of-domain replies, then each shift point's
        // Fold of f_{i−1}, each with its own power of γ_i.
        let mut coeff = gamma;
        for (&o, &y) in oods[i].iter().zip(&round.ood_answers) {
            claim += coeff * y;
            weight.add(o, coeff);
            coeff *= gamma;
        }
        for (q, &j) in shifts[i].iter().enumerate() {
            let leaf = leaf_values::<S, EF>(i - 1, j, q, a, &values, &opened)?;
            let g = fold_coset_with(leaf, geo.point(i - 1, j), &alphas[i - 1]);
            claim += coeff * g;
            weight.add(EF::from(geo.folded_point(i - 1, j)), coeff);
            coeff *= gamma;
        }
        // Checks 2c–2d: each sumcheck round's h(1) = claim − h(0).
        for (&[h0, h2], &alpha) in round.sumcheck.iter().zip(&alphas[i]) {
            claim = interpolate_quadratic([h0, claim - h0, h2], alpha);
            weight.fold(alpha);
        }
    }

    // Check 3a: f_{M−1}'s opened leaves (the input's at M = 1), folded at
    // α_{M−1}, against f̂_M at the leaf's point of L_{M−1}^{(2^{k_{M−1}})}.
    let last = m - 1;
    let checked: Vec<(usize, usize)> = if last == 0 {
        finals.iter().copied().enumerate().collect()
    } else {
        distinct(&finals).into_iter().map(|j| (0, j)).collect()
    };
    for (q, j) in checked {
        let leaf = leaf_values::<S, EF>(last, j, q, a, &values, &opened)?;
        let folded = fold_coset_with(leaf, geo.point(last, j), &alphas[last]);
        if folded != eval_at(&proof.final_poly, geo.folded_point(last, j)) {
            return Err(VerifyError::Iopp("WHIR final polynomial"));
        }
    }

    // Check 3c: Σ_b W_{M−1}(α_{M−1}, b)·f̂_M(b) on the hypercube equals the
    // claim.
    let w = weight.table();
    let f = hypercube_evals(&proof.final_poly);
    let total: EF = w.iter().zip(&f).map(|(&w, &f)| w * f).sum();
    if w.len() != f.len() || total != claim {
        return Err(VerifyError::Iopp("WHIR sumcheck"));
    }
    Ok(())
}
