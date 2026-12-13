//! STIR's verifier (spec §12.8, *Verifier*), on a decoded proof of any
//! content: the configuration is checked, the proof's shape is the
//! configuration's, the transcript is replayed with every grinding witness
//! checked, the STARK layer's input is asked for once (round 1's shift
//! positions), each round tree's multi-opening is checked against its cap,
//! then the folds of the virtual values are compared with the final
//! polynomial. Every division is by a value checked nonzero or by a point
//! of a domain (which never contains `0`).

use p3_field::TwoAdicField;
use pq_primitives::Suite;

use super::poly::{Ans, virtual_value};
use super::proof::StirProof;
use super::{Geometry, StirParams, check, ood};
use crate::Transcript;
use crate::field::BExt;
use crate::iopp::Input;
use crate::iopp::fold::{eval_at, fold_coset, rev, unflatten};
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
            .map_err(|_| VerifyError::Iopp("STIR opening"))?;
        Ok(unflatten::<S::F, EF>(&self.opening.rows[row]))
    }
}

/// Round `i`'s combination: `Ans_i` on `G_i` and `r_i^comb`.
struct Combination<EF> {
    ans: Ans<EF>,
    r_comb: EF,
}

/// The virtual values `f_i` on leaf `j` of `g_i`'s tree (`i ≥ 1`), in
/// position order: position `u` is the point `s_i·ω_{N_i}^{j + rev(u)·N_i/k_i}`
/// of `L_i`, which is not in `G_i` (§12.8, *Domains*).
fn virtual_leaf<S: Suite, EF: BExt<S::F>>(
    geo: &Geometry<S::F>,
    i: usize,
    j: usize,
    opened: &Opened<'_, S>,
    comb: &Combination<EF>,
) -> Result<Vec<EF>, VerifyError>
where
    S::F: TwoAdicField,
{
    let r = geo.rounds[i];
    let g = opened.leaf::<EF>(j)?;
    let stride = 1usize << r.log_leaves();
    Ok(g.into_iter()
        .enumerate()
        .map(|(u, g_x)| {
            let x = geo.point(i, j + rev(u, r.log_fold) * stride);
            virtual_value(g_x, x, &comb.ans, comb.r_comb, comb.ans.len())
        })
        .collect())
}

pub(super) fn verify<S, EF>(
    b: &BParams,
    p: &StirParams,
    proof: &StirProof<S, EF>,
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
        .ok_or(VerifyError::Iopp("STIR configuration"))?;
    check(b, p, log_degree, log_lde).map_err(|_| VerifyError::Iopp("STIR configuration"))?;
    let geo = Geometry::<S::F>::new(log_lde, log_degree, p);
    let m = geo.m();
    let t = geo.queries(b, p);
    let r = &geo.rounds;
    if proof.rounds.len() != m
        || proof.openings.len() != m
        || proof.final_poly.len() != 1 << p.log_final_len
        || proof.rounds.iter().zip(&r[1..]).any(|(round, d)| {
            // Each cap exactly 2^{c'_i} digests (§12.3), whatever produced
            // the proof, not only as the decoder reads it.
            round.cap.len() != 1 << d.cap_height(b.cap_height)
                || round.ood_answers.len() != p.ood_samples
        })
    {
        return Err(VerifyError::Iopp("STIR proof shape"));
    }

    // The transcript.
    if !transcript.check_pow(b.pow.commit, proof.fold0_pow) {
        return Err(VerifyError::Pow("commit"));
    }
    let mut r_fold: Vec<EF> = vec![transcript.sample_ext()];
    let mut r_comb: Vec<EF> = vec![EF::ZERO];
    let mut oods: Vec<Vec<EF>> = vec![Vec::new()];
    // shifts[i]: round i's shift indices, in draw order (shifts[0] unused).
    let mut shifts: Vec<Vec<usize>> = vec![Vec::new()];
    for (i, round) in (1..=m).zip(&proof.rounds) {
        for digest in &round.cap {
            transcript.observe_digest(digest);
        }
        oods.push(ood::sample(
            || transcript.sample_ext::<EF>(),
            p.ood_samples,
            |x| geo.excluded(i, *x),
        ));
        for beta in &round.ood_answers {
            transcript.observe_ext(beta);
        }
        if !transcript.check_pow(b.pow.commit, round.pow) {
            return Err(VerifyError::Pow("commit"));
        }
        r_fold.push(transcript.sample_ext());
        r_comb.push(transcript.sample_ext());
        let log_leaves = r[i - 1].log_leaves();
        shifts.push(
            (0..t[i - 1])
                .map(|_| transcript.sample_index(log_leaves))
                .collect(),
        );
    }
    for c in &proof.final_poly {
        transcript.observe_ext(c);
    }
    if !transcript.check_pow(b.pow.query, proof.query_pow) {
        return Err(VerifyError::Pow("query"));
    }
    let final_leaves = r[m].log_leaves();
    let finals: Vec<usize> = (0..t[m])
        .map(|_| transcript.sample_index(final_leaves))
        .collect();

    // f at round 1's shift positions, from the STARK layer (once).
    let a = 1usize << r[0].log_fold;
    let values = input(&shifts[1])?;
    if values.len() != shifts[1].len() * a {
        return Err(VerifyError::Iopp("STIR input value count"));
    }

    // The round trees' openings: round i's at round i + 1's shift indices,
    // round M's at the final indices.
    let mut opened = Vec::with_capacity(m);
    for (i, (round, opening)) in (1..=m).zip(proof.rounds.iter().zip(&proof.openings)) {
        let leaves = distinct(if i < m { &shifts[i + 1] } else { &finals });
        merkle::verify_opening::<S>(
            &round.cap,
            1 << r[i].log_n,
            Some(1 << r[i].log_fold),
            &leaves,
            opening,
            &[k],
            b.salt_elems,
        )
        .map_err(|e| VerifyError::Merkle("STIR round", e))?;
        opened.push(Opened { leaves, opening });
    }

    // Each round's G_i and Ans_i: the out-of-domain replies, then at each
    // distinct shift point y_j the fold of f_{i−1} on y_j's fold coset (the
    // input values at i = 1, the virtual values of f_{i−1} after).
    let mut combs: Vec<Combination<EF>> = Vec::with_capacity(m);
    for i in 1..=m {
        let idx = distinct(&shifts[i]);
        let mut answers = proof.rounds[i - 1].ood_answers.clone();
        for &j in &idx {
            let coset = if i == 1 {
                let q = shifts[1]
                    .iter()
                    .position(|&x| x == j)
                    .ok_or(VerifyError::Iopp("STIR input position"))?;
                values[q * a..(q + 1) * a].to_vec()
            } else {
                virtual_leaf::<S, EF>(&geo, i - 1, j, &opened[i - 2], &combs[i - 2])?
            };
            answers.push(fold_coset(coset, geo.point(i - 1, j), r_fold[i - 1]));
        }
        let points: Vec<EF> = oods[i]
            .iter()
            .copied()
            .chain(geo.shift_points::<EF>(i, &shifts[i]))
            .collect();
        let ans =
            Ans::new(&points, &answers).ok_or(VerifyError::Iopp("STIR repeated point in G"))?;
        combs.push(Combination {
            ans,
            r_comb: r_comb[i],
        });
    }

    // The final check: f_M's virtual values on each opened leaf, folded at
    // r_M^fold, against p̂ at the leaf's point of L_M^{k_M}.
    for &j in &distinct(&finals) {
        let coset = virtual_leaf::<S, EF>(&geo, m, j, &opened[m - 1], &combs[m - 1])?;
        let folded = fold_coset(coset, geo.point(m, j), r_fold[m]);
        if folded != eval_at(&proof.final_poly, geo.folded_point(m, j)) {
            return Err(VerifyError::Iopp("STIR final polynomial"));
        }
    }
    Ok(())
}
