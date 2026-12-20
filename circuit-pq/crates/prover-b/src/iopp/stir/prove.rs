//! STIR's prover (spec §12.8, *Transcript*, *Prover*, *Openings and
//! proof*).
//!
//! `ĝ_1` comes from `f`'s values: `f` folded on `K`'s fold cosets (the coset
//! fold of `iopp::fold`) is `ĝ_1` on `L_0^{k_0}`. A polynomial of `d_1 =
//! T/k_0` coefficients is fixed by its values on any `d_1` points, and in
//! the stored (bit-reversed) order the first `T` points of `K` are the coset
//! `s·⟨ω_T⟩`, whose fold cosets give the first `d_1` points of `L_0^{k_0}`,
//! the coset `s^{k_0}·⟨ω_{d_1}⟩`: `ĝ_1` is the interpolant of `f`'s fold
//! there, and the prover reads `f` on those `T` points only (`f` has degree
//! `< T`, so this is the interpolant of its fold on all of `L_0^{k_0}`). The
//! answers at round 1's shift points, anywhere in `L_0^{k_0}`, are `ĝ_1`'s
//! values from its coefficients. Later
//! polynomials stay in coefficient form (`quotient`, `deg_cor`,
//! `poly_fold`); each `g_i` is `ĝ_i` evaluated on `L_i`, one `EF` column
//! committed as its `k` base columns in a salted tree of `k_i`-row coset
//! leaves.

use std::sync::Arc;

use p3_field::TwoAdicField;
use pq_primitives::Suite;
use pq_prover::ProofRng;

use super::poly::{Ans, deg_cor, eval_ext, poly_fold, quotient};
use super::proof::{StirProof, StirRound};
use super::{Geometry, StirParams, ood};
use crate::field::BExt;
use crate::iopp::fold::{flatten, fold_word, unflatten};
use crate::merkle::{self, Tree};
use crate::stark::BParams;
use crate::zk::rng::salts;
use crate::{Transcript, ntt};

/// A cheating STIR prover's deviations (test entry points only, feature
/// `test-config`); the default is the honest prover. Each deviation
/// changes one message and continues the transcript consistently with it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StirCheat {
    /// `(i, j)`: round `i`'s reply `β_{i,j}` (`j` from 0) off by one.
    pub ood_offset: Option<(usize, usize)>,
    /// `i`: `ĝ_i` folded from `f̂_{i−1}` at `r_{i−1}^fold + 1` (`1 ≤ i ≤ M`).
    pub stale_fold: Option<usize>,
    /// The final polynomial's constant term off by one.
    pub final_offset: bool,
}

/// `fold_word`'s result as coefficients: the interpolant of `word` on the
/// coset `shift·⟨ω⟩` (stored order), its first `len` coefficients.
fn interpolate<F: TwoAdicField + Ord, EF: BExt<F>>(word: &[EF], shift: F, len: usize) -> Vec<EF> {
    let coeffs = ntt::coeffs_from_coset_evals(flatten::<F, EF>(word), shift);
    let mut out = unflatten::<F, EF>(&coeffs.values);
    out.truncate(len);
    out
}

/// `ĝ` at each of `points` (Horner), in parallel with the `parallel`
/// feature.
fn answers_at<EF: p3_field::Field>(g_hat: &[EF], points: &[EF]) -> Vec<EF> {
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        points.par_iter().map(|&x| eval_ext(g_hat, x)).collect()
    }
    #[cfg(not(feature = "parallel"))]
    points.iter().map(|&x| eval_ext(g_hat, x)).collect()
}

/// The smallest `ĝ` that [`quotient_by_evals`] takes; below it the
/// synthetic divisions are as fast.
const MIN_EVAL_QUOTIENT: usize = 256;

/// `quotient(g_hat, ans)`, the quotient of `ĝ` by `V̂_G`, computed in
/// evaluation form on the coset `shift·⟨ω_n⟩`, `n = |ĝ|`: there it is
/// `(ĝ − Âns)/V̂_G` point by point (`Âns` and `V̂_G` from their
/// coefficients, all three by one transform each), then interpolated. With
/// `ans` holding `ĝ`'s values on `G`, `ĝ − Âns` is a multiple of `V̂_G` and
/// the result is the synthetic divisions' to the coefficient. `None`
/// (the caller divides) for an `n` that is no power of two or below
/// [`MIN_EVAL_QUOTIENT`], or a coset that meets `G`.
fn quotient_by_evals<F: TwoAdicField + Ord, EF: BExt<F>>(
    g_hat: &[EF],
    ans: &Ans<EF>,
    shift: F,
) -> Option<Vec<EF>> {
    let (n, g) = (g_hat.len(), ans.len());
    if !n.is_power_of_two() || n < MIN_EVAL_QUOTIENT || n <= g {
        return None;
    }
    let evals = |c: &[EF]| -> Vec<EF> {
        let mut c = c.to_vec();
        c.resize(n, EF::ZERO);
        unflatten::<F, EF>(&ntt::evals_on_coset(flatten::<F, EF>(&c), 0, shift).values)
    };
    let v = evals(&ans.vanishing_coeffs());
    if v.iter().any(|x| x.is_zero()) {
        return None;
    }
    let v_inv = p3_field::batch_multiplicative_inverse(&v);
    let a = evals(&ans.interpolant_coeffs());
    let mut q = evals(g_hat);
    let at = |(j, x): (usize, &mut EF)| *x = (*x - a[j]) * v_inv[j];
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        q.par_iter_mut().enumerate().for_each(at);
    }
    #[cfg(not(feature = "parallel"))]
    q.iter_mut().enumerate().for_each(at);
    let mut q = interpolate(&q, shift, n);
    debug_assert!(
        q[n - g..].iter().all(|c| c.is_zero()),
        "ĝ − Âns is a multiple of V̂_G"
    );
    q.truncate(n - g);
    Some(q)
}

/// STIR's proof of `f` for the degree bound `T = 2^log_degree`, `codeword`
/// holding `f` on the first `T` points of `K` (stored order) or more (only
/// those are read), with `cheat`'s deviations; returns the proof and round
/// 1's shift indices in draw order (the positions of the input trees).
pub(super) fn prove<S, EF>(
    b: &BParams,
    p: &StirParams,
    codeword: &[EF],
    log_degree: usize,
    transcript: &mut Transcript<S>,
    salt_rng: &mut ProofRng<S>,
    cheat: &StirCheat,
) -> (StirProof<S, EF>, Vec<usize>)
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    phase!(StirFold);
    let log_lde = log_degree + b.log_blowup;
    assert!(
        codeword.len() >= 1 << log_degree && codeword.len() <= 1 << log_lde,
        "STIR reads f on the first T points of K"
    );
    let geo = Geometry::<S::F>::new(log_lde, log_degree, p);
    let m = geo.m();
    let t = geo.queries(b, p);
    let r = &geo.rounds;
    let one_off = |i: usize, x: EF| {
        if cheat.stale_fold == Some(i) {
            x + EF::ONE
        } else {
            x
        }
    };

    // Transcript 1, then ĝ_1 from f's values.
    let fold0_pow = transcript.grind(b.pow.commit);
    let r_fold: EF = transcript.sample_ext();
    // f on s·⟨ω_T⟩, folded onto s^{k_0}·⟨ω_{d_1}⟩.
    let folded = fold_word(
        codeword[..1 << log_degree].to_vec(),
        log_degree,
        r[0].log_fold,
        geo.domains[0].shift(),
        one_off(1, r_fold),
    );
    phase!(StirLde);
    let mut g_hat = interpolate(
        &folded,
        geo.folded[0].shift(),
        1 << r.get(1).map_or(0, |d| d.log_degree),
    );
    drop(folded);

    let mut rounds = Vec::with_capacity(m);
    let mut trees: Vec<Tree<S>> = Vec::with_capacity(m);
    // shifts[i − 1]: round i's shift indices, in draw order.
    let mut shifts: Vec<Vec<usize>> = Vec::with_capacity(m);
    for i in 1..=m {
        // g_i on L_i, committed.
        phase!(StirLde);
        let evals = ntt::evals_on_coset(
            flatten::<S::F, EF>(&g_hat),
            r[i].log_n - r[i].log_degree,
            geo.domains[i].shift(),
        );
        let s = salts(salt_rng, 1 << r[i].log_leaves(), b.salt_elems);
        let cap = {
            nested_phase!(StirMerkle);
            let (cap, tree) = merkle::commit::<S>(
                &[Arc::new(evals)],
                Some(s),
                b.cap_height,
                Some(1 << r[i].log_fold),
            );
            for digest in &cap {
                transcript.observe_digest(digest);
            }
            trees.push(tree);
            cap
        };

        // The out-of-domain samples and their replies.
        phase!(StirQuotient);
        let ood = ood::sample(
            || transcript.sample_ext::<EF>(),
            p.ood_samples,
            |x| geo.excluded(i, *x),
        );
        let mut ood_answers: Vec<EF> = ood.iter().map(|&x| eval_ext(&g_hat, x)).collect();
        if let Some((ci, j)) = cheat.ood_offset
            && ci == i
            && let Some(beta) = ood_answers.get_mut(j)
        {
            *beta += EF::ONE;
        }
        for beta in &ood_answers {
            transcript.observe_ext(beta);
        }

        // The round message.
        let pow = transcript.grind(b.pow.commit);
        let r_fold: EF = transcript.sample_ext();
        let r_comb: EF = transcript.sample_ext();
        let log_leaves = r[i - 1].log_leaves();
        let idx: Vec<usize> = (0..t[i - 1])
            .map(|_| transcript.sample_index(log_leaves))
            .collect();

        // G_i: the out-of-domain points, then the distinct shift points.
        let points: Vec<EF> = ood
            .iter()
            .copied()
            .chain(geo.shift_points::<EF>(i, &idx))
            .collect();
        let answers = answers_at(&g_hat, &points);
        let ans = Ans::new(&points, &answers).expect("G_i is a set");
        // On L_i's coset, which G_i avoids (§12.8, Domains).
        let q = quotient_by_evals(&g_hat, &ans, geo.domains[i].shift())
            .unwrap_or_else(|| quotient(&g_hat, &ans));
        let f_hat = deg_cor(&q, r_comb, ans.len());
        phase!(StirFold);
        g_hat = poly_fold(&f_hat, r[i].log_fold, one_off(i + 1, r_fold));

        rounds.push(StirRound {
            cap,
            ood_answers,
            pow,
        });
        shifts.push(idx);
    }

    // Transcript 3: the final polynomial p̂ = PolyFold(f̂_M, k_M, r_M^fold),
    // then the final indices.
    let mut final_poly = g_hat;
    if cheat.final_offset
        && let Some(c) = final_poly.first_mut()
    {
        *c += EF::ONE;
    }
    for c in &final_poly {
        transcript.observe_ext(c);
    }
    let query_pow = transcript.grind(b.pow.query);
    let final_leaves = r[m].log_leaves();
    let finals: Vec<usize> = (0..t[m])
        .map(|_| transcript.sample_index(final_leaves))
        .collect();

    // Round i's tree is opened at round i + 1's shift indices, round M's at
    // the final indices.
    let openings = trees
        .iter()
        .zip(shifts.iter().skip(1).chain(core::iter::once(&finals)))
        .map(|(tree, leaves)| tree.open(leaves))
        .collect();
    let positions = shifts.into_iter().next().unwrap_or_default();
    let proof = StirProof {
        fold0_pow,
        rounds,
        final_poly,
        query_pow,
        openings,
    };
    (proof, positions)
}

#[cfg(test)]
mod tests {
    use p3_goldilocks::Goldilocks;
    use p3_koala_bear::KoalaBear;

    use super::*;
    use crate::field::{Gl3, Kb5, Kb6};

    /// The quotient in evaluation form equals the synthetic divisions', for
    /// points in the extension and in the base field, `|G|` from 1 to 300.
    fn same_quotient<F: TwoAdicField + Ord, EF: BExt<F>>() {
        let n = 1024;
        let g_hat: Vec<EF> = (0..n as u64)
            .map(|i| {
                EF::from_u64(i.wrapping_mul(0x9E37_79B9) % 1_000_003)
                    + EF::GENERATOR * EF::from_u64(i)
            })
            .collect();
        let shift = F::GENERATOR;
        for g in [1usize, 7, 64, 300] {
            let points: Vec<EF> = (0..g as u64)
                .map(|j| {
                    if j % 2 == 0 {
                        EF::from(F::from_u64(j + 2).square())
                    } else {
                        EF::GENERATOR + EF::from_u64(j)
                    }
                })
                .collect();
            let answers: Vec<EF> = points.iter().map(|&x| eval_ext(&g_hat, x)).collect();
            let ans = Ans::new(&points, &answers).expect("distinct points");
            let fast = quotient_by_evals::<F, EF>(&g_hat, &ans, shift).expect("applies");
            assert_eq!(fast, quotient(&g_hat, &ans), "|G| = {g}");
        }
    }

    #[test]
    fn quotient_by_evals_is_the_synthetic_divisions() {
        same_quotient::<Goldilocks, Gl3>();
        same_quotient::<KoalaBear, Kb5>();
        same_quotient::<KoalaBear, Kb6>();
    }
}
