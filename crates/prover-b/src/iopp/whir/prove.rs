//! WHIR's prover (spec §12.9, *Transcript*, *Prover*, *Openings and
//! proof*).
//!
//! `f̂_1` comes from `f`'s values: in the stored (bit-reversed) order the
//! first `T` points of `K` are the coset `s·⟨ω_T⟩`, and `f` folded there by
//! `α_{0,1}, …, α_{0,k_0}` (one challenge per binary fold, `iopp::fold`) is
//! `f̂_1`'s univariate polynomial on `s^{2^{k_0}}·⟨ω_{T/2^{k_0}}⟩`, a coset
//! of `2^{m_1}` points: `f̂_1`'s coefficients are its interpolant there. Later
//! polynomials stay in coefficient form ([`fold_coeffs`]); each `f_i` is
//! `f̂_i` evaluated on `L_i`, one `EF` column committed as its `k` base
//! columns in a salted tree of `2^{k_i}`-row coset leaves. The sumcheck
//! runs on hypercube tables of `f̂_i` and of the weight `W_i`, both folded
//! with the challenges.

use std::sync::Arc;

use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use pq_primitives::Suite;
use pq_prover::ProofRng;

use super::proof::{WhirProof, WhirRound};
use super::sumcheck::{fold_coeffs, fold_table, hypercube_evals, round_poly_tables};
use super::weight::{add_eq_tables, pow_point};
use super::{Geometry, WhirParams};
use crate::field::BExt;
use crate::iopp::fold::{flatten, fold_word_with, unflatten};
use crate::iopp::stir::ood;
use crate::iopp::stir::poly::eval_ext;
use crate::merkle::{self, Tree};
use crate::stark::BParams;
use crate::zk::rng::salts;
use crate::{Transcript, ntt};

/// A cheating WHIR prover's deviations (test entry points only, feature
/// `test-config`); the default is the honest prover. Each deviation
/// changes one message and continues the transcript consistently with it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WhirCheat {
    /// `(i, j)`: iteration `i`'s reply `y_{i,j}` (`j` from 0) off by one.
    pub ood_offset: Option<(usize, usize)>,
    /// `(i, ℓ)`: iteration `i`'s `ĥ_{i,ℓ}(0)` (`ℓ` from 0) off by one.
    pub sumcheck_offset: Option<(usize, usize)>,
    /// The final polynomial's constant term off by one.
    pub final_offset: bool,
    /// `i`: `f_i` committed as `f̂_i + 1` on `L_i`, every opened value off
    /// by one, while the replies and the sumcheck use `f̂_i`.
    pub word_offset: Option<usize>,
}

/// The interpolant of `word` on the coset `shift·⟨ω⟩` (stored order), its
/// first `len` coefficients.
fn interpolate<F: TwoAdicField + Ord, EF: BExt<F>>(word: &[EF], shift: F, len: usize) -> Vec<EF> {
    let coeffs = ntt::coeffs_from_coset_evals(flatten::<F, EF>(word), shift);
    let mut out = unflatten::<F, EF>(&coeffs.values);
    out.truncate(len);
    out
}

/// WHIR's proof of `f` for the degree bound `T = 2^log_degree`, `codeword`
/// holding `f` on the first `T` points of `K` (stored order) or more (only
/// those are read), with `cheat`'s deviations; returns the proof and the
/// input positions (iteration 1's shift indices, the final indices at `M =
/// 1`) in draw order.
pub(super) fn prove<S, EF>(
    b: &BParams,
    p: &WhirParams,
    codeword: &[EF],
    log_degree: usize,
    transcript: &mut Transcript<S>,
    salt_rng: &mut ProofRng<S>,
    cheat: &WhirCheat,
) -> (WhirProof<S, EF>, Vec<usize>)
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    phase!(WhirFold);
    let log_lde = log_degree + b.log_blowup;
    assert!(
        codeword.len() >= 1 << log_degree && codeword.len() <= 1 << log_lde,
        "WHIR reads f on the first T points of K"
    );
    let geo = Geometry::<S::F>::new(log_lde, log_degree, p);
    let m = geo.rounds.len();
    let t = &p.round_queries;
    let s = p.ood_samples;
    let r = &geo.rounds;

    // Transcript 1: round 0's folding challenges, each after its witness.
    let mut fold0_pows = Vec::with_capacity(r[0].log_fold);
    let mut alphas = Vec::with_capacity(r[0].log_fold);
    for _ in 0..r[0].log_fold {
        fold0_pows.push(transcript.grind(b.pow.commit));
        alphas.push(transcript.sample_ext::<EF>());
    }
    // f on s·⟨ω_T⟩, folded onto s^{2^{k_0}}·⟨ω_{T/2^{k_0}}⟩: f̂_1.
    let folded = fold_word_with(
        codeword[..1 << log_degree].to_vec(),
        log_degree,
        geo.domains[0].shift(),
        &alphas,
    );
    phase!(WhirLde);
    let mut coeffs = interpolate(
        &folded,
        geo.domains[0].shift().exp_power_of_2(r[0].log_fold),
        1 << (log_degree - r[0].log_fold),
    );
    drop(folded);

    let mut rounds = Vec::with_capacity(m.saturating_sub(1));
    let mut trees: Vec<Tree<S>> = Vec::with_capacity(m.saturating_sub(1));
    // shifts[i − 1]: iteration i's shift indices, in draw order.
    let mut shifts: Vec<Vec<usize>> = Vec::with_capacity(m.saturating_sub(1));
    // W_i on the hypercube of f̂_i's variables (W_1 starts at 0: ŵ_0 = 0).
    let mut weight: Vec<EF> = Vec::new();
    for i in 1..m {
        let vars = r[i].log_degree;
        // f_i on L_i, committed.
        phase!(WhirLde);
        let committed = if cheat.word_offset == Some(i) {
            let mut c = coeffs.clone();
            c[0] += EF::ONE;
            c
        } else {
            coeffs.clone()
        };
        let evals = ntt::evals_on_coset(
            flatten::<S::F, EF>(&committed),
            r[i].log_domain - vars,
            geo.domains[i].shift(),
        );
        drop(committed);
        let leaf_salts = salts(salt_rng, 1 << r[i].log_leaves(), b.salt_elems);
        let cap = {
            nested_phase!(WhirMerkle);
            let (cap, tree) = merkle::commit::<S>(
                &[Arc::new(evals)],
                Some(leaf_salts),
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
        phase!(WhirSumcheck);
        let oods = ood::sample(|| transcript.sample_ext::<EF>(), s, |x| geo.excluded(i, *x));
        let mut ood_answers: Vec<EF> = oods.iter().map(|&x| eval_ext(&coeffs, x)).collect();
        if let Some((ci, j)) = cheat.ood_offset
            && ci == i
            && let Some(y) = ood_answers.get_mut(j)
        {
            *y += EF::ONE;
        }
        for y in &ood_answers {
            transcript.observe_ext(y);
        }

        // The shift message.
        let pow = transcript.grind(b.pow.commit);
        let gamma: EF = transcript.sample_ext();
        let log_leaves = r[i - 1].log_leaves();
        let idx: Vec<usize> = (0..t[i - 1])
            .map(|_| transcript.sample_index(log_leaves))
            .collect();

        // W_i = W_{i−1}(α_{i−1}, ·) + Σ γ^j·eq(pow(o_j), ·) + Σ γ^{s+j}·eq(pow(z_j), ·).
        if weight.is_empty() {
            weight = vec![EF::ZERO; 1 << vars];
        }
        let points = oods
            .iter()
            .copied()
            .chain(idx.iter().map(|&j| EF::from(geo.folded_point(i - 1, j))));
        let mut coeff = gamma;
        let terms: Vec<(Vec<EF>, EF)> = points
            .map(|z| {
                let term = (pow_point(z, vars), coeff);
                coeff *= gamma;
                term
            })
            .collect();
        add_eq_tables(&mut weight, &terms);

        // The sumcheck rounds.
        let mut table = hypercube_evals(&coeffs);
        let mut sumcheck = Vec::with_capacity(r[i].log_fold);
        let mut fold_pows = Vec::with_capacity(r[i].log_fold);
        for l in 0..r[i].log_fold {
            let [mut h0, _, h2] = round_poly_tables(&table, &weight);
            if cheat.sumcheck_offset == Some((i, l)) {
                h0 += EF::ONE;
            }
            transcript.observe_ext(&h0);
            transcript.observe_ext(&h2);
            sumcheck.push([h0, h2]);
            fold_pows.push(transcript.grind(b.pow.commit));
            let alpha: EF = transcript.sample_ext();
            table = fold_table(&table, alpha);
            weight = fold_table(&weight, alpha);
            coeffs = fold_coeffs(&coeffs, alpha);
        }

        rounds.push(WhirRound {
            cap,
            ood_answers,
            pow,
            sumcheck,
            fold_pows,
        });
        shifts.push(idx);
    }

    // Transcript 3: the final polynomial f̂_M, then the final indices.
    phase!(WhirFold);
    let mut final_poly = coeffs;
    if cheat.final_offset
        && let Some(c) = final_poly.first_mut()
    {
        *c += EF::ONE;
    }
    for c in &final_poly {
        transcript.observe_ext(c);
    }
    let query_pow = transcript.grind(b.pow.query);
    let final_leaves = r[m - 1].log_leaves();
    let finals: Vec<usize> = (0..t[m - 1])
        .map(|_| transcript.sample_index(final_leaves))
        .collect();

    // f_i's tree is opened at iteration i + 1's shift indices, f_{M−1}'s at
    // the final indices.
    let openings = trees
        .iter()
        .zip(shifts.iter().skip(1).chain(core::iter::once(&finals)))
        .map(|(tree, leaves)| tree.open(leaves))
        .collect();
    let positions = if m > 1 {
        shifts.into_iter().next().unwrap_or_default()
    } else {
        finals
    };
    let proof = WhirProof {
        fold0_pows,
        rounds,
        final_poly,
        query_pow,
        openings,
    };
    (proof, positions)
}
