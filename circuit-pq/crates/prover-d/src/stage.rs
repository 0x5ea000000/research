//! One stage of the masked WHIR (ePrint 2026/391, Construction 11.1, as
//! prover C's, spec §14.6): the committed oracle, the masked sumcheck that
//! folds its rows, and the code switch to the next oracle's claim.
//!
//! **The oracle.** Stage `i`'s oracle holds `2^{k_i}` rows (`K` at stage 1,
//! `EF` later), each the novel-basis coefficients ([`crate::code`]) `(r_b,
//! s_b, M_b, 0…)`: `t_i` uniform seeds, the `p_i` mask slots `(ŝ_0(b),
//! ŝ_1(b))` of the stage's mask tuple ([`Mask`] with 2 terms; at stage 1 their
//! `K` coordinates), then the row's `D_i` message coordinates. Seeds in the
//! lowest coefficients make any `t_i` evaluations uniform (Lemma 3.29:
//! `span{X_j : j < t}` is the polynomials of degree below `t`). Leaf `x` is
//! every row's value at point `x`, then at the last stage the mask row's
//! `g(x)`, then `SALT_ELEMS` salt elements.
//!
//! **The sumcheck.** The claim is `μ = ⟨c, M⟩` on the flat message. The
//! prover sends `µ̃ = Σ_b U(b)`; `ε ← EF`; the sumcheck of `U + ε·Σ_j c(X,
//! j)·M(X, j)` over the `k_i` row variables from `µ̃ + ε·μ` leaves a claim on
//! the folded row ([`Folded`]).
//!
//! What both sides compute from the transcript (the folded claim, the next
//! claim) is one function each, called by the prover and the verifier.
//!
//! **Tables** are indexed with their first variable as the most significant
//! bit: binding a variable folds the two halves. A round sends every
//! coefficient of its polynomial `h` but the linear one, which the verifier
//! recovers from the round's check `h(0) + h(1) = target`; in characteristic
//! 2 that check reads `h_1 + h_2 + … + h_d = target`, since `2·h_0 = 0`.

use core::fmt;

use rand::rngs::StdRng;
use rayon::prelude::*;

use crate::bits::Table;
use crate::code::{basis_at, encode, eq_table, point};
use crate::config::{MAX_DRAWS, Stage};
use crate::field::{
    BasedVectorSpace, EF, Field, K, PAR_MIN, PrimeCharacteristicRing, add_scaled, coord_form, dot,
    fold, load, par_sum, sum_packed,
};
use crate::mask::{Mask, MaskRounds};
use crate::merkle::{Hash, Opening, Tree};
use crate::rng;
use crate::transcript::Transcript;

/// `t` with its first variable bound to `r`: `t_lo + r·(t_hi − t_lo)`.
pub(crate) fn bind(t: &mut Vec<EF>, r: EF) {
    let half = t.len() / 2;
    let (lo, hi) = t.split_at_mut(half);
    fold(lo, hi, r);
    t.truncate(half);
}

/// The constant and quadratic coefficients of `Σ_j c(X, j)·f(X, j)`, both
/// tables linear in their first variable `X`.
pub(crate) fn product_round(c: &[EF], f: &(impl Table + ?Sized)) -> [EF; 2] {
    let half = c.len() / 2;
    let (c0, c1) = c.split_at(half);
    par_sum(half.div_ceil(PAR_MIN), |chunk| {
        let from = chunk * PAR_MIN;
        let to = half.min(from + PAR_MIN);
        let (c0, c1) = (&c0[from..to], &c1[from..to]);
        sum_packed(
            to - from,
            |j| {
                let (c0, f0) = (load(c0, j), f.packed(from + j));
                let f1 = f.packed(from + half + j);
                [c0 * f0, (c0 + load(c1, j)) * (f0 + f1)]
            },
            |j| {
                let (f0, f1) = (f.at(from + j), f.at(from + half + j));
                [c0[j] * f0, (c0[j] + c1[j]) * (f0 + f1)]
            },
        )
    })
}

/// `h(x)` for the round polynomial sent as `sent = [h_0, h_2, …, h_d]`, with
/// the linear coefficient recovered from `h(0) + h(1) = target`.
pub(crate) fn next_target(sent: &[EF], target: EF, x: EF) -> EF {
    let linear = sent[1..].iter().fold(target, |a, &c| a + c);
    let high = sent[1..].iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c);
    (high * x + linear) * x + sent[0]
}

/// A row element: `K` at stage 1, `EF` later.
pub trait Elem: BasedVectorSpace<K> + Copy + Default + Send + Sync {
    /// A uniform element.
    fn draw(rng: &mut StdRng) -> Self;
    /// A row's mask slots from `(ŝ_0(b), ŝ_1(b))`.
    fn slots(s: &[EF]) -> Vec<Self>;
    /// The element in `EF`.
    fn to_ef(self) -> EF;
}

impl Elem for K {
    fn draw(rng: &mut StdRng) -> Self {
        rng::k(rng)
    }
    fn slots(s: &[EF]) -> Vec<Self> {
        s.iter().flat_map(|x| x.coefficients()).collect()
    }
    fn to_ef(self) -> EF {
        EF::from(self)
    }
}

impl Elem for EF {
    fn draw(rng: &mut StdRng) -> Self {
        rng::ef(rng)
    }
    fn slots(s: &[EF]) -> Vec<Self> {
        s.to_vec()
    }
    fn to_ef(self) -> EF {
        self
    }
}

/// The `K` coordinates of a row element at stage `i` (from 0).
pub(crate) fn elem_dim(i: usize) -> usize {
    if i == 0 {
        <K as BasedVectorSpace<K>>::DIMENSION
    } else {
        <EF as BasedVectorSpace<K>>::DIMENSION
    }
}

/// `flat` (at most `2^k·D` coordinates, row `b` the `D` from `b·D`) at the
/// message positions of a `2^k × R` table.
pub(crate) fn table<T: Copy + Default>(flat: &[T], stage: &Stage) -> Vec<T> {
    let r = 1 << stage.log_row;
    let mut out = vec![T::default(); r << stage.log_fold];
    for (row, data) in out.chunks_mut(r).zip(flat.chunks(stage.data)) {
        row[stage.queries + stage.slots..][..data.len()].copy_from_slice(data);
    }
    out
}

/// A stage's committed oracle: its rows, their mask tuple, its leaves and its
/// tree. Secret, so without `Debug`.
pub struct Oracle {
    /// `2^k × R` coefficients.
    pub(crate) rows: Vec<EF>,
    /// The mask tuple the mask slots come from.
    mask: Mask,
    /// The mask row's `R` coefficients, at the last stage.
    pub(crate) mask_row: Option<Vec<EF>>,
    tree: Tree,
    /// A leaf's elements before the mask row's value.
    columns: usize,
}

impl Oracle {
    /// Commits the flat message `message` in one salted tree, with the
    /// base-case mask row `mask_row` as one more row at the last stage. The
    /// mask tuple, then the seeds row by row, come from `rng`, the salts from
    /// `salts`.
    ///
    /// # Panics
    ///
    /// If the message is longer than the stage's rows hold.
    pub fn commit<T: Elem>(
        stage: &Stage,
        message: &[T],
        mask_row: Option<Vec<EF>>,
        salt_elems: usize,
        rng: &mut StdRng,
        salts: &mut StdRng,
    ) -> Self {
        assert!(
            message.len() <= stage.data << stage.log_fold,
            "the message fits the stage's rows"
        );
        let mask = Mask::draw(rng, stage.log_fold, 2);
        let r = 1 << stage.log_row;
        let mut rows = table(message, stage);
        for (row, slots) in rows.chunks_mut(r).zip(mask.rows()) {
            row[..stage.queries].fill_with(|| T::draw(rng));
            row[stage.queries..][..stage.slots].copy_from_slice(&T::slots(&slots));
        }
        // One column per coordinate of every row and of the mask row, and
        // the salt's, zero until the others are encoded.
        let dim = T::DIMENSION;
        let columns = dim << stage.log_fold;
        let masks = mask_row.as_ref().map_or(0, |_| 3);
        let width = columns + masks + salt_elems;
        let mut coeffs = K::zero_vec(width << stage.log_row);
        coeffs
            .par_chunks_mut(width)
            .enumerate()
            .for_each(|(j, out)| {
                for (out, row) in out.chunks_mut(dim).zip(rows.chunks(r)) {
                    out.copy_from_slice(row[j].as_basis_coefficients_slice());
                }
                if let Some(g) = &mask_row {
                    out[columns..][..masks].copy_from_slice(&g[j].coefficients());
                }
            });
        let mut leaves = encode(&coeffs, width, stage.log_domain);
        // The salts in leaf order from the one stream.
        for leaf in leaves.chunks_mut(width) {
            leaf[columns + masks..].fill_with(|| rng::k(salts));
        }
        Self {
            rows: rows.into_iter().map(T::to_ef).collect(),
            mask,
            mask_row,
            tree: Tree::new(leaves, width),
            columns,
        }
    }

    /// The oracle's root.
    pub fn root(&self) -> Hash {
        self.tree.root()
    }

    /// The opening of the sorted, distinct `leaves`, without the mask row's
    /// values, which the verifier recomputes.
    pub(crate) fn open(&self, leaves: &[usize]) -> Opening {
        let salt_at = match self.mask_row {
            Some(_) => self.columns + 3,
            None => self.columns,
        };
        Opening {
            leaves: leaves
                .iter()
                .map(|&x| {
                    let leaf = self.tree.leaf(x);
                    [&leaf[..self.columns], &leaf[salt_at..]].concat()
                })
                .collect(),
            siblings: self.tree.siblings(leaves),
        }
    }
}

/// The claim `value = ⟨form, M⟩` on an oracle's flat message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    /// `c`.
    pub form: Vec<EF>,
    /// `μ`.
    pub value: EF,
}

/// The claim on a stage's folded row after its sumcheck: `value = ⟨form,
/// M̄⟩` over the row's `used` coefficients.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Folded {
    /// `γ_1, …, γ_k`.
    pub gamma: Vec<EF>,
    /// `F`: `ε·c̄`, plus the mask's form `slU = (1, Γ)`, `Γ = Σ γ`, on the
    /// mask slots.
    pub form: Vec<EF>,
    /// `μ'`.
    pub value: EF,
}

impl Folded {
    /// From the bound table `bound` of the claim's form.
    fn new(stage: &Stage, bound: &[EF], epsilon: EF, gamma: Vec<EF>, value: EF) -> Self {
        let mut form: Vec<EF> = bound[..stage.used].iter().map(|&c| epsilon * c).collect();
        let slots = [EF::ONE, gamma.iter().copied().sum()];
        // Stage 1's slots are the `K` coordinates of the later stages' two.
        let slots = if stage.slots == slots.len() {
            slots.to_vec()
        } else {
            coord_form(&slots)
        };
        for (f, s) in form[stage.queries..].iter_mut().zip(slots) {
            *f += s;
        }
        Self { gamma, form, value }
    }
}

/// The messages of a stage's sumcheck.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumcheckMessages {
    /// `µ̃`, the sum of the mask polynomial.
    pub mask_sum: EF,
    /// Per round, the constant and the quadratic coefficient; the verifier
    /// recovers the linear one from the round's check.
    pub rounds: Vec<[EF; 2]>,
}

/// The prover's side: the messages, the folded claim and the folded row's
/// `used` coefficients.
pub(crate) fn prove_sumcheck(
    stage: &Stage,
    oracle: &Oracle,
    claim: &Claim,
    transcript: &mut Transcript,
) -> (SumcheckMessages, Folded, Vec<EF>) {
    let mask_sum = oracle.mask.sum();
    transcript.absorb_ef(&[mask_sum]);
    let epsilon = transcript.sample();
    let mut target = mask_sum + epsilon * claim.value;
    let mut form = table(&claim.form, stage);
    let mut row = oracle.rows.clone();
    let mut mask = MaskRounds::new(&oracle.mask);
    let (mut rounds, mut gamma) = (Vec::new(), Vec::new());
    for _ in 0..stage.log_fold {
        let [constant, quadratic] = product_round(&form, &row[..]);
        let u = mask.round();
        let sent = [u[0] + epsilon * constant, u[2] + epsilon * quadratic];
        transcript.absorb_ef(&sent);
        let g = transcript.sample();
        target = next_target(&sent, target, g);
        bind(&mut form, g);
        bind(&mut row, g);
        mask.fold(g);
        rounds.push(sent);
        gamma.push(g);
    }
    row.truncate(stage.used);
    let folded = Folded::new(stage, &form, epsilon, gamma, target);
    (SumcheckMessages { mask_sum, rounds }, folded, row)
}

/// The verifier's side: every round's check is consumed into the folded
/// claim, so nothing is rejected here.
pub(crate) fn verify_sumcheck(
    stage: &Stage,
    claim: &Claim,
    messages: &SumcheckMessages,
    transcript: &mut Transcript,
) -> Folded {
    transcript.absorb_ef(&[messages.mask_sum]);
    let epsilon = transcript.sample();
    let mut target = messages.mask_sum + epsilon * claim.value;
    let mut form = table(&claim.form, stage);
    let mut gamma = Vec::with_capacity(stage.log_fold);
    for sent in &messages.rounds {
        transcript.absorb_ef(sent);
        let g = transcript.sample();
        target = next_target(sent, target, g);
        bind(&mut form, g);
        gamma.push(g);
    }
    Folded::new(stage, &form, epsilon, gamma, target)
}

/// Every draw of a resampled challenge was refused: the prover restarts the
/// attempt, the verifier rejects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfDraws;

impl fmt::Display for OutOfDraws {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a challenge refused {MAX_DRAWS} times in a row")
    }
}

impl std::error::Error for OutOfDraws {}

/// A code switch's out-of-domain sample and answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutOfDomain {
    /// `z`, outside `K` and so outside every domain.
    pub point: EF,
    /// `β`, the form on the pad (not zero).
    pub pad_form: Vec<EF>,
    /// `y`.
    pub answer: EF,
}

/// Samples `z` until it is outside `K`, then `β ∈ EF^pad` until it is not
/// zero.
///
/// # Errors
///
/// [`OutOfDraws`] when either runs out of draws.
pub(crate) fn sample_out_of_domain(
    pad: usize,
    transcript: &mut Transcript,
) -> Result<(EF, Vec<EF>), OutOfDraws> {
    let point = transcript.sample_where(|z| z.coefficients()[1..] != [K::ZERO; 2])?;
    let pad_form = (0..MAX_DRAWS)
        .map(|_| transcript.sample_vec(pad))
        .find(|beta| beta.iter().any(|b| !b.is_zero()))
        .ok_or(OutOfDraws)?;
    Ok((point, pad_form))
}

/// `y = P_M̄(z) + ⟨β, pad⟩`, uniform through the pad (Lemma 9.4).
pub(crate) fn ood_answer(stage: &Stage, row: &[EF], pad: &[EF], z: EF, beta: &[EF]) -> EF {
    dot(&basis_at(z, stage.log_row)[..stage.used], row) + dot(beta, pad)
}

/// The claim on the next oracle: the combination by `1, ρ, ρ², …` of the
/// folded claim, the out-of-domain claim and, for each query in draw order
/// (repeats included), the claim that its column folds to the encoding of the
/// row at the queried point. `columns` holds the queries and their folded
/// columns; `stage` is the stage just folded.
pub(crate) fn next_claim(
    stage: &Stage,
    folded: Folded,
    ood: &OutOfDomain,
    columns: &[(usize, EF)],
    rho: EF,
) -> Claim {
    let Folded {
        mut form,
        mut value,
        ..
    } = folded;
    let mut power = rho;
    let mut add = |at: EF, answer: EF, power: EF| {
        let basis = basis_at(at, stage.log_row);
        add_scaled(&mut form, power, &basis[..stage.used]);
        value += power * answer;
    };
    add(ood.point, ood.answer, power);
    for &(x, column) in columns {
        power *= rho;
        add(point(x), column, power);
    }
    form.extend(ood.pad_form.iter().map(|&b| rho * b));
    Claim { form, value }
}

/// Samples the stage's `t` query indices, in draw order.
pub(crate) fn sample_queries(stage: &Stage, transcript: &mut Transcript) -> Vec<usize> {
    transcript.sample_indices(stage.queries, stage.log_domain)
}

/// The sorted, distinct leaves of `queries`.
pub(crate) fn distinct(queries: &[usize]) -> Vec<usize> {
    let mut leaves = queries.to_vec();
    leaves.sort_unstable();
    leaves.dedup();
    leaves
}

/// `Σ_b eq[b]·row_b(x)` from a leaf's first `eq.len()·dim` elements.
pub(crate) fn fold_column(leaf: &[K], eq: &[EF], dim: usize) -> EF {
    leaf.chunks(dim)
        .zip(eq)
        .map(|(c, &e)| match *c {
            [c] => e * c,
            _ => e * EF::new([c[0], c[1], c[2]]),
        })
        .sum()
}

/// The queries in draw order, each with its opened column folded by `gamma`.
pub(crate) fn fold_columns(
    queries: &[usize],
    leaves: &[usize],
    opening: &Opening,
    gamma: &[EF],
    dim: usize,
) -> Vec<(usize, EF)> {
    let eq = eq_table(gamma);
    queries
        .iter()
        .map(|&x| {
            let at = leaves.binary_search(&x).expect("a distinct query");
            (x, fold_column(&opening.leaves[at], &eq, dim))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use rand::SeedableRng;

    use super::*;

    /// A full sumcheck of `Σ_x c(x)·f(x)` by [`product_round`], [`bind`] and
    /// [`next_target`]: the final target is `c(r)·f(r)` at the challenges,
    /// and a wrong claim ends in a wrong final target.
    #[test]
    fn product_sumcheck_rounds() {
        let mut rng = StdRng::seed_from_u64(1);
        let n = 6;
        let c0 = rng::efs(&mut rng, 1 << n);
        let f0 = rng::efs(&mut rng, 1 << n);
        for lie in [EF::ZERO, EF::ONE] {
            let (mut c, mut f) = (c0.clone(), f0.clone());
            let mut target = dot(&c0, &f0) + lie;
            let mut r = Vec::new();
            for _ in 0..n {
                let sent = product_round(&c, &f[..]);
                // The full polynomial agrees with the sum over the halves.
                let x = rng::ef(&mut rng);
                let half = c.len() / 2;
                let at = |t: &[EF], j: usize| t[j] + x * (t[j + half] + t[j]);
                let direct: EF = (0..half).map(|j| at(&c, j) * at(&f, j)).sum();
                assert_eq!(next_target(&sent, dot(&c, &f), x), direct);
                target = next_target(&sent, target, x);
                bind(&mut c, x);
                bind(&mut f, x);
                r.push(x);
            }
            let end = dot(&eq_table(&r), &c0) * dot(&eq_table(&r), &f0);
            assert_eq!(end, c[0] * f[0]);
            assert_eq!(target == end, lie.is_zero());
        }
    }

    /// A round of degree 3: the recovered polynomial is the true one.
    #[test]
    fn cubic_round_recovery() {
        let mut rng = StdRng::seed_from_u64(3);
        let h = rng::efs(&mut rng, 4);
        let at = |x: EF| ((h[3] * x + h[2]) * x + h[1]) * x + h[0];
        let target = at(EF::ZERO) + at(EF::ONE);
        let x = rng::ef(&mut rng);
        assert_eq!(next_target(&[h[0], h[2], h[3]], target, x), at(x));
    }
}
