//! One stage of the masked WHIR (spec §14.6, *The stages*; ePrint 2026/391,
//! Construction 11.1): the committed oracle, the masked sumcheck that folds
//! its rows (steps a to c) and the code switch to the next oracle's claim
//! (step d).
//!
//! What both sides compute from the transcript (the folded claim, the next
//! claim) is one function each, called by the prover and the verifier.

use core::fmt;
use std::sync::Arc;

use p3_field::{Algebra, BasedVectorSpace, Field, TwoAdicField};
use pq_primitives::Suite;
use pq_prover::ProofRng;
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::{self, MerkleError, MultiOpening, Tree};
use pq_prover_b::zk::rng::salts;
use pq_prover_b::{Mat, Transcript};

use crate::code::{Rows, encode_rows, eq_table, fold_rows};
use crate::config::{MAX_DRAWS, RowLayout, Stage};
use crate::hooks::Hooks;
use crate::mask::{MaskRounds, StageMask};

/// Elements handled by one task of a parallel loop.
const BLOCK: usize = 1 << 10;

/// `Σ_i terms(block i)` over the blocks of `0..len`, in parallel with the
/// `parallel` feature. The sums are exact, so their order is immaterial.
pub(crate) fn sum_blocks<EF: Field, const N: usize>(
    len: usize,
    terms: impl Fn(core::ops::Range<usize>) -> [EF; N] + Sync,
) -> [EF; N] {
    let block = |i: usize| terms(i * BLOCK..((i + 1) * BLOCK).min(len));
    let add = |a: [EF; N], b: [EF; N]| core::array::from_fn(|i| a[i] + b[i]);
    let blocks = 0..len.div_ceil(BLOCK);
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        blocks
            .into_par_iter()
            .map(block)
            .reduce(|| [EF::ZERO; N], add)
    }
    #[cfg(not(feature = "parallel"))]
    blocks.map(block).fold([EF::ZERO; N], add)
}

/// Runs `f(i, block i)` on the blocks of `out`, in parallel with the
/// `parallel` feature.
fn for_each_block<T: Send>(out: &mut [T], f: impl Fn(usize, &mut [T]) + Sync) {
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        out.par_chunks_mut(BLOCK)
            .enumerate()
            .for_each(|(i, b)| f(i, b));
    }
    #[cfg(not(feature = "parallel"))]
    out.chunks_mut(BLOCK).enumerate().for_each(|(i, b)| f(i, b));
}

/// The flat table `t` with its leading variable bound to `gamma`:
/// `t_0 + γ·(t_1 − t_0)` for its halves.
pub(crate) fn bind<T: Field, EF: Field + Algebra<T>>(t: &[T], gamma: EF) -> Vec<EF> {
    let (lo, hi) = t.split_at(t.len() / 2);
    let mut out = EF::zero_vec(lo.len());
    for_each_block(&mut out, |i, block| {
        let from = i * BLOCK;
        for (j, o) in block.iter_mut().enumerate() {
            let (l, h) = (lo[from + j], hi[from + j]);
            *o = gamma * (h - l) + l;
        }
    });
    out
}

/// The constant and quadratic coefficients in `X` of `Σ_j c(X, j)·f(X, j)`,
/// both tables linear in their leading variable `X`.
fn round_coefficients<T: Field, EF: Field + Algebra<T>>(c: &[EF], f: &[T]) -> [EF; 2] {
    assert_eq!(c.len(), f.len(), "one coefficient per element");
    let (c0, c1) = c.split_at(c.len() / 2);
    let (f0, f1) = f.split_at(f.len() / 2);
    sum_blocks(c0.len(), |range| {
        let mut out = [EF::ZERO; 2];
        for j in range {
            out[0] += c0[j] * f0[j];
            out[1] += (c1[j] - c0[j]) * (f1[j] - f0[j]);
        }
        out
    })
}

/// `Σ_j c_j·f_j`.
fn dot<EF: Field>(c: &[EF], f: &[EF]) -> EF {
    assert_eq!(c.len(), f.len(), "one coefficient per element");
    c.iter().zip(f).map(|(&c, &f)| c * f).sum()
}

/// A linear form on a message: its coefficients on the main and on the
/// auxiliary block, flat.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearForm<EF> {
    /// `c`, on the main block.
    pub main: Vec<EF>,
    /// `d`, on the auxiliary block.
    pub aux: Vec<EF>,
}

impl<EF: Field> LinearForm<EF> {
    /// The form with its leading variable (the leading bit of the row) bound
    /// to `gamma`: folding by every challenge in turn gives
    /// `Σ_b c[(b, j)]·eq(b, γ)`.
    #[must_use]
    pub fn fold(&self, gamma: EF) -> Self {
        Self {
            main: bind(&self.main, gamma),
            aux: bind(&self.aux, gamma),
        }
    }

    fn scale(&mut self, factor: EF) {
        for part in [&mut self.main, &mut self.aux] {
            for_each_block(part, |_, block| {
                block.iter_mut().for_each(|c| *c *= factor);
            });
        }
    }
}

/// The claim `value = ⟨form.main, f⟩ + ⟨form.aux, v⟩` on an oracle's
/// message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim<EF> {
    /// `(c, d)`.
    pub form: LinearForm<EF>,
    /// `μ`.
    pub value: EF,
}

/// The claim on a stage's folded row after its sumcheck: `value =
/// ⟨form.main, f̄⟩ + ⟨form.aux, v̄⟩ + ⟨mask_form, s̄⟩`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Folded<EF> {
    /// `γ_1, …, γ_k`.
    pub gamma: Vec<EF>,
    /// `(c', d')`, the factor `ε` included.
    pub form: LinearForm<EF>,
    /// `slU`, one coefficient per mask slot.
    pub mask_form: Vec<EF>,
    /// `μ'`.
    pub value: EF,
}

impl<EF: Field> Folded<EF> {
    /// The form's value on a row.
    pub fn on(&self, row: &Rows<EF>) -> EF {
        dot(&self.form.main, &row.main)
            + dot(&self.form.aux, &row.aux)
            + dot(&self.mask_form, &row.mask)
    }
}

/// The messages of a stage's sumcheck.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumcheckMessages<F, EF> {
    /// `µ̃`, the sum of the mask polynomial.
    pub mask_sum: EF,
    /// Per round, the constant and the quadratic coefficient; the verifier
    /// recovers the linear one from the round's check.
    pub rounds: Vec<[EF; 2]>,
    /// Per round, the `pow_fold` witness, observed after the round's two
    /// coefficients and before its challenge.
    pub fold_pows: Vec<F>,
}

/// A fold's proof-of-work witness fails its check, or a round has no
/// witness or a witness no round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadFoldPow;

impl fmt::Display for BadFoldPow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a fold's proof of work fails")
    }
}

impl std::error::Error for BadFoldPow {}

/// `slU`: the mask polynomial at the challenges, `ŝ_0 + ŝ_1·Γ`, as a form on
/// the folded mask slots. At the first stage a slot is one base coordinate.
fn mask_form<F: Field, EF: BExt<F>>(first: bool, gamma: &[EF]) -> Vec<EF> {
    let sum: EF = gamma.iter().copied().sum();
    if first {
        let basis = |j| EF::from_basis_coefficients_fn(|i| F::from_bool(i == j));
        [EF::ONE, sum]
            .into_iter()
            .flat_map(|x| (0..EF::DIMENSION).map(move |j| x * basis(j)))
            .collect()
    } else {
        vec![EF::ONE, sum]
    }
}

/// The value at `x` of the round polynomial of coefficients `c0`, `c2` and
/// the `c1` that `h(0) + h(1) = target` gives.
fn next_target<EF: Field>([c0, c2]: [EF; 2], target: EF, x: EF) -> EF {
    let c1 = target - c0.double() - c2;
    c0 + x * (c1 + x * c2)
}

/// The prover's steps a to c on an oracle of `rows` masked by `mask`
/// (`first`: the base-field first oracle), with a proof of work of
/// `fold_pow` bits before each challenge: the messages, the folded claim
/// and the folded row `(f̄, v̄, s̄, r̄)`. For callers that run a sumcheck alone,
/// as the tests do; the protocol's prover calls the same code with its test
/// hooks.
///
/// # Panics
///
/// If the claim's form is not on the oracle's message.
pub fn prove_sumcheck<S, T, EF>(
    first: bool,
    rows: &Rows<T>,
    mask: &StageMask<EF>,
    claim: Claim<EF>,
    fold_pow: usize,
    transcript: &mut Transcript<S>,
) -> (SumcheckMessages<S::F, EF>, Folded<EF>, Rows<EF>)
where
    S: Suite,
    S::F: TwoAdicField,
    T: Field,
    EF: BExt<S::F> + Algebra<T>,
{
    let number = if first { 1 } else { 2 };
    let hooks = Hooks::none();
    prove_sumcheck_hooked(number, rows, mask, claim, fold_pow, transcript, &hooks)
}

/// [`prove_sumcheck`] of stage `number`, with the test hooks `hooks`.
pub(crate) fn prove_sumcheck_hooked<S, T, EF>(
    number: usize,
    rows: &Rows<T>,
    mask: &StageMask<EF>,
    claim: Claim<EF>,
    fold_pow: usize,
    transcript: &mut Transcript<S>,
    hooks: &Hooks<'_, S::F>,
) -> (SumcheckMessages<S::F, EF>, Folded<EF>, Rows<EF>)
where
    S: Suite,
    S::F: TwoAdicField,
    T: Field,
    EF: BExt<S::F> + Algebra<T>,
{
    // One round, on the message as committed or as folded so far.
    struct Round<F, EF> {
        sent: [EF; 2],
        witness: F,
        gamma: EF,
        main: Vec<EF>,
        aux: Vec<EF>,
    }
    fn round<S, T, EF>(
        (main, aux): (&[T], &[T]),
        form: &mut LinearForm<EF>,
        masks: &mut MaskRounds<EF>,
        target: &mut EF,
        fold_pow: usize,
        transcript: &mut Transcript<S>,
    ) -> Round<S::F, EF>
    where
        S: Suite,
        T: Field,
        EF: BExt<S::F> + Algebra<T>,
    {
        let u = masks.round();
        let m = round_coefficients(&form.main, main);
        let a = round_coefficients(&form.aux, aux);
        let sent = [0, 1].map(|i| u[i] + m[i] + a[i]);
        observe_round(&sent, transcript);
        let witness = transcript.grind(fold_pow);
        let gamma = transcript.sample_ext();
        *target = next_target(sent, *target, gamma);
        *form = form.fold(gamma);
        masks.fold(gamma);
        Round {
            sent,
            witness,
            gamma,
            main: bind(main, gamma),
            aux: bind(aux, gamma),
        }
    }

    let (mask_sum, foreseen) = hooks.stage_mask_sum(mask.sum(), number, &claim, rows, transcript);
    transcript.observe_ext(&mask_sum);
    let epsilon: EF = transcript.sample_ext();
    foreseen.check(transcript, &[epsilon]);
    let Claim { mut form, value } = claim;
    form.scale(epsilon);
    let mut target = mask_sum + value * epsilon;
    let mut masks = MaskRounds::new(mask);
    let mut rounds = Vec::new();
    let mut fold_pows = Vec::new();
    let mut gamma = Vec::new();
    let mut step = |r: Round<S::F, EF>| {
        rounds.push(r.sent);
        fold_pows.push(r.witness);
        gamma.push(r.gamma);
        (r.main, r.aux)
    };
    let (mut main, mut aux) = step(round(
        (&rows.main, &rows.aux),
        &mut form,
        &mut masks,
        &mut target,
        fold_pow,
        transcript,
    ));
    for _ in 1..mask.log_rows() {
        (main, aux) = step(round(
            (&main, &aux),
            &mut form,
            &mut masks,
            &mut target,
            fold_pow,
            transcript,
        ));
    }
    let eq = eq_table(&gamma);
    let row = Rows {
        main,
        aux,
        mask: fold_rows(&rows.mask, &eq),
        seed: fold_rows(&rows.seed, &eq),
    };
    let folded = Folded {
        mask_form: mask_form::<S::F, EF>(number == 1, &gamma),
        gamma,
        form,
        value: target,
    };
    let messages = SumcheckMessages {
        mask_sum,
        rounds,
        fold_pows,
    };
    (messages, folded, row)
}

/// Observes a round's two coefficients, which its `pow_fold` witness
/// follows.
fn observe_round<S: Suite, EF: BExt<S::F>>(sent: &[EF; 2], transcript: &mut Transcript<S>) {
    transcript.observe_ext(&sent[0]);
    transcript.observe_ext(&sent[1]);
}

/// The verifier's steps a to c, with a proof of work of `fold_pow` bits
/// before each challenge: the folded claim. Only a fold's proof of work is
/// rejected here: each round's check defines its linear coefficient.
///
/// # Errors
///
/// [`BadFoldPow`] at the first witness that fails its check, or if the
/// rounds and the witnesses differ in number.
pub fn verify_sumcheck<S, EF>(
    first: bool,
    messages: &SumcheckMessages<S::F, EF>,
    claim: Claim<EF>,
    fold_pow: usize,
    transcript: &mut Transcript<S>,
) -> Result<Folded<EF>, BadFoldPow>
where
    S: Suite,
    S::F: TwoAdicField,
    EF: BExt<S::F>,
{
    if messages.fold_pows.len() != messages.rounds.len() {
        return Err(BadFoldPow);
    }
    transcript.observe_ext(&messages.mask_sum);
    let epsilon: EF = transcript.sample_ext();
    let Claim { mut form, value } = claim;
    form.scale(epsilon);
    let mut target = messages.mask_sum + value * epsilon;
    let mut gamma = Vec::with_capacity(messages.rounds.len());
    for (sent, &witness) in messages.rounds.iter().zip(&messages.fold_pows) {
        observe_round(sent, transcript);
        if !transcript.check_pow(fold_pow, witness) {
            return Err(BadFoldPow);
        }
        let g = transcript.sample_ext();
        target = next_target(*sent, target, g);
        form = form.fold(g);
        gamma.push(g);
    }
    Ok(Folded {
        mask_form: mask_form::<S::F, EF>(first, &gamma),
        gamma,
        form,
        value: target,
    })
}

/// A stage's committed oracle: its rows, their mask tuple and its tree.
/// Secret, so without `Debug`.
pub struct Oracle<S: Suite, T, EF> {
    /// The rows: message, mask slots and seeds.
    pub rows: Rows<T>,
    /// The mask tuple the mask slots come from.
    pub mask: StageMask<EF>,
    /// The Merkle tree (spec §14.3).
    pub tree: Tree<S>,
}

impl<S, T, EF> Oracle<S, T, EF>
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    T: BasedVectorSpace<S::F>,
    EF: BExt<S::F>,
{
    /// Commits `rows` in one salted tree, with the base-case mask row `g` as
    /// one more row at the last stage: leaf `x` is the column at `x`, then
    /// `g(x)`, then the salt.
    ///
    /// # Panics
    ///
    /// If the rows are not the stage's.
    pub fn commit(
        stage: &Stage,
        rows: Rows<T>,
        mask: StageMask<EF>,
        g: Option<&Rows<EF>>,
        salt_elems: usize,
        salt_rng: &mut ProofRng<S>,
    ) -> Self {
        Self::commit_hooked(
            stage,
            rows,
            mask,
            g,
            salt_elems,
            salt_rng,
            &Hooks::<S::F>::none(),
        )
    }

    /// [`Self::commit`] with the test hooks `hooks`.
    ///
    /// # Panics
    ///
    /// If the rows are not the stage's.
    pub(crate) fn commit_hooked(
        stage: &Stage,
        rows: Rows<T>,
        mask: StageMask<EF>,
        g: Option<&Rows<EF>>,
        salt_elems: usize,
        salt_rng: &mut ProofRng<S>,
        hooks: &Hooks<'_, S::F>,
    ) -> Self {
        assert!(
            rows.fits(&stage.row, 1 << stage.log_fold),
            "the stage's rows"
        );
        let mut mats: Vec<Arc<Mat<S::F>>> =
            vec![Arc::new(encode_rows(&stage.row, &rows, stage.log_domain))];
        if let Some(g) = g {
            mats.push(Arc::new(encode_rows(&stage.row, g, stage.log_domain)));
        }
        let mut leaf_salts = salts(salt_rng, 1 << stage.log_domain, salt_elems);
        hooks.salts(&mut leaf_salts);
        let (_, tree) = merkle::commit::<S>(&mats, Some(leaf_salts), stage.cap_height, None);
        Self { rows, mask, tree }
    }
}

/// Every draw of a resampled challenge was refused (spec §14.6,
/// *Restarts*): the prover restarts the attempt, the verifier rejects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfDraws;

impl fmt::Display for OutOfDraws {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a challenge refused {MAX_DRAWS} times in a row")
    }
}

impl std::error::Error for OutOfDraws {}

/// The first draw that `accept` takes, of at most [`MAX_DRAWS`].
///
/// # Errors
///
/// [`OutOfDraws`] when it takes none.
pub fn resample<T>(
    mut draw: impl FnMut() -> T,
    accept: impl Fn(&T) -> bool,
) -> Result<T, OutOfDraws> {
    (0..MAX_DRAWS)
        .map(|_| draw())
        .find(|x| accept(x))
        .ok_or(OutOfDraws)
}

/// A code switch's out-of-domain sample and answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutOfDomain<EF> {
    /// `z`.
    pub point: EF,
    /// `β`, the form on the pad (not zero).
    pub pad_form: Vec<EF>,
    /// `y`.
    pub answer: EF,
}

/// Samples `z`, then `β ∈ EF^pad` until it is not zero.
///
/// # Errors
///
/// [`OutOfDraws`] when every `β` was zero.
pub(crate) fn sample_out_of_domain<S: Suite, EF: BExt<S::F>>(
    pad: usize,
    transcript: &mut Transcript<S>,
) -> Result<(EF, Vec<EF>), OutOfDraws> {
    let point = transcript.sample_ext();
    let pad_form = resample(
        || (0..pad).map(|_| transcript.sample_ext()).collect(),
        |beta: &Vec<EF>| beta.iter().any(|b| !b.is_zero()),
    )?;
    Ok((point, pad_form))
}

/// The next oracle's auxiliary message `(v̄, s̄, r̄, pad)`; its main message is
/// `f̄`.
pub fn next_aux<EF: Copy>(row: &Rows<EF>, pad: &[EF]) -> Vec<EF> {
    [&row.aux[..], &row.mask, &row.seed, pad].concat()
}

/// `y = ev(f̄, z) + z^ℓ·ev((v̄, s̄, r̄), z) + ⟨β, pad⟩`.
pub fn ood_answer<EF: Field>(row: &Rows<EF>, pad: &[EF], z: EF, beta: &[EF]) -> EF {
    let message = [&row.main, &row.aux, &row.mask, &row.seed];
    let value = message
        .into_iter()
        .rev()
        .flat_map(|part| part.iter().rev())
        .fold(EF::ZERO, |acc, &c| acc * z + c);
    value + dot(beta, pad)
}

/// `Σ_q w_q·h_q^e` for `e < len`, over the pairs `(h_q, w_q)`.
fn power_sums<F: Field, EF: Field + Algebra<F>>(points: &[(F, EF)], len: usize) -> Vec<EF> {
    let mut out = EF::zero_vec(len);
    for_each_block(&mut out, |i, block| {
        for &(h, w) in points {
            let mut term = w * h.exp_u64((i * BLOCK) as u64);
            for o in block.iter_mut() {
                *o += term;
                term *= h;
            }
        }
    });
    out
}

/// The claim on the next oracle: the combination by `1, ρ, ρ², …` of the
/// folded claim, the out-of-domain claim and, for each query in draw order
/// (repeats included), the claim that its column folds to the encoding of
/// the row at the queried point. `columns` holds the points and the folded
/// columns; `row` is the layout of the stage just folded.
pub fn next_claim<F: Field, EF: Field + Algebra<F>>(
    row: &RowLayout,
    folded: &Folded<EF>,
    ood: &OutOfDomain<EF>,
    columns: &[(F, EF)],
    rho: EF,
) -> Claim<EF> {
    let mut value = folded.value + rho * ood.answer;
    let mut points = Vec::with_capacity(columns.len());
    let mut power = rho * rho;
    for &(h, column) in columns {
        value += power * column;
        points.push((h, power));
        power *= rho;
    }
    // The consistency claims by coefficient of the row's polynomial: the
    // seed, the mask slots, the main block, the auxiliary block.
    let consistency = power_sums(&points, row.degree());
    let (seed, rest) = consistency.split_at(row.seed);
    let (mask, rest) = rest.split_at(row.mask);
    let (main, aux) = rest.split_at(row.main);

    let mut z_power = rho;
    let mut combine = |ours: Option<&[EF]>, consistency: &[EF]| -> Vec<EF> {
        consistency
            .iter()
            .enumerate()
            .map(|(j, &c)| {
                let out = ours.map_or(EF::ZERO, |o| o[j]) + z_power + c;
                z_power *= ood.point;
                out
            })
            .collect()
    };
    let next_main = combine(Some(&folded.form.main), main);
    let mut next_aux = combine(Some(&folded.form.aux), aux);
    next_aux.extend(combine(Some(&folded.mask_form), mask));
    next_aux.extend(combine(None, seed));
    next_aux.extend(ood.pad_form.iter().map(|&b| rho * b));
    Claim {
        form: LinearForm {
            main: next_main,
            aux: next_aux,
        },
        value,
    }
}

/// Samples the stage's `t` query indices, in draw order.
pub(crate) fn sample_queries<S: Suite>(
    stage: &Stage,
    transcript: &mut Transcript<S>,
) -> Vec<usize> {
    (0..stage.row.seed)
        .map(|_| transcript.sample_index(stage.log_domain))
        .collect()
}

/// The sorted, distinct leaves of `queries`.
pub(crate) fn distinct(queries: &[usize]) -> Vec<usize> {
    let mut leaves = queries.to_vec();
    leaves.sort_unstable();
    leaves.dedup();
    leaves
}

/// The opened columns of `leaves`, folded by `gamma`: base elements at the
/// first stage, `EF` elements as their coordinates later.
///
/// # Errors
///
/// The opening does not hold one column of the stage per leaf.
pub(crate) fn fold_columns<S: Suite, EF: BExt<S::F>>(
    first: bool,
    leaves: &[usize],
    opening: &MultiOpening<S>,
    gamma: &[EF],
) -> Result<Vec<EF>, MerkleError> {
    let len = column_elems::<S::F, EF>(first, gamma.len());
    if opening.rows.len() != leaves.len() {
        return Err(MerkleError::RowCount);
    }
    if opening.rows.iter().any(|r| r.len() != len) {
        return Err(MerkleError::RowLength);
    }
    let eq = eq_table(gamma);
    let fold = |column: &Vec<S::F>| {
        let folded = if first {
            fold_rows(column, &eq)
        } else {
            let column: Vec<EF> = column
                .chunks_exact(EF::DIMENSION)
                .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
                .collect();
            fold_rows(&column, &eq)
        };
        folded[0]
    };
    Ok(opening.rows.iter().map(fold).collect())
}

/// The base elements of a stage's opened column, without the base-case mask
/// row and the salt.
pub(crate) fn column_elems<F: Field, EF: BExt<F>>(first: bool, log_fold: usize) -> usize {
    (if first { 1 } else { EF::DIMENSION }) << log_fold
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The eighth draw is the last one taken; a refused eighth ends it.
    #[test]
    fn resampling_stops_after_eight_draws() {
        let run = |good: usize| {
            let mut n = 0;
            let out = resample(
                || {
                    n += 1;
                    n
                },
                |&x| x == good,
            );
            (out, n)
        };
        assert_eq!(run(1), (Ok(1), 1));
        assert_eq!(run(8), (Ok(8), 8));
        assert_eq!(run(9), (Err(OutOfDraws), 8));
    }
}
