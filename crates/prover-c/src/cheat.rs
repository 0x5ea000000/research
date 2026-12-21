//! The cheating prover of the soundness tests (feature `test-config`): it
//! changes one message ([`Cheat`]) and otherwise follows the protocol on its
//! own transcript. Most changes make a claim true that a false statement
//! left false, so that one check of the verifier alone refuses the proof.

use p3_field::{Algebra, Field, TwoAdicField};
use pq_primitives::Suite;
use pq_prover_b::Transcript;
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::MultiOpening;

use crate::code::{Rows, domain_point, eq_table, eval_row_at};
use crate::config::{Dims, PowSites, Stage};
use crate::outer::Zerocheck;
use crate::stage::{Claim, Folded, sample_queries};

/// A part of a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// The main message.
    Main,
    /// The auxiliary message.
    Aux,
    /// The mask slots.
    Mask,
    /// The seed.
    Seed,
}

/// The message a cheating prover changes. Stages count from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cheat {
    /// `µ̃`: the sum that makes the reduction's claim true under the `ε` and
    /// `β` that would follow the honest one.
    MaskSum,
    /// `v_C`: the value that makes the zerocheck's claim true.
    Values,
    /// A stage's `µ̃_i`: the sum that makes its claim true under the `ε_i`
    /// that would follow the honest one.
    StageMaskSum(usize),
    /// The row that the code switch of a stage commits: its first element of
    /// the part changed so that the row satisfies the folded claim, or, for
    /// the seed, which no folded claim reads, increased by one.
    NextRow(usize, Part),
    /// The same for the main part, and the opened columns of the stage
    /// changed so that they fold to that row's encoding, under the Merkle
    /// paths of the committed ones. For a stage of extension elements, so
    /// not the first.
    Columns(usize),
    /// A stage's `y_i`, increased by one.
    Answer(usize),
    /// A stage's `y_i`: the answer that makes the next claim true under the
    /// `ρ_i` that would follow the honest one.
    FittedAnswer(usize),
    /// `μ_⋆`: the value that makes the base case's equation true under the
    /// `γ_⋆` that would follow the honest one.
    MaskedValue,
    /// The disclosed row, changed as in [`Self::NextRow`] so that it
    /// satisfies the base case's equation.
    Disclosure(Part),
}

/// What to add to `µ̃`: the zerocheck's sum `ε·Σ_a eq(β, a)·(Az∘Bz − Cz)(a)`
/// over the interleaved tables `products`, for the `ε` and `β` that
/// `transcript` gives if nothing more is observed.
pub(crate) fn violation<S, T, EF>(
    dims: &Dims,
    products: &[Vec<T>; 3],
    mut transcript: Transcript<S>,
) -> EF
where
    S: Suite,
    T: Field,
    EF: BExt<S::F> + Algebra<T>,
{
    transcript.grind(dims.pow.zero);
    let Zerocheck { epsilon, beta } =
        Zerocheck::<EF>::sample(dims.log_witness + 1, &mut transcript);
    let [a, b, c] = products;
    let rows = a.iter().zip(b).zip(c);
    let sum: EF = eq_table(&beta)
        .into_iter()
        .zip(rows)
        .map(|(weight, ((&a, &b), &c))| weight * (a * b - c))
        .sum();
    epsilon * sum
}

/// What the claim's value lacks of the form's value on `rows`.
pub(crate) fn claim_gap<T: Field, EF: Field + Algebra<T>>(claim: &Claim<EF>, rows: &Rows<T>) -> EF {
    let on = |c: &[EF], f: &[T]| -> EF { c.iter().zip(f).map(|(&c, &f)| c * f).sum() };
    on(&claim.form.main, &rows.main) + on(&claim.form.aux, &rows.aux) - claim.value
}

/// Changes the first element of `part` of `row` so that the folded claim's
/// form is `target` on it, which it must not be yet; or, for the seed,
/// increases it by one, and the form must be `target` already.
///
/// # Panics
///
/// If that is not so.
pub(crate) fn fit<EF: Field>(folded: &Folded<EF>, row: &mut Rows<EF>, part: Part, target: EF) {
    let gap = target - folded.on(row);
    assert_eq!(gap.is_zero(), part == Part::Seed, "{part:?}");
    let (element, coefficient) = match part {
        Part::Main => (&mut row.main[0], folded.form.main[0]),
        Part::Aux => (&mut row.aux[0], folded.form.aux[0]),
        Part::Mask => (&mut row.mask[0], folded.mask_form[0]),
        Part::Seed => {
            row.seed[0] += EF::ONE;
            return;
        }
    };
    *element += gap * coefficient.inverse();
    assert_eq!(folded.on(row), target, "{part:?}");
}

/// Changes the first extension element of every opened column so that the
/// column folds to the value of `row` at its point.
pub(crate) fn columns_of<S, EF>(
    stage: &Stage,
    leaves: &[usize],
    opening: &mut MultiOpening<S>,
    gamma: &[EF],
    row: &Rows<EF>,
) where
    S: Suite<F: TwoAdicField>,
    EF: BExt<S::F>,
{
    let eq = eq_table(gamma);
    let k = EF::DIMENSION;
    for (&x, column) in leaves.iter().zip(&mut opening.rows) {
        let elements: Vec<EF> = column
            .chunks_exact(k)
            .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
            .collect();
        let folded: EF = elements.iter().zip(&eq).map(|(&x, &e)| x * e).sum();
        let want = eval_row_at(row, domain_point::<S::F>(stage.log_domain, x));
        let first = elements[0] + (want - folded) * eq[0].inverse();
        column[..k].copy_from_slice(first.as_basis_coefficients_slice());
    }
}

/// `ρ_i`, if `transcript` observes no answer `y_i`.
pub(crate) fn foreseen_batching<S, EF>(
    stage: &Stage,
    pow: &PowSites,
    mut transcript: Transcript<S>,
) -> EF
where
    S: Suite,
    EF: BExt<S::F>,
{
    transcript.grind(pow.query);
    sample_queries(stage, &mut transcript);
    transcript.grind(pow.batch);
    transcript.sample_ext()
}
