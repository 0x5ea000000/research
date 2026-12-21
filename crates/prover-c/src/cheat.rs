//! The cheating prover of the soundness tests (feature `test-config`): it
//! changes one message ([`Cheat`]) and otherwise follows the protocol on its
//! own transcript. Most changes make a claim true that a false statement
//! left false, so that one check of the verifier alone refuses the proof.
//! A verifier refuses a change that misses its aim as well, so each is
//! asserted to reach it: the claim is true for the changed message, under
//! the challenges that an unobserved message would give ([`Forecast`]).

use p3_field::{Algebra, Field, PrimeCharacteristicRing, TwoAdicField};
use pq_primitives::Suite;
use pq_prover_b::Transcript;
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::MultiOpening;
use pq_prover_b::transcript::Op;

use crate::base_case::combine;
use crate::code::{Rows, domain_point, eq_table, eval_row_at, fold_rows};
use crate::config::{Dims, PowSites, Stage};
use crate::outer::{Zerocheck, product_round};
use crate::stage::{Claim, Folded, OutOfDomain, next_aux, next_claim, sample_queries};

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

/// The challenges a cheating prover foresees for a message it is about to
/// make up: those that `transcript` gives if the message is not observed.
pub(crate) struct Forecast<S: Suite, EF> {
    /// The transcript before the message.
    unbound: Transcript<S>,
    challenges: Vec<EF>,
}

impl<S: Suite, EF: BExt<S::F>> Forecast<S, EF> {
    pub(crate) fn new(transcript: &Transcript<S>, challenges: Vec<EF>) -> Self {
        Self {
            unbound: transcript.clone(),
            challenges,
        }
    }

    /// Checks the forecast once the real challenges `drawn` are the last
    /// samples of `transcript`: every operation of `transcript` after the
    /// message, repeated on the transcript that has not observed it, gives
    /// the foreseen ones.
    ///
    /// # Panics
    ///
    /// If that is not so.
    pub(crate) fn check(self, transcript: &Transcript<S>, drawn: &[EF]) {
        let Self {
            mut unbound,
            challenges,
        } = self;
        let since = &transcript.log()[unbound.log().len()..];
        let (message, steps) = since.split_at(EF::DIMENSION);
        assert!(
            message.iter().all(|op| matches!(op, Op::Observe(_))),
            "the message is observed"
        );
        let f = S::F::from_u64;
        let (mut real, mut foreseen) = (Vec::new(), Vec::new());
        for op in steps {
            match *op {
                Op::Observe(x) => unbound.observe(f(x)),
                Op::Sample(x) => {
                    real.push(f(x));
                    foreseen.push(unbound.sample());
                }
                Op::SampleIndex { log_n, .. } => {
                    unbound.sample_index(log_n);
                }
                Op::Pow { bits, .. } => {
                    unbound.grind(bits);
                }
            }
        }
        let flat = |xs: &[EF]| -> Vec<S::F> {
            let coordinates = xs.iter().map(|x| x.as_basis_coefficients_slice());
            coordinates.collect::<Vec<_>>().concat()
        };
        assert!(real.ends_with(&flat(drawn)), "the real challenges");
        assert!(foreseen.ends_with(&flat(&challenges)), "the foreseen ones");
    }
}

/// The `µ̃` that makes up for the violation of the constraints whose
/// interleaved tables are `products`, `sum` being the honest one, and the
/// `ε, β_1, β_2, …` it is made for.
///
/// # Panics
///
/// If no constraint is violated.
pub(crate) fn mask_sum<S, T, EF>(
    sum: EF,
    dims: &Dims,
    products: &[Vec<T>; 3],
    mut transcript: Transcript<S>,
) -> (EF, Vec<EF>)
where
    S: Suite,
    T: Field,
    EF: BExt<S::F> + Algebra<T>,
{
    transcript.grind(dims.pow.zero);
    let Zerocheck { epsilon, beta } =
        Zerocheck::<EF>::sample(dims.log_witness + 1, &mut transcript);
    // ε·Σ_a eq(β, a)·(Az∘Bz − Cz)(a).
    let [a, b, c] = products;
    let rows = a.iter().zip(b).zip(c);
    let violation: EF = eq_table(&beta)
        .into_iter()
        .zip(rows)
        .map(|(weight, ((&a, &b), &c))| weight * (a * b - c))
        .sum();
    let altered = sum + epsilon * violation;
    // It is the sum over X = 0, 1 of the polynomial that the first round
    // would send.
    let tables = products.each_ref().map(|t| &t[..]);
    let [q0, q1, q2] = product_round(tables, &eq_table(&beta[1..]));
    let round = (EF::ONE - beta[0]) * q0 + beta[0] * (q0 + q1 + q2);
    assert!(!round.is_zero(), "a violated constraint");
    assert_eq!(altered, sum + epsilon * round, "the first round's sum");
    (altered, [&[epsilon], &beta[..]].concat())
}

/// The values with the `v_C` for which the zerocheck's claim is true:
/// `target`, the last round's value, is `mask + weight·(v_A·v_B − v_C)`,
/// where `mask = U^ξ(α)` and `weight = ε·eq(β, α)`.
///
/// # Panics
///
/// If the claim is true already.
pub(crate) fn values<EF: Field>(values: [EF; 3], target: EF, mask: EF, weight: EF) -> [EF; 3] {
    let holds = |[a, b, c]: [EF; 3]| target == mask + weight * (a * b - c);
    assert!(!holds(values), "a violated constraint");
    let [a, b, _] = values;
    let altered = [a, b, a * b - (target - mask) * weight.inverse()];
    assert!(holds(altered), "the zerocheck's claim");
    altered
}

/// The value of the claim's form on `rows`.
pub(crate) fn form_on<T: Field, EF: Field + Algebra<T>>(claim: &Claim<EF>, rows: &Rows<T>) -> EF {
    let on = |c: &[EF], f: &[T]| -> EF { c.iter().zip(f).map(|(&c, &f)| c * f).sum() };
    on(&claim.form.main, &rows.main) + on(&claim.form.aux, &rows.aux)
}

/// The `µ̃_i` that makes up for the false claim `claim` on `rows`, `sum` being
/// the honest one, and the `ε_i` it is made for.
///
/// # Panics
///
/// If the claim is true.
pub(crate) fn stage_mask_sum<S, T, EF>(
    sum: EF,
    claim: &Claim<EF>,
    rows: &Rows<T>,
    mut transcript: Transcript<S>,
) -> (EF, EF)
where
    S: Suite,
    T: Field,
    EF: BExt<S::F> + Algebra<T>,
{
    let on = form_on(claim, rows);
    assert_ne!(on, claim.value, "a false claim");
    let epsilon: EF = transcript.sample_ext();
    let altered = sum + epsilon * (on - claim.value);
    // The sum that the sumcheck starts from is that of its polynomial.
    assert_eq!(altered + claim.value * epsilon, sum + on * epsilon);
    (altered, epsilon)
}

/// The `y_i` that makes up for the false claim `folded` on `row`, `honest`
/// holding the right one, and the `ρ_i` it is made for.
///
/// # Panics
///
/// If the claim is true.
pub(crate) fn answer<S, EF>(
    stage: &Stage,
    pow: &PowSites,
    folded: &Folded<EF>,
    (row, pad): (&Rows<EF>, &[EF]),
    honest: OutOfDomain<EF>,
    mut transcript: Transcript<S>,
) -> (EF, EF)
where
    S: Suite<F: TwoAdicField>,
    EF: BExt<S::F>,
{
    let on = folded.on(row);
    assert_ne!(on, folded.value, "a false claim");
    transcript.grind(pow.query);
    sample_queries(stage, &mut transcript);
    transcript.grind(pow.batch);
    let rho: EF = transcript.sample_ext();
    let altered = honest.answer + (on - folded.value) * rho.inverse();
    // The next claim, which has true terms for the queries, is true of the
    // next message.
    let sent = OutOfDomain {
        answer: altered,
        ..honest
    };
    let next = next_claim::<S::F, EF>(&stage.row, folded, &sent, &[], rho);
    let message = Rows {
        main: row.main.clone(),
        aux: next_aux(row, pad),
        mask: Vec::new(),
        seed: Vec::new(),
    };
    assert_eq!(form_on(&next, &message), next.value, "the next claim");
    (altered, rho)
}

/// The `μ_⋆` that makes up for the false claim `folded` on `row`, for the mask
/// row `g`, and the `γ_⋆` it is made for.
///
/// # Panics
///
/// If the claim is true.
pub(crate) fn masked_value<S, EF>(
    pow: &PowSites,
    folded: &Folded<EF>,
    (g, row): (&Rows<EF>, &Rows<EF>),
    mut transcript: Transcript<S>,
) -> (EF, EF)
where
    S: Suite,
    EF: BExt<S::F>,
{
    let on = folded.on(row);
    assert_ne!(on, folded.value, "a false claim");
    transcript.grind(pow.batch);
    let gamma: EF = transcript.sample_ext();
    let altered = folded.on(g) + gamma * (on - folded.value);
    // The verifier's equation, on the disclosed row.
    let disclosed = folded.on(&combine(g, row, gamma));
    assert_eq!(disclosed, altered + folded.value * gamma);
    (altered, gamma)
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
        let altered = fold_rows(&[&[first], &elements[1..]].concat(), &eq);
        assert_eq!(altered, [want], "the column at {x}");
    }
}
