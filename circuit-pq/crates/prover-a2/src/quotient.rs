//! A2's constraints and quotient (spec §13.6, *Constraints and the
//! quotient*).
//!
//! - The prover evaluates the AIR's and the LogUp gadget's constraints,
//!   combined by the powers of `α_c`, with Plonky3's `quotient_values` on
//!   its quotient domain `s·⟨ω_Q⟩` ([`quotient_on_domain`]): the masked
//!   main and LogUp polynomials and the preprocessed polynomials there,
//!   the selectors of `H`, the next row at `x·g` (`Q/|H|` rows on), the
//!   terminal `0`. It interpolates `q` and refuses a coefficient of index
//!   `≥ K_q` ([`interpolate`]).
//! - [`quotient_matrix`] splits `q` into prover B's masked chunks
//!   (`pq_prover_b::zk::masks::split_quotient`, with A2's `h_q = k + n_D`)
//!   and appends the randomizer's `k` columns: the quotient tree's matrix
//!   `[q̂_0, …, q̂_{d−1} ‖ R_0, …, R_{k−1}]` on `H′`.
//! - [`fold_at`] folds the same constraints at one point with Plonky3's
//!   verifier folder (`VerifierConstraintFolderWithLookups`): the constraint
//!   fingerprint of the circuit digest, and the verifier's check at `ζ`
//!   ([`constraints_hold_at`], with `q(ζ)` recombined from the chunks'
//!   openings by [`quotient_at`]), which the prover runs on its own
//!   openings before it releases a proof.
//!
//! Polynomials are coefficient matrices (row `j` the coefficients of `X^j`)
//! or evaluation matrices in natural row order; [`coefficients`],
//! [`on_subgroup`] and [`on_coset`] convert with `p3-dft`.

use p3_air::symbolic::{AirLayout, SymbolicExpressionExt};
use p3_air::{Air, BaseAir, RowWindow};
use p3_batch_stark::folder::{
    ProverConstraintFolderWithLookups, VerifierConstraintFolderWithLookups,
};
use p3_batch_stark::prover::quotient_values;
use p3_commit::{PeriodicColumns, PolynomialSpace};
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{Algebra, ExtensionField, Field, PrimeCharacteristicRing, TwoAdicField};
use p3_lookup::{InteractionSymbolicBuilder, LogUpGadget, Lookup, LookupProtocol};
use p3_matrix::Matrix;
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixView};
use p3_matrix::stack::VerticalPair;
use p3_uni_stark::{Domain, StarkGenericConfig, Val, VerifierConstraintFolder};
use pq_prover_b::zk::masks::split_quotient;

/// The values A2's constraints read at one point (spec §13.6): the main,
/// preprocessed and LogUp rows and their next rows, the periodic columns,
/// the selectors of `H` and the per-lookup challenges. An AIR without
/// preprocessed columns or bus interactions has empty slices there.
pub struct PointValues<'a, EF> {
    /// The main row.
    pub main: &'a [EF],
    /// The main next row.
    pub main_next: &'a [EF],
    /// The preprocessed row.
    pub prep: &'a [EF],
    /// The preprocessed next row.
    pub prep_next: &'a [EF],
    /// The periodic columns.
    pub periodic: &'a [EF],
    /// `is_first_row`.
    pub is_first_row: EF,
    /// `is_last_row`.
    pub is_last_row: EF,
    /// `is_transition`.
    pub is_transition: EF,
    /// The per-lookup challenges (`transcript::lookup_challenges`).
    pub lookup_challenges: &'a [EF],
    /// The LogUp row: the accumulator, then the fraction columns.
    pub logup: &'a [EF],
    /// The LogUp next row.
    pub logup_next: &'a [EF],
}

/// A2's constraints at one point, combined by the powers of `challenge` as
/// Plonky3's verifier folder combines them (the AIR's, then the LogUp
/// gadget's over the packed `lookups`, the terminal fixed to `0`).
pub fn fold_at<SC, A>(
    air: &A,
    lookups: &[Lookup<Val<SC>>],
    publics: &[Val<SC>],
    values: &PointValues<'_, SC::Challenge>,
    challenge: SC::Challenge,
) -> SC::Challenge
where
    SC: StarkGenericConfig,
    A: for<'a> Air<VerifierConstraintFolderWithLookups<'a, SC>>,
{
    let terminal = [SC::Challenge::ZERO];
    let permutation_values: &[SC::Challenge] = if lookups.is_empty() { &[] } else { &terminal };
    let inner = VerifierConstraintFolder {
        main: VerticalPair::new(
            RowMajorMatrixView::new_row(values.main),
            RowMajorMatrixView::new_row(values.main_next),
        ),
        preprocessed: VerticalPair::new(
            RowMajorMatrixView::new_row(values.prep),
            RowMajorMatrixView::new_row(values.prep_next),
        ),
        preprocessed_window: RowWindow::from_two_rows(values.prep, values.prep_next),
        periodic_values: values.periodic,
        public_values: publics,
        is_first_row: values.is_first_row,
        is_last_row: values.is_last_row,
        is_transition: values.is_transition,
        alpha: challenge,
        accumulator: SC::Challenge::ZERO,
    };
    let mut folder = VerifierConstraintFolderWithLookups {
        inner,
        permutation: VerticalPair::new(
            RowMajorMatrixView::new_row(values.logup),
            RowMajorMatrixView::new_row(values.logup_next),
        ),
        permutation_challenges: values.lookup_challenges,
        permutation_values,
    };
    LogUpGadget::new().eval_air_and_lookups(air, &mut folder, lookups);
    folder.inner.accumulator
}

/// The opened values A2's constraint check reads at `ζ` (spec §13.6): per
/// tree, the values of its base columns at its points.
pub struct Openings<'a, EF> {
    /// The preprocessed tree at `ζ` (and `ζ·g` if opened there); empty
    /// without preprocessed columns.
    pub prep: &'a [Vec<EF>],
    /// The main tree at `ζ` and `ζ·g`.
    pub main: &'a [Vec<EF>],
    /// The LogUp tree at `ζ` and `ζ·g`; empty without bus interactions.
    pub logup: &'a [Vec<EF>],
    /// The quotient tree at `ζ`.
    pub quotient: &'a [Vec<EF>],
}

impl<'a, EF> Openings<'a, EF> {
    /// The opened values of each tree, `trees`, in the order of the openings
    /// (spec §13.6, step 10): preprocessed (if `prep`), main, LogUp (if
    /// `logup`), quotient.
    ///
    /// # Panics
    ///
    /// If `trees` has fewer trees than that.
    pub fn new(trees: impl IntoIterator<Item = &'a [Vec<EF>]>, prep: bool, logup: bool) -> Self {
        let mut trees = trees.into_iter();
        let mut next = |opened: bool| match opened {
            true => trees.next().expect("the values of every opened tree"),
            false => &[],
        };
        Self {
            prep: next(prep),
            main: next(true),
            logup: next(logup),
            quotient: next(true),
        }
    }
}

/// `Σ_i e_i·v_i` over each run of `k` values: the extension columns of
/// opened base coordinates.
pub fn recombine<F: Field, EF: ExtensionField<F>>(values: &[EF]) -> Vec<EF> {
    values
        .chunks_exact(EF::DIMENSION)
        .map(|chunk| {
            chunk
                .iter()
                .enumerate()
                .map(|(i, &v)| EF::ith_basis_element(i).expect("a basis element") * v)
                .sum()
        })
        .collect()
}

/// `q(ζ) = Σ_{i<d} ζ^{i·k̂}·q̂_i(ζ)` from the quotient tree's values at `ζ`
/// (`d` chunks of span `chunk`; the randomizer's columns after them are
/// not read).
pub fn quotient_at<F: Field, EF: ExtensionField<F>>(
    values: &[EF],
    d: usize,
    chunk: usize,
    zeta: EF,
) -> EF {
    let chunks = recombine::<F, EF>(&values[..d * EF::DIMENSION]);
    let step = zeta.exp_u64(chunk as u64);
    chunks.iter().rev().fold(EF::ZERO, |acc, &q| acc * step + q)
}

/// The verifier's check of A2's constraints at `ζ` (spec §13.6): their
/// combination at the opened values divided by `Z_H(ζ)`
/// ([`expected_quotient_at`]) equals `q(ζ)` from the quotient tree's first
/// `d·k` columns ([`quotient_at`]).
#[allow(clippy::too_many_arguments)]
pub fn constraints_hold_at<SC, A>(
    air: &A,
    lookups: &[Lookup<Val<SC>>],
    publics: &[Val<SC>],
    log_h: usize,
    openings: &Openings<'_, SC::Challenge>,
    challenges: &[SC::Challenge],
    alpha: SC::Challenge,
    zeta: SC::Challenge,
    d: usize,
    chunk: usize,
) -> bool
where
    SC: StarkGenericConfig,
    Val<SC>: TwoAdicField,
    A: BaseAir<Val<SC>> + for<'a> Air<VerifierConstraintFolderWithLookups<'a, SC>>,
{
    let expected = expected_quotient_at::<SC, A>(
        air, lookups, publics, log_h, openings, challenges, alpha, zeta,
    );
    let q = quotient_at::<Val<SC>, SC::Challenge>(&openings.quotient[0], d, chunk, zeta);
    expected == Some(q)
}

/// A2's constraints at `ζ`, combined by the powers of `alpha` ([`fold_at`])
/// and divided by `Z_H(ζ)`, at the opened values: the main matrix as the
/// main row, the LogUp values recombined per extension column, the
/// selectors and periodic columns of `H` (`2^log_h` rows) at `ζ ∉ H`, the
/// preprocessed next row zero when it is not opened. `None` if the AIR's
/// periodic columns do not fit `H`.
#[allow(clippy::too_many_arguments)]
pub fn expected_quotient_at<SC, A>(
    air: &A,
    lookups: &[Lookup<Val<SC>>],
    publics: &[Val<SC>],
    log_h: usize,
    openings: &Openings<'_, SC::Challenge>,
    challenges: &[SC::Challenge],
    alpha: SC::Challenge,
    zeta: SC::Challenge,
) -> Option<SC::Challenge>
where
    SC: StarkGenericConfig,
    Val<SC>: TwoAdicField,
    A: BaseAir<Val<SC>> + for<'a> Air<VerifierConstraintFolderWithLookups<'a, SC>>,
{
    let h = TwoAdicMultiplicativeCoset::new(Val::<SC>::ONE, log_h).expect("H");
    let sels = h.selectors_at_point(zeta);
    let declared = air.periodic_columns();
    let periodic = PeriodicColumns::new(&declared, 1 << log_h).ok()?;
    let periodic = h.evaluate_periodic_columns_at(periodic, zeta);
    let w_prep = air.preprocessed_width();
    let zeros = vec![SC::Challenge::ZERO; w_prep];
    let (prep, prep_next) = match openings.prep {
        [] => (&zeros[..], &zeros[..]),
        [local] => (&local[..], &zeros[..]),
        [local, next, ..] => (&local[..], &next[..]),
    };
    let (logup, logup_next) = match openings.logup {
        [local, next, ..] => (
            recombine::<Val<SC>, SC::Challenge>(local),
            recombine::<Val<SC>, SC::Challenge>(next),
        ),
        _ => (Vec::new(), Vec::new()),
    };
    let values = PointValues {
        main: &openings.main[0],
        main_next: &openings.main[1],
        prep,
        prep_next,
        periodic: &periodic,
        is_first_row: sels.is_first_row,
        is_last_row: sels.is_last_row,
        is_transition: sels.is_transition,
        lookup_challenges: challenges,
        logup: &logup,
        logup_next: &logup_next,
    };
    let folded = fold_at::<SC, A>(air, lookups, publics, &values, alpha);
    Some(folded * sels.inv_vanishing)
}

/// The polynomials A2's quotient reads, evaluated on the quotient domain
/// `s·⟨ω_Q⟩` in natural row order: the masked main trace, the masked LogUp
/// trace (base coordinates, with bus interactions) and the preprocessed
/// columns (if any).
pub struct OnQuotientDomain<'a, F: Clone + Send + Sync> {
    /// The masked main trace.
    pub main: &'a RowMajorMatrix<F>,
    /// The masked LogUp trace, `k·(n_L + 1)` base columns.
    pub logup: Option<&'a RowMajorMatrix<F>>,
    /// The preprocessed columns.
    pub prep: Option<&'a RowMajorMatrix<F>>,
}

/// The constraint combination divided by `Z_H` on the quotient domain
/// `quotient_domain` (`s·⟨ω_Q⟩`, `s = F::GENERATOR`), natural order:
/// Plonky3's `quotient_values` with the trace domain `trace_domain` (`H`),
/// the lookups `lookups` and their `challenges`, the terminal `0`, folded
/// by `alpha` (`α_c`).
#[allow(clippy::too_many_arguments)]
pub fn quotient_on_domain<SC, A>(
    pcs: &SC::Pcs,
    air: &A,
    publics: &[Val<SC>],
    lookups: &[Lookup<Val<SC>>],
    trace_domain: Domain<SC>,
    quotient_domain: Domain<SC>,
    inputs: &OnQuotientDomain<'_, Val<SC>>,
    challenges: &[SC::Challenge],
    alpha: SC::Challenge,
) -> Vec<SC::Challenge>
where
    SC: StarkGenericConfig,
    A: BaseAir<Val<SC>>
        + Air<InteractionSymbolicBuilder<Val<SC>, SC::Challenge>>
        + for<'a> Air<ProverConstraintFolderWithLookups<'a, SC>>,
    SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
{
    let terminal = [SC::Challenge::ZERO];
    let permutation_values: &[SC::Challenge] = if lookups.is_empty() { &[] } else { &terminal };
    quotient_values::<SC, A, RowMajorMatrix<Val<SC>>, _>(
        pcs,
        air,
        publics,
        AirLayout::from_air(air),
        trace_domain,
        quotient_domain,
        inputs.main,
        inputs.logup,
        lookups,
        permutation_values,
        &LogUpGadget::new(),
        challenges,
        inputs.prep,
        alpha,
    )
}

/// The coefficients of `q` from its values on `s·⟨ω_Q⟩` (natural order,
/// `s = F::GENERATOR`): the first `k_q`, as an `Err` if another is not
/// zero (the trace does not satisfy the constraints).
pub fn interpolate<F, EF>(
    dft: &Radix2DitParallel<F>,
    values: Vec<EF>,
    k_q: usize,
) -> Result<Vec<EF>, Vec<EF>>
where
    F: TwoAdicField + Ord,
    EF: ExtensionField<F>,
{
    let mut coeffs = dft.coset_idft_algebra(values, F::GENERATOR);
    let exact = coeffs[k_q.min(coeffs.len())..].iter().all(|c| c.is_zero());
    coeffs.truncate(k_q);
    if exact { Ok(coeffs) } else { Err(coeffs) }
}

/// The quotient tree's matrix on `H′` (`t = T` rows, natural order):
/// the masked chunks `q̂_0, …, q̂_{d−1}` of `q` (`d·k` columns, chunk `i`'s
/// coordinate `j` at column `i·k + j`; spec §13.6 with span `chunk = k̂` and
/// the masks `masks`, `d − 1` of `h_q` coefficients), then the randomizer's
/// `k` columns, given by their values on `H′` (`randomizer`, `t × k`).
pub fn quotient_matrix<F, EF>(
    dft: &Radix2DitParallel<F>,
    q: &[EF],
    chunk: usize,
    d: usize,
    masks: &[RowMajorMatrix<F>],
    randomizer: &RowMajorMatrix<F>,
    t: usize,
) -> RowMajorMatrix<F>
where
    F: TwoAdicField + Ord,
    EF: ExtensionField<F>,
{
    let k = EF::DIMENSION;
    let q = RowMajorMatrix::new(
        q.iter()
            .flat_map(|c| c.as_basis_coefficients_slice().to_vec())
            .collect(),
        k,
    );
    let chunks = on_subgroup(dft, split_quotient(&q, chunk, d, masks, t));
    assert_eq!(randomizer.height(), t, "the randomizer on H′");
    assert_eq!(randomizer.width(), k, "k randomizer columns");
    let width = (d + 1) * k;
    let mut values = Vec::with_capacity(t * width);
    for (c, r) in chunks.row_slices().zip(randomizer.row_slices()) {
        values.extend_from_slice(c);
        values.extend_from_slice(r);
    }
    RowMajorMatrix::new(values, width)
}

/// The coefficients of `evals`' columns, each the evaluations of a
/// polynomial on the subgroup of the matrix's height, natural order.
pub fn coefficients<F: TwoAdicField + Ord>(
    dft: &Radix2DitParallel<F>,
    evals: RowMajorMatrix<F>,
) -> RowMajorMatrix<F> {
    if evals.width() == 0 {
        return evals;
    }
    dft.idft_batch(evals)
}

/// The evaluations on the subgroup of the matrix's height, natural order,
/// of the polynomials whose coefficients are `coeffs`' columns.
pub fn on_subgroup<F: TwoAdicField + Ord>(
    dft: &Radix2DitParallel<F>,
    coeffs: RowMajorMatrix<F>,
) -> RowMajorMatrix<F> {
    if coeffs.width() == 0 {
        return coeffs;
    }
    dft.dft_batch(coeffs).to_row_major_matrix()
}

/// The evaluations on the coset `F::GENERATOR·⟨ω⟩` of `2^log_size` points,
/// natural order, of the polynomials whose coefficients are `coeffs`'
/// columns (at most `2^log_size` rows).
pub fn on_coset<F: TwoAdicField + Ord>(
    dft: &Radix2DitParallel<F>,
    coeffs: &RowMajorMatrix<F>,
    log_size: usize,
) -> RowMajorMatrix<F> {
    let width = coeffs.width();
    let size = 1usize << log_size;
    assert!(coeffs.height() <= size, "degree below the coset's size");
    let mut values = coeffs.values.clone();
    values.resize(size * width, F::ZERO);
    if width == 0 {
        return RowMajorMatrix::new(values, 0);
    }
    dft.coset_dft_batch(RowMajorMatrix::new(values, width), F::GENERATOR)
        .to_row_major_matrix()
}
