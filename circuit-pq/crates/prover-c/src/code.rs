//! The row encoding (spec §14.6, *The stage layout*): a row of message
//! `(main, aux)`, mask slots `s` and seed `r` is the values on
//! `L_i = s·⟨ω_i⟩` of
//!
//! `ev(r, X) + Σ_j s_j·X^{t + j} + X^{t + p}·ev((main, aux), X)`,
//!
//! over the base field at stage 1 and over `EF` later.

use p3_field::{Algebra, BasedVectorSpace, PrimeCharacteristicRing, TwoAdicField};
use pq_prover_b::ntt::{default_shift, evals_on_coset};
use pq_prover_b::{Coset, Mat};

use crate::config::RowLayout;

/// Rows of one stage, part by part, each part flat: row `b` holds the
/// elements `b·len … (b + 1)·len − 1` of a part of `len` elements a row. The
/// folds of a stage, the base-case mask row and the base case's disclosure
/// are single rows.
///
/// Its contents are secret but for the disclosure, so it has no `Debug`.
#[derive(Clone, PartialEq, Eq)]
pub struct Rows<T> {
    /// The main message.
    pub main: Vec<T>,
    /// The auxiliary message.
    pub aux: Vec<T>,
    /// The mask slots.
    pub mask: Vec<T>,
    /// The seeds.
    pub seed: Vec<T>,
}

impl<T> Rows<T> {
    /// The parts in the order of a row's coefficients, `1, X, X², …`.
    pub(crate) fn coefficient_order(&self) -> [&[T]; 4] {
        [&self.seed, &self.mask, &self.main, &self.aux]
    }

    /// Whether these are `count` rows of the layout `row`.
    pub fn fits(&self, row: &RowLayout, count: usize) -> bool {
        self.main.len() == count * row.main
            && self.aux.len() == count * row.aux
            && self.mask.len() == count * row.mask
            && self.seed.len() == count * row.seed
    }
}

/// `eq(b, γ)` for every row index `b`, `γ_1` against its most significant
/// bit.
pub fn eq_table<EF: PrimeCharacteristicRing + Copy>(gamma: &[EF]) -> Vec<EF> {
    let mut table = vec![EF::ONE];
    for &g in gamma {
        table = table
            .iter()
            .flat_map(|&e| {
                let one = e * g;
                [e - one, one]
            })
            .collect();
    }
    table
}

/// `Σ_b eq[b]·row_b` for the `eq.len()` rows of `flat` (`eq` as
/// [`eq_table`] gives it): a part's fold, or an opened column's with rows of
/// one element.
///
/// # Panics
///
/// If `flat` is not `eq.len()` rows of one length.
pub fn fold_rows<T: Copy, EF: Algebra<T> + Copy>(flat: &[T], eq: &[EF]) -> Vec<EF> {
    assert!(
        flat.len().is_multiple_of(eq.len()),
        "{} elements in {} rows",
        flat.len(),
        eq.len()
    );
    let len = flat.len() / eq.len();
    let mut out = vec![EF::ZERO; len];
    if len > 0 {
        for (row, &e) in flat.chunks(len).zip(eq) {
            for (o, &x) in out.iter_mut().zip(row) {
                *o += e * x;
            }
        }
    }
    out
}

/// Point `x` of the evaluation domain of `2^log_domain` points, in natural
/// order: `s·ω^x`.
pub fn domain_point<F: TwoAdicField>(log_domain: usize, x: usize) -> F {
    let domain = Coset::<F>::new(log_domain, default_shift());
    domain.shift() * domain.generator().exp_u64(x as u64)
}

/// The value at `x` of the polynomial of a single row.
pub fn eval_row_at<P: Copy, A: Algebra<P> + Copy>(row: &Rows<A>, x: P) -> A {
    row.coefficient_order()
        .into_iter()
        .rev()
        .flat_map(|part| part.iter().rev())
        .fold(A::ZERO, |acc, &c| acc * x + c)
}

/// The codewords of `rows` on the domain of `2^log_domain` points: one
/// matrix row per point, in the FFT's stored (bit-reversed) order, holding
/// the point's column, each element as its base coordinates.
///
/// # Panics
///
/// If the parts do not hold the same number of rows of the layout `row`, or
/// the domain is smaller than a row or beyond the field's two-adicity.
pub fn encode_rows<F, T>(row: &RowLayout, rows: &Rows<T>, log_domain: usize) -> Mat<F>
where
    F: TwoAdicField + Ord,
    T: BasedVectorSpace<F>,
{
    let count = rows.seed.len() / row.seed.max(1);
    assert!(count > 0 && rows.fits(row, count), "rows of the layout");
    let k = T::DIMENSION;
    let width = count * k;
    let height = row.degree().next_power_of_two();
    let log_height = height.ilog2() as usize;
    assert!(log_height <= log_domain, "the domain holds a row");
    // Row j of the matrix: every row's coefficient of X^j.
    let mut coeffs = F::zero_vec(width * height);
    let mut start = 0;
    for part in rows.coefficient_order() {
        let len = part.len() / count;
        for (b, elements) in part.chunks(len.max(1)).enumerate() {
            for (j, x) in elements.iter().enumerate() {
                let at = (start + j) * width + b * k;
                coeffs[at..at + k].copy_from_slice(x.as_basis_coefficients_slice());
            }
        }
        start += len;
    }
    evals_on_coset(
        Mat::new(coeffs, width),
        log_domain - log_height,
        default_shift(),
    )
}
