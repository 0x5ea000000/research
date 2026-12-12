//! B's LogUp: the bus argument over the [`Program`]'s interactions, with
//! one pair of challenges `(α, β)` from the extension field `EF`, fraction
//! columns grouped by degree ([`LogUpLayout`]), and one running-sum
//! accumulator that starts at 0 on the first row and wraps back to 0 after
//! the last: no partial sum is published (a published terminal would
//! fingerprint the private range-checked limbs).
//!
//! # The argument
//!
//! Interaction `i` (bus `b_i`, tuple `(f_{i,1}, …, f_{i,w})`, multiplicity
//! `m_i`) contributes `m_i / d_i` on every row, with the fingerprint
//!
//! `d_i = α − (b_i + Σ_{j=1}^{w} β^j · f_{i,j})`,
//!
//! `b_i` the bus index (its order of first use in the AIR, an element of
//! the base field): the bus index is element 0 of the tuple, so one pair of
//! challenges serves every bus. The buses balance iff `Σ_rows Σ_i m_i/d_i =
//! 0` (with high probability over `α`, `β`).
//!
//! The interactions are grouped, in AIR order, into *fraction columns*: a
//! column `g_j` holds `Σ_{i ∈ G_j} m_i / d_i`, constrained by
//!
//! `g_j · Π_{i ∈ G_j} d_i − Σ_{i ∈ G_j} m_i · Π_{k ∈ G_j, k ≠ i} d_k = 0`,
//!
//! of degree `max(1 + Σ deg d_i, max_i (deg m_i + Σ_{k ≠ i} deg d_k))`. An
//! interaction joins the current group while the group's degree stays
//! within the budget `max(AIR degree, 2)`, else it opens a new group (an
//! interaction whose degree alone exceeds the budget is a group of its
//! own). The accumulator `φ` (the last auxiliary column) satisfies, on every
//! row of `H`, the next row of the last being row 0,
//!
//! `φ(ωx) − φ(x) − Σ_j g_j(x) = 0` (degree 1), and `L_0(x) · φ(x) = 0`
//! (degree 2):
//!
//! `φ` is 0 on row 0 and `φ(r) = Σ_{r' < r} Σ_j g_j(r')`; the transition
//! out of the last row reads `φ(0) = 0`, so it holds iff the whole sum is
//! 0 — the buses balance, and nothing is published. The constraints are
//! appended to the AIR's in this order: the fraction columns', the
//! accumulator's transition, its first-row boundary.

use p3_field::{
    Algebra, ExtensionField, Field, PrimeCharacteristicRing, TwoAdicField,
    batch_multiplicative_inverse,
};
use p3_matrix::Matrix;

use super::program::{Program, RowView};
use crate::Mat;

/// The grouping of a program's interactions into fraction columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogUpLayout {
    fractions: Vec<Vec<usize>>,
    degree: usize,
}

/// Why the auxiliary trace cannot be built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogUpError {
    /// A fingerprint `d_i` is zero on some row: the challenges must be
    /// drawn again (a new attempt).
    ZeroDenominator,
}

impl core::fmt::Display for LogUpError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ZeroDenominator => write!(f, "a LogUp fingerprint is zero"),
        }
    }
}

impl std::error::Error for LogUpError {}

impl LogUpLayout {
    /// The grouping of `program`'s interactions (module documentation).
    pub fn new<F: Field>(program: &Program<F>) -> Self {
        let budget = program.degree().max(2);
        let denominator = |i: usize| -> usize {
            program.interactions()[i]
                .fields
                .iter()
                .map(|&f| program.node_degree(f))
                .max()
                .unwrap_or(0)
        };
        let count = |i: usize| program.node_degree(program.interactions()[i].count);
        let group_degree = |group: &[usize]| -> usize {
            let sum: usize = group.iter().map(|&i| denominator(i)).sum();
            group
                .iter()
                .map(|&i| count(i) + sum - denominator(i))
                .max()
                .unwrap_or(0)
                .max(1 + sum)
        };
        let mut fractions: Vec<Vec<usize>> = Vec::new();
        for i in 0..program.interactions().len() {
            let fits = fractions.last().is_some_and(|group| {
                let mut extended = group.clone();
                extended.push(i);
                group_degree(&extended) <= budget
            });
            match fractions.last_mut() {
                Some(group) if fits => group.push(i),
                _ => fractions.push(vec![i]),
            }
        }
        let degree = if fractions.is_empty() {
            0
        } else {
            fractions
                .iter()
                .map(|g| group_degree(g))
                .max()
                .unwrap_or(0)
                .max(2)
        };
        Self { fractions, degree }
    }

    /// The fraction columns: each the interactions it sums, in AIR order.
    pub fn fractions(&self) -> &[Vec<usize>] {
        &self.fractions
    }

    /// The largest degree of a LogUp constraint (`0` without interactions).
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// The auxiliary columns (over `EF`): the fraction columns, then the
    /// accumulator; none without interactions.
    pub fn num_columns(&self) -> usize {
        if self.fractions.is_empty() {
            0
        } else {
            self.fractions.len() + 1
        }
    }

    /// The LogUp constraints: one per fraction column, the accumulator's
    /// transition and its first-row boundary; none without interactions.
    pub fn num_constraints(&self) -> usize {
        if self.fractions.is_empty() {
            0
        } else {
            self.fractions.len() + 2
        }
    }

    /// The accumulator's column: the last auxiliary column.
    pub fn accumulator(&self) -> usize {
        self.fractions.len()
    }
}

/// `1, β, β², …, β^{max width}`.
fn beta_powers<F: Field, EF: ExtensionField<F>>(program: &Program<F>, beta: EF) -> Vec<EF> {
    let width = program
        .interactions()
        .iter()
        .map(|i| i.fields.len())
        .max()
        .unwrap_or(0);
    beta.powers().take(width + 1).collect()
}

/// The combined tuple `b_i + Σ_j β^j · f_{i,j}` of interaction `i` from the
/// node values (`powers` = `1, β, β², …`).
fn combined<F, V, E, EF>(program: &Program<F>, i: usize, values: &[V], powers: &[EF]) -> E
where
    F: Field,
    EF: ExtensionField<F>,
    V: Algebra<F> + Copy,
    E: Algebra<V> + Algebra<EF> + Copy,
{
    let interaction = &program.interactions()[i];
    let bus = E::from(EF::from_usize(interaction.bus));
    interaction
        .fields
        .iter()
        .zip(&powers[1..])
        .fold(bus, |acc, (&f, &p)| acc + E::from(p) * values[f])
}

/// The fingerprint `d_i = α − (b_i + Σ_j β^j·f_{i,j})` of interaction `i`
/// from the node values.
fn fingerprint<F, V, E, EF>(
    program: &Program<F>,
    i: usize,
    values: &[V],
    alpha: EF,
    powers: &[EF],
) -> E
where
    F: Field,
    EF: ExtensionField<F>,
    V: Algebra<F> + Copy,
    E: Algebra<V> + Algebra<EF> + Copy,
{
    E::from(alpha) - combined::<F, V, E, EF>(program, i, values, powers)
}

/// The `α` that zeroes the fingerprint of interaction `i` on row `r` of the
/// trace `main` for `β`: `b_i + Σ_j β^j·f_{i,j}(row r)`. Test hooks force a
/// zero denominator with it (spec §12.6, restarts).
pub(crate) fn zeroing_alpha<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    main: &Mat<F>,
    publics: &[F],
    (i, r): (usize, usize),
    beta: EF,
) -> EF {
    let powers = beta_powers(program, beta);
    let values = program.trace_row_values(main, publics, r);
    combined::<F, F, EF, EF>(program, i, &values, &powers)
}

/// The sum `Σ_i m_i / d_i` of row `r` of the trace `main`, from its
/// interactions (the term the row adds to the running sum).
///
/// # Errors
///
/// [`LogUpError::ZeroDenominator`] if a fingerprint is zero on the row.
pub fn row_sum<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    main: &Mat<F>,
    publics: &[F],
    r: usize,
    (alpha, beta): (EF, EF),
) -> Result<EF, LogUpError> {
    let powers = beta_powers(program, beta);
    let values = program.trace_row_values(main, publics, r);
    let mut sum = EF::ZERO;
    for (i, interaction) in program.interactions().iter().enumerate() {
        let d: EF = fingerprint(program, i, &values, alpha, &powers);
        if d.is_zero() {
            return Err(LogUpError::ZeroDenominator);
        }
        sum += d.inverse() * values[interaction.count];
    }
    Ok(sum)
}

/// The auxiliary (LogUp) trace of `main` with `publics` and the challenges
/// `(α, β)`: `N` rows of [`LogUpLayout::num_columns`] extension elements,
/// the fraction columns then the accumulator (0 on row 0). Its closing sum
/// ([`closing`]) is 0 iff the buses balance (with high probability).
///
/// # Errors
///
/// [`LogUpError::ZeroDenominator`] if a fingerprint is zero on some row
/// (whatever its multiplicity): the attempt restarts with new challenges.
pub fn aux_trace<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    layout: &LogUpLayout,
    main: &Mat<F>,
    publics: &[F],
    challenges: (EF, EF),
) -> Result<Mat<EF>, LogUpError> {
    let width = layout.num_columns();
    let n = program.height();
    if width == 0 {
        return Ok(Mat::new(Vec::new(), 0));
    }
    let prep = Split::new(program, layout, publics, challenges);
    // The constant fingerprints, inverted once (a zero one is zero on every
    // row).
    let constant: Vec<EF> = prep
        .columns
        .iter()
        .flat_map(|c| c.constant.iter().map(|&(_, d)| d))
        .collect();
    if constant.iter().any(|d| d.is_zero()) {
        return Err(LogUpError::ZeroDenominator);
    }
    let constant_inv = batch_multiplicative_inverse(&constant);
    // The fraction columns, block of rows by block of rows (in parallel
    // with the `parallel` feature): the varying fingerprints of the block,
    // inverted together.
    const BLOCK_ROWS: usize = 256;
    let fill = |(b, block): (usize, &mut [EF])| -> Result<(), LogUpError> {
        let first = b * BLOCK_ROWS;
        let rows = block.len() / width;
        let mut counts: Vec<Vec<F>> = Vec::with_capacity(rows);
        let mut d: Vec<EF> = Vec::new();
        for r in first..first + rows {
            let values = program.trace_row_values(main, publics, r);
            for column in &prep.columns {
                for &i in &column.varying {
                    let f: EF = fingerprint(program, i, &values, prep.alpha, &prep.powers);
                    if f.is_zero() {
                        return Err(LogUpError::ZeroDenominator);
                    }
                    d.push(f);
                }
            }
            counts.push(
                program
                    .interactions()
                    .iter()
                    .map(|interaction| values[interaction.count])
                    .collect(),
            );
        }
        let inv = batch_multiplicative_inverse(&d);
        let mut v = 0;
        for (row, counts) in block.chunks_mut(width).zip(&counts) {
            let mut c = 0;
            for (j, column) in prep.columns.iter().enumerate() {
                let mut sum = EF::ZERO;
                for &(i, _) in &column.constant {
                    sum += constant_inv[c] * counts[i];
                    c += 1;
                }
                for &i in &column.varying {
                    sum += inv[v] * counts[i];
                    v += 1;
                }
                row[j] = sum;
            }
        }
        Ok(())
    };
    let mut aux = vec![EF::ZERO; n * width];
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        aux.par_chunks_mut(BLOCK_ROWS * width)
            .enumerate()
            .try_for_each(fill)?;
    }
    #[cfg(not(feature = "parallel"))]
    aux.chunks_mut(BLOCK_ROWS * width)
        .enumerate()
        .try_for_each(fill)?;
    // The accumulator: the running sum of the rows before.
    let mut acc = EF::ZERO;
    for row in aux.chunks_mut(width) {
        row[layout.accumulator()] = acc;
        acc += row[..layout.accumulator()].iter().copied().sum::<EF>();
    }
    Ok(Mat::new(aux, width))
}

/// The running sum after the last row, `φ(N − 1) + Σ_j g_j(N − 1)`: what
/// the accumulator's transition out of the last row compares with
/// `φ(0) = 0`. Zero iff the buses balance (with high probability); never
/// published.
///
/// # Panics
///
/// If `aux` has no rows or no columns.
pub fn closing<EF: Field>(layout: &LogUpLayout, aux: &Mat<EF>) -> EF {
    let last = aux.height() - 1;
    let row = &aux.values[last * aux.width..];
    row[layout.accumulator()] + row[..layout.accumulator()].iter().copied().sum::<EF>()
}

/// What the LogUp constraints need beyond a point's values, computed once
/// per proof: `α`, `β`'s powers and, per fraction column, the split of its
/// interactions into *constant* ones, whose tuple reads only constants and
/// public values (degree 0: the fingerprint is the same at every point),
/// and the others. A constant fingerprint is computed once, with the
/// product of the column's other constant fingerprints; the constraint's
/// value is the same field element as the formula's (module
/// documentation), in linear time in the column's size.
#[derive(Clone, Debug)]
pub struct LogUpPrep<EF> {
    alpha: EF,
    powers: Vec<EF>,
    columns: Vec<ColumnPrep<EF>>,
}

/// One fraction column of a [`LogUpPrep`].
#[derive(Clone, Debug)]
struct ColumnPrep<EF> {
    /// Each constant interaction with its fingerprint and the product of
    /// the column's other constant fingerprints.
    constant: Vec<(usize, EF, EF)>,
    /// The product of the column's constant fingerprints (1 if none).
    constant_product: EF,
    /// The other interactions, in AIR order.
    varying: Vec<usize>,
}

/// The product of every element of `values` but the one at each index
/// (prefix and suffix products).
fn others_products<E: PrimeCharacteristicRing + Copy>(values: &[E]) -> Vec<E> {
    let mut suffix = vec![E::ONE; values.len() + 1];
    for a in (0..values.len()).rev() {
        suffix[a] = suffix[a + 1] * values[a];
    }
    let mut prefix = E::ONE;
    values
        .iter()
        .enumerate()
        .map(|(a, &v)| {
            let others = prefix * suffix[a + 1];
            prefix *= v;
            others
        })
        .collect()
}

/// The split of each fraction column's interactions into constant ones,
/// with their fingerprints, and varying ones, for the challenges: all that
/// [`aux_trace`] reads, and what [`LogUpPrep`] completes with the products
/// of the constant fingerprints.
struct Split<EF> {
    alpha: EF,
    powers: Vec<EF>,
    columns: Vec<SplitColumn<EF>>,
}

/// One fraction column of a [`Split`].
struct SplitColumn<EF> {
    /// Each constant interaction with its fingerprint.
    constant: Vec<(usize, EF)>,
    /// The other interactions, in AIR order.
    varying: Vec<usize>,
}

impl<EF: Field> Split<EF> {
    /// The split for the challenges `(α, β)`, with the constant fingerprints
    /// of the public values `publics`.
    fn new<F>(
        program: &Program<F>,
        layout: &LogUpLayout,
        publics: &[F],
        (alpha, beta): (EF, EF),
    ) -> Self
    where
        F: Field,
        EF: ExtensionField<F>,
    {
        let powers = beta_powers(program, beta);
        if layout.num_columns() == 0 {
            return Self {
                alpha,
                powers,
                columns: Vec::new(),
            };
        }
        // The nodes of degree 0 read only constants and public values: any
        // point gives them; the inputs are set to zero.
        let zeros = vec![F::ZERO; program.main_width().max(program.prep().width)];
        let periodic = vec![F::ZERO; program.periodic().len()];
        let view = RowView {
            main: &zeros[..program.main_width()],
            next: &zeros[..program.main_width()],
            prep: &zeros[..program.prep().width],
            prep_next: &zeros[..program.prep().width],
            periodic: &periodic,
            publics,
            first: F::ZERO,
            last: F::ZERO,
            transition: F::ZERO,
        };
        let mut values = Vec::new();
        program.eval_nodes(&view, &mut values);
        let is_constant = |i: usize| {
            program.interactions()[i]
                .fields
                .iter()
                .all(|&f| program.node_degree(f) == 0)
        };
        let columns = layout
            .fractions()
            .iter()
            .map(|group| {
                let (constant, varying): (Vec<usize>, Vec<usize>) =
                    group.iter().partition(|&&i| is_constant(i));
                SplitColumn {
                    constant: constant
                        .into_iter()
                        .map(|i| {
                            let d =
                                fingerprint::<F, F, EF, EF>(program, i, &values, alpha, &powers);
                            (i, d)
                        })
                        .collect(),
                    varying,
                }
            })
            .collect();
        Self {
            alpha,
            powers,
            columns,
        }
    }
}

impl<EF: Field> LogUpPrep<EF> {
    /// The preparation for the challenges `(α, β)`, with the constant
    /// fingerprints of the public values `publics`.
    pub fn new<F>(
        program: &Program<F>,
        layout: &LogUpLayout,
        publics: &[F],
        challenges: (EF, EF),
    ) -> Self
    where
        F: Field,
        EF: ExtensionField<F>,
    {
        let split = Split::new(program, layout, publics, challenges);
        let columns = split
            .columns
            .into_iter()
            .map(|column| {
                let d: Vec<EF> = column.constant.iter().map(|&(_, d)| d).collect();
                let others = others_products(&d);
                ColumnPrep {
                    constant_product: d.iter().copied().product(),
                    constant: column
                        .constant
                        .into_iter()
                        .zip(others)
                        .map(|((i, d), o)| (i, d, o))
                        .collect(),
                    varying: column.varying,
                }
            })
            .collect();
        Self {
            alpha: split.alpha,
            powers: split.powers,
            columns,
        }
    }
}

/// Appends the LogUp constraints' values at a point to `out` (module
/// documentation, in this order): from the program's node values `values`
/// at the point, the auxiliary row `aux` (the fraction columns then the
/// accumulator), the accumulator on the next row `acc_next`, and `L_0` at
/// the point. `V` is the base values' type (base field, packed, or the
/// extension at an out-of-domain point), `E` the extension values'.
///
/// Equivalent to [`constraints_prepared`] with the preparation of `publics`
/// and the challenges.
#[allow(clippy::too_many_arguments)]
pub fn constraints<F, EF, V, E>(
    program: &Program<F>,
    layout: &LogUpLayout,
    values: &[V],
    aux: &[E],
    acc_next: E,
    first: V,
    publics: &[F],
    challenges: (EF, EF),
    out: &mut Vec<E>,
) where
    F: Field,
    EF: ExtensionField<F>,
    V: Algebra<F> + Copy,
    E: Algebra<V> + Algebra<EF> + Copy,
{
    let prep = LogUpPrep::new(program, layout, publics, challenges);
    constraints_prepared(program, layout, &prep, values, aux, acc_next, first, out);
}

/// [`constraints`] with the per-proof preparation `prep`
/// ([`LogUpPrep::new`] of the same program, public values and challenges):
/// the quotient's evaluation prepares once for every point.
#[allow(clippy::too_many_arguments)]
pub fn constraints_prepared<F, EF, V, E>(
    program: &Program<F>,
    layout: &LogUpLayout,
    prep: &LogUpPrep<EF>,
    values: &[V],
    aux: &[E],
    acc_next: E,
    first: V,
    out: &mut Vec<E>,
) where
    F: Field,
    EF: ExtensionField<F>,
    V: Algebra<F> + Copy,
    E: Algebra<V> + Algebra<EF> + Copy,
{
    if layout.num_columns() == 0 {
        return;
    }
    let count = |i: usize| values[program.interactions()[i].count];
    let mut sum = E::ZERO;
    for (j, column) in prep.columns.iter().enumerate() {
        // `g_j · Π d − Σ_a m_a · Π_{b ≠ a} d_b`, the constant and the
        // varying fingerprints apart: with `C`, `P_C` the constant ones and
        // their product, `V`, `P_V` the varying ones and theirs,
        // `Π d = P_C·P_V` and the sum is
        // `P_V · Σ_{a ∈ C} m_a·Π_{b ∈ C, b ≠ a} d_b + P_C · Σ_{a ∈ V} m_a·Π_{b ∈ V, b ≠ a} d_b`.
        let d: Vec<E> = column
            .varying
            .iter()
            .map(|&i| fingerprint(program, i, values, prep.alpha, &prep.powers))
            .collect();
        let varying_product: E = d.iter().copied().product();
        let varying_sum = column
            .varying
            .iter()
            .zip(others_products(&d))
            .fold(E::ZERO, |acc, (&i, others)| acc + others * count(i));
        let constant_sum = column
            .constant
            .iter()
            .fold(E::ZERO, |acc, &(i, _, others)| {
                acc + E::from(others) * count(i)
            });
        let constant_product = E::from(column.constant_product);
        let numerator = constant_sum * varying_product + varying_sum * constant_product;
        out.push(aux[j] * (constant_product * varying_product) - numerator);
        sum += aux[j];
    }
    let acc = aux[layout.accumulator()];
    out.push(acc_next - acc - sum);
    out.push(acc * first);
}
