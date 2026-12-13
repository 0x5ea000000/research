//! The DEEP polynomial (spec §12.6, steps 10–12): the columns at the
//! out-of-domain points, the DEEP weights and `f` on `K`, and the division
//! of the quotient's numerator by the vanishing polynomial.

use p3_field::{ExtensionField, Field, TwoAdicField, batch_multiplicative_inverse};
use pq_air::AirSuite;

use super::{Prepared, reverse_bits};
use crate::domain::Coset;
use crate::field::{self, BExt};
use crate::iopp::Iopp;
use crate::{Mat, ntt};

/// `Σ_i e_i·v_i`: an extension polynomial's value from its `k` base
/// coordinates' values `v_i ∈ EF` at an extension point.
pub(super) fn combine_ext<F: Field, EF: ExtensionField<F>>(values: &[EF]) -> EF {
    values
        .iter()
        .enumerate()
        .map(|(i, &v)| EF::ith_basis_element(i).expect("a basis element") * v)
        .sum()
}

/// Each column's polynomial (coefficient matrix, row `j` the coefficients
/// of `X^j`) at the extension point `z`.
pub(super) fn eval_columns<F: Field, EF: ExtensionField<F>>(coeffs: &Mat<F>, z: EF) -> Vec<EF> {
    let w = coeffs.width;
    if w == 0 {
        return Vec::new();
    }
    const BLOCK: usize = 1 << 10;
    let block = |(b, chunk): (usize, &[F])| -> Vec<EF> {
        let mut acc = vec![EF::ZERO; w];
        let mut power = z.exp_u64((b * BLOCK) as u64);
        for row in chunk.chunks_exact(w) {
            for (a, &c) in acc.iter_mut().zip(row) {
                *a += power * c;
            }
            power *= z;
        }
        acc
    };
    let add = |mut a: Vec<EF>, b: Vec<EF>| {
        for (x, y) in a.iter_mut().zip(b) {
            *x += y;
        }
        a
    };
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        coeffs
            .values
            .par_chunks(BLOCK * w)
            .enumerate()
            .map(block)
            .reduce(|| vec![EF::ZERO; w], add)
    }
    #[cfg(not(feature = "parallel"))]
    coeffs
        .values
        .chunks(BLOCK * w)
        .enumerate()
        .map(block)
        .fold(vec![EF::ZERO; w], add)
}

/// A periodic column (period `p` dividing `n`) at the point `x`: the
/// polynomial `f(X^{n/p})`, `f` interpolating the column on the subgroup of
/// order `p` (barycentric form; `x^n ≠ 1`).
pub(super) fn periodic_at<F: TwoAdicField, EF: ExtensionField<F>>(
    column: &[F],
    n: usize,
    x: EF,
) -> EF {
    let p = column.len();
    let log_p = p.trailing_zeros() as usize;
    let y = x.exp_power_of_2((n / p).trailing_zeros() as usize);
    let omega = F::two_adic_generator(log_p);
    let denominators: Vec<EF> = omega.powers().take(p).map(|w| y - w).collect();
    let inverses = batch_multiplicative_inverse(&denominators);
    let sum: EF = column
        .iter()
        .zip(omega.powers())
        .zip(&inverses)
        .map(|((&c, w), &inv)| inv * (c * w))
        .sum();
    sum * (y.exp_power_of_2(log_p) - EF::ONE) * F::from_usize(p).inverse()
}

/// The DEEP combination of spec §12.6, step 12, at the points of `K`: the
/// weights of every committed base column in the `ζ` group (dense) and in
/// the `ζ·g` group (sparse), and the groups' constants `Σ γ_j·v_j`.
pub(super) struct Deep<EF> {
    /// Per input tree (preprocessed, main, LogUp, quotient): one weight per
    /// base column.
    zeta: [Vec<EF>; 4],
    /// Per input tree: `(column, weight)`.
    next: [Vec<(usize, EF)>; 4],
    v_zeta: EF,
    v_next: EF,
    zeta_point: EF,
    next_point: EF,
}

impl<EF: Field> Deep<EF> {
    /// `f(x)`, from the rows of the four input trees at `x` (main without
    /// the randomizer) and the randomizer's `k` columns there.
    pub(super) fn at<F: Field>(&self, rows: [&[F]; 4], randomizer: &[F], x: F) -> EF
    where
        EF: ExtensionField<F>,
    {
        let (z, n) = self.sums(rows);
        (z - self.v_zeta) * (EF::from(x) - self.zeta_point).inverse()
            + (n - self.v_next) * (EF::from(x) - self.next_point).inverse()
            + field::combine_basis::<F, EF>(randomizer)
    }

    /// The two groups' `Σ_c w_c·col_c(x)`.
    fn sums<F: Field>(&self, rows: [&[F]; 4]) -> (EF, EF)
    where
        EF: ExtensionField<F>,
    {
        let mut z = EF::ZERO;
        let mut n = EF::ZERO;
        for ((zeta, next), row) in self.zeta.iter().zip(&self.next).zip(rows) {
            for (&w, &v) in zeta.iter().zip(row) {
                z += w * v;
            }
            for &(c, w) in next {
                n += w * row[c];
            }
        }
        (z, n)
    }
}

/// Divides `values` (on the quotient `domain`, stored order) by `Z_H(x) =
/// x^{|H|} − 1`, `|H| = 2^log_n`.
pub(super) fn divide_by_vanishing<F: TwoAdicField, EF: ExtensionField<F>>(
    values: &mut [EF],
    domain: &Coset<F>,
    log_n: usize,
) {
    // x^{|H|} for natural index i is s^{|H|}·ω_{Q/|H|}^i: Q/|H| values.
    let log_q = domain.log_n();
    let log_m = log_q - log_n;
    let s_n = domain.shift().exp_power_of_2(log_n);
    let z: Vec<F> = F::two_adic_generator(log_m)
        .shifted_powers(s_n)
        .take(1 << log_m)
        .map(|x| x - F::ONE)
        .collect();
    let inv = batch_multiplicative_inverse(&z);
    let mask = (1usize << log_m) - 1;
    for (r, v) in values.iter_mut().enumerate() {
        *v *= inv[reverse_bits(r, log_q) & mask];
    }
}

impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// The DEEP weights (step 12) for the coefficients `gammas` of the
    /// openings `opened` (step 10's order).
    pub(super) fn deep(&self, gammas: &[EF], opened: &[EF], zeta: EF, zeta_next: EF) -> Deep<EF> {
        let k = EF::DIMENSION;
        let program = &self.program;
        let (pw, mw) = (program.prep().width, program.main_width());
        let (aw, dq) = (self.layout.num_columns(), self.dims.chunks);
        let basis: Vec<EF> = (0..k)
            .map(|i| EF::ith_basis_element(i).expect("a basis element"))
            .collect();
        let ext = |g: &[EF]| -> Vec<EF> {
            g.iter()
                .flat_map(|&g| basis.iter().map(move |&e| g * e))
                .collect()
        };
        let mut j = 0;
        let mut take = |count: usize| {
            let s = &gammas[j..j + count];
            j += count;
            s
        };
        let zeta_w = [
            take(pw).to_vec(),
            take(mw).to_vec(),
            ext(take(aw)),
            ext(take(dq)),
        ];
        let mut next: [Vec<(usize, EF)>; 4] = Default::default();
        next[0] = program
            .next_prep()
            .iter()
            .zip(take(program.next_prep().len()))
            .map(|(&c, &g)| (c, g))
            .collect();
        next[1] = program
            .next_main()
            .iter()
            .zip(take(program.next_main().len()))
            .map(|(&c, &g)| (c, g))
            .collect();
        if aw > 0 {
            let g = take(1)[0];
            let acc = self.layout.accumulator();
            next[2] = (0..k).map(|i| (acc * k + i, g * basis[i])).collect();
        }
        let (n_zeta, _) = self.num_openings();
        let dot = |g: &[EF], v: &[EF]| g.iter().zip(v).map(|(&g, &v)| g * v).sum::<EF>();
        Deep {
            zeta: zeta_w,
            next,
            v_zeta: dot(&gammas[..n_zeta], &opened[..n_zeta]),
            v_next: dot(&gammas[n_zeta..], &opened[n_zeta..]),
            zeta_point: zeta,
            next_point: zeta_next,
        }
    }

    /// `f` at the first `len` points of `K` (stored order; all of `K` at
    /// `len = |K|`), from the input matrices on `K` (preprocessed, main,
    /// LogUp, quotient; `None` if absent) and the randomizer's columns.
    pub(super) fn deep_codeword(
        &self,
        deep: &Deep<EF>,
        mats: [Option<&Mat<S::F>>; 4],
        rand: &Mat<S::F>,
        len: usize,
    ) -> Vec<EF> {
        // The first `len` points of K in stored order: the coset of the
        // subgroup of order `len`, in its own bit-reversed order.
        assert!(
            len.is_power_of_two() && len <= self.dims.lde(),
            "a power-of-two prefix of K"
        );
        let log_len = len.trailing_zeros() as usize;
        let lde = len;
        let shift = ntt::default_shift::<S::F>();
        let points: Vec<S::F> = {
            let natural = Coset::new(log_len, shift).elements();
            (0..lde)
                .map(|r| natural[reverse_bits(r, log_len)])
                .collect()
        };
        let den_z: Vec<EF> = points
            .iter()
            .map(|&x| EF::from(x) - deep.zeta_point)
            .collect();
        let den_n: Vec<EF> = points
            .iter()
            .map(|&x| EF::from(x) - deep.next_point)
            .collect();
        let inv_z = batch_multiplicative_inverse(&den_z);
        let inv_n = batch_multiplicative_inverse(&den_n);
        fn row<F>(m: Option<&Mat<F>>, r: usize) -> &[F] {
            match m {
                Some(m) if m.width > 0 => &m.values[r * m.width..(r + 1) * m.width],
                _ => &[],
            }
        }
        let k = EF::DIMENSION;
        let value = |r: usize| -> EF {
            let rows = [
                row(mats[0], r),
                row(mats[1], r),
                row(mats[2], r),
                row(mats[3], r),
            ];
            let (z, n) = deep.sums(rows);
            (z - deep.v_zeta) * inv_z[r]
                + (n - deep.v_next) * inv_n[r]
                + field::combine_basis::<S::F, EF>(&rand.values[r * k..(r + 1) * k])
        };
        #[cfg(feature = "parallel")]
        {
            use rayon::prelude::*;
            (0..lde).into_par_iter().map(value).collect()
        }
        #[cfg(not(feature = "parallel"))]
        (0..lde).map(value).collect()
    }
}
