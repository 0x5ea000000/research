//! Reed–Solomon codes over GF(2)-subspaces of `K` by the additive NTT of
//! Lin, Chung and Han (LCH14), and the `eq` tables. The counterpart of prover
//! C's FFT code.
//!
//! - The domain of `2^m` points is `U_m = span{β_0, …, β_{m−1}}` with `β_b =
//!   x^b`, and point `q` is the element whose integer value is `q`. The
//!   domains are nested, so every stage shares one basis.
//! - `W_i(X) = Π_{u ∈ U_i} (X − u)` is GF(2)-linear, `X̂_i = W_i / W_i(β_i)`,
//!   and the novel basis is `X_j = Π_{i : bit i of j} X̂_i`, of degree `j`.
//!   A row's coefficients are in this basis, so `span{X_j : j < d}` is the
//!   polynomials of degree below `d` and the code is Reed–Solomon.
//! - `P(X) = Σ_j a_j·X_j(X)`; [`encode`] gives `P(q)` for every point `q`,
//!   [`basis_at`] the vector `(X_j(z))_j` at any `z ∈ EF`, which is the
//!   linear form of an out-of-domain or in-domain evaluation.

use std::sync::OnceLock;

use p3_binary_dft::BasisNtt;
use rayon::prelude::*;

use crate::field::{EF, Field, K, PAR_MIN, PrimeCharacteristicRing, add_scaled};

/// `W_i(β_i)` and its inverse, for `i < 64`.
fn norms() -> &'static [(K, K); 64] {
    static T: OnceLock<[(K, K); 64]> = OnceLock::new();
    T.get_or_init(|| {
        // w[b] = W_i(β_b), updated by W_{i+1}(X) = W_i(X)·(W_i(X) + W_i(β_i)).
        let mut w: [K; 64] = core::array::from_fn(|b| K::new(1u64 << b));
        core::array::from_fn(|i| {
            let norm = w[i];
            w.iter_mut().for_each(|wb| *wb *= *wb + norm);
            (norm, norm.inverse())
        })
    })
}

/// `X̂_i(z)` for `i < d`, at any `z ∈ EF`.
fn xhats(z: EF, d: usize) -> Vec<EF> {
    let mut w = z;
    norms()[..d]
        .iter()
        .map(|&(norm, inverse)| {
            let out = w * inverse;
            w *= w + EF::from(norm);
            out
        })
        .collect()
}

/// `(X_j(z))_{j < 2^d}`: the tensor product of `(1, X̂_i(z))`, bit `i` of `j`
/// selecting the second factor.
pub fn basis_at(z: EF, d: usize) -> Vec<EF> {
    let mut out = vec![EF::ZERO; 1 << d];
    out[0] = EF::ONE;
    for (i, x) in xhats(z, d).into_iter().enumerate() {
        let (known, rest) = out.split_at_mut(1 << i);
        add_scaled(&mut rest[..1 << i], x, known);
    }
    out
}

/// Point `q` of the domain.
pub fn point(q: usize) -> EF {
    EF::from(K::new(q as u64))
}

/// Encodes the columns of a matrix: `coeffs` holds, row by row, the novel-basis
/// coefficients of `width` polynomials (a power of two of rows), and row `q`
/// of the result, `width` elements, their values at point `q < 2^log_domain`.
///
/// # Panics
///
/// If the coefficients do not fit the domain.
pub fn encode(coeffs: &[K], width: usize, log_domain: usize) -> Vec<K> {
    let rows = coeffs.len() / width;
    assert!(
        rows.is_power_of_two() && rows <= 1 << log_domain && rows * width == coeffs.len(),
        "message fits the domain"
    );
    let log_rows = rows.trailing_zeros() as usize;
    let mut out = K::zero_vec(width << log_domain);
    // The domain is the union of the cosets of its first `2^log_rows` points.
    out.par_chunks_mut(coeffs.len())
        .enumerate()
        .for_each(|(coset, values)| {
            values.copy_from_slice(coeffs);
            let shift = K::new((coset << log_rows) as u64);
            BasisNtt::polynomial(log_rows, shift).forward_batch(values, width);
        });
    out
}

/// `eq(r, b)` for every `b ∈ {0,1}^n`, `r_1` against the most significant bit.
pub fn eq_table(r: &[EF]) -> Vec<EF> {
    let mut t = Vec::with_capacity(1 << r.len());
    t.push(EF::ONE);
    // From the last variable, the least significant bit, to the first.
    for &x in r.iter().rev() {
        let len = t.len();
        t.extend_from_within(..);
        let (lo, hi) = t.split_at_mut(len);
        let run = |(lo, hi): (&mut [EF], &mut [EF])| {
            // hi = x·lo, lo = lo + hi.
            hi.fill(EF::ZERO);
            add_scaled(hi, x, lo);
            lo.iter_mut().zip(hi).for_each(|(l, &mut h)| *l += h);
        };
        if len >= PAR_MIN {
            let halves = lo.par_chunks_mut(PAR_MIN).zip(hi.par_chunks_mut(PAR_MIN));
            halves.for_each(run);
        } else {
            run((lo, hi));
        }
    }
    t
}

/// `eq(r, ·)` as two tables, of the high and the low bits of the index.
pub(crate) struct SplitEq {
    /// Over the first variables.
    pub(crate) hi: Vec<EF>,
    /// Over the last `log_lo`.
    pub(crate) lo: Vec<EF>,
    pub(crate) log_lo: usize,
}

impl SplitEq {
    pub(crate) fn new(r: &[EF], log_lo: usize) -> Self {
        let log_lo = log_lo.min(r.len());
        let (hi, lo) = r.split_at(r.len() - log_lo);
        Self {
            hi: eq_table(hi),
            lo: eq_table(lo),
            log_lo,
        }
    }

    /// `eq(r, i)`.
    #[inline]
    pub(crate) fn at(&self, i: usize) -> EF {
        self.hi[i >> self.log_lo] * self.lo[i & ((1 << self.log_lo) - 1)]
    }
}

/// `eq(a, b) = Π (a_k·b_k + (1 + a_k)(1 + b_k))`.
pub fn eq_eval(a: &[EF], b: &[EF]) -> EF {
    a.iter().zip(b).fold(EF::ONE, |acc, (&x, &y)| {
        acc * (x * y + (EF::ONE + x) * (EF::ONE + y))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::field::dot;
    use crate::rng::{ef as re, k};

    /// `P(z)` from the definition: `Σ_j a_j·X_j(z)`, `X_j` as a product of
    /// `X̂_i(z)`, each `W_i(z)` the product over the subspace.
    fn naive(coeffs: &[EF], z: EF) -> EF {
        let d = coeffs.len().trailing_zeros() as usize;
        let w = |i: usize, x: EF| {
            (0..1u64 << i)
                .map(|u| x + EF::from(K::new(u)))
                .fold(EF::ONE, |a, b| a * b)
        };
        let xh: Vec<EF> = (0..d)
            .map(|i| w(i, z) * w(i, EF::from(K::new(1 << i))).inverse())
            .collect();
        coeffs
            .iter()
            .enumerate()
            .map(|(j, &a)| {
                (0..d)
                    .filter(|i| j >> i & 1 == 1)
                    .fold(a, |acc, i| acc * xh[i])
            })
            .sum()
    }

    /// Every column of an encoded matrix is its polynomial's values, from the
    /// definition and by [`basis_at`].
    #[test]
    fn encoding_matches_definition() {
        let mut rng = StdRng::seed_from_u64(1);
        for (log_rows, width, log_domain) in [(0, 1, 0), (0, 2, 3), (3, 1, 3), (3, 5, 5)] {
            let coeffs: Vec<K> = (0..width << log_rows).map(|_| k(&mut rng)).collect();
            let code = encode(&coeffs, width, log_domain);
            assert_eq!(code.len(), width << log_domain);
            for column in 0..width {
                let poly: Vec<EF> = coeffs[column..]
                    .iter()
                    .step_by(width)
                    .map(|&c| EF::from(c))
                    .collect();
                for (q, values) in code.chunks(width).enumerate() {
                    let value = EF::from(values[column]);
                    assert_eq!(value, naive(&poly, point(q)), "point {q}");
                    assert_eq!(value, dot(&basis_at(point(q), log_rows), &poly));
                }
            }
        }
        let coeffs: Vec<EF> = (0..8).map(|_| re(&mut rng)).collect();
        let z = re(&mut rng);
        assert_eq!(dot(&basis_at(z, 3), &coeffs), naive(&coeffs, z));
    }

    #[test]
    fn eq_table_matches_eq_eval() {
        let mut rng = StdRng::seed_from_u64(2);
        let r: Vec<EF> = (0..4).map(|_| re(&mut rng)).collect();
        let t = eq_table(&r);
        for (b, &v) in t.iter().enumerate() {
            let bits: Vec<EF> = (0..4)
                .map(|k| EF::from_bool(b >> (3 - k) & 1 == 1))
                .collect();
            assert_eq!(v, eq_eval(&r, &bits));
        }
        assert_eq!(t.iter().copied().sum::<EF>(), EF::ONE);
    }
}
