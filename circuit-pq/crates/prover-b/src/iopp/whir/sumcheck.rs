//! WHIR's sumcheck rounds (spec §12.9, *Prover*, *Verifier*; ePrint
//! 2024/1586, Construction 5.1, item 2e): with `f̂` and the weight `W`
//! multilinear, each round's polynomial `h(X) = Σ_{b'} f̂(X, b')·W(X, b')`
//! has degree at most 2, sent as `h(0)` and `h(2)`; the verifier takes
//! `h(1) = σ − h(0)`.
//!
//! - [`hypercube_evals`]: `f̂` on `{0, 1}^m` from its coefficients;
//! - [`fold_coeffs`]: `f̂(α, X_2, …)`'s coefficients (Claim 4.15: the first
//!   variable is folded first), the binary fold of Definition 4.14 in
//!   coefficient form;
//! - [`round_poly`]: `h(0), h(1), h(2)` of one round; the prover's
//!   [`round_poly_tables`] and [`fold_table`] work on hypercube tables;
//! - [`interpolate_quadratic`]: `h(α)` from `h(0), h(1), h(2)`.
//!
//! The parallel sums are of field elements, exact in any order, so the
//! results do not depend on the thread count.

use p3_field::Field;

use super::weight::Weight;

/// `f̂(b)` for every `b ∈ {0, 1}^m` from `f̂`'s `2^m` coefficients (index
/// `e` with bit `l − 1` for `X_l`): `f̂(b) = Σ_{e ⊆ b} c_e`, one variable
/// after the other, each level's blocks (or, when they are few, each
/// block's halves) in parallel with the `parallel` feature.
pub fn hypercube_evals<EF: Field>(coeffs: &[EF]) -> Vec<EF> {
    let add = |chunk: &mut [EF]| {
        let half = chunk.len() / 2;
        let (lo, hi) = chunk.split_at_mut(half);
        for (h, &l) in hi.iter_mut().zip(lo.iter()) {
            *h += l;
        }
    };
    let mut v = coeffs.to_vec();
    let mut half = 1;
    while half < v.len() {
        #[cfg(feature = "parallel")]
        {
            use rayon::prelude::*;
            // Enough blocks to share out, or the halves of few large ones.
            const MIN_BLOCKS: usize = 64;
            if v.len() / (2 * half) >= MIN_BLOCKS {
                v.par_chunks_mut(2 * half).for_each(add);
            } else {
                for chunk in v.chunks_mut(2 * half) {
                    let (lo, hi) = chunk.split_at_mut(half);
                    hi.par_iter_mut()
                        .zip(lo.par_iter())
                        .for_each(|(h, &l)| *h += l);
                }
            }
        }
        #[cfg(not(feature = "parallel"))]
        v.chunks_mut(2 * half).for_each(add);
        half *= 2;
    }
    v
}

/// The coefficients of `f̂(α, X_2, …, X_m)`: coefficient `j` is `c_{2j} +
/// α·c_{2j+1}`. An odd trailing coefficient folds with `0`.
pub fn fold_coeffs<EF: Field>(coeffs: &[EF], alpha: EF) -> Vec<EF> {
    coeffs
        .chunks(2)
        .map(|c| c[0] + alpha * c.get(1).copied().unwrap_or(EF::ZERO))
        .collect()
}

/// A hypercube table with its first variable fixed to `α`: entry `j` is
/// `t_{2j} + α·(t_{2j+1} − t_{2j})`.
pub fn fold_table<EF: Field>(table: &[EF], alpha: EF) -> Vec<EF> {
    let at = |c: &[EF]| c[0] + alpha * (c[1] - c[0]);
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        table.par_chunks_exact(2).map(at).collect()
    }
    #[cfg(not(feature = "parallel"))]
    table.chunks_exact(2).map(at).collect()
}

/// `h(0), h(1), h(2)` of `h(X) = Σ_{b'} f(X, b')·w(X, b')` for the hypercube
/// tables `f` and `w` of equal length `2^m`, `m ≥ 1`.
pub fn round_poly_tables<EF: Field>(f: &[EF], w: &[EF]) -> [EF; 3] {
    let at = |(f, w): (&[EF], &[EF])| -> [EF; 3] {
        let (f0, f1, w0, w1) = (f[0], f[1], w[0], w[1]);
        [f0 * w0, f1 * w1, (f1.double() - f0) * (w1.double() - w0)]
    };
    let add = |a: [EF; 3], b: [EF; 3]| [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
    let zero = [EF::ZERO; 3];
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        f.par_chunks_exact(2)
            .zip(w.par_chunks_exact(2))
            .map(at)
            .reduce(|| zero, add)
    }
    #[cfg(not(feature = "parallel"))]
    f.chunks_exact(2)
        .zip(w.chunks_exact(2))
        .map(at)
        .fold(zero, add)
}

/// `h(0), h(1), h(2)` of one sumcheck round of `Σ_b f̂(b)·W(b)`, `f̂` given
/// by its `2^m` coefficients and `W` of `m ≥ 1` variables.
pub fn round_poly<EF: Field>(coeffs: &[EF], weight: &Weight<EF>) -> [EF; 3] {
    round_poly_tables(&hypercube_evals(coeffs), &weight.table())
}

/// `h(α)` for the polynomial of degree `≤ 2` through `(0, h_0)`, `(1, h_1)`,
/// `(2, h_2)`: `h_0·(α−1)(α−2)/2 − h_1·α(α−2) + h_2·α(α−1)/2`.
pub fn interpolate_quadratic<EF: Field>(h: [EF; 3], alpha: EF) -> EF {
    let half = EF::TWO.inverse();
    let (a1, a2) = (alpha - EF::ONE, alpha - EF::TWO);
    (h[0] * a1 * a2 + h[2] * alpha * a1) * half - h[1] * alpha * a2
}
