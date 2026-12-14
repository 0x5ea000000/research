//! The fold helpers of prover B's IOPPs (spec §12.7's fold, which STIR
//! shares, §12.8; ePrint 2024/390, Def 4.8).
//!
//! Words are in the NTT's stored (bit-reversed) order: stored rows `2t` and
//! `2t + 1` of a coset `s·⟨ω_N⟩` are the points `±x`, `x = s·ω_N^{rev(t)}`
//! ([`crate::ntt`]), so a binary fold maps stored row pairs to stored rows.
//! A fold of arity `2^r` by `β` is `r` binary folds by `β, β², β⁴, …`: on a
//! fold coset, the interpolant of its values at `β`.
//!
//! - [`fold_coset`]: one fold coset's values folded (the verifier's side);
//! - `fold_word`: a whole word folded (the prover's side);
//! - [`fold_coset_with`], [`fold_word_with`]: the same with one challenge
//!   per binary fold, `α_1, α_2, …` in place of `β, β², β⁴, …` (WHIR's fold,
//!   ePrint 2024/1586, Definition 4.14, §12.9);
//! - `flatten`, `unflatten`: extension words as base matrices and back;
//!   `eval_at`: a polynomial at a base-field point; `rev`, `arity`.
//!
//! The module is public, and hidden from the documentation, for the tests
//! only: its items are not part of the crate's interface.

use p3_field::{BasedVectorSpace, Field, TwoAdicField};

use crate::Mat;
use crate::field::BExt;

/// The reversal of the low `bits` bits of `x`.
pub(crate) fn rev(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// `2^log` as a leaf arity, `0` if it does not fit (refused by the STARK
/// layer's configuration).
pub(crate) fn arity(log: usize) -> usize {
    u32::try_from(log)
        .ok()
        .and_then(|l| 1usize.checked_shl(l))
        .unwrap_or(0)
}

/// One binary fold of `word` on `shift·⟨ω_N⟩` (`N = 2^log_n`, stored
/// order) by `beta`: `(g(x) + g(−x))/2 + β·(g(x) − g(−x))/(2x)` at `x²`, the
/// result stored on `shift²·⟨ω_N²⟩`.
pub(crate) fn fold_binary<F: TwoAdicField, EF: BExt<F>>(
    word: &[EF],
    log_n: usize,
    shift: F,
    beta: EF,
) -> Vec<EF> {
    let half = word.len() / 2;
    let log_half = log_n - 1;
    // 1/(2x) for x = shift·ω^{rev(t)}: (2·shift)^{-1}·ω^{−i}, i natural.
    let inv_two_shift = (shift.double()).inverse();
    let inv_omega = F::two_adic_generator(log_n).inverse();
    let inv_x: Vec<F> = inv_omega
        .powers()
        .take(half)
        .map(|w| w * inv_two_shift)
        .collect();
    let one_half = F::TWO.inverse();
    let at = |t: usize| -> EF {
        let (a, b) = (word[2 * t], word[2 * t + 1]);
        (a + b) * one_half + beta * (a - b) * inv_x[rev(t, log_half)]
    };
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        (0..half).into_par_iter().map(at).collect()
    }
    #[cfg(not(feature = "parallel"))]
    (0..half).map(at).collect()
}

/// A fold of arity `2^log_arity` of `word` on `shift·⟨ω_N⟩` (stored order),
/// by `beta`.
pub(crate) fn fold_word<F: TwoAdicField, EF: BExt<F>>(
    word: Vec<EF>,
    log_height: usize,
    log_arity: usize,
    shift: F,
    beta: EF,
) -> Vec<EF> {
    let (mut word, mut shift, mut beta) = (word, shift, beta);
    for step in 0..log_arity {
        word = fold_binary(&word, log_height - step, shift, beta);
        shift = shift.square();
        beta = beta.square();
    }
    word
}

/// The fold by `beta` of a fold coset's values in leaf-position order
/// (§12.3: position `u` at `x·ω_a^{rev(u)}`, `x` the coset's point of
/// position 0): its interpolant at `beta`.
pub fn fold_coset<F: TwoAdicField, EF: BExt<F>>(mut values: Vec<EF>, x: F, beta: EF) -> EF {
    let one_half = F::TWO.inverse();
    let (mut x, mut beta) = (x, beta);
    let mut len = values.len();
    while len > 1 {
        let half = len / 2;
        let log_half = half.trailing_zeros() as usize;
        let omega = F::two_adic_generator(log_half + 1);
        for v in 0..half {
            let point = x * omega.exp_u64(rev(v, log_half) as u64);
            let (a, b) = (values[2 * v], values[2 * v + 1]);
            values[v] = (a + b) * one_half + beta * (a - b) * point.double().inverse();
        }
        len = half;
        x = x.square();
        beta = beta.square();
    }
    values[0]
}

/// A fold of `word` on `shift·⟨ω_N⟩` (`N = 2^log_height`, stored order) by
/// `alphas`: binary fold `l` by `alphas[l]` (WHIR's `Fold`, ePrint
/// 2024/1586, Definition 4.14, with Claim 4.15's order: the first variable
/// first). The result is stored on `shift^{2^k}·⟨ω_N^{2^k}⟩`, `k =
/// alphas.len()`.
pub fn fold_word_with<F: TwoAdicField, EF: BExt<F>>(
    word: Vec<EF>,
    log_height: usize,
    shift: F,
    alphas: &[EF],
) -> Vec<EF> {
    let (mut word, mut shift) = (word, shift);
    for (step, &alpha) in alphas.iter().enumerate() {
        word = fold_binary(&word, log_height - step, shift, alpha);
        shift = shift.square();
    }
    word
}

/// The fold by `alphas` of a fold coset's values in leaf-position order
/// (§12.3: position `u` at `x·ω_a^{rev(u)}`, `a = 2^{alphas.len()}`, `x` the
/// coset's point of position 0): binary fold `l` by `alphas[l]`, as
/// [`fold_word_with`]. For `values` of another length than
/// `2^{alphas.len()}` the result is unspecified (`0` if empty), never a
/// panic; the verifiers check the lengths first.
pub fn fold_coset_with<F: TwoAdicField, EF: BExt<F>>(
    mut values: Vec<EF>,
    x: F,
    alphas: &[EF],
) -> EF {
    let one_half = F::TWO.inverse();
    let mut x = x;
    let mut len = values.len();
    for &alpha in alphas {
        if len < 2 {
            break;
        }
        let half = len / 2;
        let log_half = half.trailing_zeros() as usize;
        let omega = F::two_adic_generator(log_half + 1);
        for v in 0..half {
            let point = x * omega.exp_u64(rev(v, log_half) as u64);
            let (a, b) = (values[2 * v], values[2 * v + 1]);
            values[v] = (a + b) * one_half + alpha * (a - b) * point.double().inverse();
        }
        len = half;
        x = x.square();
    }
    values.first().copied().unwrap_or(EF::ZERO)
}

/// An extension word as a matrix of its base coordinates.
pub(crate) fn flatten<F: Field, EF: BasedVectorSpace<F>>(word: &[EF]) -> Mat<F> {
    Mat::new(
        word.iter()
            .flat_map(|e| e.as_basis_coefficients_slice().to_vec())
            .collect(),
        EF::DIMENSION,
    )
}

/// An opened leaf's base elements as extension values.
pub(crate) fn unflatten<F: Field, EF: BasedVectorSpace<F>>(row: &[F]) -> Vec<EF> {
    row.chunks_exact(EF::DIMENSION)
        .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}

/// `p(x)`, `p` given by its coefficients (Horner).
pub(crate) fn eval_at<F: Field, EF: BExt<F>>(coeffs: &[EF], x: F) -> EF {
    coeffs.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c)
}
