//! BCIKS20's Johnson-regime counts (ePrint 2020/654), the proven-JB batch and
//! fold terms on Goldilocks ([`crate::JbBound::Bciks20Curves`]).
//!
//! - [`count_log2`]: `BC = (m + ½)^7·n²/(3ρ^{3/2})` exceptional challenges
//!   per unit of curve degree (2020/654 Thm 5.1, as 2024/1553 Thm 2's
//!   `ε₃`), `n` the evaluation domain's size. A batch of `N` words combined
//!   by the powers of one challenge is a curve of degree `N − 1`: it costs
//!   `(N − 1)·BC/|F|`; one combined by independent challenges is a uniform
//!   point of an affine space, which 2020/654 Thm 1.6 bounds at one count,
//!   `BC/|F|` ([`crate::regimes`], *Batching*).
//! - [`fold_bits`]: one FRI fold of arity `a`, a curve of degree `a − 1`
//!   plus the weighted-agreement term of 2020/654 Lemma 8.2, summed as
//!   Thm 8.3 does: `((a − 1)·BC + a(2m + 1)(n + 1)/√ρ)/|F|`.

/// `log2` of BCIKS20's Johnson-regime count per unit of curve degree,
/// `(m + ½)^7·n²/(3ρ^{3/2})` with `n = 2^{log_trace + log_blowup}`.
pub(crate) fn count_log2(log_trace: usize, log_blowup: usize, m: usize) -> f64 {
    count_log2_at((log_trace + log_blowup) as f64, log_blowup as f64, m)
}

/// [`count_log2`] at a real domain size and rate: `log_n = log2 n` and
/// `log_inv_rate = log2(1/ρ)`, which prover C's stages have as real numbers
/// (their row length is no power of two).
pub(crate) fn count_log2_at(log_n: f64, log_inv_rate: f64, m: usize) -> f64 {
    7.0 * (m as f64 + 0.5).log2() + 2.0 * log_n - 3f64.log2() + 1.5 * log_inv_rate
}

/// `log2(2^a + 2^b)`.
fn log2_sum(a: f64, b: f64) -> f64 {
    let (hi, lo) = if a >= b { (a, b) } else { (b, a) };
    hi + (1.0 + (lo - hi).exp2()).log2()
}

/// The bits of one fold round of arity `2^log_arity` at multiplicity `m`
/// over a field of `modulus_bits` bits, before grinding and clamped at 0;
/// nothing without a fold.
pub(crate) fn fold_bits(
    modulus_bits: usize,
    log_trace: usize,
    log_blowup: usize,
    log_arity: usize,
    m: usize,
) -> Option<f64> {
    let a = (log_arity as f64).exp2();
    if a <= 1.0 {
        return None;
    }
    let lde = (log_trace + log_blowup) as f64;
    let curve = (a - 1.0).log2() + count_log2(log_trace, log_blowup, m);
    let weighted = a.log2()
        + (2.0 * m as f64 + 1.0).log2()
        + lde
        + (1.0 + (-lde).exp2()).log2()
        + 0.5 * log_blowup as f64;
    Some((modulus_bits as f64 - log2_sum(curve, weighted)).max(0.0))
}
