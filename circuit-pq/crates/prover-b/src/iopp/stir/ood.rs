//! STIR's out-of-domain samples (spec §12.8, *Transcript*, step 2.2; ePrint
//! 2024/390, Construction 5.2, round step 2, and Lemma 4.5).
//!
//! The paper treats `G_i` as a set and draws `r_{i,j}^out` from `F \ L_i`;
//! B draws each sample from the transcript and discards one in `L_i`, in
//! `L_{i−1}^{k_{i−1}}` or equal to an earlier sample of the round, drawing
//! the next in its place, by the prover and the verifier alike: the samples
//! are a function of the transcript only.

/// The round's `s` out-of-domain points: values of `next` in draw order,
/// skipping each one `excluded` refuses (`L_i ∪ L_{i−1}^{k_{i−1}}`) or
/// already kept. `next` is called until `s` points are kept, and no more.
///
/// With transcript samples each draw is refused with probability at most
/// `(|L_i| + |L_{i−1}|/k_{i−1} + s)/|EF|`, so the loop ends; a `next` that
/// only yields refused points would not.
pub fn sample<EF: PartialEq>(
    mut next: impl FnMut() -> EF,
    s: usize,
    excluded: impl Fn(&EF) -> bool,
) -> Vec<EF> {
    let mut out = Vec::with_capacity(s);
    while out.len() < s {
        let x = next();
        if !excluded(&x) && !out.contains(&x) {
            out.push(x);
        }
    }
    out
}
