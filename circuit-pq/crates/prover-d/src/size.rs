//! A proof's size, part by part as [`crate::proof`] encodes it.
//!
//! - **Fixed by the configuration and the instance:** the first root (32
//!   bytes); the reduction's `µ̃`, `nvar` outer rounds of 5 coefficients, `v_A,
//!   v_B, v_C`, `µ̃_in` and `nvar` inner rounds of 2 (24 bytes each, no
//!   `w̃(r')`); `ŝ`, 64 `EF`; per stage `µ̃_i` and `2·k_i` coefficients, the
//!   8-byte proof-of-work nonce and two 4-byte counts, then for `i < n` a root
//!   and `y_i`, for `i = n` `μ_⋆` and the `used_n` disclosed elements.
//! - **Per opened leaf:** `dim_i·2^{k_i} + salt_elems` elements of 8 bytes
//!   (`dim` 1 at stage 1, 3 later; the last stage's `g(x)` is not sent).
//! - **Per sibling:** 32 bytes.
//!
//! The opened leaves and siblings vary with the queries: [`bytes_with`]
//! gives the exact size for given counts, [`expected`] the expectation over
//! uniform queries, `m·(1 − (1 − 1/m)^t)` distinct leaves and
//! [`expected_siblings`] (prover C's formulas, without a cap).

use crate::config::Stage;

const EF_BYTES: usize = 24;

/// The bytes that do not depend on the queries.
pub fn fixed(nvar: usize, dims: &[Stage]) -> usize {
    let n = dims.len();
    let mut out = 32 + EF_BYTES * (1 + 5 * nvar + 3 + 1 + 2 * nvar) + EF_BYTES * 64;
    for (i, st) in dims.iter().enumerate() {
        out += EF_BYTES * (1 + 2 * st.log_fold) + 8 + 4 + 4;
        out += if i + 1 < n {
            32 + EF_BYTES
        } else {
            EF_BYTES * (1 + st.used)
        };
    }
    out
}

/// The bytes of one opened leaf of stage `i`.
pub fn leaf_bytes(i: usize, st: &Stage, salt_elems: usize) -> usize {
    8 * ((if i == 0 { 1 } else { 3 } << st.log_fold) + salt_elems)
}

/// The exact size with `leaves[i]` opened leaves and `siblings[i]` siblings
/// at stage `i`.
pub fn bytes_with(
    nvar: usize,
    dims: &[Stage],
    salt_elems: usize,
    leaves: &[usize],
    siblings: &[usize],
) -> usize {
    fixed(nvar, dims)
        + dims
            .iter()
            .enumerate()
            .map(|(i, st)| leaves[i] * leaf_bytes(i, st, salt_elems) + 32 * siblings[i])
            .sum::<usize>()
}

/// The expected digests of a pruned multi-opening of `q` uniform queries in
/// a tree of height `h`: at level `l`, a node whose subtree holds no query
/// while its sibling's does.
pub fn expected_siblings(h: usize, q: usize) -> f64 {
    (0..h)
        .map(|l| {
            let f = ((l as f64) - h as f64).exp2();
            ((h - l) as f64).exp2() * ((1.0 - f).powi(q as i32) - (1.0 - 2.0 * f).powi(q as i32))
        })
        .sum()
}

/// The expected size, by part.
#[derive(Clone, Debug, PartialEq)]
pub struct Size {
    /// [`fixed`].
    pub fixed: usize,
    /// Expected distinct leaves per stage.
    pub leaves: Vec<f64>,
    /// Expected siblings per stage.
    pub siblings: Vec<f64>,
    /// The bytes.
    pub total: f64,
}

/// The expected size of a proof.
pub fn expected(nvar: usize, dims: &[Stage], salt_elems: usize) -> Size {
    let fixed = fixed(nvar, dims);
    let leaves: Vec<f64> = dims
        .iter()
        .map(|st| {
            let m = (st.log_domain as f64).exp2();
            m * (1.0 - (1.0 - 1.0 / m).powi(st.queries as i32))
        })
        .collect();
    let siblings: Vec<f64> = dims
        .iter()
        .map(|st| expected_siblings(st.log_domain, st.queries))
        .collect();
    let total = fixed as f64
        + dims
            .iter()
            .enumerate()
            .map(|(i, st)| leaves[i] * leaf_bytes(i, st, salt_elems) as f64 + 32.0 * siblings[i])
            .sum::<f64>();
    Size {
        fixed,
        leaves,
        siblings,
        total,
    }
}
