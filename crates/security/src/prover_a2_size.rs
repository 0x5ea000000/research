//! The expected size of a prover-A2 proof, part by part as spec §13.4 lays
//! it out: base elements at a fixed width (8 bytes on Goldilocks, 4 on
//! KoalaBear), an extension element its `k` coordinates, a digest its `D`
//! elements, a cap `2^{c'}` digests, and the only variable lengths, each
//! multi-opening's sibling count, as minimal LEB128. The parts are named as
//! the benchmark CSV's `b_*` breakdown columns.
//!
//! - **Exact for the configuration:** the caps (main, LogUp with bus
//!   interactions, quotient; each FRI layer), the proof of work (lookup,
//!   out-of-domain, batch, one per FRI round, query: every site in every
//!   proof), the opened values (one `EF` value per committed base column and
//!   point, `N` in all), the final polynomial's `2^{log_final_len}`
//!   coefficients. Plonky3's multi-openings are per query: every query sends
//!   its row and its salt of each input tree, a repeated index repeats them,
//!   and its `2^{r_i} − 1` sibling values and salt of each FRI layer.
//! - **Expected:** the sibling digests of a pruned multi-opening of `q`
//!   uniform indices, [`pq_prover_b::merkle::expected_siblings`], the one
//!   formula of every prover's size model. FRI's query `j` opens leaf `j ≫
//!   (r_0 + … + r_i)` of layer `i`, uniform too.
//!
//! The randomizer's `k` columns sit in the quotient tree; their opened
//! values at `ζ` are [`SizeBreakdown::ood_random`] and their opened rows
//! [`SizeBreakdown::q_random`], the chunks' are `*_quotient`.

use pq_prover_b::merkle::expected_siblings;

use crate::prover_a2::{A2Dims, A2Params};
use crate::size::varint;

/// The expected bytes of an A2 proof, by part (the CSV's `b_*` columns).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SizeBreakdown {
    /// The input trees' caps: main, LogUp, quotient (the preprocessed cap
    /// is the verifier's).
    pub commitments: f64,
    /// The main tree's opened values at `ζ` and `ζ·g`.
    pub ood_main: f64,
    /// The preprocessed tree's at `ζ` (and `ζ·g` if read).
    pub ood_prep: f64,
    /// The LogUp tree's at `ζ` and `ζ·g`.
    pub ood_perm: f64,
    /// The quotient chunks' at `ζ`.
    pub ood_quotient: f64,
    /// The randomizer's at `ζ`.
    pub ood_random: f64,
    /// The main tree's opened rows, every query.
    pub q_main: f64,
    /// The preprocessed tree's.
    pub q_prep: f64,
    /// The LogUp tree's.
    pub q_perm: f64,
    /// The quotient chunks' columns of the quotient tree's.
    pub q_quotient: f64,
    /// The randomizer's columns of the quotient tree's.
    pub q_random: f64,
    /// The input trees' salts, every query and tree (the preprocessed
    /// tree's public salts included).
    pub input_salts: f64,
    /// The input trees' sibling digests.
    pub input_merkle: f64,
    /// Their expected number.
    pub input_digests: f64,
    /// FRI's layer caps.
    pub fri_commits: f64,
    /// FRI's sibling values, every query and layer.
    pub fri_siblings: f64,
    /// FRI's layer salts, every query and layer.
    pub fri_salts: f64,
    /// FRI's layer sibling digests.
    pub fri_merkle: f64,
    /// Their expected number.
    pub fri_digests: f64,
    /// The final polynomial.
    pub final_poly: f64,
    /// The proof-of-work witnesses.
    pub pow: f64,
    /// The multi-openings' LEB128 sibling counts.
    pub other: f64,
}

impl SizeBreakdown {
    /// The whole proof, in expected bytes (the digest counts are counts,
    /// not bytes).
    pub fn total(&self) -> f64 {
        self.commitments
            + self.ood_main
            + self.ood_prep
            + self.ood_perm
            + self.ood_quotient
            + self.ood_random
            + self.q_main
            + self.q_prep
            + self.q_perm
            + self.q_quotient
            + self.q_random
            + self.input_salts
            + self.input_merkle
            + self.fri_commits
            + self.fri_siblings
            + self.fri_salts
            + self.fri_merkle
            + self.final_poly
            + self.pow
            + self.other
    }
}

/// The expected size of a proof under `params` with the sizes `dims`
/// ([`crate::prover_a2::dims_for`] of the same `params`).
pub fn model_bytes(dims: &A2Dims, params: &A2Params) -> SizeBreakdown {
    let k = dims.ext.degree;
    let e = dims.ext.field.element_bytes() as f64;
    let ee = dims.ext.element_bytes() as f64;
    let digest = dims.digest_elems as f64 * e;
    let q = params.num_queries;
    let qf = q as f64;
    let salt = params.salt_elems as f64 * e;
    let chunk_cols = dims.chunks * k;
    let cap = |c: usize| (c as f64).exp2() * digest;
    let private_trees = 2 + usize::from(dims.logup_width > 0);
    let rounds = dims.fold_schedule.len();

    let mut s = SizeBreakdown {
        commitments: private_trees as f64 * cap(dims.cap_height),
        ood_main: (2 * dims.main_width) as f64 * ee,
        ood_prep: (dims.prep_points * dims.prep_width) as f64 * ee,
        ood_perm: (2 * dims.logup_width) as f64 * ee,
        ood_quotient: chunk_cols as f64 * ee,
        ood_random: k as f64 * ee,
        q_main: qf * dims.main_width as f64 * e,
        q_prep: qf * dims.prep_width as f64 * e,
        q_perm: qf * dims.logup_width as f64 * e,
        q_quotient: qf * chunk_cols as f64 * e,
        q_random: qf * k as f64 * e,
        final_poly: (params.log_final_len as f64).exp2() * ee,
        // Lookup, out-of-domain, batch, one per round, query.
        pow: (4 + rounds) as f64 * e,
        ..SizeBreakdown::default()
    };

    // The input trees, |K| leaves each: per query a row and a salt, then
    // the pruned siblings.
    for _ in dims.input_trees() {
        let siblings = expected_siblings(dims.log_lde, dims.cap_height, q);
        s.input_salts += qf * salt;
        s.input_merkle += siblings * digest;
        s.input_digests += siblings;
        s.other += varint(siblings.round() as usize);
    }

    // FRI's layers: per query 2^{r_i} − 1 sibling values and a salt.
    for (&r, log_leaves) in dims.fold_schedule.iter().zip(dims.layer_log_leaves()) {
        let c = params.cap_height.min(log_leaves);
        let siblings = expected_siblings(log_leaves, c, q);
        s.fri_commits += cap(c);
        s.fri_siblings += qf * ((1usize << r) - 1) as f64 * ee;
        s.fri_salts += qf * salt;
        s.fri_merkle += siblings * digest;
        s.fri_digests += siblings;
        s.other += varint(siblings.round() as usize);
    }
    s
}
