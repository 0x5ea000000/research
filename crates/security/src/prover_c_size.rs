//! The expected size of a prover-C proof, part by part as spec §14.4 and
//! §14.6 (*Protocol order*) lay it out: base elements at a fixed width (8
//! bytes on Goldilocks, 4 on KoalaBear), an `EF` element its `k`
//! coordinates, a digest its `D` elements, and the only variable lengths, a
//! multi-opening's leaf and sibling counts, as minimal LEB128.
//!
//! - **Exact for the shape:** the `n` caps (`2^{c'_i}` digests each,
//!   `c'_i = min(c, log2 m_i)`), the `3n + 1 + k_1 + … + k_n` proof-of-work
//!   witnesses (one base element each, present even at 0 bits, one of them
//!   before every fold challenge), the reduction's `µ̃`, the
//!   `d_r1cs − 1 = 5` coefficients of each of the `nvar = log_witness + 1`
//!   round polynomials and `v_A`, `v_B`, `v_C`; per stage `µ̃_i` and the two
//!   coefficients of each of its `k_i` rounds, then either (`i < n`) the
//!   out-of-domain answer `y_i` or (`i = n`) `µ_⋆` and the disclosure
//!   `(f*, v*, s*, r*)` of `ℓ_n + a_n + p_n + t_n` elements of `EF`.
//! - **Expected:** a multi-opening of `t_i` uniform indices of a tree of
//!   `m_i` leaves opens `m_i·(1 − (1 − 1/m_i)^{t_i})` distinct leaves (each
//!   its column and its salt) and
//!   [`pq_prover_b::merkle::expected_siblings`] siblings, the one formula of
//!   every size model of this crate.
//!
//! A leaf of stage 1 holds `2^{k_1}` base elements, a later one the `k`
//! coordinates of each of its `2^{k_i}` rows. The base-case mask row `g`
//! shares the last tree's leaves but costs no proof byte: the verifier
//! recomputes `g(x)` from the base-case equation and hashes it in (§14.3).
//! Nothing else is committed: C has no preprocessed tree, no quotient, no
//! final polynomial and no opening of a column at an out-of-domain point.

use pq_prover_b::merkle::expected_siblings;

use crate::prover_c::CDims;
use crate::size::{distinct, varint};

/// The expected bytes of a prover-C proof, by part.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct CProofSize {
    /// The stages' Merkle caps.
    pub caps: f64,
    /// The `3n + 1 + k_1 + … + k_n` proof-of-work witnesses
    /// ([`CDims::pow_witnesses`]).
    pub pow: f64,
    /// The reduction's messages: `µ̃`, the round polynomials, `v_A`, `v_B`,
    /// `v_C`.
    pub reduction: f64,
    /// The stages' messages: `µ̃_i`, their round polynomials, the
    /// out-of-domain answers and `µ_⋆`.
    pub stage_messages: f64,
    /// The base case's disclosure.
    pub disclosure: f64,
    /// The opened leaves' columns.
    pub values: f64,
    /// Their salts.
    pub salts: f64,
    /// The sibling digests.
    pub merkle: f64,
    /// The multi-openings' LEB128 counts.
    pub lengths: f64,
    /// The expected number of opened leaves of every multi-opening.
    pub opened_leaves: f64,
    /// The expected number of sibling digests of every multi-opening.
    pub merkle_digests: f64,
}

impl CProofSize {
    /// The whole proof, in expected bytes.
    pub fn total(&self) -> f64 {
        self.caps
            + self.pow
            + self.reduction
            + self.stage_messages
            + self.disclosure
            + self.values
            + self.salts
            + self.merkle
            + self.lengths
    }
}

/// The expected size of a proof of the configuration `dims` describes
/// (module documentation).
pub fn size(dims: &CDims) -> CProofSize {
    let ext = dims.ext;
    let e = ext.field.element_bytes() as f64;
    let ee = ext.element_bytes() as f64;
    let digest = dims.digest as f64 * e;
    let n = dims.stages();
    let mut s = CProofSize {
        pow: dims.pow_witnesses() as f64 * e,
        // µ̃, the five coefficients of every ĥ_j, and v_A, v_B, v_C.
        reduction: (1 + (crate::prover_c::D_R1CS - 1) * dims.nvar + 3) as f64 * ee,
        ..CProofSize::default()
    };
    for (i, stage) in dims.stages.iter().enumerate() {
        s.caps += (stage.cap_height as f64).exp2() * digest;
        // µ̃_i and the two coefficients of each of the k_i rounds.
        s.stage_messages += (1 + (crate::prover_c::D_S - 1) * stage.log_fold) as f64 * ee;
        if i + 1 < n {
            // The out-of-domain answer y_i.
            s.stage_messages += ee;
        } else {
            // µ_⋆, then the disclosure (f*, v*, s*, r*).
            s.stage_messages += ee;
            s.disclosure += (stage.main + stage.aux + stage.mask + stage.seed) as f64 * ee;
        }
        let leaves = distinct(stage.log_domain, stage.queries);
        let siblings = expected_siblings(stage.log_domain, stage.cap_height, stage.queries);
        s.values += leaves * stage.leaf_elems as f64 * e;
        s.salts += leaves * dims.salt_elems as f64 * e;
        s.merkle += siblings * digest;
        s.lengths += varint(leaves.round() as usize) + varint(siblings.round() as usize);
        s.opened_leaves += leaves;
        s.merkle_digests += siblings;
    }
    s
}

/// The expected bytes of a proof of the configuration `dims` describes
/// ([`size`]).
pub fn expected_bytes(dims: &CDims) -> f64 {
    size(dims).total()
}
