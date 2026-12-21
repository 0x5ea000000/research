//! Primitives of the post-quantum Logos circuits: the six hash suites
//! (Poseidon2 / RPO over Goldilocks / KoalaBear, and the two that hash the
//! statements with RPO and the proofs with Poseidon2), the tagged sponge, the Jive
//! compression, the field encodings, the Merkle trees, the lottery and the
//! native reference of the proof-system hashing (spec §1.5).
//! Normative description: `spec/pq-statements.md` §1–§4.

#![forbid(unsafe_code)]

mod encode;
mod lottery;
mod merkle;
mod proof_hash;
mod rpo;
mod sponge;
mod suite;
#[cfg(feature = "trace")]
pub mod trace;

pub use encode::{
    EncodeError, Limbs, bytes_to_elems, digest_lt, limb_layout, ticket_int, vrf_order,
};
pub use lottery::{lottery_constants, t0_constant, t1_constant, threshold, wins};
pub use merkle::{Imt, ImtError, MerklePath, SparseTree, imt_leaf, path_root};
pub use proof_hash::{
    PROVER_A2_PROTOCOL, PROVER_B_FRI, PROVER_B_PROTOCOLS, PROVER_B_STIR, PROVER_B_WHIR,
    PROVER_C_PROTOCOL, ProofTranscript, proof_compress, proof_leaf_hash, proof_rate,
    proof_rng_ctr_block, proof_rng_ctr_stream, proof_rng_stream,
};
pub use rpo::{
    CirculantRpo, GL_RPO_MDS_FIRST_ROW, KB_RPO_MDS_FIRST_ROW, KbRpoPermutation,
    gl_rpo_round_constants, inverse_mod,
};
pub use sponge::dst_tag;
pub use suite::{Digest, Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite, permute_lanes};
