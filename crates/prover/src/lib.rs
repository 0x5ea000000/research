//! Prover A of the PQ Logos circuits: Plonky3's batch STARK configured with
//! the spec's proof hash and transcript.
//!
//! - [`ProofLeafHasher`], [`ProofCompression`]: the Merkle-tree hashing of
//!   spec §1.5 (leaf sponge with capacity `[len, tag(PROOF_LEAF_V1)]` and
//!   lane `W − 1 = 1`; Jive_2 nodes on `l ‖ r ‖ 1 ‖ 0^{W−2D−1}`).
//! - [`ProofChallenger`]: the Fiat–Shamir duplex of spec §1.5 (capacity
//!   `[0, tag(PROOF_TRANSCRIPT_V1)]`, lane `W − 1 = 1`, overwrite
//!   absorption, proof of work through its proof permutation, `g = 0`
//!   accepting only the witness `0`), built with the transcript binding of
//!   spec §2.6 O6 pre-absorbed.
//! - [`ProofHashTypes`]: these types pinned per suite (the design's sizes,
//!   not Plonky3's 124-bit KoalaBear examples: GL width 12, digest and
//!   capacity 4; KB width 24, digest and capacity 9).
//!
//! - [`ProofRng`]: the random generators of spec §1.5 (*RNG hedge*, *Bulk
//!   randomness*): the `PROOF_RNG_V1` sponge read as a stream, and the bulk
//!   generators ([`BulkRng`]: counter-mode Poseidon2 or ChaCha12) an
//!   attempt's forks switch to once keyed from it.
//! - [`ZkConfig`]: the zero-knowledge configuration (hiding FRI PCS over
//!   hiding Merkle trees of the proof hash, `SALT_ELEMS` 3 / 5), with public
//!   salts for the verifier key's preprocessed commitment (so that a
//!   verifier rebuilds the key), hedged randomness per proof and the
//!   replay-and-retry loop of [`retry`] (`α` in a proper subfield, `ζ = 0` or
//!   in the trace domain or the LDE coset).
//! - [`Binding`]: the transcript binding of spec §2.6 O6 (statement ID,
//!   suite, configuration, [`circuit_digest`], byte inputs at their fixed
//!   length), built by [`ZkConfig::binding`] from the configuration's
//!   [`StatementId`].
//! - [`statements`]: ZKTransfer, PoL and PoQ in zero knowledge, bound.
//!
//! Each hash type gives the outputs of its native reference in
//! `pq-primitives` (`proof_leaf_hash`, `proof_compress`, `ProofTranscript`,
//! `proof_rng_stream`).

#![forbid(unsafe_code)]

mod binding;
mod challenger;
mod proof_hash;
pub mod retry;
mod rng;
pub mod statements;
mod zk;

pub use binding::{
    Binding, ByteInputsError, ConfigParams, StatementId, binding_elems, circuit_digest,
};
pub use challenger::ProofChallenger;
pub use proof_hash::{ProofCompression, ProofLeafHasher};
pub use rng::{BulkRng, ProofRng, os_entropy};
pub use zk::{
    GlZkConfig, KbZkConfig, ZkConfig, ZkFriMmcs, ZkKey, ZkMmcs, ZkParams, ZkPcs, ZkProof,
    ZkProveError, ZkStarkConfig, max_pow_bits, salt_elems,
};

use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};

/// The proof-hash types of a suite, with the suite's proof permutation and
/// the design's sizes: width `W = S::WIDTH`, digest and capacity
/// `D = S::DIGEST_LEN`.
pub trait ProofHashTypes: Suite {
    /// [`ProofLeafHasher`] of the suite.
    type LeafHasher;
    /// [`ProofCompression`] of the suite.
    type Compression;
    /// [`ProofChallenger`] of the suite.
    type Challenger;
    /// The leaf hash.
    fn leaf_hasher() -> Self::LeafHasher;
    /// The node compression.
    fn compression() -> Self::Compression;
    /// The transcript with `binding` observed (spec §2.6 O6).
    fn challenger(binding: &[Self::F]) -> Self::Challenger;
}

macro_rules! proof_hash_types {
    ($($suite:ty, $w:literal, $d:literal;)*) => {$(
        impl ProofHashTypes for $suite {
            type LeafHasher = ProofLeafHasher<Self, $w, $d>;
            type Compression = ProofCompression<Self, $w, $d>;
            type Challenger = ProofChallenger<Self, $w, $d>;
            fn leaf_hasher() -> Self::LeafHasher {
                ProofLeafHasher::new()
            }
            fn compression() -> Self::Compression {
                ProofCompression::new()
            }
            fn challenger(binding: &[Self::F]) -> Self::Challenger {
                ProofChallenger::new(binding)
            }
        }
    )*};
}

proof_hash_types! {
    GlP2, 12, 4;
    GlRpo, 12, 4;
    KbP2, 24, 9;
    KbRpo, 24, 9;
    GlRpoP2, 12, 4;
    KbRpoP2, 24, 9;
}
