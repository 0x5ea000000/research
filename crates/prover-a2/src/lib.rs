//! Prover A2 of the PQ Logos circuits (spec §13): Plonky3's polynomial
//! commitment scheme as it stands at the pinned revision, unpatched —
//! `TwoAdicFriPcs` commits, opens and checks the input trees, which are
//! `MerkleTreeHidingMmcs` trees of the §1.5 proof hash, FRI's layers an
//! `ExtensionMmcs` over such trees — around A2's own prover and verifier:
//! prover B's zero knowledge (spec §12.6, after Haböck–Al Kindi, ePrint
//! 2024/1037), one salt per tree and a canonical encoding.
//!
//! - [`config`]: the configuration ([`A2Config`]: one statement, its
//!   circuit and an [`A2Params`] the calculator accepts, refused exactly
//!   as `pq_security::prover_a2::dims_for` refuses it) and the key
//!   ([`A2Key`]: the preprocessed tree with public salts, the circuit
//!   digest with its constraint fingerprint).
//! - [`transcript`]: A2's transcript up to the opening — the binding
//!   (§13.2), the constraint fingerprint, the LogUp challenges' layout, the
//!   zero-fingerprint check and the restart predicates (§13.5).
//! - [`quotient`]: the constraints, evaluated by Plonky3's
//!   `quotient_values` on the prover's quotient domain and by its verifier
//!   folder at a point; the quotient's masked chunks and the randomizer
//!   (§13.6).
//! - [`prove`]: the prover, an attempt in §13.6's order with its six
//!   generators (§13.5), restarted on `ζ = 0`, `ζ ∈ H′ ∪ K`, a zero LogUp
//!   fingerprint or a batching challenge in a proper subfield, each checked
//!   before anything is inverted.
//! - [`verify`]: the verifier — the decoded proof, the transcript's replay,
//!   the constraints at `ζ`, then Plonky3's `TwoAdicFriPcs::verify`.
//! - [`encode`], [`decode`]: the proof's parts ([`A2Proof`]), their
//!   canonical encoding (§13.4) and its decoder.
//!
//! The prover's test hooks (forced restarts, cheating provers, the
//! attempts' draws) are in `hooks`, inert without the feature `test-config`.
//!
//! The masks and the quotient split are prover B's (`pq_prover_b::zk`),
//! the proof hash, the transcript and the generators prover A's
//! (`pq_prover`).

#![forbid(unsafe_code)]

#[cfg(feature = "test-config")]
mod cheat;
pub mod config;
pub mod decode;
pub mod encode;
mod hooks;
pub mod prove;
pub mod quotient;
pub mod transcript;
pub mod verify;

/// The test entry points' inputs and records (feature `test-config`).
#[cfg(feature = "test-config")]
#[doc(hidden)]
pub mod testing {
    pub use crate::hooks::{BadZeta, Cheat, Draws, Faults, Traced};
}

use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_fri::TwoAdicFriPcs;
use p3_uni_stark::StarkConfig;
use pq_primitives::Suite;
use pq_prover::{ProofChallenger, ZkMmcs};

pub use config::{A2Config, A2Key, A2VerifierKey, GlA2Config, KbA2Config};
pub use encode::A2Proof;
pub use pq_security::prover_a2::{A2Dims, A2Params, MAX_ATTEMPTS, Refusal};
pub use prove::{ProveError, Proven, Restart};
pub use verify::VerifyError;

/// The input trees: the hiding Merkle trees of the §1.5 proof hash, `SALT`
/// salt elements per leaf (prover A's).
pub type A2Mmcs<S, const W: usize, const D: usize, const SALT: usize> = ZkMmcs<S, W, D, SALT>;

/// FRI's layer trees: the same trees over the extension.
pub type A2FriMmcs<S, EF, const W: usize, const D: usize, const SALT: usize> =
    ExtensionMmcs<<S as Suite>::F, EF, A2Mmcs<S, W, D, SALT>>;

/// Plonky3's FRI polynomial commitment scheme over A2's trees.
pub type A2Pcs<S, EF, const W: usize, const D: usize, const SALT: usize> = TwoAdicFriPcs<
    <S as Suite>::F,
    Radix2DitParallel<<S as Suite>::F>,
    A2Mmcs<S, W, D, SALT>,
    A2FriMmcs<S, EF, W, D, SALT>,
>;

/// The Plonky3 configuration type that names A2's field, extension, PCS
/// and transcript to Plonky3's constraint folders (A2 runs neither
/// Plonky3's STARK prover nor its verifier).
pub type A2Stark<S, EF, const W: usize, const D: usize, const SALT: usize> =
    StarkConfig<A2Pcs<S, EF, W, D, SALT>, EF, ProofChallenger<S, W, D>>;
