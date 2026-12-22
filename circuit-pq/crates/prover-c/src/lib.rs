//! Prover C of the PQ Logos circuits (spec §14): R1CS with the zero-knowledge
//! reduction and the zero-knowledge WHIR of ePrint 2026/391.
//!
//! - [`config`]: the configuration of one statement ([`CConfig`]: its
//!   constraint system and a [`CParams`]), every stage's lengths and the
//!   refusals.
//! - [`prove`]: the prover, its attempts and their restarts.
//! - [`verify`]: the verifier.
//! - [`proof`]: a proof's messages ([`CProof`]) and their encoding.
//! - [`transcript`]: the binding.
//! - `outer`: the reduction from the constraint system to a linear claim on
//!   the first oracle.
//! - [`code`]: the row encoding and the fold of rows.
//! - [`mask`]: a stage's mask tuple and mask polynomial.
//! - [`stage`]: one stage: the committed oracle, the masked sumcheck, the
//!   code switch.
//! - [`base_case`]: the disclosure of the last folded row under a mask row.
//! - [`iopp`]: the protocol ([`iopp::prove`], [`iopp::verify`]) and the
//!   proof's encoding.
//! - [`rng`]: an attempt's generators.
//! - `simulator`: a simulator of its transcripts, from the public values
//!   alone (feature `test-config`).
//!
//! The first oracle holds base-field elements and everything after it
//! elements of the challenge field. Merkle trees, transcript, FFTs,
//! extensions, element encoding and salts are prover B's; the constraint
//! system is `pq-circuit`'s (`Circuit::r1cs`).
//!
//! The test hooks (forced restarts and draws, the attempts' draws, a prover
//! that cheats: `cheat`, the challenges given in advance, one class of the
//! prover's randomness set to zero) are in `hooks`, inert without the feature
//! `test-config`.

#![forbid(unsafe_code)]

pub mod base_case;
#[cfg(feature = "test-config")]
mod cheat;
pub mod code;
pub mod config;
mod hooks;
pub mod iopp;
pub mod mask;
mod outer;
pub mod proof;
pub mod prove;
pub mod rng;
#[cfg(feature = "test-config")]
mod simulator;
pub mod stage;
pub mod transcript;
pub mod verify;

/// The test entry points' inputs and records (feature `test-config`).
#[cfg(feature = "test-config")]
#[doc(hidden)]
pub mod testing {
    pub use crate::cheat::{Cheat, Part};
    pub use crate::hooks::{Draws, Faults, MASK_CLASSES, MaskClass};
}

pub use config::{CConfig, CParams, Dims, Refusal};
pub use proof::CProof;
pub use prove::{ProveError, Proven, Restart};
pub use verify::VerifyError;
