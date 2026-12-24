//! Prover D of the PQ Logos circuits (`spec/prover-d.md`): the statements as
//! rank-1 constraint systems over GF(2) with BLAKE3 as every hash, proved over
//! a binary field with prover C's zero-knowledge reduction and masked WHIR
//! (ePrint 2026/391).
//!
//! The modules follow prover C's, name by name:
//! - [`config`]: the configuration of one statement ([`DConfig`]: its
//!   constraint system and a [`DParams`]), every stage's lengths, the refusals
//!   and the named parameter sets.
//! - [`prove`]: the prover, its attempts and their restarts.
//! - [`verify`]: the verifier.
//! - [`proof`]: a proof's messages ([`DProof`]) and their encoding.
//! - [`transcript`]: the binding and the Fiat–Shamir transcript.
//! - `outer`: the reduction from the constraint system to a linear claim.
//! - [`code`]: the row encoding (additive NTT).
//! - [`mask`]: a mask tuple and its mask polynomial.
//! - [`stage`]: one stage: the committed oracle, the masked sumcheck, the
//!   code switch.
//! - [`base_case`]: the disclosure of the last folded row under a mask row.
//! - [`iopp`]: the protocol ([`iopp::prove`], [`iopp::verify`]) and the
//!   proof's encoding.
//! - [`rng`]: an attempt's generators.
//! - `bits`: the tables that the sumchecks bind.
//!
//! What prover C does not have, or takes from another crate:
//! - [`circuit`]: the bit circuits of the statements (C's are `pq-circuit`'s).
//! - [`ring_switch`]: from a claim on the witness's bits to one on the
//!   elements that pack 64 of them.
//! - [`field`]: Plonky3's binary fields and the loops over them.
//! - [`merkle`], [`encode`]: the BLAKE3 trees and the byte encoding (C's are
//!   Plonky3's and prover B's).
//! - [`security`], [`size`]: the calculator and the proof size (C's are in
//!   `pq-security`). They are here because [`DConfig::new`] refuses a
//!   configuration that the calculator puts below 128 bits.
//!
//! Features: `test-config` (`DConfig::new_unchecked`, `prove_unchecked`).

#![deny(unsafe_code)]

pub mod base_case;
mod bits;
pub mod circuit;
pub mod code;
pub mod config;
pub mod encode;
pub mod field;
pub mod iopp;
pub mod mask;
pub mod merkle;
mod outer;
pub mod proof;
pub mod prove;
pub mod ring_switch;
pub mod rng;
pub mod security;
pub mod size;
pub mod stage;
pub mod transcript;
pub mod verify;

pub use config::{DConfig, DParams, Dims, Refusal};
pub use proof::DProof;
pub use prove::{ProveError, Proven, Restart};
pub use verify::VerifyError;
