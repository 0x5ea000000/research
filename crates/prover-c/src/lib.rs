//! Prover C of the PQ Logos circuits (spec §14): R1CS with the zero-knowledge
//! reduction and the zero-knowledge WHIR of ePrint 2026/391. So far the
//! masked WHIR alone, a proof of a linear claim on a committed first oracle.
//!
//! - [`config`]: the configuration, every stage's lengths and the refusals.
//! - [`code`]: the row encoding and the fold of rows.
//! - [`mask`]: a stage's mask tuple and mask polynomial.
//! - [`stage`]: one stage: the committed oracle, the masked sumcheck, the
//!   code switch.
//! - [`base_case`]: the disclosure of the last folded row under a mask row.
//! - [`iopp`]: the protocol ([`iopp::prove`], [`iopp::verify`]) and the
//!   proof's encoding.
//! - [`rng`]: an attempt's generators.
//!
//! The first oracle holds base-field elements and everything after it
//! elements of the challenge field. Merkle trees, transcript, FFTs,
//! extensions, element encoding and salts are prover B's.

#![forbid(unsafe_code)]

pub mod base_case;
pub mod code;
pub mod config;
pub mod iopp;
pub mod mask;
pub mod rng;
pub mod stage;
