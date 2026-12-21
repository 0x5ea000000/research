//! Plonky3 AIRs for the hash suites of the PQ Logos circuits: the four
//! permutations (Poseidon2 and RPO over Goldilocks and KoalaBear) and their
//! sponge and Jive modes, each matching the native `pq-primitives` suite.
//! Normative description: `spec/pq-statements.md` §1, §2.6 (O4).

#![forbid(unsafe_code)]

pub mod config;
pub mod costs;
mod hash;
mod permutation;
mod rounds;

pub use hash::{HashAir, HashCall, HashCallShape, ModeSelector, PermutationWitness};
pub use permutation::{Layout as PermutationLayout, PermutationAir};
pub use rounds::{AirSuite, RoundKind, apply_round, matrix_of, permute_by_rounds};
