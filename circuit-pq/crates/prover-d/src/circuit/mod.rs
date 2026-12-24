//! The statements as rank-1 constraint systems over GF(2), with BLAKE3 as
//! every ledger hash. The provers A, B and C read their circuits from
//! `pq-circuit`; a bit circuit shares nothing with those but the statement.
//!
//! - [`r1cs`]: the constraint builder and its bit-vector gadgets.
//! - [`blake3`]: the compression function and `derive_key`.
//! - [`gadgets`]: the hashes, paths and lottery the statements share.
//! - [`blocks`]: the matrices as copies of two repeated blocks.
//! - [`instance`]: the constraint system as the protocol reads it.
//! - [`native`]: the statements outside a circuit (the reference), with their
//!   violations and random instances.
//! - [`pol`], [`transfer`], [`poq`]: the statements of spec §7, §6 and §8.
//! - [`tracer`]: one BLAKE3 compression, the smallest complete statement.

pub mod blake3;
pub mod blocks;
pub mod gadgets;
pub mod instance;
pub mod native;
pub mod pol;
pub mod poq;
pub mod r1cs;
pub mod tracer;
pub mod transfer;
