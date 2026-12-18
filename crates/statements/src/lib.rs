//! Statements of the post-quantum Logos circuits: the note derivations, a toy
//! ledger to build honest witnesses, the ZKTransfer, PoL and PoQ relations,
//! and their test vectors. Normative description: `spec/pq-statements.md`
//! §5–§9.

#![forbid(unsafe_code)]

pub mod ledger;
pub mod notes;
pub mod pol;
pub mod poq;
#[doc(hidden)]
pub mod random;
pub mod transfer;
pub mod vectors;
