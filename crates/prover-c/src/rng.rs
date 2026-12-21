//! An attempt's generators (spec §14.5) and draws (§14.6, *Randomness*).
//!
//! C forks `2n + 2` bulk generators from the attempt's root, one per purpose
//! and stage, where prover B forks five; the generators themselves and the
//! salts' draw are B's.

use p3_field::BasedVectorSpace;
use pq_primitives::Suite;
use pq_prover::{BulkRng, ProofRng};
use pq_prover_b::zk::rng::elements;

/// The `2n + 2` generators of an attempt, in fork order.
pub struct Forks<S: Suite> {
    /// The reduction's masks.
    pub reduction: ProofRng<S>,
    /// Each stage's mask tuple, then its seeds.
    pub stages: Vec<ProofRng<S>>,
    /// The code-switch pads of the stages `1, …, n − 1`.
    pub pads: Vec<ProofRng<S>>,
    /// The base-case mask row.
    pub base_case: ProofRng<S>,
    /// The Merkle salts, tree by tree in commitment order.
    pub salts: ProofRng<S>,
}

impl<S: Suite> Forks<S> {
    /// The generators `bulk` of a proof of `stages` stages, each seeded with
    /// the next 32 bytes of the attempt's `root`.
    ///
    /// # Panics
    ///
    /// If `stages` is 0.
    pub fn new(root: &mut ProofRng<S>, bulk: BulkRng, stages: usize) -> Self {
        assert!(stages > 0, "at least one stage");
        let mut fork = || ProofRng::bulk_from_rng(root, bulk);
        Self {
            reduction: fork(),
            stages: (0..stages).map(|_| fork()).collect(),
            pads: (0..stages - 1).map(|_| fork()).collect(),
            base_case: fork(),
            salts: fork(),
        }
    }
}

/// `n` uniform elements of `T`, each the next `T::DIMENSION` elements of
/// `rng` as its coordinates in basis order.
pub fn draw<S: Suite, T: BasedVectorSpace<S::F>>(rng: &mut ProofRng<S>, n: usize) -> Vec<T> {
    elements(rng, n * T::DIMENSION)
        .chunks_exact(T::DIMENSION)
        .map(|c| T::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}
