//! The generators of an attempt (spec §12.5): five bulk generators forked,
//! in order, from the attempt's root, each serving one purpose in the draw
//! order of §12.6.

use p3_field::PrimeCharacteristicRing;
use pq_primitives::Suite;
use pq_prover::{BulkRng, ProofRng};

use crate::Mat;

/// The five generators of an attempt, in fork order (spec §12.5).
pub struct Forks<S: Suite> {
    /// 1. The trace masks: the main trace's, then the LogUp trace's.
    pub trace: ProofRng<S>,
    /// 2. The quotient masks.
    pub quotient: ProofRng<S>,
    /// 3. The randomizer polynomial.
    pub randomizer: ProofRng<S>,
    /// 4. The salts of the private input trees.
    pub input_salts: ProofRng<S>,
    /// 5. The salts of the IOPP's trees.
    pub iopp_salts: ProofRng<S>,
    /// Fork 5's seed (feature `test-config`): the IOPP's generator is
    /// `ProofRng::bulk_from_seed(iopp_seed, bulk)`.
    #[cfg(feature = "test-config")]
    pub iopp_seed: [u8; 32],
}

impl<S: Suite> Forks<S> {
    /// The five generators `bulk` forked from the attempt's `root`, each
    /// seeded with the next 32 bytes of the root's `fill_bytes`.
    pub fn new(root: &mut ProofRng<S>, bulk: BulkRng) -> Self {
        nested_phase!(Randomness);
        let mut fork = || ProofRng::bulk_from_rng(root, bulk);
        let (trace, quotient, randomizer, input_salts) = (fork(), fork(), fork(), fork());
        #[cfg(not(feature = "test-config"))]
        let iopp_salts = fork();
        // `bulk_from_rng`'s two steps, the seed kept.
        #[cfg(feature = "test-config")]
        let (iopp_salts, iopp_seed) = {
            let mut seed = [0u8; 32];
            rand::Rng::fill_bytes(root, &mut seed);
            (ProofRng::bulk_from_seed(seed, bulk), seed)
        };
        Self {
            trace,
            quotient,
            randomizer,
            input_salts,
            iopp_salts,
            #[cfg(feature = "test-config")]
            iopp_seed,
        }
    }
}

/// `n` successive elements of `rng`.
pub fn elements<S: Suite>(rng: &mut ProofRng<S>, n: usize) -> Vec<S::F> {
    nested_phase!(Randomness);
    let mut out = vec![S::F::ZERO; n];
    rng.fill_elements(&mut out);
    out
}

/// A matrix of `rows` × `width` successive elements of `rng`, row by row.
pub fn matrix<S: Suite>(rng: &mut ProofRng<S>, rows: usize, width: usize) -> Mat<S::F> {
    Mat::new(elements(rng, rows * width), width.max(1))
}

/// The salts of a tree of `leaves` leaves: `salt_elems` successive elements
/// per leaf, leaf by leaf in index order (spec §12.5).
pub fn salts<S: Suite>(rng: &mut ProofRng<S>, leaves: usize, salt_elems: usize) -> Mat<S::F> {
    matrix(rng, leaves, salt_elems)
}
