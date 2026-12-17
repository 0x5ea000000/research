//! The Merkle-tree hashing of spec §1.5 as Plonky3 types: the leaf sponge
//! ([`ProofLeafHasher`]) and the node compression ([`ProofCompression`]).
//!
//! Both are generic over the element type `T` (the field or its packing,
//! one leaf or node per packed lane) and over the permutation `P`, which is
//! the suite's proof permutation ([`SuitePermutation`]) unless a test
//! instruments it.
//! `W` and `D` are the suite's width and digest length (checked at compile
//! time against `S::WIDTH` and `S::DIGEST_LEN`).

use core::marker::PhantomData;

use p3_field::{Algebra, PrimeCharacteristicRing, PrimeField64};
use p3_symmetric::{CryptographicHasher, CryptographicPermutation, PseudoCompressionFunction};
use pq_air::config::SuitePermutation;
use pq_primitives::{Dst, Suite, dst_tag};

/// Compile-time check that `W`, `D` are suite `S`'s width and digest, and
/// that the reserved lanes fit (`W − 2D ≥ 2`, so lane `2D` and lane
/// `W − 1` are distinct).
pub(crate) const fn check_shape<S: Suite, const W: usize, const D: usize>() {
    assert!(W == S::WIDTH, "W must be the suite's width");
    assert!(D == S::DIGEST_LEN, "D must be the suite's digest length");
    assert!(W >= 2 * D + 2, "the reserved lanes need W − 2D ≥ 2");
}

/// The Merkle-leaf hash of spec §1.5: capacity `[len, tag(PROOF_LEAF_V1)]`,
/// the input written over lanes `D..W − 1` in zero-filled blocks of `R − 1`
/// elements, lane `W − 1` set to `1` before every permutation (one
/// permutation for the empty input); the digest is `state[D..2D]`.
/// Output equal to `pq_primitives::proof_leaf_hash`.
pub struct ProofLeafHasher<S: Suite, const W: usize, const D: usize, P = SuitePermutation<S>> {
    perm: P,
    /// `tag(PROOF_LEAF_V1)`: `D − 1` elements.
    tag: Vec<S::F>,
    _suite: PhantomData<fn() -> S>,
}

impl<S: Suite, const W: usize, const D: usize, P: Clone> Clone for ProofLeafHasher<S, W, D, P> {
    fn clone(&self) -> Self {
        Self {
            perm: self.perm.clone(),
            tag: self.tag.clone(),
            _suite: PhantomData,
        }
    }
}

impl<S: Suite, const W: usize, const D: usize, P> ProofLeafHasher<S, W, D, P> {
    /// Permutation width.
    pub const WIDTH: usize = W;
    /// Digest length.
    pub const DIGEST: usize = D;
    /// Capacity: lanes `0..D`.
    pub const CAPACITY: usize = D;
    /// Data elements per block: `R − 1 = W − D − 1`.
    pub const RATE: usize = W - D - 1;
    /// The lane set to `1` before every permutation: `W − 1`.
    pub const RESERVED_LANE: usize = W - 1;

    /// The leaf hash with permutation `perm`.
    pub fn with_permutation(perm: P) -> Self {
        const { check_shape::<S, W, D>() };
        Self {
            perm,
            tag: dst_tag::<S>(Dst::ProofLeafV1),
            _suite: PhantomData,
        }
    }
}

impl<S: Suite, const W: usize, const D: usize> ProofLeafHasher<S, W, D> {
    /// The leaf hash with the suite's proof permutation.
    pub fn new() -> Self {
        Self::with_permutation(SuitePermutation::new())
    }
}

impl<S: Suite, const W: usize, const D: usize> Default for ProofLeafHasher<S, W, D> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S, T, P, const W: usize, const D: usize> CryptographicHasher<T, [T; D]>
    for ProofLeafHasher<S, W, D, P>
where
    S: Suite,
    T: Algebra<S::F> + Copy,
    P: CryptographicPermutation<[T; W]>,
{
    fn hash_iter<I>(&self, input: I) -> [T; D]
    where
        I: IntoIterator<Item = T>,
    {
        let input: Vec<T> = input.into_iter().collect();
        let len = input.len() as u64;
        assert!(len < S::F::ORDER_U64, "leaf hash: input length below p");
        let mut state = [T::ZERO; W];
        state[0] = T::from(S::F::from_u64(len));
        for (lane, &t) in state[1..D].iter_mut().zip(&self.tag) {
            *lane = T::from(t);
        }
        if input.is_empty() {
            state[W - 1] = T::ONE;
            self.perm.permute_mut(&mut state);
        }
        for block in input.chunks(Self::RATE) {
            state[D..W - 1].fill(T::ZERO);
            state[D..D + block.len()].copy_from_slice(block);
            state[W - 1] = T::ONE;
            self.perm.permute_mut(&mut state);
        }
        core::array::from_fn(|i| state[D + i])
    }
}

/// The Merkle-node compression of spec §1.5: Jive_2 (§1.4) on
/// `x = l ‖ r ‖ 1 ‖ 0^{W−2D−1}`, output `i < D` is
/// `(x + P(x))[i] + (x + P(x))[D + i]`. Output equal to
/// `pq_primitives::proof_compress`.
pub struct ProofCompression<S, const W: usize, const D: usize, P = SuitePermutation<S>> {
    perm: P,
    _suite: PhantomData<fn() -> S>,
}

impl<S, const W: usize, const D: usize, P: Clone> Clone for ProofCompression<S, W, D, P> {
    fn clone(&self) -> Self {
        Self {
            perm: self.perm.clone(),
            _suite: PhantomData,
        }
    }
}

impl<S: Suite, const W: usize, const D: usize, P> ProofCompression<S, W, D, P> {
    /// Permutation width.
    pub const WIDTH: usize = W;
    /// Digest length.
    pub const DIGEST: usize = D;
    /// The lane holding the reserved constant `1`: `2D`.
    pub const RESERVED_LANE: usize = 2 * D;
    /// The zero lanes `2D + 1..W`: `W − 2D − 1` of them.
    pub const ZERO_LANES: usize = W - 2 * D - 1;

    /// The compression with permutation `perm`.
    pub fn with_permutation(perm: P) -> Self {
        const { check_shape::<S, W, D>() };
        Self {
            perm,
            _suite: PhantomData,
        }
    }
}

impl<S: Suite, const W: usize, const D: usize> ProofCompression<S, W, D> {
    /// The compression with the suite's proof permutation.
    pub fn new() -> Self {
        Self::with_permutation(SuitePermutation::new())
    }
}

impl<S: Suite, const W: usize, const D: usize> Default for ProofCompression<S, W, D> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S, T, P, const W: usize, const D: usize> PseudoCompressionFunction<[T; D], 2>
    for ProofCompression<S, W, D, P>
where
    S: Suite,
    T: PrimeCharacteristicRing + Copy,
    P: CryptographicPermutation<[T; W]>,
{
    fn compress(&self, [l, r]: [[T; D]; 2]) -> [T; D] {
        let mut x = [T::ZERO; W];
        x[..D].copy_from_slice(&l);
        x[D..2 * D].copy_from_slice(&r);
        x[2 * D] = T::ONE;
        let mut y = x;
        self.perm.permute_mut(&mut y);
        core::array::from_fn(|i| x[i] + y[i] + x[D + i] + y[D + i])
    }
}
