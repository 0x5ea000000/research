//! STARK configurations: Plonky3's uni-stark with FRI over the suite field and
//! smallest extension that can reach 128 bits (Goldilocks cubic, KoalaBear
//! quintic, never GL² / KB⁴), at the like-for-like baseline of the security
//! review §4.8: rate
//! `ρ = 1/8`, 38 queries, 16 bits of query grinding.
//!
//! - `test_config_gl`, `test_config_kb` (one per field, tests only; feature
//!   `test-config`, off by default): the Merkle trees and the Fiat–Shamir
//!   transcript hash with Keccak (Plonky3's test configuration). Keccak is
//!   not a permitted proof hash: these configurations exist for this crate's
//!   tests and the cost table's reference column only.
//! - [`ProofHashSuite::proof_config`] (one per suite, measurements): the
//!   Merkle trees and the transcript hash with the suite's proof permutation
//!   ([`SuitePermutation`]), with the design's digest and capacity sizes —
//!   Goldilocks width 12: digest 4, capacity 4 (rate 8); KoalaBear width 24:
//!   digest 9, capacity 9 (rate 15). Plonky3's stock overwrite sponge
//!   (`PaddingFreeSponge`: rate lanes first, digest `state[0..D]`), truncated
//!   compression (`TruncatedPermutation`: `P(l ‖ r ‖ 0)[0..D]`) and duplex
//!   challenger; the spec §1.5 separation (reserved tags, lane `W − 1 = 1`,
//!   lane `2D = 1`) is not applied: this is the non-ZK baseline, and prover
//!   A (`pq-prover`) applies it.
//! - [`permitted_extension`]: the challenge extensions a prover-A
//!   configuration may take (GL³, GL⁵, KB⁵, KB⁸), checked at compile time
//!   where a configuration is built. KB⁶ is prover B's alone (spec §12.2).
//!
//! **Preliminary, for tests and measurements only.** The proofs are not
//! zero-knowledge (`TwoAdicFriPcs`, no hiding), and no security level is
//! claimed here: prover A's parameters are sized by `pq-security`.

use std::any::Any;
use std::marker::PhantomData;

use p3_challenger::DuplexChallenger;
use p3_commit::{ExtensionMmcs, Mmcs};
use p3_dft::Radix2DitParallel;
use p3_field::extension::{CubicTrinomialExtensionField, QuinticTrinomialExtensionField};
use p3_field::{BasedVectorSpace, Field, PackedValue, PrimeField64};
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{
    CryptographicPermutation, PaddingFreeSponge, Permutation, TruncatedPermutation,
};
use p3_uni_stark::StarkConfig;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};

use crate::rounds::AirSuite;

#[cfg(feature = "test-config")]
pub use keccak::{GlConfig, KbConfig, test_config_gl, test_config_kb};

/// `log2(1/ρ)`: the FRI blowup is 8.
pub const LOG_BLOWUP: usize = 3;
/// FRI queries.
pub const NUM_QUERIES: usize = 38;
/// Grinding bits before the FRI queries are sampled.
pub const QUERY_POW_BITS: usize = 16;

/// Whether an extension of degree `degree` over the prime field of order
/// `order` is a permitted challenge field (security review §4.7): GL³ or GL⁵
/// over Goldilocks, KB⁵ or KB⁸ over KoalaBear. Never GL² or KB⁴, which
/// cannot reach 128 bits, never KB⁶, which is prover B's alone (spec §12.2),
/// nor any other degree or field. `const`: the configurations assert it at
/// compile time.
pub const fn permitted_extension(order: u64, degree: usize) -> bool {
    if order == <Goldilocks as PrimeField64>::ORDER_U64 {
        degree == 3 || degree == 5
    } else if order == <KoalaBear as PrimeField64>::ORDER_U64 {
        degree == 5 || degree == 8
    } else {
        false
    }
}

/// Goldilocks challenge field: the cubic extension.
pub type GlChallenge = CubicTrinomialExtensionField<Goldilocks>;
/// KoalaBear challenge field: the quintic extension.
pub type KbChallenge = QuinticTrinomialExtensionField<KoalaBear>;

/// FRI over `F` with challenge field `EF` at the baseline parameters, with
/// the Merkle trees of `val_mmcs`.
fn fri_pcs<F: Field, EF, M: Mmcs<F> + Clone>(
    val_mmcs: M,
) -> TwoAdicFriPcs<F, Radix2DitParallel<F>, M, ExtensionMmcs<F, EF, M>>
where
    Radix2DitParallel<F>: Default,
{
    let fri = FriParameters {
        log_blowup: LOG_BLOWUP,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: NUM_QUERIES,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: QUERY_POW_BITS,
        mmcs: ExtensionMmcs::new(val_mmcs.clone()),
    };
    TwoAdicFriPcs::new(Radix2DitParallel::default(), val_mmcs, fri)
}

/// The proof permutation of suite `S` (the native `S::proof_permute`) as a
/// Plonky3 cryptographic permutation of `W` field elements, scalar or packed.
/// On the field's packing (`<S::F as Field>::Packing` of width above 1, the
/// type Plonky3's Merkle trees and grinding use) it runs
/// `S::proof_permute_packed`, the suite's SIMD proof permutation; on scalars
/// and on any other packed value, the native proof permutation lane by lane.
/// `W` must be `S::WIDTH`: `S::proof_permute` panics otherwise.
pub struct SuitePermutation<S>(PhantomData<fn() -> S>);

impl<S> SuitePermutation<S> {
    /// The proof permutation of `S`.
    pub const fn new() -> Self {
        Self(PhantomData)
    }
}

impl<S> Default for SuitePermutation<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S> Clone for SuitePermutation<S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for SuitePermutation<S> {}

impl<S: Suite, P: PackedValue<Value = S::F>, const W: usize> Permutation<[P; W]>
    for SuitePermutation<S>
{
    fn permute_mut(&self, state: &mut [P; W]) {
        if P::WIDTH > 1
            && let Some(packed) =
                (state as &mut dyn Any).downcast_mut::<[<S::F as Field>::Packing; W]>()
        {
            S::proof_permute_packed(packed);
            return;
        }
        pq_primitives::permute_lanes(state, |x| S::proof_permute(x));
    }
}

impl<S: Suite, P: PackedValue<Value = S::F>, const W: usize> CryptographicPermutation<[P; W]>
    for SuitePermutation<S>
{
}

/// A configuration whose Merkle trees and Fiat–Shamir transcript hash with
/// the proof permutation of suite `S` (width `W`, rate `RATE`, digest `D`) and
/// whose challenges are in `EF` (module documentation).
pub type SuiteHashConfig<S, EF, const W: usize, const RATE: usize, const D: usize> = StarkConfig<
    TwoAdicFriPcs<
        <S as Suite>::F,
        Radix2DitParallel<<S as Suite>::F>,
        SuiteMmcs<S, W, RATE, D>,
        ExtensionMmcs<<S as Suite>::F, EF, SuiteMmcs<S, W, RATE, D>>,
    >,
    EF,
    DuplexChallenger<<S as Suite>::F, SuitePermutation<S>, W, RATE>,
>;

/// Binary Merkle trees over the suite field: leaves hashed by the overwrite
/// sponge (rate `RATE`, digest `D`), nodes compressed by `P(l ‖ r ‖ 0)[0..D]`.
/// The trees hash `<F as Field>::Packing::WIDTH` rows and nodes at a time
/// (the packed proof permutation; the same digests as one at a time).
type SuiteMmcs<S, const W: usize, const RATE: usize, const D: usize> = MerkleTreeMmcs<
    <<S as Suite>::F as Field>::Packing,
    <<S as Suite>::F as Field>::Packing,
    PaddingFreeSponge<SuitePermutation<S>, W, RATE, D>,
    TruncatedPermutation<SuitePermutation<S>, 2, D, W>,
    2,
    D,
>;

/// A Goldilocks suite's configuration: width 12, digest 4, capacity 4.
pub type GlSuiteConfig<S> = SuiteHashConfig<S, GlChallenge, 12, 8, 4>;
/// A KoalaBear suite's configuration: width 24, digest 9, capacity 9.
pub type KbSuiteConfig<S> = SuiteHashConfig<S, KbChallenge, 24, 15, 9>;

/// The configuration of `S` hashing with its proof permutation.
fn suite_hash_config<S: Suite, EF, const W: usize, const RATE: usize, const D: usize>()
-> SuiteHashConfig<S, EF, W, RATE, D>
where
    Radix2DitParallel<S::F>: Default,
    SuiteMmcs<S, W, RATE, D>: Mmcs<S::F> + Clone,
    EF: BasedVectorSpace<S::F> + Clone,
{
    const {
        assert!(
            permitted_extension(S::F::ORDER_U64, EF::DIMENSION),
            "the challenge extension must be GL³, GL⁵, KB⁵ or KB⁸"
        );
    };
    assert_eq!(W, S::WIDTH, "{}: proof hash width", S::NAME);
    assert_eq!(D, S::DIGEST_LEN, "{}: proof hash digest", S::NAME);
    assert_eq!(W - RATE, D, "{}: proof hash capacity", S::NAME);
    let perm = SuitePermutation::<S>::new();
    let mmcs = SuiteMmcs::<S, W, RATE, D>::new(
        PaddingFreeSponge::new(perm),
        TruncatedPermutation::new(perm),
        0,
    );
    StarkConfig::new(fri_pcs(mmcs), DuplexChallenger::new(perm))
}

/// A suite with a configuration that hashes with its proof permutation: the
/// cost-table configuration ([`crate::costs`]). Non-ZK, `ρ = 1/8`, 38
/// queries, query grinding 16 bits, GL³ / KB⁵ challenges, §1.5 separation
/// not applied. Preliminary (module documentation).
pub trait ProofHashSuite: AirSuite {
    /// The configuration type: [`GlSuiteConfig`] or [`KbSuiteConfig`] of the
    /// suite itself, hashing with `SuitePermutation<Self>` (a test checks the
    /// type; the bound alone would accept another suite's of the same field).
    type Config;
    /// The configuration.
    fn proof_config() -> Self::Config;
}

impl ProofHashSuite for GlP2 {
    type Config = GlSuiteConfig<Self>;
    fn proof_config() -> Self::Config {
        suite_hash_config()
    }
}

impl ProofHashSuite for GlRpo {
    type Config = GlSuiteConfig<Self>;
    fn proof_config() -> Self::Config {
        suite_hash_config()
    }
}

impl ProofHashSuite for KbP2 {
    type Config = KbSuiteConfig<Self>;
    fn proof_config() -> Self::Config {
        suite_hash_config()
    }
}

impl ProofHashSuite for KbRpo {
    type Config = KbSuiteConfig<Self>;
    fn proof_config() -> Self::Config {
        suite_hash_config()
    }
}

impl ProofHashSuite for GlRpoP2 {
    type Config = GlSuiteConfig<Self>;
    fn proof_config() -> Self::Config {
        suite_hash_config()
    }
}

impl ProofHashSuite for KbRpoP2 {
    type Config = KbSuiteConfig<Self>;
    fn proof_config() -> Self::Config {
        suite_hash_config()
    }
}

/// The Keccak test configurations (feature `test-config`).
#[cfg(feature = "test-config")]
mod keccak {
    use p3_challenger::{HashChallenger, SerializingChallenger32, SerializingChallenger64};
    use p3_commit::ExtensionMmcs;
    use p3_dft::Radix2DitParallel;
    use p3_field::Field;
    use p3_fri::TwoAdicFriPcs;
    use p3_goldilocks::Goldilocks;
    use p3_keccak::{Keccak256Hash, KeccakF, VECTOR_LEN};
    use p3_koala_bear::KoalaBear;
    use p3_merkle_tree::MerkleTreeMmcs;
    use p3_symmetric::{CompressionFunctionFromHasher, PaddingFreeSponge, SerializingHasher};
    use p3_uni_stark::StarkConfig;

    use super::{GlChallenge, KbChallenge, fri_pcs};

    type KeccakSponge = PaddingFreeSponge<KeccakF, 25, 17, 4>;
    type KeccakCompress = CompressionFunctionFromHasher<KeccakSponge, 2, 4>;
    type ValMmcs<F> = MerkleTreeMmcs<
        [F; VECTOR_LEN],
        [u64; VECTOR_LEN],
        SerializingHasher<KeccakSponge>,
        KeccakCompress,
        2,
        4,
    >;
    type Pcs<F, EF> =
        TwoAdicFriPcs<F, Radix2DitParallel<F>, ValMmcs<F>, ExtensionMmcs<F, EF, ValMmcs<F>>>;
    type Transcript = HashChallenger<u8, Keccak256Hash, 32>;

    /// The Goldilocks test configuration (gl-p2, gl-rpo).
    pub type GlConfig = StarkConfig<
        Pcs<Goldilocks, GlChallenge>,
        GlChallenge,
        SerializingChallenger64<Goldilocks, Transcript>,
    >;
    /// The KoalaBear test configuration (kb-p2, kb-rpo).
    pub type KbConfig = StarkConfig<
        Pcs<KoalaBear, KbChallenge>,
        KbChallenge,
        SerializingChallenger32<KoalaBear, Transcript>,
    >;

    /// FRI over `F` with challenge field `EF` at the baseline parameters, the
    /// Keccak Merkle trees of the test configurations.
    fn pcs<F: Field, EF>() -> Pcs<F, EF>
    where
        Radix2DitParallel<F>: Default,
    {
        let sponge = KeccakSponge::new(KeccakF {});
        fri_pcs(ValMmcs::<F>::new(
            SerializingHasher::new(sponge),
            KeccakCompress::new(sponge),
            0,
        ))
    }

    /// The Goldilocks test configuration: non-ZK, GL³ challenges, `ρ = 1/8`,
    /// 38 queries, query grinding 16 bits. Preliminary (module documentation).
    pub fn test_config_gl() -> GlConfig {
        GlConfig::new(
            pcs(),
            SerializingChallenger64::from_hasher(vec![], Keccak256Hash {}),
        )
    }

    /// The KoalaBear test configuration: non-ZK, KB⁵ challenges, `ρ = 1/8`,
    /// 38 queries, query grinding 16 bits. Preliminary (module documentation).
    pub fn test_config_kb() -> KbConfig {
        KbConfig::new(
            pcs(),
            SerializingChallenger32::from_hasher(vec![], Keccak256Hash {}),
        )
    }
}
