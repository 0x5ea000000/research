//! The [`Suite`] trait and its six instances (spec §1.1).

use std::sync::OnceLock;

use p3_field::{Field, PackedValue, PrimeField64};
use p3_goldilocks::{Goldilocks, Poseidon2Goldilocks, default_goldilocks_poseidon2_12};
use p3_koala_bear::{KoalaBear, Poseidon2KoalaBear, default_koalabear_poseidon2_24};
// p3-rescue is deprecated upstream (planned for removal); RPO is a required
// family of the design, so the deprecation is allowed where RPO is named.
#[allow(deprecated)]
use p3_rescue::RpoGoldilocks;
use p3_symmetric::Permutation;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::rpo::{CirculantRpo, KbRpoPermutation};
use crate::sponge::{self, TagTable};

/// Seals [`Suite`]: only the six suites of this crate implement it, so the
/// DST tags (`dst_tags`) cannot be supplied from outside.
mod private {
    pub trait Sealed {}
}

/// A field together with a permutation and the derived sponge and compression.
/// Sealed: implemented only by [`GlP2`], [`GlRpo`], [`KbP2`], [`KbRpo`] and
/// the two mixed suites [`GlRpoP2`] and [`KbRpoP2`].
///
/// State layout of `permute`, the sponge and the compression: see spec §1.
pub trait Suite: private::Sealed + Clone + Copy + Send + Sync + 'static {
    /// The base field.
    type F: PrimeField64;
    /// Short identifier: `"gl-p2" | "gl-rpo" | "kb-p2" | "kb-rpo" |
    /// "gl-rpo-p2" | "kb-rpo-p2"`.
    const NAME: &'static str;
    /// The [`Self::NAME`] of the suite whose permutation is this suite's
    /// statement hash ([`Self::permute`]): the statements, their AIRs and
    /// their circuits depend on it, not on the proof hash. [`Self::NAME`]
    /// unless set.
    const STATEMENT_NAME: &'static str = Self::NAME;
    /// Permutation width (elements).
    const WIDTH: usize;
    /// Digest length in elements; also the sponge capacity.
    const DIGEST_LEN: usize;
    /// Elements of a secret or of randomness: `SECRET_LEN · log2 p` bits, 192
    /// (Goldilocks, 3) and 185.9 (KoalaBear, 6); spec §5.2 Key security.
    const SECRET_LEN: usize;
    /// `k` such that the lottery works modulo `VRF_order = p^k`: 3 (Goldilocks,
    /// `≈ 2^192.0`) and 5 (KoalaBear, `≈ 2^154.9`), so that the order-2 term
    /// `⌊t1_constant / S²⌋` stays non-zero for every 64-bit stake `S` in LEPTA
    /// (spec §2.4, §4.3).
    const TICKET_LIMBS: usize;

    /// Applies the permutation in place: the statement hash (spec §1.2–§1.4).
    /// Panics unless `state.len() == WIDTH`.
    fn permute(state: &mut [Self::F]);

    /// Applies the permutation to every lane of a state of the field's
    /// packing (`<F as Field>::Packing`, SIMD with the target's vector
    /// features, `F` itself otherwise): lane `k` of the result is `permute`
    /// of lane `k`. Poseidon2 through Plonky3's packed Poseidon2 (the same
    /// instance), `kb-rpo` through [`crate::CirculantRpo`], `gl-rpo` through
    /// Plonky3's scalar RPO lane by lane. Panics unless `state.len() == WIDTH`.
    fn permute_packed(state: &mut [<Self::F as Field>::Packing]);

    /// The permutation of the proof system's hashing (spec §1.5): the Merkle
    /// leaves and nodes of its commitments, its Fiat–Shamir transcript and
    /// grinding, and the prover's RNG hedge. [`Self::permute`] unless set.
    /// Panics unless `state.len() == WIDTH`.
    fn proof_permute(state: &mut [Self::F]) {
        Self::permute(state);
    }

    /// [`Self::proof_permute`] on every lane of a state of the field's
    /// packing: lane `k` of the result is `proof_permute` of lane `k`.
    /// [`Self::permute_packed`] unless set. Panics unless
    /// `state.len() == WIDTH`.
    fn proof_permute_packed(state: &mut [<Self::F as Field>::Packing]) {
        Self::permute_packed(state);
    }

    /// Poseidon2 of the suite's field and width with Plonky3's default
    /// constants (Poseidon2-GL-12 or Poseidon2-KB-24), whatever the suite's
    /// own permutation: the permutation of the prover's counter-mode bulk
    /// randomness (spec §1.5, `PROOF_RNG_CTR_V1`). On `gl-p2` and `kb-p2` it
    /// is [`Self::permute`], and on the mixed suites (`gl-rpo-p2`,
    /// `kb-rpo-p2`) [`Self::proof_permute`]. Panics unless
    /// `state.len() == WIDTH`.
    fn poseidon2_permute(state: &mut [Self::F]);

    /// [`Self::poseidon2_permute`] on every lane of a state of the field's
    /// packing (Plonky3's packed Poseidon2). Panics unless
    /// `state.len() == WIDTH`.
    fn poseidon2_permute_packed(state: &mut [<Self::F as Field>::Packing]);

    /// Tagged sponge hash of a variable-length input (spec §1.2).
    fn hash(dst: Dst, input: &[Self::F]) -> Digest<Self::F> {
        sponge::hash::<Self>(dst, input)
    }

    /// Jive_2 two-to-one compression (spec §1.4).
    fn compress(l: &Digest<Self::F>, r: &Digest<Self::F>) -> Digest<Self::F> {
        sponge::jive2::<Self>(l, r)
    }

    /// The suite's DST tags, derived once (a per-suite `static OnceLock`, filled
    /// by the `suite!` macro). Use [`crate::dst_tag`] instead.
    #[doc(hidden)]
    fn dst_tags() -> &'static TagTable<Self::F>;
}

/// A digest: `DIGEST_LEN` field elements.
///
/// Serde writes it as an array of the canonical integers of its elements in
/// decimal strings (spec §2), not Plonky3's internal form (Montgomery on
/// KoalaBear); reading rejects a string that is not a canonical decimal
/// integer or an integer `≥ p` (nothing is reduced). The length is not
/// checked.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Digest<F>(pub Vec<F>);

impl<F: PrimeField64> Serialize for Digest<F> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_seq(self.0.iter().map(|x| x.as_canonical_u64().to_string()))
    }
}

impl<'de, F: PrimeField64> Deserialize<'de> for Digest<F> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Vec::<String>::deserialize(d)?
            .iter()
            .map(|s| {
                let canonical = !s.is_empty()
                    && s.bytes().all(|b| b.is_ascii_digit())
                    && (s == "0" || !s.starts_with('0'));
                match s.parse::<u64>() {
                    Ok(x) if canonical && x < F::ORDER_U64 => Ok(F::from_u64(x)),
                    _ => Err(D::Error::custom(format!(
                        "{s:?} is not a canonical decimal integer below p = {}",
                        F::ORDER_U64
                    ))),
                }
            })
            .collect::<Result<_, _>>()
            .map(Digest)
    }
}

impl<F> Digest<F> {
    /// Wraps `elems`. Panics unless `elems.len() == S::DIGEST_LEN`.
    pub fn new<S: Suite<F = F>>(elems: Vec<F>) -> Self {
        assert_eq!(elems.len(), S::DIGEST_LEN, "digest length");
        Self(elems)
    }
}

/// Domain separation tags: the 13 statement tags, named after the circom constants
/// (`misc/constants.circom`), the wallet tag `REWARD_RANDOMNESS_V1` (spec §11.3),
/// then four reserved for proof-system hashing (spec §1.5). No statement uses the
/// last five.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dst {
    Empty,
    Kdf,
    NfKdfV1,
    NoteCmV1,
    NoteNfV1,
    EligibleSetLeafV1,
    NullifierImtLeafV1,
    NonceSeedV1,
    RewardNonceV1,
    LeadV1,
    NonceContribV1,
    SelectionRandomnessV1,
    KeyNullifierV1,
    /// Wallet: the reward randomness of a leader reward note (spec §11.3).
    RewardRandomnessV1,
    /// Reserved: Merkle leaves of the proof system's commitments (spec §1.5).
    ProofLeafV1,
    /// Reserved: the proof system's Fiat–Shamir sponge (spec §1.5).
    ProofTranscriptV1,
    /// Reserved: the prover's RNG hedge (spec §1.5); never absorbed by a
    /// transcript or a Merkle tree.
    ProofRngV1,
    /// Reserved: the prover's counter-mode bulk randomness (spec §1.5); never
    /// absorbed by a transcript or a Merkle tree.
    ProofRngCtrV1,
}

impl Dst {
    /// Every tag, in declaration order: `Dst::ALL[d as usize] == d`.
    pub const ALL: [Self; 18] = [
        Self::Empty,
        Self::Kdf,
        Self::NfKdfV1,
        Self::NoteCmV1,
        Self::NoteNfV1,
        Self::EligibleSetLeafV1,
        Self::NullifierImtLeafV1,
        Self::NonceSeedV1,
        Self::RewardNonceV1,
        Self::LeadV1,
        Self::NonceContribV1,
        Self::SelectionRandomnessV1,
        Self::KeyNullifierV1,
        Self::RewardRandomnessV1,
        Self::ProofLeafV1,
        Self::ProofTranscriptV1,
        Self::ProofRngV1,
        Self::ProofRngCtrV1,
    ];

    /// The ASCII name: exactly as in the circom circuits for the statement tags
    /// (`b""` for `Empty`), and as in the wallet standard for the wallet tag.
    pub const fn ascii(self) -> &'static [u8] {
        match self {
            Self::Empty => b"",
            Self::Kdf => b"KDF",
            Self::NfKdfV1 => b"NF_KDF_V1",
            Self::NoteCmV1 => b"NOTE_CM_V1",
            Self::NoteNfV1 => b"NOTE_NF_V1",
            Self::EligibleSetLeafV1 => b"ELIGIBLE_SET_LEAF_V1",
            Self::NullifierImtLeafV1 => b"NULLIFIER_IMT_LEAF_V1",
            Self::NonceSeedV1 => b"NONCE_SEED_V1",
            Self::RewardNonceV1 => b"REWARD_NONCE_V1",
            Self::LeadV1 => b"LEAD_V1",
            Self::NonceContribV1 => b"NONCE_CONTRIB_V1",
            Self::SelectionRandomnessV1 => b"SELECTION_RANDOMNESS_V1",
            Self::KeyNullifierV1 => b"KEY_NULLIFIER_V1",
            Self::RewardRandomnessV1 => b"REWARD_RANDOMNESS_V1",
            Self::ProofLeafV1 => b"PROOF_LEAF_V1",
            Self::ProofTranscriptV1 => b"PROOF_TRANSCRIPT_V1",
            Self::ProofRngV1 => b"PROOF_RNG_V1",
            Self::ProofRngCtrV1 => b"PROOF_RNG_CTR_V1",
        }
    }
}

macro_rules! suite {
    (
        $(#[$doc:meta])*
        $suite:ident, $name:literal, $field:ty, $width:literal, $digest:literal,
        $secret:literal, $ticket:literal, $perm:ty, $ctor:expr,
        packed: $packed_perm:ty, $packed_ctor:expr,
        poseidon2: $p2_perm:ty, $p2_ctor:expr
        $(, statement: $statement:literal, proof: poseidon2)?
    ) => {
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
        pub struct $suite;

        // Jive input `l || r` fits in the state, and the sponge rate holds a digest.
        const _: () = assert!(2 * $digest <= $width);
        // The ticket integer takes its limbs from one digest.
        const _: () = assert!($ticket <= $digest);
        // The nullifier key is the first SECRET_LEN elements of a digest.
        const _: () = assert!($secret <= $digest);

        impl private::Sealed for $suite {}

        #[allow(deprecated)] // p3-rescue, see the `use` above
        impl Suite for $suite {
            type F = $field;
            const NAME: &'static str = $name;
            const WIDTH: usize = $width;
            const DIGEST_LEN: usize = $digest;
            const SECRET_LEN: usize = $secret;
            const TICKET_LIMBS: usize = $ticket;

            fn permute(state: &mut [$field]) {
                #[cfg(feature = "trace")]
                crate::trace::count_permutation();
                static PERM: OnceLock<$perm> = OnceLock::new();
                let state: &mut [$field; $width] = state
                    .try_into()
                    .expect("permute: state length must equal WIDTH");
                PERM.get_or_init(|| $ctor).permute_mut(state);
            }

            fn permute_packed(state: &mut [<$field as Field>::Packing]) {
                #[cfg(feature = "trace")]
                for _ in 0..<<$field as Field>::Packing as PackedValue>::WIDTH {
                    crate::trace::count_permutation();
                }
                static PERM: OnceLock<$packed_perm> = OnceLock::new();
                let state: &mut [<$field as Field>::Packing; $width] = state
                    .try_into()
                    .expect("permute_packed: state length must equal WIDTH");
                PERM.get_or_init(|| $packed_ctor).permute_mut(state);
            }

            fn poseidon2_permute(state: &mut [$field]) {
                static PERM: OnceLock<$p2_perm> = OnceLock::new();
                let state: &mut [$field; $width] = state
                    .try_into()
                    .expect("poseidon2_permute: state length must equal WIDTH");
                PERM.get_or_init(|| $p2_ctor).permute_mut(state);
            }

            fn poseidon2_permute_packed(state: &mut [<$field as Field>::Packing]) {
                static PERM: OnceLock<$p2_perm> = OnceLock::new();
                let state: &mut [<$field as Field>::Packing; $width] = state
                    .try_into()
                    .expect("poseidon2_permute_packed: state length must equal WIDTH");
                PERM.get_or_init(|| $p2_ctor).permute_mut(state);
            }

            $(
                const STATEMENT_NAME: &'static str = $statement;

                fn proof_permute(state: &mut [$field]) {
                    #[cfg(feature = "trace")]
                    crate::trace::count_permutation();
                    Self::poseidon2_permute(state);
                }

                fn proof_permute_packed(state: &mut [<$field as Field>::Packing]) {
                    #[cfg(feature = "trace")]
                    for _ in 0..<<$field as Field>::Packing as PackedValue>::WIDTH {
                        crate::trace::count_permutation();
                    }
                    Self::poseidon2_permute_packed(state);
                }
            )?

            fn dst_tags() -> &'static TagTable<$field> {
                static TAGS: OnceLock<TagTable<$field>> = OnceLock::new();
                TAGS.get_or_init(sponge::derive_tags::<Self>)
            }
        }
    };
}

suite!(
    /// Goldilocks, Poseidon2 width 12, Plonky3 default constants.
    GlP2, "gl-p2", Goldilocks, 12, 4, 3, 3,
    Poseidon2Goldilocks<12>, default_goldilocks_poseidon2_12(),
    packed: Poseidon2Goldilocks<12>, default_goldilocks_poseidon2_12(),
    poseidon2: Poseidon2Goldilocks<12>, default_goldilocks_poseidon2_12()
);
suite!(
    /// Goldilocks, Rescue-Prime Optimized width 12 (eprint 2022/1577).
    GlRpo, "gl-rpo", Goldilocks, 12, 4, 3, 3,
    RpoGoldilocks, RpoGoldilocks::from_standard_constants(),
    // Lane by lane: an AVX2 packed Goldilocks mul costs ≈ 4 scalar muls, so
    // `CirculantRpo::gl_rpo` lost (PoL prove 3328 ms vs 2369 ms lane by lane).
    packed: Lanes<RpoGoldilocks>, Lanes(RpoGoldilocks::from_standard_constants()),
    poseidon2: Poseidon2Goldilocks<12>, default_goldilocks_poseidon2_12()
);
suite!(
    /// KoalaBear, Poseidon2 width 24, Plonky3 default constants.
    KbP2, "kb-p2", KoalaBear, 24, 9, 6, 5,
    Poseidon2KoalaBear<24>, default_koalabear_poseidon2_24(),
    packed: Poseidon2KoalaBear<24>, default_koalabear_poseidon2_24(),
    poseidon2: Poseidon2KoalaBear<24>, default_koalabear_poseidon2_24()
);
suite!(
    /// KoalaBear, Rescue-Prime Optimized width 24 with 8 rounds
    /// ([`KbRpoPermutation`], spec §1.1).
    KbRpo, "kb-rpo", KoalaBear, 24, 9, 6, 5,
    KbRpoPermutation, KbRpoPermutation::new(),
    packed: CirculantRpo<KoalaBear, 24, 3>, CirculantRpo::kb_rpo(),
    poseidon2: Poseidon2KoalaBear<24>, default_koalabear_poseidon2_24()
);

suite!(
    /// Goldilocks, mixed: the statements of [`GlRpo`] (its RPO permutation,
    /// so its tags, statements, AIRs and vectors) and the proof hash of
    /// [`GlP2`] (Poseidon2 width 12, Plonky3 default constants; spec §1.1,
    /// §1.5).
    GlRpoP2, "gl-rpo-p2", Goldilocks, 12, 4, 3, 3,
    RpoGoldilocks, RpoGoldilocks::from_standard_constants(),
    packed: Lanes<RpoGoldilocks>, Lanes(RpoGoldilocks::from_standard_constants()),
    poseidon2: Poseidon2Goldilocks<12>, default_goldilocks_poseidon2_12(),
    statement: "gl-rpo", proof: poseidon2
);
suite!(
    /// KoalaBear, mixed: the statements of [`KbRpo`] (its RPO permutation,
    /// so its tags, statements, AIRs and vectors) and the proof hash of
    /// [`KbP2`] (Poseidon2 width 24, Plonky3 default constants; spec §1.1,
    /// §1.5).
    KbRpoP2, "kb-rpo-p2", KoalaBear, 24, 9, 6, 5,
    KbRpoPermutation, KbRpoPermutation::new(),
    packed: CirculantRpo<KoalaBear, 24, 3>, CirculantRpo::kb_rpo(),
    poseidon2: Poseidon2KoalaBear<24>, default_koalabear_poseidon2_24(),
    statement: "kb-rpo", proof: poseidon2
);

/// `permute` applied to each lane of the packed state `state` in turn: lane
/// `l` of every element is gathered into one scalar state, permuted and
/// scattered back. The one lane-by-lane loop of the suites' packed paths
/// (gl-rpo here, `pq_air`'s `SuitePermutation` on any packing).
pub fn permute_lanes<F, PF, const W: usize>(
    state: &mut [PF; W],
    mut permute: impl FnMut(&mut [F; W]),
) where
    F: Field,
    PF: PackedValue<Value = F>,
{
    for lane in 0..PF::WIDTH {
        let mut x: [F; W] = core::array::from_fn(|i| state[i].as_slice()[lane]);
        permute(&mut x);
        for (p, x) in state.iter_mut().zip(x) {
            p.as_slice_mut()[lane] = x;
        }
    }
}

/// A scalar permutation applied to each lane of a packed state in turn.
#[derive(Clone, Debug)]
struct Lanes<P>(P);

impl<F, PF, P, const W: usize> Permutation<[PF; W]> for Lanes<P>
where
    F: Field,
    PF: PackedValue<Value = F>,
    P: Permutation<[F; W]>,
{
    fn permute_mut(&self, state: &mut [PF; W]) {
        permute_lanes(state, |x| self.0.permute_mut(x));
    }
}

#[cfg(test)]
mod tests {
    use p3_field::{Field, PackedValue, PrimeCharacteristicRing};

    use super::{Dst, GlP2, GlRpo, KbP2, KbRpo, Suite};

    #[test]
    fn dst_discriminant_is_index_in_all() {
        for (i, d) in Dst::ALL.into_iter().enumerate() {
            assert_eq!(d as usize, i);
        }
    }

    /// The four existing suites hash their proofs with their own permutation
    /// (statement and proof hash alike) and keep their name as the
    /// statement's: scalar and packed, on the zero state and on a state with
    /// distinct lanes.
    #[test]
    fn proof_permute_is_permute_for_existing_suites() {
        fn check<S: Suite>() {
            assert_eq!(S::STATEMENT_NAME, S::NAME);
            for start in [0, 1] {
                let x: Vec<S::F> = (0..S::WIDTH)
                    .map(|i| S::F::from_usize(start * (7 * i + 3)))
                    .collect();
                let (mut a, mut b) = (x.clone(), x.clone());
                S::permute(&mut a);
                S::proof_permute(&mut b);
                assert_eq!(a, b, "{} scalar", S::NAME);

                type Pk<S> = <<S as Suite>::F as Field>::Packing;
                let packed: Vec<Pk<S>> = x
                    .iter()
                    .map(|&v| Pk::<S>::from_fn(|l| v + S::F::from_usize(start * l)))
                    .collect();
                let (mut a, mut b) = (packed.clone(), packed);
                S::permute_packed(&mut a);
                S::proof_permute_packed(&mut b);
                for l in 0..Pk::<S>::WIDTH {
                    let lane = |s: &[Pk<S>]| s.iter().map(|p| p.as_slice()[l]).collect::<Vec<_>>();
                    assert_eq!(lane(&a), lane(&b), "{} packed lane {l}", S::NAME);
                }
            }
        }
        check::<GlP2>();
        check::<GlRpo>();
        check::<KbP2>();
        check::<KbRpo>();
    }
}
