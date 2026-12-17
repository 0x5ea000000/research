//! Tests of the hash suites: permutation wiring, tagged sponge, DST tags
//! and Jive compression. Every behavioural test runs for all six suites; the
//! two mixed suites hash their statements exactly as their RPO parents do
//! (`mixed_suites_hash_statements_with_rpo`).

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, KbRpoPermutation, Suite, dst_tag,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0x5eed)
}

fn random_elems<S: Suite>(rng: &mut SmallRng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
        .collect()
}

fn random_digest<S: Suite>(rng: &mut SmallRng) -> Digest<S::F> {
    Digest::new::<S>(random_elems::<S>(rng, S::DIGEST_LEN))
}

fn rate<S: Suite>() -> usize {
    S::WIDTH - S::DIGEST_LEN
}

fn assert_pairwise_distinct<T: PartialEq + std::fmt::Debug>(items: &[T]) {
    for i in 0..items.len() {
        for j in i + 1..items.len() {
            assert_ne!(items[i], items[j], "items {i} and {j} collide");
        }
    }
}

fn hash_is_deterministic_with_digest_len<S: Suite>() {
    let mut rng = rng();
    for n in [0, 1, 3, rate::<S>(), rate::<S>() + 1] {
        let x = random_elems::<S>(&mut rng, n);
        let d = S::hash(Dst::Kdf, &x);
        assert_eq!(d.0.len(), S::DIGEST_LEN);
        assert_eq!(d, S::hash(Dst::Kdf, &x));
    }
}

fn hash_separates_all_dsts<S: Suite>() {
    let x = random_elems::<S>(&mut rng(), 3);
    assert_ne!(S::hash(Dst::Kdf, &x), S::hash(Dst::NfKdfV1, &x));
    let digests: Vec<_> = Dst::ALL.iter().map(|&d| S::hash(d, &x)).collect();
    assert_pairwise_distinct(&digests);
    // Also on the empty input, where only the capacity differs.
    let digests: Vec<_> = Dst::ALL.iter().map(|&d| S::hash(d, &[])).collect();
    assert_pairwise_distinct(&digests);
}

fn hash_separates_lengths<S: Suite>() {
    let a = random_elems::<S>(&mut rng(), 1)[0];
    let z = S::F::ZERO;
    assert_ne!(S::hash(Dst::Kdf, &[a]), S::hash(Dst::Kdf, &[a, z]));
    assert_ne!(S::hash(Dst::Kdf, &[]), S::hash(Dst::Kdf, &[z]));
    assert_ne!(S::hash(Dst::Kdf, &[z]), S::hash(Dst::Kdf, &[z, z]));
    // A full block and the same block followed by a zero (an extra block).
    let mut block = random_elems::<S>(&mut rng(), rate::<S>());
    let d_block = S::hash(Dst::Kdf, &block);
    block.push(z);
    assert_ne!(d_block, S::hash(Dst::Kdf, &block));
}

fn hash_handles_multi_block_input<S: Suite>() {
    let r = rate::<S>();
    let x = random_elems::<S>(&mut rng(), 2 * r + 1);
    let full = S::hash(Dst::Kdf, &x);
    assert_eq!(full.0.len(), S::DIGEST_LEN);
    for cut in [1, r, r + 1, 2 * r] {
        assert_ne!(full, S::hash(Dst::Kdf, &x[..cut]), "truncation to {cut}");
    }
    // Every block takes part: changing the first element changes the digest.
    let mut y = x.clone();
    y[0] += S::F::ONE;
    assert_ne!(full, S::hash(Dst::Kdf, &y));
}

fn tags_are_distinct_with_len_digest_minus_one<S: Suite>() {
    // 13 statement tags, the wallet tag (spec §11.3) and the 4 reserved for
    // proof-system hashing (spec §1.5), the RNG hedge's and the counter-mode
    // bulk stream's among them.
    let tags: Vec<_> = Dst::ALL.iter().map(|&d| dst_tag::<S>(d)).collect();
    assert_eq!(tags.len(), 18);
    assert!(Dst::ALL.contains(&Dst::ProofRngV1));
    assert!(Dst::ALL.contains(&Dst::ProofRngCtrV1));
    for t in &tags {
        assert_eq!(t.len(), S::DIGEST_LEN - 1);
        assert!(t.iter().any(|e| *e != S::F::ZERO), "all-zero tag");
    }
    assert_pairwise_distinct(&tags);
    // Cached value is stable.
    assert_eq!(dst_tag::<S>(Dst::NoteCmV1), dst_tag::<S>(Dst::NoteCmV1));
}

fn compress_has_digest_len_and_is_not_symmetric<S: Suite>() {
    let mut rng = rng();
    let a = random_digest::<S>(&mut rng);
    let b = random_digest::<S>(&mut rng);
    assert_ne!(a, b);
    let ab = S::compress(&a, &b);
    assert_eq!(ab.0.len(), S::DIGEST_LEN);
    assert_eq!(ab, S::compress(&a, &b));
    assert_ne!(ab, S::compress(&b, &a));
}

fn compress_differs_from_hash<S: Suite>() {
    let mut rng = rng();
    let a = random_digest::<S>(&mut rng);
    let b = random_digest::<S>(&mut rng);
    let ab: Vec<S::F> = a.0.iter().chain(&b.0).copied().collect();
    assert_ne!(S::compress(&a, &b), S::hash(Dst::Empty, &ab));
}

fn compress_depends_on_both_inputs<S: Suite>() {
    let mut rng = rng();
    let a = random_digest::<S>(&mut rng);
    let b = random_digest::<S>(&mut rng);
    let ab = S::compress(&a, &b);
    for i in 0..S::DIGEST_LEN {
        let mut a2 = a.clone();
        a2.0[i] += S::F::ONE;
        assert_ne!(ab, S::compress(&a2, &b), "left element {i}");
        let mut b2 = b.clone();
        b2.0[i] += S::F::ONE;
        assert_ne!(ab, S::compress(&a, &b2), "right element {i}");
    }
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn hash_is_deterministic_with_digest_len() { super::hash_is_deterministic_with_digest_len::<$S>() }
            #[test] fn hash_separates_all_dsts() { super::hash_separates_all_dsts::<$S>() }
            #[test] fn hash_separates_lengths() { super::hash_separates_lengths::<$S>() }
            #[test] fn hash_handles_multi_block_input() { super::hash_handles_multi_block_input::<$S>() }
            #[test] fn tags_are_distinct_with_len_digest_minus_one() { super::tags_are_distinct_with_len_digest_minus_one::<$S>() }
            #[test] fn compress_has_digest_len_and_is_not_symmetric() { super::compress_has_digest_len_and_is_not_symmetric::<$S>() }
            #[test] fn compress_differs_from_hash() { super::compress_differs_from_hash::<$S>() }
            #[test] fn compress_depends_on_both_inputs() { super::compress_depends_on_both_inputs::<$S>() }
        }
    )*};
}

suite_tests! {
    gl_p2 => GlP2,
    gl_rpo => GlRpo,
    kb_p2 => KbP2,
    kb_rpo => KbRpo,
    gl_rpo_p2 => GlRpoP2,
    kb_rpo_p2 => KbRpoP2,
}

/// The statement hash of a mixed suite `M` is its RPO parent `R`'s: the
/// permutation (scalar and packed), every DST tag, the tagged sponge on
/// inputs of 0 to 3 blocks under every tag, and Jive, on fixed random
/// inputs; and `M` names `R` as its statement suite.
fn statements_hash_as<M: Suite, R: Suite<F = M::F>>() {
    use p3_field::{Field, PackedValue};
    assert_eq!(M::STATEMENT_NAME, R::NAME);
    assert_ne!(M::NAME, R::NAME);
    let mut rng = rng();
    for _ in 0..4 {
        let x = random_elems::<M>(&mut rng, M::WIDTH);
        let (mut a, mut b) = (x.clone(), x.clone());
        M::permute(&mut a);
        R::permute(&mut b);
        assert_eq!(a, b, "{} permute", M::NAME);

        type Pk<F> = <F as Field>::Packing;
        let packed: Vec<Pk<M::F>> = (0..M::WIDTH)
            .map(|_| Pk::<M::F>::from_fn(|_| random_elems::<M>(&mut rng, 1)[0]))
            .collect();
        let (mut a, mut b) = (packed.clone(), packed);
        M::permute_packed(&mut a);
        R::permute_packed(&mut b);
        for l in 0..Pk::<M::F>::WIDTH {
            let lane = |s: &[Pk<M::F>]| s.iter().map(|p| p.as_slice()[l]).collect::<Vec<_>>();
            assert_eq!(lane(&a), lane(&b), "{} permute_packed lane {l}", M::NAME);
        }
    }
    for dst in Dst::ALL {
        assert_eq!(
            dst_tag::<M>(dst),
            dst_tag::<R>(dst),
            "{} tag {dst:?}",
            M::NAME
        );
        for n in [0, 1, rate::<M>(), 3 * rate::<M>() + 1] {
            let x = random_elems::<M>(&mut rng, n);
            assert_eq!(
                M::hash(dst, &x),
                R::hash(dst, &x),
                "{} {dst:?} len {n}",
                M::NAME
            );
        }
    }
    let (l, r) = (random_digest::<M>(&mut rng), random_digest::<M>(&mut rng));
    assert_eq!(M::compress(&l, &r), R::compress(&l, &r), "{} Jive", M::NAME);
}

#[test]
fn mixed_suites_hash_statements_with_rpo() {
    statements_hash_as::<GlRpoP2, GlRpo>();
    statements_hash_as::<KbRpoP2, KbRpo>();
}

#[test]
fn suite_parameters() {
    fn params<S: Suite>() -> (&'static str, usize, usize, usize, usize) {
        (
            S::NAME,
            S::WIDTH,
            S::DIGEST_LEN,
            S::SECRET_LEN,
            S::TICKET_LIMBS,
        )
    }
    assert_eq!(params::<GlP2>(), ("gl-p2", 12, 4, 3, 3));
    assert_eq!(params::<GlRpo>(), ("gl-rpo", 12, 4, 3, 3));
    assert_eq!(params::<KbP2>(), ("kb-p2", 24, 9, 6, 5));
    assert_eq!(params::<KbRpo>(), ("kb-rpo", 24, 9, 6, 5));
    assert_eq!(params::<GlRpoP2>(), ("gl-rpo-p2", 12, 4, 3, 3));
    assert_eq!(params::<KbRpoP2>(), ("kb-rpo-p2", 24, 9, 6, 5));
    assert_eq!(Goldilocks::ORDER_U64, <GlP2 as Suite>::F::ORDER_U64);
    assert_eq!(KoalaBear::ORDER_U64, <KbRpo as Suite>::F::ORDER_U64);
}

/// The 13 circom DST names (`misc/constants.circom`), the wallet's
/// `REWARD_RANDOMNESS_V1` (spec §11.3), then the four reserved for proof-system
/// hashing (spec §1.5).
#[test]
fn dst_ascii_names() {
    let expected: [(Dst, &[u8]); 18] = [
        (Dst::Empty, b""),
        (Dst::Kdf, b"KDF"),
        (Dst::NfKdfV1, b"NF_KDF_V1"),
        (Dst::NoteCmV1, b"NOTE_CM_V1"),
        (Dst::NoteNfV1, b"NOTE_NF_V1"),
        (Dst::EligibleSetLeafV1, b"ELIGIBLE_SET_LEAF_V1"),
        (Dst::NullifierImtLeafV1, b"NULLIFIER_IMT_LEAF_V1"),
        (Dst::NonceSeedV1, b"NONCE_SEED_V1"),
        (Dst::RewardNonceV1, b"REWARD_NONCE_V1"),
        (Dst::LeadV1, b"LEAD_V1"),
        (Dst::NonceContribV1, b"NONCE_CONTRIB_V1"),
        (Dst::SelectionRandomnessV1, b"SELECTION_RANDOMNESS_V1"),
        (Dst::KeyNullifierV1, b"KEY_NULLIFIER_V1"),
        (Dst::RewardRandomnessV1, b"REWARD_RANDOMNESS_V1"),
        (Dst::ProofLeafV1, b"PROOF_LEAF_V1"),
        (Dst::ProofTranscriptV1, b"PROOF_TRANSCRIPT_V1"),
        (Dst::ProofRngV1, b"PROOF_RNG_V1"),
        (Dst::ProofRngCtrV1, b"PROOF_RNG_CTR_V1"),
    ];
    assert_eq!(Dst::ALL.to_vec(), expected.map(|(d, _)| d).to_vec());
    for (dst, ascii) in expected {
        assert_eq!(dst.ascii(), ascii, "{dst:?}");
    }
}

#[test]
#[should_panic(expected = "digest length")]
fn digest_new_rejects_wrong_length() {
    let _ = Digest::new::<GlP2>(vec![Goldilocks::ZERO; 3]);
}

#[test]
#[should_panic(expected = "permute: state length must equal WIDTH")]
fn permute_rejects_wrong_state_length() {
    let mut state = vec![KoalaBear::ZERO; 23];
    KbP2::permute(&mut state);
}

#[test]
#[should_panic(expected = "compress: digests must have DIGEST_LEN elements")]
fn compress_rejects_wrong_digest_length() {
    // `Digest.0` is public and serde accepts any length, so a short digest can
    // reach `compress`.
    let short = Digest(vec![Goldilocks::ONE; 3]);
    let ok = Digest::new::<GlRpo>(vec![Goldilocks::ONE; 4]);
    let _ = GlRpo::compress(&ok, &short);
}

#[test]
fn digest_serde_round_trip() {
    let d = random_digest::<KbRpo>(&mut rng());
    let json = serde_json::to_string(&d).unwrap();
    assert_eq!(serde_json::from_str::<Digest<KoalaBear>>(&json).unwrap(), d);
}

/// Serde writes a KoalaBear digest as the canonical integers of its elements
/// (decimal strings), not their Montgomery form.
#[test]
fn digest_serde_is_canonical_decimal() {
    let elems = [0, 1, 2, KoalaBear::ORDER_U64 - 1];
    let d = Digest(elems.map(KoalaBear::from_u64).to_vec());
    assert_eq!(
        serde_json::to_string(&d).unwrap(),
        format!(r#"["0","1","2","{}"]"#, KoalaBear::ORDER_U64 - 1)
    );
    let d = random_digest::<KbP2>(&mut rng());
    let written: Vec<String> = serde_json::from_str(&serde_json::to_string(&d).unwrap()).unwrap();
    let canonical: Vec<String> =
        d.0.iter()
            .map(|x| x.as_canonical_u64().to_string())
            .collect();
    assert_eq!(written, canonical);
}

/// Reading rejects an element `≥ p` (not reduced) and a string that is not a
/// canonical decimal integer.
#[test]
fn digest_serde_rejects_non_canonical() {
    let p = KoalaBear::ORDER_U64;
    for bad in [
        format!(r#"["{p}"]"#),
        format!(r#"["{}"]"#, p + 1),
        format!(r#"["{}"]"#, u64::MAX),
        r#"["18446744073709551616"]"#.into(),
        r#"["01"]"#.into(),
        r#"["+1"]"#.into(),
        r#"["-1"]"#.into(),
        r#"[""]"#.into(),
        r#"[1]"#.into(),
    ] {
        assert!(
            serde_json::from_str::<Digest<KoalaBear>>(&bad).is_err(),
            "{bad}"
        );
    }
    let ok = serde_json::from_str::<Digest<KoalaBear>>(&format!(r#"["{}"]"#, p - 1)).unwrap();
    assert_eq!(ok, Digest(vec![KoalaBear::NEG_ONE]));
    let gl =
        serde_json::from_str::<Digest<Goldilocks>>(&format!(r#"["{}"]"#, Goldilocks::ORDER_U64));
    assert!(gl.is_err());
}

// Known-answer tests. gl-p2, gl-rpo and kb-p2 wrap the upstream Plonky3 instances;
// their vectors are copied from the Plonky3 unit tests at the pinned revision, so
// they pin "unmodified upstream". The gl-rpo vector is the Miden-crypto one quoted
// by Plonky3, and `scripts/rpo_kat.py` re-derives it independently. No HorizenLabs
// Poseidon2 vector for these two instances is available offline.

fn permute_vec<S: Suite>(input: Vec<S::F>) -> Vec<S::F> {
    let mut state = input;
    S::permute(&mut state);
    state
}

#[test]
fn gl_p2_permutation_kat() {
    let input = (0..12).map(Goldilocks::from_u64).collect();
    let expected: Vec<_> = [
        0xf292ab67c0f14b03u64,
        0x0a32f1b37656544c,
        0x053c61ab895498de,
        0x02ff92e55b196ffb,
        0x58176e8f6f58cab2,
        0xb0aa1206e7aec0f8,
        0xe90c13f3dce83ca4,
        0xf4da15333edf39c2,
        0x23b701c053c2ca6c,
        0xd233d593dcdfbf58,
        0x4effa5f9516fb52e,
        0x0aaf4489f1f40166,
    ]
    .map(Goldilocks::from_u64)
    .to_vec();
    assert_eq!(permute_vec::<GlP2>(input), expected);
}

#[test]
fn gl_rpo_permutation_kat() {
    // Interoperable with Miden-crypto RPO.
    let input = (0..12).map(Goldilocks::from_u64).collect();
    let expected: Vec<_> = [
        15056646954853821376u64,
        594518210294093573,
        10395398226526937664,
        3903707756219396109,
        7670128982698747483,
        4249514323476682720,
        16506822133651532340,
        10593868791806571942,
        9413309068803954142,
        15946782832277734471,
        7904287043744270535,
        16548919317472389167,
    ]
    .map(Goldilocks::from_u64)
    .to_vec();
    assert_eq!(permute_vec::<GlRpo>(input), expected);
}

#[test]
fn kb_p2_permutation_kat() {
    let input = [
        886409618u32,
        1327899896,
        1902407911,
        591953491,
        648428576,
        1844789031,
        1198336108,
        355597330,
        1799586834,
        59617783,
        790334801,
        1968791836,
        559272107,
        31054313,
        1042221543,
        474748436,
        135686258,
        263665994,
        1962340735,
        1741539604,
        2026927696,
        449439011,
        1131357108,
        50869465,
    ]
    .map(KoalaBear::from_u32)
    .to_vec();
    let expected: Vec<_> = [
        382801106u32,
        82839311,
        1503190615,
        1987418517,
        854076995,
        1862291425,
        262755189,
        1050814217,
        722724562,
        741265943,
        1026879332,
        754316749,
        1966025564,
        1518878196,
        502200188,
        1368172258,
        845459257,
        1711434837,
        724453836,
        171032289,
        655223446,
        1098636135,
        407832555,
        1707498914,
    ]
    .map(KoalaBear::from_u32)
    .to_vec();
    assert_eq!(permute_vec::<KbP2>(input), expected);
}

/// kb-rpo: 8 rounds, seed `"RPO(2130706433,24,9,128)"` (spec §1.1). No upstream
/// instance exists; the vector is computed by `scripts/rpo_kat.py`, an
/// implementation of the RPO round function from its definition (Python integers,
/// `hashlib` SHAKE-256) that shares no code with this crate or Plonky3, and that
/// first reproduces the upstream 7-round `RpoKoalaBear` and Miden `gl-rpo` vectors.
/// The script checks that this pin equals its output.
#[test]
fn kb_rpo_permutation_kat() {
    let input = (0..24).map(KoalaBear::from_u32).collect();
    let expected: Vec<_> = [
        232_353_696u32,
        377_019_207,
        1_476_448_455,
        874_739_368,
        1_014_685_723,
        1_970_133_177,
        1_383_275_457,
        1_288_201_098,
        957_339_688,
        15_836_706,
        1_429_524_988,
        1_190_745_666,
        571_649_024,
        1_104_490_390,
        1_978_741_206,
        1_434_562_588,
        1_591_936_836,
        1_366_504_100,
        1_220_113_625,
        1_148_440_001,
        995_377_972,
        1_178_731_896,
        909_582_678,
        1_091_859_070,
    ]
    .map(KoalaBear::from_u32)
    .to_vec();
    assert_eq!(permute_vec::<KbRpo>(input), expected);
}

/// kb-rpo is the 8-round instance (the Rescue-Prime formula's count), not Plonky3's 7-round one: the
/// round count is read off the constants the permutation actually holds.
#[test]
fn kb_rpo_has_8_rounds() {
    assert_eq!(KbRpoPermutation::ROUNDS, 8);
    assert_eq!(KbRpoPermutation::new().rounds(), 8);
    assert_eq!(
        KbRpoPermutation::SEED,
        format!("RPO({},24,9,128)", KoalaBear::ORDER_U64)
    );
}

/// The upstream 7-round instance gives a different permutation.
#[test]
#[allow(deprecated)] // p3-rescue
fn kb_rpo_differs_from_upstream_7_round_instance() {
    use p3_rescue::RpoKoalaBear;
    use p3_symmetric::Permutation;
    let input: [KoalaBear; 24] = core::array::from_fn(KoalaBear::from_usize);
    let upstream = RpoKoalaBear::from_standard_constants().permute(input);
    assert_ne!(permute_vec::<KbRpo>(input.to_vec()), upstream.to_vec());
}

// Pin the sponge layout itself (not only the permutation): an independent
// re-computation of the specification in terms of `S::permute`.

fn spec_hash<S: Suite>(dst: Dst, input: &[S::F]) -> Vec<S::F> {
    let d = S::DIGEST_LEN;
    let mut state = vec![S::F::ZERO; S::WIDTH];
    state[0] = S::F::from_usize(input.len());
    state[1..d].copy_from_slice(&dst_tag::<S>(dst));
    let mut blocks: Vec<&[S::F]> = input.chunks(rate::<S>()).collect();
    if blocks.is_empty() {
        blocks.push(&[]);
    }
    for block in blocks {
        for (i, x) in block.iter().enumerate() {
            state[d + i] += *x;
        }
        S::permute(&mut state);
    }
    state[d..2 * d].to_vec()
}

fn spec_jive<S: Suite>(l: &[S::F], r: &[S::F]) -> Vec<S::F> {
    let d = S::DIGEST_LEN;
    let mut x = vec![S::F::ZERO; S::WIDTH];
    x[..d].copy_from_slice(l);
    x[d..2 * d].copy_from_slice(r);
    let y = permute_vec::<S>(x.clone());
    (0..d).map(|i| x[i] + y[i] + x[d + i] + y[d + i]).collect()
}

fn spec_tag<S: Suite>(ascii: &[u8]) -> Vec<S::F> {
    let d = S::DIGEST_LEN;
    let bytes_per_elem = if S::F::ORDER_U64 > 1 << 56 { 7 } else { 3 };
    let elems: Vec<S::F> = ascii
        .chunks(bytes_per_elem)
        .map(|c| {
            let v = c
                .iter()
                .rev()
                .fold(0u64, |acc, &b| (acc << 8) | u64::from(b));
            S::F::from_u64(v)
        })
        .collect();
    let mut state = vec![S::F::ZERO; S::WIDTH];
    let mut blocks: Vec<&[S::F]> = elems.chunks(rate::<S>()).collect();
    if blocks.is_empty() {
        blocks.push(&[]);
    }
    for block in blocks {
        for (i, x) in block.iter().enumerate() {
            state[d + i] += *x;
        }
        S::permute(&mut state);
    }
    state[d..2 * d - 1].to_vec()
}

fn layout_matches_spec<S: Suite>() {
    let mut rng = rng();
    for dst in Dst::ALL {
        assert_eq!(dst_tag::<S>(dst), spec_tag::<S>(dst.ascii()), "{dst:?}");
    }
    for n in [0, 1, rate::<S>(), 2 * rate::<S>() + 3] {
        let x = random_elems::<S>(&mut rng, n);
        assert_eq!(
            S::hash(Dst::NoteCmV1, &x).0,
            spec_hash::<S>(Dst::NoteCmV1, &x)
        );
    }
    let a = random_digest::<S>(&mut rng);
    let b = random_digest::<S>(&mut rng);
    assert_eq!(S::compress(&a, &b).0, spec_jive::<S>(&a.0, &b.0));
}

#[test]
fn layout_matches_spec_all_suites() {
    layout_matches_spec::<GlP2>();
    layout_matches_spec::<GlRpo>();
    layout_matches_spec::<KbP2>();
    layout_matches_spec::<KbRpo>();
    layout_matches_spec::<GlRpoP2>();
    layout_matches_spec::<KbRpoP2>();
}
