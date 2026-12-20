//! Tests of B's proof encoding (spec §12.4): fixed-width little-endian
//! canonical elements (8 bytes on Goldilocks, 4 on KoalaBear), minimal
//! unsigned LEB128 lengths of at most 64 bits, multi-openings with their
//! query-dependent counts bounded at decode, and no trailing bytes.

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use pq_primitives::{Digest, GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover_b::encode::{DecodeError, Reader, Writer};
use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::merkle::MultiOpening;
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

fn elem<F: PrimeField64>(rng: &mut StdRng) -> F {
    F::from_u64(rng.random_range(0..F::ORDER_U64))
}

fn elems<F: PrimeField64>(rng: &mut StdRng, n: usize) -> Vec<F> {
    (0..n).map(|_| elem(rng)).collect()
}

fn elem_bytes<S: Suite>() -> usize {
    if S::F::ORDER_U64 > u32::MAX as u64 {
        8
    } else {
        4
    }
}

#[test]
fn element_layout() {
    // Fixed width, little-endian canonical integer.
    let mut w = Writer::<GlP2>::new();
    w.elem(p3_goldilocks::Goldilocks::from_u64(0x0102_0304_0506_0708));
    assert_eq!(w.finish(), vec![8, 7, 6, 5, 4, 3, 2, 1]);
    let mut w = Writer::<KbP2>::new();
    // KoalaBear holds Montgomery forms internally: the canonical value is
    // written.
    w.elem(p3_koala_bear::KoalaBear::from_u64(0x0102_0304));
    assert_eq!(w.finish(), vec![4, 3, 2, 1]);
    assert_eq!(Writer::<KbRpo>::new().finish(), Vec::<u8>::new());
}

#[test]
fn leb128_layout() {
    for (v, bytes) in [
        (0u64, vec![0x00]),
        (1, vec![0x01]),
        (127, vec![0x7f]),
        (128, vec![0x80, 0x01]),
        (300, vec![0xac, 0x02]),
        (16_384, vec![0x80, 0x80, 0x01]),
        (
            u64::MAX,
            vec![0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01],
        ),
    ] {
        let mut w = Writer::<GlP2>::new();
        w.len(v);
        let out = w.finish();
        assert_eq!(out, bytes, "{v}");
        let mut r = Reader::<GlP2>::new(&out);
        assert_eq!(r.len_minimal(), Ok(v));
        assert_eq!(r.finish(), Ok(()));
    }
}

fn roundtrip_suite<S: Suite, E1, E2>(seed: u64)
where
    E1: BasedVectorSpace<S::F> + PartialEq + core::fmt::Debug,
    E2: BasedVectorSpace<S::F> + PartialEq + core::fmt::Debug,
{
    let mut rng = StdRng::seed_from_u64(seed);
    for _ in 0..20 {
        let a: S::F = elem(&mut rng);
        let edge = [S::F::ZERO, S::F::ONE, S::F::NEG_ONE];
        let n = rng.random_range(0..10);
        let xs = elems::<S::F>(&mut rng, n);
        let e1 = E1::from_basis_coefficients_fn(|_| elem(&mut rng));
        let e2 = E2::from_basis_coefficients_fn(|_| elem(&mut rng));
        let d = Digest(elems::<S::F>(&mut rng, S::DIGEST_LEN));
        let lens = [
            0u64,
            127,
            128,
            rng.random::<u64>() >> rng.random_range(0..64),
            u64::MAX,
        ];
        let leaf_len = rng.random_range(1..12);
        let salt_elems = [0, 3, 5][rng.random_range(0..3)];
        let leaves = rng.random_range(1..6);
        let opening = MultiOpening::<S> {
            rows: (0..leaves).map(|_| elems(&mut rng, leaf_len)).collect(),
            salts: if salt_elems == 0 {
                vec![]
            } else {
                (0..leaves).map(|_| elems(&mut rng, salt_elems)).collect()
            },
            siblings: vec![],
        };
        let mut opening = opening;
        for _ in 0..rng.random_range(0..9) {
            opening
                .siblings
                .push(Digest(elems(&mut rng, S::DIGEST_LEN)));
        }

        let mut w = Writer::<S>::new();
        w.elem(a);
        edge.iter().for_each(|&x| w.elem(x));
        w.elems(&xs);
        w.ext(&e1);
        w.ext(&e2);
        w.digest(&d);
        lens.iter().for_each(|&l| w.len(l));
        w.opening(&opening);
        let bytes = w.finish();
        let fixed =
            (4 + xs.len() + E1::DIMENSION + E2::DIMENSION + S::DIGEST_LEN) * elem_bytes::<S>();
        assert!(bytes.len() > fixed);

        let mut r = Reader::<S>::new(&bytes);
        assert_eq!(r.elem(), Ok(a));
        for &x in &edge {
            assert_eq!(r.elem(), Ok(x));
        }
        assert_eq!(r.elems(xs.len()), Ok(xs.clone()));
        assert_eq!(r.ext::<E1>(), Ok(e1));
        assert_eq!(r.ext::<E2>(), Ok(e2));
        assert_eq!(r.digest(), Ok(d));
        for &l in &lens {
            assert_eq!(r.len_minimal(), Ok(l));
        }
        let max_siblings = opening.siblings.len();
        assert_eq!(
            r.opening(leaf_len, salt_elems, leaves, max_siblings),
            Ok(opening.clone())
        );
        assert_eq!(r.finish(), Ok(()));
    }
}

#[test]
fn roundtrip() {
    roundtrip_suite::<GlP2, Gl3, Gl5>(1);
    roundtrip_suite::<GlRpo, Gl5, Gl3>(2);
    roundtrip_suite::<KbP2, Kb5, Kb8>(3);
    roundtrip_suite::<KbRpo, Kb8, Kb5>(4);
    roundtrip_suite::<KbP2, Kb6, Kb5>(5);
    roundtrip_suite::<KbRpo, Kb8, Kb6>(6);
}

#[test]
fn rejects_trailing_bytes() {
    let mut w = Writer::<GlP2>::new();
    w.elem(p3_goldilocks::Goldilocks::ONE);
    let mut bytes = w.finish();
    bytes.push(0);
    let mut r = Reader::<GlP2>::new(&bytes);
    assert!(r.elem().is_ok());
    assert_eq!(r.finish(), Err(DecodeError::TrailingBytes));
    // Nothing read at all.
    assert_eq!(
        Reader::<KbP2>::new(&[1]).finish(),
        Err(DecodeError::TrailingBytes)
    );
    assert_eq!(Reader::<KbP2>::new(&[]).finish(), Ok(()));
}

fn noncanonical<S: Suite>() {
    let p = S::F::ORDER_U64;
    let width = elem_bytes::<S>();
    let max = if width == 8 {
        u64::MAX
    } else {
        u32::MAX as u64
    };
    for v in [p, p + 1, max] {
        let bytes = v.to_le_bytes()[..width].to_vec();
        let mut r = Reader::<S>::new(&bytes);
        assert_eq!(r.elem(), Err(DecodeError::NonCanonical), "{} {v}", S::NAME);
        // Inside extensions and digests too.
        let mut ext = Vec::new();
        ext.extend(vec![0u8; width]);
        ext.extend(&bytes);
        ext.extend(vec![0u8; width * 8]);
        assert_eq!(
            Reader::<S>::new(&ext).digest(),
            Err(DecodeError::NonCanonical)
        );
    }
    // p − 1 is canonical.
    let bytes = (p - 1).to_le_bytes()[..width].to_vec();
    assert_eq!(Reader::<S>::new(&bytes).elem(), Ok(S::F::NEG_ONE));
    // A truncated element.
    assert_eq!(
        Reader::<S>::new(&bytes[..width - 1]).elem(),
        Err(DecodeError::Eof)
    );
}

#[test]
fn rejects_noncanonical_element() {
    noncanonical::<GlP2>();
    noncanonical::<GlRpo>();
    noncanonical::<KbP2>();
    noncanonical::<KbRpo>();
    // Goldilocks p and KoalaBear p by value.
    let gl_p: u64 = 0xffff_ffff_0000_0001;
    assert_eq!(
        Reader::<GlP2>::new(&gl_p.to_le_bytes()).elem(),
        Err(DecodeError::NonCanonical)
    );
    let kb_p: u32 = 0x7f00_0001;
    assert_eq!(
        Reader::<KbP2>::new(&kb_p.to_le_bytes()).elem(),
        Err(DecodeError::NonCanonical)
    );
}

#[test]
fn rejects_nonminimal_leb128() {
    let cases: [(&[u8], DecodeError); 8] = [
        (&[0x80, 0x00], DecodeError::NonMinimal),
        (&[0x81, 0x00], DecodeError::NonMinimal),
        (&[0xff, 0x80, 0x00], DecodeError::NonMinimal),
        (&[0x80], DecodeError::Eof),
        (&[], DecodeError::Eof),
        // 2^64: the tenth byte carries bit 64.
        (
            &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02],
            DecodeError::Overflow,
        ),
        // Eleven bytes.
        (
            &[
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x81, 0x00,
            ],
            DecodeError::Overflow,
        ),
        (
            &[
                0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01,
            ],
            DecodeError::Overflow,
        ),
    ];
    for (bytes, err) in cases {
        assert_eq!(
            Reader::<GlP2>::new(bytes).len_minimal(),
            Err(err),
            "{bytes:x?}"
        );
    }
}

#[test]
fn rejects_counts_above_the_configuration() {
    let mut w = Writer::<KbP2>::new();
    w.len(41);
    let bytes = w.finish();
    assert_eq!(Reader::<KbP2>::new(&bytes).count(41), Ok(41));
    assert_eq!(
        Reader::<KbP2>::new(&bytes).count(40),
        Err(DecodeError::TooLong)
    );

    // An opening with more leaves or siblings than the bounds.
    let mut rng = StdRng::seed_from_u64(5);
    let opening = MultiOpening::<GlP2> {
        rows: (0..3).map(|_| elems(&mut rng, 4)).collect(),
        salts: (0..3).map(|_| elems(&mut rng, 3)).collect(),
        siblings: (0..5).map(|_| Digest(elems(&mut rng, 4))).collect(),
    };
    let mut w = Writer::<GlP2>::new();
    w.opening(&opening);
    let bytes = w.finish();
    assert_eq!(
        Reader::<GlP2>::new(&bytes).opening(4, 3, 2, 5),
        Err(DecodeError::TooLong)
    );
    assert_eq!(
        Reader::<GlP2>::new(&bytes).opening(4, 3, 3, 4),
        Err(DecodeError::TooLong)
    );
    // A huge count is refused before anything is allocated.
    let mut w = Writer::<GlP2>::new();
    w.len(u64::MAX);
    let bytes = w.finish();
    assert_eq!(
        Reader::<GlP2>::new(&bytes).opening(4, 3, usize::MAX, usize::MAX),
        Err(DecodeError::Eof)
    );
    assert_eq!(
        Reader::<GlP2>::new(&bytes).elems(usize::MAX),
        Err(DecodeError::Eof)
    );
}

/// A leaf whose byte size overflows (`leaf_len` and `salt_elems` from the
/// configuration) is refused as too long, not reported as the end of the
/// proof.
#[test]
fn per_leaf_overflow_is_not_eof() {
    let mut w = Writer::<GlP2>::new();
    w.len(1);
    w.elem(Goldilocks::ONE);
    let bytes = w.finish();
    for (leaf_len, salt_elems) in [(usize::MAX, 1), (usize::MAX / 8 + 1, 0), (1, usize::MAX)] {
        assert_eq!(
            Reader::<GlP2>::new(&bytes).opening(leaf_len, salt_elems, 4, 4),
            Err(DecodeError::TooLong),
            "leaf of {leaf_len} elements and {salt_elems} salt elements"
        );
    }
    // A leaf that fits but is not in the bytes is still the end of the proof.
    assert_eq!(
        Reader::<GlP2>::new(&bytes).opening(2, 0, 4, 4),
        Err(DecodeError::Eof)
    );
}
