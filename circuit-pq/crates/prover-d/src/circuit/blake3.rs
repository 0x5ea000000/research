//! BLAKE3 in bit R1CS: the compression function and the single-chunk
//! `derive_key` hash every ledger derivation uses.
//!
//! Cost of one compression with every input a variable: 7 rounds × 8 `G`,
//! each `G` two three-input adds (`add3`, 61 constraints) and two two-input
//! adds (`add`, 31): 56 × 184 = 10,304 constraints and as many witness bits
//! (one sum bit per constraint). XOR, rotations and the output feed-forward
//! are linear and free. The IV words are always constant and fold 6 carries
//! (10,298 for a compression of variable chaining value and block); a constant
//! key (every `derive_key` here) and zero padding fold more of round 1. The
//! sum bits 0 (and 1 of `add3`) stay linear and grow through the rounds;
//! [`R1cs::compact`](crate::circuit::r1cs::R1cs::compact) materializes those past
//! 32 terms, about 170 linear rows per compression.

use crate::circuit::r1cs::{Bits, Lc, R1cs, constant, xor};

/// BLAKE3's initial state.
pub const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
/// The flag of a chunk's first block.
pub const CHUNK_START: u32 = 1;
/// The flag of a chunk's last block.
pub const CHUNK_END: u32 = 2;
/// The flag of the root compression.
pub const ROOT: u32 = 8;
/// The flag of `derive_key`'s second pass.
pub const DERIVE_KEY_MATERIAL: u32 = 64;

fn const_word(w: u32) -> Bits {
    (0..32).map(|i| constant((w >> i) & 1 == 1)).collect()
}

/// `rotr(w, n)`: bit `i` of the result is bit `i + n mod 32` of `w`.
fn rotr(w: &[Lc], n: usize) -> Bits {
    (0..32).map(|i| w[(i + n) % 32].clone()).collect()
}

fn xor_word(a: &[Lc], b: &[Lc]) -> Bits {
    a.iter().zip(b).map(|(x, y)| xor(x, y)).collect()
}

#[allow(clippy::too_many_arguments)]
fn g(cs: &mut R1cs, v: &mut [Bits], a: usize, b: usize, c: usize, d: usize, mx: &[Lc], my: &[Lc]) {
    v[a] = cs.add3(&v[a], &v[b], mx);
    v[d] = rotr(&xor_word(&v[d], &v[a]), 16);
    v[c] = cs.add(&v[c], &v[d]);
    v[b] = rotr(&xor_word(&v[b], &v[c]), 12);
    v[a] = cs.add3(&v[a], &v[b], my);
    v[d] = rotr(&xor_word(&v[d], &v[a]), 8);
    v[c] = cs.add(&v[c], &v[d]);
    v[b] = rotr(&xor_word(&v[b], &v[c]), 7);
}

/// The BLAKE3 compression function on a 256-bit chaining value and a 512-bit
/// block (both little-endian words, bits as [`crate::circuit::r1cs::bytes_bits`]).
/// Returns all 512 output bits (the extended output); the hash output and the
/// next chaining value are the first 256.
pub fn compress(
    cs: &mut R1cs,
    cv: &[Lc],
    block: &[Lc],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> Bits {
    let words = [
        const_word(counter as u32),
        const_word((counter >> 32) as u32),
        const_word(block_len),
        const_word(flags),
    ];
    compress_words(cs, cv, block, words)
}

/// [`compress`] with the state words 12–15 (counter low and high, block
/// length, flags) given as bits, constant or not.
pub fn compress_words(cs: &mut R1cs, cv: &[Lc], block: &[Lc], words: [Bits; 4]) -> Bits {
    assert!(cv.len() == 256 && block.len() == 512 && words.iter().all(|w| w.len() == 32));
    cs.scope("blake3", |cs| {
        let cvw: Vec<Bits> = cv.chunks(32).map(<[Lc]>::to_vec).collect();
        let mut m: Vec<Bits> = block.chunks(32).map(<[Lc]>::to_vec).collect();
        let mut v: Vec<Bits> = cvw.clone();
        v.extend(IV[..4].iter().map(|&w| const_word(w)));
        v.extend(words);
        for r in 0..7 {
            g(cs, &mut v, 0, 4, 8, 12, &m[0], &m[1]);
            g(cs, &mut v, 1, 5, 9, 13, &m[2], &m[3]);
            g(cs, &mut v, 2, 6, 10, 14, &m[4], &m[5]);
            g(cs, &mut v, 3, 7, 11, 15, &m[6], &m[7]);
            g(cs, &mut v, 0, 5, 10, 15, &m[8], &m[9]);
            g(cs, &mut v, 1, 6, 11, 12, &m[10], &m[11]);
            g(cs, &mut v, 2, 7, 8, 13, &m[12], &m[13]);
            g(cs, &mut v, 3, 4, 9, 14, &m[14], &m[15]);
            if r < 6 {
                m = MSG_PERMUTATION.iter().map(|&i| m[i].clone()).collect();
            }
        }
        let mut out = Vec::with_capacity(512);
        for i in 0..8 {
            out.extend(xor_word(&v[i], &v[i + 8]));
        }
        for i in 0..8 {
            out.extend(xor_word(&v[i + 8], &cvw[i]));
        }
        out
    })
}

/// `blake3::derive_key(context, material)` for material of whole bytes, at
/// most one chunk (1024 bytes): `⌈len/64⌉` compressions (at least one) keyed
/// by the context key, a constant computed outside the circuit.
pub fn derive_key(cs: &mut R1cs, context: &str, material: &[Lc]) -> Bits {
    assert!(material.len().is_multiple_of(8) && material.len() <= 8 * 1024);
    let key = blake3::hazmat::hash_derive_key_context(context);
    let mut cv: Bits = crate::circuit::r1cs::bytes_bits(&key)
        .into_iter()
        .map(constant)
        .collect();
    let len = material.len() / 8;
    let blocks = len.div_ceil(64).max(1);
    for j in 0..blocks {
        let start = 512 * j;
        let end = (start + 512).min(material.len());
        let mut block: Bits = material[start..end].to_vec();
        block.resize(512, Vec::new());
        let mut flags = DERIVE_KEY_MATERIAL;
        if j == 0 {
            flags |= CHUNK_START;
        }
        if j + 1 == blocks {
            flags |= CHUNK_END | ROOT;
        }
        let out = compress(cs, &cv, &block, 0, ((end - start) / 8) as u32, flags);
        cv = out[..256].to_vec();
    }
    cv
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::r1cs::{bits_bytes, bytes_bits};
    use rand::rngs::StdRng;
    use rand::{Rng, RngExt, SeedableRng};

    fn oracle(cv: &[u8; 32], block: &[u8; 64], counter: u64, len: u8, flags: u8) -> [u8; 64] {
        let cvw = blake3::platform::words_from_le_bytes_32(cv);
        blake3::platform::Platform::portable().compress_xof(&cvw, block, len, counter, flags)
    }

    /// A compression with every input a witness variable, its outputs bound to
    /// public inputs `out`.
    fn bound(
        cv: &[u8; 32],
        block: &[u8; 64],
        counter: u64,
        len: u8,
        flags: u8,
        out: &[u8; 64],
    ) -> R1cs {
        let mut cs = R1cs::new(true);
        let cvb = cs.alloc_bits(bytes_bits(cv));
        let bb = cs.alloc_bits(bytes_bits(block));
        let o = compress(&mut cs, &cvb, &bb, counter, len as u32, flags as u32);
        let pubo = cs.input_bits(bytes_bits(out));
        cs.assert_eq_bits(&o, &pubo);
        cs
    }

    #[test]
    fn compression_matches_blake3_on_random_inputs() {
        let mut rng = StdRng::seed_from_u64(7);
        for _ in 0..20 {
            let (mut cv, mut block) = ([0u8; 32], [0u8; 64]);
            rng.fill_bytes(&mut cv);
            rng.fill_bytes(&mut block);
            let (counter, len, flags) = (
                rng.random::<u64>(),
                rng.random_range(0..=64u8),
                rng.random::<u8>(),
            );
            let mut cs = R1cs::new(false);
            let cvb = cs.alloc_bits(bytes_bits(&cv));
            let bb = cs.alloc_bits(bytes_bits(&block));
            let o = compress(&mut cs, &cvb, &bb, counter, len as u32, flags as u32);
            assert_eq!(
                bits_bytes(&cs.value_bits(&o)),
                oracle(&cv, &block, counter, len, flags)
            );
            assert!(cs.is_satisfied());
        }
    }

    #[test]
    fn derive_key_matches_blake3() {
        let mut rng = StdRng::seed_from_u64(8);
        for len in [0usize, 8, 32, 40, 63, 64, 65, 72, 104, 128, 200] {
            let mut msg = vec![0u8; len];
            rng.fill_bytes(&mut msg);
            let mut cs = R1cs::new(false);
            let m = cs.alloc_bits(bytes_bits(&msg));
            let h = derive_key(&mut cs, "prover-d test context", &m);
            assert_eq!(
                bits_bytes(&cs.value_bits(&h)),
                blake3::derive_key("prover-d test context", &msg)
            );
            assert!(cs.is_satisfied());
        }
    }

    #[test]
    fn generic_compression_cost() {
        let mut cs = R1cs::new(false);
        let cvb = cs.alloc_bits(vec![true; 256]);
        let bb = cs.alloc_bits(vec![true; 512]);
        compress(&mut cs, &cvb, &bb, 1, 64, 11);
        // 56 × 184 = 10,304, less 6 carries that the constant IV words fold,
        // plus the rows that materialize long linear combinations (~170).
        assert_eq!(cs.num_constraints() - cs.compactions, 10_298);
        assert!(cs.compactions < 200);
        assert_eq!(cs.num_witness() - 768, cs.num_constraints());
    }

    /// Every single flipped output bit is rejected, and so is every flipped
    /// variable of a sample of the internal ones.
    #[test]
    fn rejects_any_single_flipped_bit() {
        let mut rng = StdRng::seed_from_u64(9);
        let (mut cv, mut block) = ([0u8; 32], [0u8; 64]);
        rng.fill_bytes(&mut cv);
        rng.fill_bytes(&mut block);
        let out = oracle(&cv, &block, 5, 64, 3);
        let cs = bound(&cv, &block, 5, 64, 3, &out);
        let z = cs.assignment().to_vec();
        assert_eq!(cs.check(&z), Ok(()));
        let n = z.len();
        // The 512 public output bits are the last variables.
        let internal = 1 + 768..n - 512;
        let sample: Vec<usize> = (0..300)
            .map(|_| rng.random_range(internal.clone()))
            .collect();
        for i in (n - 512..n).chain(sample) {
            let mut zz = z.clone();
            zz[i] = !zz[i];
            assert!(cs.check(&zz).is_err(), "flip of variable {i} accepted");
        }
    }
}
