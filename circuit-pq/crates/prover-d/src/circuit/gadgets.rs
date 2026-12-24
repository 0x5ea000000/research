//! The gadgets the statements share: every ledger hash as copies of the two
//! repeated blocks ([`crate::circuit::blocks`]), the Merkle path, the digest's
//! integer and the lottery threshold.

use blake3::platform::{Platform, le_bytes_from_words_32, words_from_le_bytes_32};

use crate::circuit::blake3::{
    CHUNK_END, CHUNK_START, DERIVE_KEY_MATERIAL, ROOT, compress_words, derive_key,
};
use crate::circuit::native::{Digest, context, node};
use crate::circuit::r1cs::{Bits, BlockRec, Lc, R1cs, bits_bytes, bytes_bits, constant, zero};

fn cat(parts: &[&Bits]) -> Bits {
    parts.iter().flat_map(|p| p.iter().cloned()).collect()
}

/// `hash(DST, parts)` = `derive_key(context(DST), parts)`, every compression
/// a copy of the block `blake3` ([`compression`]).
pub(crate) fn hash(cs: &mut R1cs, dst: &str, parts: &[&Bits]) -> Bits {
    let material = cat(parts);
    let key = blake3::hazmat::hash_derive_key_context(&context(dst));
    let mut cv: Bits = bytes_bits(&key).into_iter().map(constant).collect();
    let blocks = material.len().div_ceil(512).max(1);
    for j in 0..blocks {
        let end = (512 * (j + 1)).min(material.len());
        let mut block: Bits = material[512 * j..end].to_vec();
        block.resize(512, zero());
        let mut flags = DERIVE_KEY_MATERIAL;
        if j == 0 {
            flags |= CHUNK_START;
        }
        if j + 1 == blocks {
            flags |= CHUNK_END | ROOT;
        }
        cv = compression(cs, &cv, &block, ((end - 512 * j) / 8) as u32, flags);
    }
    cv
}

/// One BLAKE3 compression in generic form, as a copy of the block `blake3`
/// (counter 0): its output (256 bits, allocated first so that it is a
/// 256-aligned group), then local copies of the chaining value, the block
/// and the low 7 bits of the length and flags words, bound to the actual
/// inputs (constant or not) by rows outside the block. Every copy then has
/// the same rows on its own variables. Returns the output variables.
fn compression(cs: &mut R1cs, cv: &[Lc], block: &[Lc], len: u32, flags: u32) -> Bits {
    assert!(len < 128 && flags < 128);
    let bits7 = |w: u32| (0..7).map(move |i| w >> i & 1 == 1);
    let (v0, _) = cs.mark();
    let out = cs.alloc_bits(vec![false; 256]);
    let (cv_v, block_v) = (cs.value_bits(cv), cs.value_bits(block));
    let cv_l = cs.alloc_bits(cv_v);
    let block_l = cs.alloc_bits(block_v);
    let len_l = cs.alloc_bits(bits7(len));
    let flags_l = cs.alloc_bits(bits7(flags));
    cs.scope("blake3-in", |cs| {
        cs.assert_eq_bits(&cv_l, cv);
        cs.assert_eq_bits(&block_l, block);
        cs.assert_eq_bits(&len_l, &bits7(len).map(constant).collect::<Bits>());
        cs.assert_eq_bits(&flags_l, &bits7(flags).map(constant).collect::<Bits>());
    });
    let (_, r0) = cs.mark();
    let word = |low: &Bits| -> Bits {
        low.iter()
            .cloned()
            .chain(core::iter::repeat_n(zero(), 25))
            .collect()
    };
    let words = [
        vec![zero(); 32],
        vec![zero(); 32],
        word(&len_l),
        word(&flags_l),
    ];
    let h = compress_words(cs, &cv_l, &block_l, words);
    materialize(cs, &out, &h[..256]);
    let (v1, r1) = cs.mark();
    cs.blocks.push(BlockRec {
        ty: "blake3",
        vars: v0..v1,
        rows: r0..r1,
        groups: Vec::new(),
    });
    out
}

/// `out = h`, `out` allocated ahead of its value.
fn materialize(cs: &mut R1cs, out: &Bits, h: &[Lc]) {
    cs.scope("blake3-out", |cs| {
        for (o, x) in out.iter().zip(h) {
            let v = cs.eval(x);
            cs.set(o, v);
            cs.assert_eq(o, x);
        }
    });
}

/// Spec §3.1: per level one copy of the block `merkle-node`: its output
/// (allocated first), the sibling (a witness input), the swap and the
/// compression keyed by `MERKLE_NODE_V1`. The running digest (the previous
/// output) and the selector are external groups, so consecutive levels
/// share variables and no row binds them.
pub(crate) fn path_root(cs: &mut R1cs, leaf: &Bits, nodes: &[Digest], sel: &[Lc]) -> Bits {
    let mut acc = leaf.clone();
    for (n, s) in nodes.iter().zip(sel) {
        let (v0, _) = cs.mark();
        let out = cs.alloc_bits(vec![false; 256]);
        let sib = cs.scope("witness", |cs| cs.alloc_bits(bytes_bits(n)));
        let (_, r0) = cs.mark();
        let (l, r) = cs.scope("merkle-mux", |cs| cs.swap(s, &acc, &sib));
        let h = derive_key(cs, &context("MERKLE_NODE_V1"), &cat(&[&l, &r]));
        materialize(cs, &out, &h);
        let (v1, r1) = cs.mark();
        let single = |x: &Lc| {
            assert_eq!(x.len(), 1, "a group variable");
            x[0]
        };
        let groups = vec![acc.iter().map(single).collect(), vec![single(s)]];
        cs.blocks.push(BlockRec {
            ty: "merkle-node",
            vars: v0..v1,
            rows: r0..r1,
            groups,
        });
        acc = out;
    }
    acc
}

/// The output of a copy of block `ty` outside the circuit, from its inputs'
/// values: `own` starts with the copy's own variables in the order that
/// [`compression`] or [`path_root`] allocates them, `groups` are the external
/// ones it records.
pub(crate) fn block_output(ty: &str, own: &[bool], groups: &[&[bool]]) -> Digest {
    let digest = |bits: &[bool]| -> Digest { bits_bytes(bits).try_into().expect("256 bits") };
    let first = digest(&own[256..512]);
    match (ty, groups) {
        ("blake3", _) => {
            let block = bits_bytes(&own[512..1024]).try_into().expect("512 bits");
            let bits7 = |at: usize| {
                own[at..at + 7]
                    .iter()
                    .rev()
                    .fold(0, |x, &b| x << 1 | u8::from(b))
            };
            let mut cv = words_from_le_bytes_32(&first);
            Platform::detect().compress_in_place(&mut cv, &block, bits7(1024), 0, bits7(1031));
            le_bytes_from_words_32(&cv)
        }
        ("merkle-node", [running, selector]) => match selector[0] {
            false => node(&digest(running), &first),
            true => node(&first, &digest(running)),
        },
        _ => panic!("no block {ty} with {} external groups", groups.len()),
    }
}

/// Digest order (§2.3 in bytes): byte 0 most significant, so the big-endian
/// integer's bits, least significant first.
pub(crate) fn be_int(d: &Bits) -> Bits {
    (0..256)
        .map(|i| d[8 * (31 - i / 8) + i % 8].clone())
        .collect()
}

/// The lottery threshold `v·(t0 + t1·v) mod 2^256` (spec §4.2).
pub(crate) fn threshold(cs: &mut R1cs, t0: &Bits, t1: &Bits, value: &Bits) -> Bits {
    let t1v = cs.scope("lottery-mul", |cs| cs.mul_trunc(t1, value));
    let u = cs.scope("lottery-add", |cs| cs.add(t0, &t1v));
    cs.scope("lottery-mul", |cs| cs.mul_trunc(&u, value))
}
