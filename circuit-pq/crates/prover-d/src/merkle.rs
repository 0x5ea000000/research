//! Merkle trees over BLAKE3 and their multi-openings.
//!
//! A leaf is the keyed BLAKE3 hash of its elements' `K` coordinates, 8 bytes
//! each little-endian; a node is the keyed BLAKE3 hash of its two children
//! (64 bytes, one compression). Leaves and nodes use different keys, both
//! derived from fixed context strings. The commitment is the root.
//!
//! Hiding comes from the leaves' contents: [`crate::stage`] ends every leaf
//! with `salt_elems` uniform `K` elements, by the salt rule `64·salt_elems ≥
//! 128 + log2 L` of spec §1.5 ([`crate::config::Refusal::Salt`]).
//!
//! A multi-opening of the sorted, distinct leaves `x_1 < … < x_t` is their
//! contents and the minimal sibling set, level by level from the leaves, in
//! increasing order of index within a level: the siblings a verifier cannot
//! compute from the opened leaves.

use core::fmt;
use std::sync::OnceLock;

use blake3::platform::words_from_le_bytes_32;
use p3_blake3::{LANES, compress_raw_packed};
use rayon::prelude::*;

use crate::field::K;

/// A digest.
pub type Hash = [u8; 32];

fn key(which: usize) -> &'static Hash {
    static KEYS: OnceLock<[Hash; 2]> = OnceLock::new();
    &KEYS.get_or_init(|| {
        [
            blake3::derive_key("logos prover-d v0 merkle leaf", b""),
            blake3::derive_key("logos prover-d v0 merkle node", b""),
        ]
    })[which]
}

/// The hash of a leaf.
pub fn leaf_hash(elems: &[K]) -> Hash {
    let mut h = blake3::Hasher::new_keyed(key(0));
    for e in elems {
        h.update(&e.to_bits().to_le_bytes());
    }
    *h.finalize().as_bytes()
}

fn node_hash(l: &Hash, r: &Hash) -> Hash {
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(l);
    buf[32..].copy_from_slice(r);
    *blake3::keyed_hash(key(1), &buf).as_bytes()
}

/// BLAKE3's flags of a keyed chunk: its first block, its last, the root, the
/// mode.
const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 2;
const ROOT: u32 = 8;
const KEYED_HASH: u32 = 16;

/// The bytes of a BLAKE3 chunk.
const CHUNK: usize = 1024;

/// `keyed_hash(key, message)` of [`LANES`] messages of `len` bytes, at least
/// one and at most [`CHUNK`], one vector lane each: `word(l, w)` is word `w`
/// of message `l`, for `w < len / 4` (`len` is a multiple of 4).
#[inline(always)]
fn keyed_hashes(key: &Hash, len: usize, word: impl Fn(usize, usize) -> u32, out: &mut [Hash]) {
    let mut cv: [[u32; LANES]; 8] = words_from_le_bytes_32(key).map(|w| [w; LANES]);
    let blocks = len.div_ceil(64);
    for block in 0..blocks {
        let words = (len / 4 - 16 * block).min(16);
        let mut message = [[0u32; LANES]; 16];
        for (w, lanes) in message[..words].iter_mut().enumerate() {
            for (l, x) in lanes.iter_mut().enumerate() {
                *x = word(l, 16 * block + w);
            }
        }
        let mut flags = KEYED_HASH;
        if block == 0 {
            flags |= CHUNK_START;
        }
        if block + 1 == blocks {
            flags |= CHUNK_END | ROOT;
        }
        cv = compress_raw_packed(&cv, &message, &[0, 0, 4 * words as u32, flags]);
    }
    for (l, hash) in out.iter_mut().enumerate() {
        for (bytes, w) in hash.chunks_exact_mut(4).zip(&cv) {
            bytes.copy_from_slice(&w[l].to_le_bytes());
        }
    }
}

/// The hashes of the leaves, `width` elements each.
fn leaf_hashes(leaves: &[K], width: usize) -> Vec<Hash> {
    let mut out = vec![[0; 32]; leaves.len() / width];
    let batches = out
        .par_chunks_mut(LANES)
        .zip(leaves.par_chunks(LANES * width));
    batches.for_each(|(out, leaves)| {
        if out.len() == LANES && 8 * width <= CHUNK {
            let word =
                |l: usize, w: usize| (leaves[l * width + w / 2].to_bits() >> (32 * (w % 2))) as u32;
            keyed_hashes(key(0), 8 * width, word, out);
        } else {
            for (hash, leaf) in out.iter_mut().zip(leaves.chunks(width)) {
                *hash = leaf_hash(leaf);
            }
        }
    });
    out
}

/// The level above `level`.
fn parents_of(level: &[Hash]) -> Vec<Hash> {
    let mut out = vec![[0; 32]; level.len() / 2];
    let batches = out.par_chunks_mut(LANES).zip(level.par_chunks(2 * LANES));
    batches.with_min_len(4).for_each(|(out, children)| {
        if out.len() == LANES {
            let word = |l: usize, w: usize| {
                let child = &children[2 * l + w / 8];
                u32::from_le_bytes(child[4 * (w % 8)..][..4].try_into().expect("4 bytes"))
            };
            keyed_hashes(key(1), 64, word, out);
        } else {
            for (hash, pair) in out.iter_mut().zip(children.chunks(2)) {
                *hash = node_hash(&pair[0], &pair[1]);
            }
        }
    });
    out
}

/// A tree with its leaves: `levels[0]` the leaf hashes, the last level the
/// root.
pub struct Tree {
    leaves: Vec<K>,
    width: usize,
    levels: Vec<Vec<Hash>>,
}

/// The opened leaves' contents and the sibling hashes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    /// Per opened leaf, its elements.
    pub leaves: Vec<Vec<K>>,
    /// The sibling set, in the order above.
    pub siblings: Vec<Hash>,
}

/// Why an opening is rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MerkleError {
    /// Not one opened leaf per distinct index, or a leaf of the wrong length.
    Shape,
    /// Too few or too many siblings.
    Siblings,
    /// The recomputed root differs.
    Root,
}

impl fmt::Display for MerkleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Shape => "a leaf count or length is not the configuration's",
            Self::Siblings => "too few or too many siblings",
            Self::Root => "the root differs",
        })
    }
}

impl std::error::Error for MerkleError {}

impl Tree {
    /// The tree over `leaves`, `width` elements each.
    ///
    /// # Panics
    ///
    /// Unless their number is a power of two.
    pub fn new(leaves: Vec<K>, width: usize) -> Tree {
        assert!((leaves.len() / width).is_power_of_two() && leaves.len().is_multiple_of(width));
        let mut levels = vec![leaf_hashes(&leaves, width)];
        while levels[levels.len() - 1].len() > 1 {
            levels.push(parents_of(&levels[levels.len() - 1]));
        }
        Tree {
            leaves,
            width,
            levels,
        }
    }

    /// The elements of leaf `x`.
    pub fn leaf(&self, x: usize) -> &[K] {
        &self.leaves[x * self.width..][..self.width]
    }

    /// The root.
    pub fn root(&self) -> Hash {
        self.levels.last().unwrap()[0]
    }

    /// The siblings of the sorted, distinct `indices`.
    pub fn siblings(&self, indices: &[usize]) -> Vec<Hash> {
        let mut known = indices.to_vec();
        let mut out = Vec::new();
        for level in &self.levels[..self.levels.len() - 1] {
            for (s, _) in missing_siblings(&known) {
                out.push(level[s]);
            }
            known = parents(&known);
        }
        out
    }
}

/// For each known index whose sibling is not known, `(sibling, position in
/// known)`, in order.
fn missing_siblings(known: &[usize]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < known.len() {
        let x = known[i];
        if x.is_multiple_of(2) && known.get(i + 1) == Some(&(x + 1)) {
            i += 2;
        } else {
            out.push((x ^ 1, i));
            i += 1;
        }
    }
    out
}

fn parents(known: &[usize]) -> Vec<usize> {
    let mut p: Vec<usize> = known.iter().map(|x| x / 2).collect();
    p.dedup();
    p
}

/// Checks `opening` of the sorted, distinct `indices` against `root`, for a
/// tree of `depth` levels above its leaves whose leaves hold `leaf_len`
/// elements.
///
/// # Errors
///
/// A [`MerkleError`].
pub fn verify(
    root: &Hash,
    depth: usize,
    leaf_len: usize,
    indices: &[usize],
    opening: &Opening,
) -> Result<(), MerkleError> {
    if opening.leaves.len() != indices.len() || opening.leaves.iter().any(|l| l.len() != leaf_len) {
        return Err(MerkleError::Shape);
    }
    let mut known: Vec<(usize, Hash)> = indices
        .iter()
        .zip(&opening.leaves)
        .map(|(&x, l)| (x, leaf_hash(l)))
        .collect();
    let mut sib = opening.siblings.iter();
    for _ in 0..depth {
        let idx: Vec<usize> = known.iter().map(|k| k.0).collect();
        let missing = missing_siblings(&idx);
        let mut m = missing.iter().peekable();
        let mut next = Vec::with_capacity(known.len());
        let mut i = 0;
        while i < known.len() {
            let (x, h) = known[i];
            let (l, r) = if m.peek().is_some_and(|&&(_, at)| at == i) {
                m.next();
                let s = sib.next().ok_or(MerkleError::Siblings)?;
                i += 1;
                if x % 2 == 0 { (h, *s) } else { (*s, h) }
            } else {
                // x even and x + 1 known.
                let r = known[i + 1].1;
                i += 2;
                (h, r)
            };
            next.push((x / 2, node_hash(&l, &r)));
        }
        known = next;
    }
    if sib.next().is_some() {
        return Err(MerkleError::Siblings);
    }
    if known.len() == 1 && known[0].1 == *root {
        Ok(())
    } else {
        Err(MerkleError::Root)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn openings_verify_and_tampering_fails() {
        let leaves: Vec<K> = (0..32u64).flat_map(|i| [i, i * i]).map(K::new).collect();
        let tree = Tree::new(leaves, 2);
        for idx in [
            vec![0],
            vec![31],
            vec![0, 1],
            vec![3, 4, 5, 17, 30, 31],
            (0..32).collect(),
        ] {
            let opening = Opening {
                leaves: idx.iter().map(|&i| tree.leaf(i).to_vec()).collect(),
                siblings: tree.siblings(&idx),
            };
            assert_eq!(verify(&tree.root(), 5, 2, &idx, &opening), Ok(()));
            let mut bad = opening.clone();
            bad.leaves[0][1] = K::new(99);
            assert_eq!(
                verify(&tree.root(), 5, 2, &idx, &bad),
                Err(MerkleError::Root)
            );
            let mut bad = opening.clone();
            bad.siblings.push([0; 32]);
            assert_eq!(
                verify(&tree.root(), 5, 2, &idx, &bad),
                Err(MerkleError::Siblings)
            );
            if !opening.siblings.is_empty() {
                let mut bad = opening.clone();
                bad.siblings.pop();
                assert_eq!(
                    verify(&tree.root(), 5, 2, &idx, &bad),
                    Err(MerkleError::Siblings)
                );
            }
        }
    }

    /// The hashes made a register at a time are the `blake3` crate's, for
    /// leaves around one block, one chunk and more than a chunk.
    #[test]
    fn trees_match_single_hashes() {
        for width in [1, 7, 8, 9, 67, 128, 129] {
            for log_leaves in [0, 3, 7] {
                let leaves: Vec<K> = (0..(width as u64) << log_leaves)
                    .map(|i| K::new(i.wrapping_mul(0x9e37_79b9_7f4a_7c15)))
                    .collect();
                let mut level: Vec<Hash> = leaves.chunks(width).map(leaf_hash).collect();
                let tree = Tree::new(leaves, width);
                for got in &tree.levels {
                    assert_eq!(*got, level, "width {width}");
                    level = level
                        .chunks(2)
                        .map(|p| node_hash(&p[0], &p[p.len() - 1]))
                        .collect();
                }
            }
        }
    }
}
