//! Salted Merkle commitments with caps and pruned multi-openings (spec
//! §12.3), over the proof hash of §1.5: leaves are the proof-leaf sponge
//! (capacity `[len, tag(PROOF_LEAF_V1)]`), nodes the proof compression
//! (Jive_2 with lane `2D` set to `1`). The prover hashes leaves and nodes on
//! the field's packing ([`Suite::proof_permute_packed`]), in parallel with the
//! `parallel` feature; the result equals the scalar references
//! `pq_primitives::{proof_leaf_hash, proof_compress}` bit for bit, whatever
//! the thread count. The verifier uses the references themselves.
//!
//! **Leaf numbering.** §12.3 numbers leaves in natural domain order (leaf
//! `i` holds the point `s·ω^i`; coset leaf `j` holds at position `u` the row
//! `j + rev_s(u)·N/a` of the natural order, `a = 2^s`). [`commit`] takes the
//! matrices in the NTT's stored order (bit-reversed rows, as
//! [`crate::ntt`] returns them, `N = 2^m` rows) and maps:
//!
//! - single-row leaf `i` = stored row `rev_m(i)`;
//! - coset leaf `j` = the stored chunk `rev_{m−s}(j)`, i.e. stored rows
//!   `a·rev_{m−s}(j) … a·rev_{m−s}(j) + a − 1`, whose order inside the chunk
//!   is already §12.3's position order (`rev_m(j + rev_s(u)·2^{m−s}) =
//!   a·rev_{m−s}(j) + u`).
//!
//! The single-row case is the coset case with `a = 1`. [`Tree::open`],
//! [`verify_opening`] and the salts use §12.3's (natural) leaf indices: salt
//! row `j` is leaf `j`'s salt, drawn leaf by leaf in index order (§12.5).
//!
//! An extension matrix is committed as its base coordinates
//! ([`crate::mat::flatten_ext`]); widths are in base elements per row.

use core::borrow::Borrow;
use core::fmt;
use std::sync::Arc;

use p3_field::{Field, PackedValue, PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use pq_primitives::{Digest, Dst, Suite, dst_tag, proof_compress, proof_leaf_hash, proof_rate};

use crate::Mat;

/// A Merkle cap: the `2^{c'}` nodes of level `log2 L − c'` in index order,
/// `c' = min(c, log2 L)` (the root alone at `c' = 0`).
pub type Cap<S> = Vec<Digest<<S as Suite>::F>>;

type Packed<S> = <<S as Suite>::F as Field>::Packing;

/// Leaves (or parents) hashed by one task: a multiple of every packing width.
const TASK: usize = 64;

/// The reversal of the low `bits` bits of `i`.
fn rev(i: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        i.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// Appends leaf `j`'s contents (without salt) to `buf`: for each position
/// `u`, each matrix's stored row `a·rev_{m−s}(j) + u`, in matrix order.
fn contents<F: Copy, M: Borrow<Mat<F>>>(
    mats: &[M],
    log_rows: usize,
    log_arity: usize,
    j: usize,
    buf: &mut Vec<F>,
) {
    let a = 1usize << log_arity;
    let first = a * rev(j, log_rows - log_arity);
    for r in first..first + a {
        for m in mats {
            let m = m.borrow();
            buf.extend_from_slice(&m.values[r * m.width..(r + 1) * m.width]);
        }
    }
}

/// Runs `f(task, chunk)` over the `chunk`-sized pieces of `out`, in parallel
/// with the `parallel` feature.
fn for_each_chunk<T: Send>(out: &mut [T], chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        out.par_chunks_mut(chunk)
            .enumerate()
            .for_each(|(i, c)| f(i, c));
    }
    #[cfg(not(feature = "parallel"))]
    out.chunks_mut(chunk).enumerate().for_each(|(i, c)| f(i, c));
}

/// The proof-leaf sponge of §1.5 on `lanes` inputs of `len` elements each
/// at once (`buf` holds input `l` at `l·len …`), one per packed lane; digest
/// `l` written to `out[l·D …]`.
fn leaf_hash_packed<S: Suite>(buf: &[S::F], len: usize, tag: &[S::F], out: &mut [S::F]) {
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    let lanes = Packed::<S>::WIDTH;
    // The length is one element, as in the reference `proof_leaf_hash`.
    debug_assert!(
        (len as u64) < S::F::ORDER_U64,
        "proof-leaf sponge: input length below p"
    );
    let mut state = vec![Packed::<S>::ZERO; w];
    state[0] = Packed::<S>::from_fn(|_| S::F::from_usize(len));
    for (s, &t) in state[1..d].iter_mut().zip(tag) {
        *s = Packed::<S>::from_fn(|_| t);
    }
    if len == 0 {
        state[w - 1] = Packed::<S>::ONE;
        S::proof_permute_packed(&mut state);
    }
    let rate = proof_rate::<S>();
    for start in (0..len).step_by(rate) {
        for t in 0..rate {
            let idx = start + t;
            state[d + t] = if idx < len {
                Packed::<S>::from_fn(|l| buf[l * len + idx])
            } else {
                Packed::<S>::ZERO
            };
        }
        state[w - 1] = Packed::<S>::ONE;
        S::proof_permute_packed(&mut state);
    }
    for l in 0..lanes {
        for i in 0..d {
            out[l * d + i] = state[d + i].as_slice()[l];
        }
    }
}

/// The proof compression of §1.5 on `lanes` pairs at once: `prev` holds
/// `2·lanes` digests (pair `l` at `2l`, `2l + 1`), `out` receives `lanes`.
fn compress_packed<S: Suite>(prev: &[S::F], out: &mut [S::F]) {
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    let lanes = Packed::<S>::WIDTH;
    let mut x = vec![Packed::<S>::ZERO; w];
    for i in 0..d {
        x[i] = Packed::<S>::from_fn(|l| prev[2 * l * d + i]);
        x[d + i] = Packed::<S>::from_fn(|l| prev[(2 * l + 1) * d + i]);
    }
    x[2 * d] = Packed::<S>::ONE;
    let mut y = x.clone();
    S::proof_permute_packed(&mut y);
    for i in 0..d {
        let o = x[i] + y[i] + x[d + i] + y[d + i];
        for l in 0..lanes {
            out[l * d + i] = o.as_slice()[l];
        }
    }
}

/// Level `ℓ + 1` from level `ℓ` (flat, `D` elements per node).
fn compress_level<S: Suite>(prev: &[S::F]) -> Vec<S::F> {
    let d = S::DIGEST_LEN;
    let lanes = Packed::<S>::WIDTH;
    let mut out = vec![S::F::ZERO; prev.len() / 2];
    for_each_chunk(&mut out, TASK * d, |task, chunk| {
        let first = task * TASK;
        let parents = chunk.len() / d;
        let src = &prev[2 * first * d..2 * (first + parents) * d];
        if parents.is_multiple_of(lanes) {
            for (p, o) in src.chunks(2 * lanes * d).zip(chunk.chunks_mut(lanes * d)) {
                compress_packed::<S>(p, o);
            }
        } else {
            // Fewer parents than lanes (levels are powers of two).
            for (p, o) in src.chunks(2 * d).zip(chunk.chunks_mut(d)) {
                let digest =
                    proof_compress::<S>(&Digest(p[..d].to_vec()), &Digest(p[d..].to_vec()));
                o.copy_from_slice(&digest.0);
            }
        }
    });
    out
}

/// A committed round: the prover's data (the matrices in stored order,
/// shared with the caller, not copied; the salts; the digests of every
/// level from the leaves up to the cap).
#[derive(Clone)]
pub struct Tree<S: Suite> {
    mats: Vec<Arc<Mat<S::F>>>,
    salts: Option<Mat<S::F>>,
    log_rows: usize,
    log_arity: usize,
    cap_height: usize,
    /// `levels[ℓ]`, `ℓ = 0 … log2 L − c'`: the nodes of level `ℓ`, `D`
    /// elements each.
    levels: Vec<Vec<S::F>>,
    cap: Cap<S>,
}

/// A multi-opening (spec §12.3): the opened leaves' contents and salts in
/// index order, then the §12.3 siblings level by level. A public tree has
/// no salts (`salts` empty).
#[derive(Clone)]
pub struct MultiOpening<S: Suite> {
    /// Leaf `k`'s contents: the `a` positions' row concatenations (one row
    /// without coset leaves), base elements.
    pub rows: Vec<Vec<S::F>>,
    /// Leaf `k`'s salt (`SALT_ELEMS` elements); empty for a public tree.
    pub salts: Vec<Vec<S::F>>,
    /// The sibling digests, level by level from the leaves, in index order
    /// within a level.
    pub siblings: Vec<Digest<S::F>>,
}

// Equality and formatting without bounds on the suite marker `S` (derive
// would ask for `S: PartialEq + Debug`).
impl<S: Suite> PartialEq for MultiOpening<S> {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows && self.salts == other.salts && self.siblings == other.siblings
    }
}

impl<S: Suite> Eq for MultiOpening<S> {}

impl<S: Suite> fmt::Debug for MultiOpening<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MultiOpening")
            .field("rows", &self.rows)
            .field("salts", &self.salts)
            .field("siblings", &self.siblings)
            .finish()
    }
}

impl<S: Suite> PartialEq for Tree<S> {
    fn eq(&self, other: &Self) -> bool {
        self.mats == other.mats
            && self.salts == other.salts
            && self.log_rows == other.log_rows
            && self.log_arity == other.log_arity
            && self.cap_height == other.cap_height
            && self.levels == other.levels
            && self.cap == other.cap
    }
}

impl<S: Suite> Eq for Tree<S> {}

impl<S: Suite> fmt::Debug for Tree<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tree")
            .field("suite", &S::NAME)
            .field("log_rows", &self.log_rows)
            .field("log_arity", &self.log_arity)
            .field("cap_height", &self.cap_height)
            .field("cap", &self.cap)
            .finish_non_exhaustive()
    }
}

/// Commits `mats` (all of one height `N`, a power of two, rows in the NTT's
/// stored bit-reversed order; the tree keeps the shared matrices, it does
/// not copy them) in one tree, salted by `salts` (one row of
/// `SALT_ELEMS` per leaf, in leaf order; `None` for a public tree), with
/// the cap of height `min(cap_height, log2 L)`. `coset_leaves`: `None` for
/// one row per leaf, `Some(a)` for coset leaves of `a` rows (`a` a power of
/// two, `a ≤ N`; `Some(1)` is the same as `None`). See the module
/// documentation for the leaf numbering.
///
/// # Panics
///
/// If `mats` is empty, the heights differ or are not a power of two, the
/// arity is not a power of two at most `N`, or `salts` does not have one
/// non-empty row per leaf.
pub fn commit<S: Suite>(
    mats: &[Arc<Mat<S::F>>],
    salts: Option<Mat<S::F>>,
    cap_height: usize,
    coset_leaves: Option<usize>,
) -> (Cap<S>, Tree<S>) {
    assert!(!mats.is_empty(), "commit: at least one matrix");
    let n = mats[0].height();
    assert!(
        n.is_power_of_two(),
        "commit: height {n} is not a power of two"
    );
    assert!(
        mats.iter().all(|m| m.height() == n),
        "commit: matrices of different heights"
    );
    let a = coset_leaves.unwrap_or(1);
    assert!(
        a.is_power_of_two() && a <= n,
        "commit: coset leaves of {a} rows must be a power of two at most the height {n}"
    );
    let log_rows = n.trailing_zeros() as usize;
    let log_arity = a.trailing_zeros() as usize;
    let log_leaves = log_rows - log_arity;
    let leaves = 1usize << log_leaves;
    if let Some(s) = &salts {
        assert!(
            s.width > 0 && s.height() == leaves,
            "commit: one salt row per leaf ({leaves}), got {} rows of {}",
            s.height(),
            s.width
        );
    }
    let salt_elems = salts.as_ref().map_or(0, |s| s.width);
    let len = a * mats.iter().map(|m| m.width).sum::<usize>() + salt_elems;

    let d = S::DIGEST_LEN;
    let lanes = Packed::<S>::WIDTH;
    let tag = dst_tag::<S>(Dst::ProofLeafV1);
    let mut level0 = vec![S::F::ZERO; leaves * d];
    for_each_chunk(&mut level0, TASK * d, |task, chunk| {
        let first = task * TASK;
        let count = chunk.len() / d;
        let leaf = |j: usize, buf: &mut Vec<S::F>| {
            contents(mats, log_rows, log_arity, j, buf);
            if let Some(s) = &salts {
                buf.extend_from_slice(&s.values[j * s.width..(j + 1) * s.width]);
            }
        };
        let mut buf = Vec::with_capacity(lanes * len);
        if count.is_multiple_of(lanes) {
            for (g, out) in chunk.chunks_mut(lanes * d).enumerate() {
                buf.clear();
                for l in 0..lanes {
                    leaf(first + g * lanes + l, &mut buf);
                }
                leaf_hash_packed::<S>(&buf, len, &tag, out);
            }
        } else {
            // Fewer leaves than lanes (leaf counts are powers of two).
            for (k, out) in chunk.chunks_mut(d).enumerate() {
                buf.clear();
                leaf(first + k, &mut buf);
                out.copy_from_slice(&proof_leaf_hash::<S>(&buf).0);
            }
        }
    });

    let c = cap_height.min(log_leaves);
    let mut levels = vec![level0];
    for _ in 0..log_leaves - c {
        let next = compress_level::<S>(levels.last().expect("level 0"));
        levels.push(next);
    }
    let cap: Cap<S> = levels
        .last()
        .expect("level 0")
        .chunks(d)
        .map(|x| Digest(x.to_vec()))
        .collect();
    let tree = Tree {
        mats: mats.to_vec(),
        salts,
        log_rows,
        log_arity,
        cap_height: c,
        levels,
        cap: cap.clone(),
    };
    (cap, tree)
}

impl<S: Suite> Tree<S> {
    /// `log2 L`, the tree height (`L` leaves).
    pub fn log_leaves(&self) -> usize {
        self.log_rows - self.log_arity
    }

    /// The cap height `c' = min(c, log2 L)`.
    pub fn cap_height(&self) -> usize {
        self.cap_height
    }

    /// The cap.
    pub fn cap(&self) -> &Cap<S> {
        &self.cap
    }

    /// The committed matrices, in stored (bit-reversed) row order.
    pub fn matrices(&self) -> &[Arc<Mat<S::F>>] {
        &self.mats
    }

    /// Node `index` of level `level` (`0` the leaf digests), for levels up
    /// to the cap's, `log2 L − c'`.
    ///
    /// # Panics
    ///
    /// If the level is above the cap's or the index out of range.
    pub fn node(&self, level: usize, index: usize) -> Digest<S::F> {
        let d = S::DIGEST_LEN;
        Digest(self.levels[level][index * d..(index + 1) * d].to_vec())
    }

    /// The multi-opening of the leaves `indices` (natural leaf indices of
    /// §12.3, sorted and deduplicated here): their contents and salts in
    /// index order, then the minimal siblings of §12.3. No index (`&[]`)
    /// gives the empty opening (no rows, salts or siblings), which
    /// [`verify_opening`] rejects ([`MerkleError::Indices`]).
    ///
    /// # Panics
    ///
    /// If an index is not below the leaf count.
    pub fn open(&self, indices: &[usize]) -> MultiOpening<S> {
        nested_phase!(Openings);
        let mut path = indices.to_vec();
        path.sort_unstable();
        path.dedup();
        let leaves = 1usize << self.log_leaves();
        assert!(
            path.last().is_none_or(|&j| j < leaves),
            "open: leaf index out of range ({leaves} leaves)"
        );
        let rows = path
            .iter()
            .map(|&j| {
                let mut buf = Vec::new();
                contents(&self.mats, self.log_rows, self.log_arity, j, &mut buf);
                buf
            })
            .collect();
        let salts = match &self.salts {
            Some(s) => path
                .iter()
                .map(|&j| s.values[j * s.width..(j + 1) * s.width].to_vec())
                .collect(),
            None => Vec::new(),
        };
        let mut siblings = Vec::new();
        for level in 0..self.log_leaves() - self.cap_height {
            let mut next = Vec::with_capacity(path.len());
            let mut k = 0;
            while k < path.len() {
                let i = path[k];
                if i.is_multiple_of(2) && path.get(k + 1) == Some(&(i + 1)) {
                    k += 2;
                } else {
                    siblings.push(self.node(level, i ^ 1));
                    k += 1;
                }
                next.push(i >> 1);
            }
            path = next;
        }
        MultiOpening {
            rows,
            salts,
            siblings,
        }
    }
}

/// Why a multi-opening is rejected. Every malformed opening is an `Err`,
/// never a panic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MerkleError {
    /// The height is not a power of two, the coset arity not a power of two
    /// at most the height, or the cap not `2^{c'}` digests with
    /// `c' ≤ log2 L`.
    Shape,
    /// The indices are empty, not strictly increasing, or not below the
    /// leaf count.
    Indices,
    /// Not one row vector per opened leaf.
    RowCount,
    /// A leaf's contents do not have `a · Σ widths` elements.
    RowLength,
    /// Not one salt per opened leaf (private tree), or a salt sent for a
    /// public tree.
    SaltCount,
    /// A salt does not have `salt_elems` elements.
    SaltLength,
    /// A cap entry or a sibling does not have `D` elements.
    DigestLength,
    /// Fewer or more siblings than the §12.3 rule selects.
    SiblingCount,
    /// The recomputed nodes differ from the cap.
    Mismatch,
}

impl fmt::Display for MerkleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Shape => "tree shape",
            Self::Indices => "opened leaf indices",
            Self::RowCount => "number of opened leaves",
            Self::RowLength => "length of an opened leaf",
            Self::SaltCount => "number of salts",
            Self::SaltLength => "length of a salt",
            Self::DigestLength => "length of a digest",
            Self::SiblingCount => "number of sibling digests",
            Self::Mismatch => "opening does not match the cap",
        })
    }
}

impl std::error::Error for MerkleError {}

/// Verifies a multi-opening of the leaves `indices` (natural leaf indices,
/// strictly increasing, non-empty) against `cap`, for a tree of `height`
/// rows `N` with coset leaves of `coset_leaves` rows (`None`: one row per
/// leaf), matrices of `widths` base elements per row in round order, and
/// `salt_elems` salt elements per leaf (`0` for a public tree, whose
/// opening has no salts). The cap height is the cap's: `cap.len() = 2^{c'}`
/// with `c' ≤ log2 L` (the decoder reads exactly `2^{min(c, log2 L)}`
/// digests, §12.4). The leaves are hashed with the reference
/// `proof_leaf_hash`, the path set climbed with `proof_compress` and the §12.3
/// siblings in order; it accepts iff every sibling is used and the nodes
/// reached equal the cap's entries at their indices.
///
/// # Errors
///
/// A [`MerkleError`] for every malformed or wrong opening; it never panics.
pub fn verify_opening<S: Suite>(
    cap: &Cap<S>,
    height: usize,
    coset_leaves: Option<usize>,
    indices: &[usize],
    opening: &MultiOpening<S>,
    widths: &[usize],
    salt_elems: usize,
) -> Result<(), MerkleError> {
    let d = S::DIGEST_LEN;
    let a = coset_leaves.unwrap_or(1);
    if !height.is_power_of_two() || !a.is_power_of_two() || a > height {
        return Err(MerkleError::Shape);
    }
    let log_leaves = (height / a).trailing_zeros() as usize;
    let leaves = height / a;
    if !cap.len().is_power_of_two() || cap.len() > leaves {
        return Err(MerkleError::Shape);
    }
    let c = cap.len().trailing_zeros() as usize;
    let increasing = indices.windows(2).all(|w| w[0] < w[1]);
    if indices.is_empty() || !increasing || indices[indices.len() - 1] >= leaves {
        return Err(MerkleError::Indices);
    }
    if cap.iter().any(|x| x.0.len() != d) {
        return Err(MerkleError::DigestLength);
    }
    if opening.rows.len() != indices.len() {
        return Err(MerkleError::RowCount);
    }
    let leaf_len = widths
        .iter()
        .try_fold(0usize, |acc, &w| acc.checked_add(w))
        .and_then(|w| w.checked_mul(a))
        .ok_or(MerkleError::Shape)?;
    if opening.rows.iter().any(|r| r.len() != leaf_len) {
        return Err(MerkleError::RowLength);
    }
    if salt_elems == 0 {
        if !opening.salts.is_empty() {
            return Err(MerkleError::SaltCount);
        }
    } else {
        if opening.salts.len() != indices.len() {
            return Err(MerkleError::SaltCount);
        }
        if opening.salts.iter().any(|s| s.len() != salt_elems) {
            return Err(MerkleError::SaltLength);
        }
    }
    if opening.siblings.iter().any(|x| x.0.len() != d) {
        return Err(MerkleError::DigestLength);
    }

    // A public tree's leaf is hashed in place; a salted one through one
    // buffer, its row then its salt.
    let mut input = Vec::new();
    let mut path: Vec<(usize, Digest<S::F>)> = indices
        .iter()
        .enumerate()
        .map(|(k, &j)| {
            let digest = if salt_elems == 0 {
                proof_leaf_hash::<S>(&opening.rows[k])
            } else {
                input.clear();
                input.extend_from_slice(&opening.rows[k]);
                input.extend_from_slice(&opening.salts[k]);
                proof_leaf_hash::<S>(&input)
            };
            (j, digest)
        })
        .collect();
    let mut siblings = opening.siblings.iter();
    for _ in 0..log_leaves - c {
        let mut next = Vec::with_capacity(path.len());
        let mut k = 0;
        while k < path.len() {
            let (i, ref node) = path[k];
            let parent = if i.is_multiple_of(2) && path.get(k + 1).is_some_and(|p| p.0 == i + 1) {
                k += 2;
                proof_compress::<S>(node, &path[k - 1].1)
            } else {
                let sibling = siblings.next().ok_or(MerkleError::SiblingCount)?;
                k += 1;
                if i.is_multiple_of(2) {
                    proof_compress::<S>(node, sibling)
                } else {
                    proof_compress::<S>(sibling, node)
                }
            };
            next.push((i >> 1, parent));
        }
        path = next;
    }
    if siblings.next().is_some() {
        return Err(MerkleError::SiblingCount);
    }
    if path.iter().all(|(i, node)| cap[*i] == *node) {
        Ok(())
    } else {
        Err(MerkleError::Mismatch)
    }
}

/// The expected number of sibling digests of a multi-opening of `queries`
/// uniform leaf indices (drawn with replacement) in a tree of height
/// `log_height` below a cap of height `cap_height`: at level `ℓ`, each of
/// the `2^{t−ℓ−1}` parents sends one sibling iff exactly one of its two
/// children is on the path set, with probability
/// `2·((1 − a)^q − (1 − 2a)^q)`, `a = 2^{ℓ−t}`. The one formula of the
/// size models: `pq-security`'s (prover A's and prover B's) call it.
pub fn expected_siblings(log_height: usize, cap_height: usize, queries: usize) -> f64 {
    let t = log_height;
    let q = queries as f64;
    (0..t.saturating_sub(cap_height))
        .map(|l| {
            let a = ((l as f64) - (t as f64)).exp2();
            ((t - l) as f64).exp2() * ((1.0 - a).powf(q) - (1.0 - 2.0 * a).powf(q))
        })
        .sum()
}
