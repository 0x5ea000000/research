//! Tests of B's Merkle commitments (spec §12.3, §1.5) in all six suites:
//!
//! - every leaf digest is the reference proof-leaf sponge (`proof_leaf_hash`)
//!   of §12.3's leaf (natural-order rows, coset leaves in position order, then
//!   the salt), and every node the reference compression (`proof_compress`) of
//!   its children: the packed paths equal the scalar reference;
//! - leaf numbering: single-row leaf `i` is stored row `rev_m(i)`, coset leaf
//!   `j` the stored chunk `rev_{m−s}(j)`, i.e. the natural rows
//!   `j + rev(u)·N/a` at positions `u` (checked on a real LDE);
//! - multi-openings round-trip, send exactly the §12.3 siblings, as many on
//!   average as `expected_siblings` predicts, and every tampered or malformed
//!   opening is an `Err`, never a panic;
//! - one thread and sixteen commit the same tree.

use std::sync::Arc;

use p3_field::{
    BasedVectorSpace, Field, PackedValue, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_primitives::{
    Digest, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite, proof_compress, proof_leaf_hash,
};
use pq_prover_b::field::{Gl3, Kb5, Kb6};
use pq_prover_b::merkle::{
    Cap, MerkleError, MultiOpening, Tree, commit, expected_siblings, verify_opening,
};
use pq_prover_b::{Mat, mat, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

/// The reversal of the low `bits` bits of `i`.
fn rev(i: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        i.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

fn elem<F: PrimeField64>(rng: &mut StdRng) -> F {
    F::from_u64(rng.random_range(0..F::ORDER_U64))
}

fn random_mat<F: PrimeField64>(rng: &mut StdRng, height: usize, width: usize) -> Mat<F> {
    Mat::new((0..height * width).map(|_| elem(rng)).collect(), width)
}

/// The salt elements of a private tree (spec D4: 3 on Goldilocks, 5 on
/// KoalaBear).
fn salt_elems<S: Suite>() -> usize {
    if S::F::ORDER_U64 > u32::MAX as u64 {
        3
    } else {
        5
    }
}

fn row<F: Copy>(m: &Mat<F>, r: usize) -> &[F] {
    &m.values[r * m.width..(r + 1) * m.width]
}

/// The contents of leaf `j` (without salt) read in NATURAL row order (spec
/// §12.3): position `u` holds natural row `j + rev_s(u)·N/a`, which is stored
/// row `rev_m(·)` (the NTT's bit-reversed storage).
fn leaf_natural<F: Copy>(mats: &[&Mat<F>], log_n: usize, log_a: usize, j: usize) -> Vec<F> {
    let n = 1usize << log_n;
    let a = 1usize << log_a;
    let mut out = Vec::new();
    for u in 0..a {
        let natural = j + rev(u, log_a) * (n / a);
        for m in mats {
            out.extend_from_slice(row(m, rev(natural, log_n)));
        }
    }
    out
}

/// The same contents read in STORED order: stored rows
/// `a·rev_{m−s}(j) … a·rev_{m−s}(j) + a − 1`.
fn leaf_stored<F: Copy>(mats: &[&Mat<F>], log_n: usize, log_a: usize, j: usize) -> Vec<F> {
    let a = 1usize << log_a;
    let chunk = rev(j, log_n - log_a);
    let mut out = Vec::new();
    for u in 0..a {
        for m in mats {
            out.extend_from_slice(row(m, a * chunk + u));
        }
    }
    out
}

fn log_arity(coset: Option<usize>) -> usize {
    coset.map_or(0, |a| a.trailing_zeros() as usize)
}

struct Fixture<S: Suite> {
    mats: Vec<Mat<S::F>>,
    salts: Option<Mat<S::F>>,
    log_n: usize,
    coset: Option<usize>,
    cap: Cap<S>,
    tree: Tree<S>,
}

impl<S: Suite> Fixture<S> {
    fn new(
        rng: &mut StdRng,
        log_n: usize,
        widths: &[usize],
        salted: bool,
        cap_height: usize,
        coset: Option<usize>,
    ) -> Self {
        let n = 1usize << log_n;
        let mats: Vec<Mat<S::F>> = widths.iter().map(|&w| random_mat(rng, n, w)).collect();
        let leaves = n >> log_arity(coset);
        let salts = salted.then(|| random_mat(rng, leaves, salt_elems::<S>()));
        let shared: Vec<Arc<Mat<S::F>>> = mats.iter().cloned().map(Arc::new).collect();
        let (cap, tree) = commit::<S>(&shared, salts.clone(), cap_height, coset);
        Self {
            mats,
            salts,
            log_n,
            coset,
            cap,
            tree,
        }
    }

    fn refs(&self) -> Vec<&Mat<S::F>> {
        self.mats.iter().collect()
    }

    fn widths(&self) -> Vec<usize> {
        self.mats.iter().map(|m| m.width).collect()
    }

    fn salt_elems(&self) -> usize {
        self.salts.as_ref().map_or(0, |s| s.width)
    }

    fn log_leaves(&self) -> usize {
        self.log_n - log_arity(self.coset)
    }

    /// §12.3's leaf input: contents in natural order, then the salt.
    fn leaf_input(&self, j: usize) -> Vec<S::F> {
        let mut input = leaf_natural(&self.refs(), self.log_n, log_arity(self.coset), j);
        if let Some(s) = &self.salts {
            input.extend_from_slice(row(s, j));
        }
        input
    }

    fn verify(&self, indices: &[usize], opening: &MultiOpening<S>) -> Result<(), MerkleError> {
        verify_opening::<S>(
            &self.cap,
            1 << self.log_n,
            self.coset,
            indices,
            opening,
            &self.widths(),
            self.salt_elems(),
        )
    }
}

/// Leaf lengths around the block boundaries of the sponge (`R − 1` = 7 on
/// Goldilocks, 14 on KoalaBear).
const WIDTHS: [&[usize]; 6] = [&[1], &[6], &[7], &[3, 4, 8], &[13, 1, 14], &[29]];

fn leaves_match<S: Suite>(seed: u64) {
    // Width 1 in a default build; the SIMD width with
    // `RUSTFLAGS="-C target-cpu=native"` (trees of 1 to 256 leaves cover
    // both the packed path and the scalar fallback below the width).
    eprintln!(
        "{}: packing width {}",
        S::NAME,
        <<S::F as Field>::Packing as PackedValue>::WIDTH
    );
    let mut rng = StdRng::seed_from_u64(seed);
    for log_n in [0, 1, 2, 3, 5, 6, 8] {
        for coset in [None, Some(2), Some(4), Some(8)] {
            if coset.is_some_and(|a| a > 1 << log_n) {
                continue;
            }
            for (w, widths) in WIDTHS.iter().enumerate() {
                for salted in [false, true] {
                    let f = Fixture::<S>::new(&mut rng, log_n, widths, salted, w % 3, coset);
                    let log_a = log_arity(coset);
                    for j in 0..1usize << f.log_leaves() {
                        // Statement (2): the natural rows are the stored chunk.
                        assert_eq!(
                            leaf_natural(&f.refs(), log_n, log_a, j),
                            leaf_stored(&f.refs(), log_n, log_a, j)
                        );
                        assert_eq!(
                            f.tree.node(0, j),
                            proof_leaf_hash::<S>(&f.leaf_input(j)),
                            "{} n=2^{log_n} coset={coset:?} widths={widths:?} leaf {j}",
                            S::NAME
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn leaf_matches_reference() {
    leaves_match::<GlP2>(1);
    leaves_match::<GlRpo>(2);
    leaves_match::<KbP2>(3);
    leaves_match::<KbRpo>(4);
    leaves_match::<GlRpoP2>(44);
    leaves_match::<KbRpoP2>(45);
}

fn nodes_match<S: Suite>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    for log_n in [0, 1, 2, 4, 5, 7, 9] {
        for cap_height in [0, 1, 3, 12] {
            for coset in [None, Some(2)] {
                if coset.is_some_and(|a| a > 1 << log_n) {
                    continue;
                }
                let f = Fixture::<S>::new(&mut rng, log_n, &[3, 2], true, cap_height, coset);
                let log_l = f.log_leaves();
                let c = cap_height.min(log_l);
                assert_eq!(f.tree.cap_height(), c);
                assert_eq!(f.tree.log_leaves(), log_l);
                for level in 0..log_l - c {
                    for m in 0..1usize << (log_l - level - 1) {
                        assert_eq!(
                            f.tree.node(level + 1, m),
                            proof_compress::<S>(
                                &f.tree.node(level, 2 * m),
                                &f.tree.node(level, 2 * m + 1)
                            ),
                            "{} level {level} node {m}",
                            S::NAME
                        );
                    }
                }
                let top: Vec<_> = (0..1usize << c)
                    .map(|i| f.tree.node(log_l - c, i))
                    .collect();
                assert_eq!(f.cap, top, "cap = level log2 L − c'");
                assert_eq!(f.tree.cap(), &f.cap);
            }
        }
    }
}

#[test]
fn node_matches_reference() {
    nodes_match::<GlP2>(5);
    nodes_match::<GlRpo>(6);
    nodes_match::<KbP2>(7);
    nodes_match::<KbRpo>(8);
    nodes_match::<GlRpoP2>(46);
    nodes_match::<KbRpoP2>(47);
}

/// On a real LDE (bit-reversed rows from `ntt`), the opened coset leaf `j`
/// holds at position `u` the evaluations at the natural point
/// `shift·ω^{j + rev(u)·N/a}`, i.e. natural row `j + rev(u)·N/a`, which is
/// stored row `a·rev_{m−s}(j) + u`.
fn coset_rows<S: Suite>(seed: u64)
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let (log_h, log_blowup, width) = (4, 2, 3);
    let m = log_h + log_blowup;
    let n = 1usize << m;
    let coeffs = random_mat::<S::F>(&mut rng, 1 << log_h, width);
    let shift = ntt::default_shift::<S::F>();
    let stored = ntt::evals_on_coset(coeffs.clone(), log_blowup, shift);
    let omega = S::F::two_adic_generator(m);
    let eval = |r: usize, c: usize| {
        let x = shift * omega.exp_u64(r as u64);
        (0..1usize << log_h)
            .rev()
            .fold(S::F::ZERO, |acc, i| acc * x + coeffs.values[i * width + c])
    };
    for log_a in 0..=3 {
        let a = 1usize << log_a;
        let coset = (a > 1).then_some(a);
        let (cap, tree) = commit::<S>(&[Arc::new(stored.clone())], None, 1, coset);
        let leaves: Vec<usize> = (0..n / a).collect();
        let opening = tree.open(&leaves);
        verify_opening::<S>(&cap, n, coset, &leaves, &opening, &[width], 0).expect("valid");
        for j in 0..n / a {
            let mut natural = Vec::new();
            let mut by_chunk = Vec::new();
            for u in 0..a {
                let r = j + rev(u, log_a) * (n / a);
                natural.extend((0..width).map(|c| eval(r, c)));
                by_chunk.extend_from_slice(row(&stored, a * rev(j, m - log_a) + u));
            }
            assert_eq!(opening.rows[j], natural, "statement (1): a={a} leaf {j}");
            assert_eq!(opening.rows[j], by_chunk, "statement (2): a={a} leaf {j}");
        }
    }
}

#[test]
fn coset_leaf_rows_are_natural_rows() {
    coset_rows::<GlP2>(9);
    coset_rows::<KbRpo>(10);
}

/// A random multiset of `q` indices below `l`.
fn random_indices(rng: &mut StdRng, l: usize, q: usize) -> Vec<usize> {
    (0..q).map(|_| rng.random_range(0..l)).collect()
}

fn normalized(indices: &[usize]) -> Vec<usize> {
    let mut v = indices.to_vec();
    v.sort_unstable();
    v.dedup();
    v
}

fn roundtrip<S: Suite>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    for log_n in 0..=16 {
        // Large trees once each (debug builds), small ones over every shape.
        let shapes: Vec<(usize, Option<usize>, bool)> = if log_n > 10 {
            vec![(
                rng.random_range(0..=4),
                [None, Some(2), Some(4)][rng.random_range(0..3)],
                rng.random_range(0..2) == 1,
            )]
        } else {
            (0..=4)
                .flat_map(|c| {
                    [None, Some(2), Some(4)]
                        .into_iter()
                        .flat_map(move |a| [(c, a, false), (c, a, true)])
                })
                .collect()
        };
        for (cap_height, coset, salted) in shapes {
            if coset.is_some_and(|a| a > 1 << log_n) {
                continue;
            }
            let widths: &[usize] = if log_n > 10 { &[1] } else { &[2, 5] };
            let f = Fixture::<S>::new(&mut rng, log_n, widths, salted, cap_height, coset);
            let l = 1usize << f.log_leaves();
            for _ in 0..4 {
                let q = rng.random_range(1..=40);
                let raw = random_indices(&mut rng, l, q);
                let indices = normalized(&raw);
                // `open` sorts and deduplicates.
                let opening = f.tree.open(&raw);
                assert_eq!(opening, f.tree.open(&indices));
                assert_eq!(opening.rows.len(), indices.len());
                for (k, &j) in indices.iter().enumerate() {
                    let input = f.leaf_input(j);
                    let contents = input.len() - f.salt_elems();
                    assert_eq!(opening.rows[k], input[..contents]);
                    if salted {
                        assert_eq!(opening.salts[k], input[contents..]);
                    }
                }
                if !salted {
                    assert!(opening.salts.is_empty(), "a public tree opens no salt");
                }
                f.verify(&indices, &opening).unwrap_or_else(|e| {
                    panic!(
                        "{} n=2^{log_n} c={cap_height} coset={coset:?}: {e:?}",
                        S::NAME
                    )
                });
            }
        }
    }
}

#[test]
fn multi_opening_roundtrip() {
    roundtrip::<GlP2>(11);
    roundtrip::<GlRpo>(12);
    roundtrip::<KbP2>(13);
    roundtrip::<KbRpo>(14);
}

/// The nodes §12.3 sends, computed from sets: at each level below the cap,
/// the other child of every parent with exactly one child on the path set,
/// in index order.
fn expected_sibling_nodes(indices: &[usize], log_l: usize, c: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut path: Vec<usize> = normalized(indices);
    for level in 0..log_l - c {
        for &i in &path {
            if !path.contains(&(i ^ 1)) {
                out.push((level, i ^ 1));
            }
        }
        path = normalized(&path.iter().map(|i| i >> 1).collect::<Vec<_>>());
    }
    out
}

#[test]
fn sibling_count_is_minimal() {
    let mut rng = StdRng::seed_from_u64(15);
    for (log_n, cap_height, coset) in [
        (6, 0, None),
        (8, 2, Some(2)),
        (10, 4, Some(4)),
        (3, 5, None),
    ] {
        let f = Fixture::<GlP2>::new(&mut rng, log_n, &[2], true, cap_height, coset);
        let log_l = f.log_leaves();
        let c = f.tree.cap_height();
        for _ in 0..50 {
            let q = rng.random_range(1..=30);
            let indices = normalized(&random_indices(&mut rng, 1 << log_l, q));
            let opening = f.tree.open(&indices);
            let expected = expected_sibling_nodes(&indices, log_l, c);
            assert_eq!(opening.siblings.len(), expected.len());
            for (sent, &(level, i)) in opening.siblings.iter().zip(&expected) {
                assert_eq!(*sent, f.tree.node(level, i));
            }
        }
        // All leaves: nothing to send.
        let all: Vec<usize> = (0..1 << log_l).collect();
        assert!(f.tree.open(&all).siblings.is_empty());
    }
}

#[test]
fn mean_siblings_match_expected() {
    let mut rng = StdRng::seed_from_u64(16);
    for (log_l, cap_height, q) in [(12, 2, 40), (10, 0, 100), (14, 4, 27)] {
        let f = Fixture::<GlP2>::new(&mut rng, log_l, &[1], false, cap_height, None);
        let sets = 2000;
        let total: usize = (0..sets)
            .map(|_| {
                let raw = random_indices(&mut rng, 1 << log_l, q);
                f.tree.open(&raw).siblings.len()
            })
            .sum();
        let mean = total as f64 / sets as f64;
        let expected = expected_siblings(log_l, cap_height, q);
        assert!(
            (mean - expected).abs() <= 0.01 * expected,
            "t={log_l} c={cap_height} q={q}: mean {mean} vs expected {expected}"
        );
    }
    // Degenerate cases of the formula.
    assert_eq!(expected_siblings(5, 5, 10), 0.0);
    assert_eq!(expected_siblings(5, 9, 10), 0.0);
    assert_eq!(expected_siblings(3, 0, 0), 0.0);
    // One query: one sibling per level below the cap.
    assert!((expected_siblings(10, 3, 1) - 7.0).abs() < 1e-12);
}

/// A salted fixture with a valid opening of a few leaves.
fn tamper_fixture<S: Suite>(seed: u64) -> (Fixture<S>, Vec<usize>, MultiOpening<S>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let f = Fixture::<S>::new(&mut rng, 8, &[3, 2], true, 2, Some(2));
    let indices = vec![0, 5, 6, 40, 77, 127];
    let opening = f.tree.open(&indices);
    f.verify(&indices, &opening).expect("valid opening");
    (f, indices, opening)
}

fn bump<F: PrimeField64>(x: &mut F) {
    *x += F::ONE;
}

fn tampered_row<S: Suite>(seed: u64) {
    let (f, indices, opening) = tamper_fixture::<S>(seed);
    for k in 0..indices.len() {
        for e in [0, opening.rows[k].len() - 1] {
            let mut bad = opening.clone();
            bump(&mut bad.rows[k][e]);
            assert_eq!(f.verify(&indices, &bad), Err(MerkleError::Mismatch));
        }
    }
}

#[test]
fn tampered_row_rejected() {
    tampered_row::<GlP2>(17);
    tampered_row::<GlRpo>(18);
    tampered_row::<KbP2>(19);
    tampered_row::<KbRpo>(20);
}

fn tampered_salt<S: Suite>(seed: u64) {
    let (f, indices, opening) = tamper_fixture::<S>(seed);
    for k in 0..indices.len() {
        for e in 0..salt_elems::<S>() {
            let mut bad = opening.clone();
            bump(&mut bad.salts[k][e]);
            assert_eq!(f.verify(&indices, &bad), Err(MerkleError::Mismatch));
        }
    }
}

#[test]
fn tampered_salt_rejected() {
    tampered_salt::<GlP2>(21);
    tampered_salt::<GlRpo>(22);
    tampered_salt::<KbP2>(23);
    tampered_salt::<KbRpo>(24);
}

fn tampered_sibling<S: Suite>(seed: u64) {
    let (f, indices, opening) = tamper_fixture::<S>(seed);
    assert!(!opening.siblings.is_empty());
    for k in 0..opening.siblings.len() {
        let mut bad = opening.clone();
        bump(&mut bad.siblings[k].0[k % S::DIGEST_LEN]);
        assert_eq!(f.verify(&indices, &bad), Err(MerkleError::Mismatch));
    }
    // Two siblings swapped.
    if opening.siblings.len() >= 2 && opening.siblings[0] != opening.siblings[1] {
        let mut bad = opening.clone();
        bad.siblings.swap(0, 1);
        assert_eq!(f.verify(&indices, &bad), Err(MerkleError::Mismatch));
    }
}

#[test]
fn tampered_sibling_rejected() {
    tampered_sibling::<GlP2>(25);
    tampered_sibling::<GlRpo>(26);
    tampered_sibling::<KbP2>(27);
    tampered_sibling::<KbRpo>(28);
}

fn tampered_cap<S: Suite>(seed: u64) {
    let (mut f, indices, opening) = tamper_fixture::<S>(seed);
    for k in 0..f.cap.len() {
        let saved = f.cap.clone();
        bump(&mut f.cap[k].0[0]);
        // Every cap entry is reached by some opened leaf of the fixture.
        assert_eq!(f.verify(&indices, &opening), Err(MerkleError::Mismatch));
        f.cap = saved;
    }
    // Opened indices shifted: the right leaves at the wrong places.
    let shifted: Vec<usize> = indices.iter().map(|i| i + 1).collect();
    assert!(f.verify(&shifted, &opening).is_err());
}

#[test]
fn tampered_cap_rejected() {
    tampered_cap::<GlP2>(29);
    tampered_cap::<GlRpo>(30);
    tampered_cap::<KbP2>(31);
    tampered_cap::<KbRpo>(32);
}

fn malformed<S: Suite>(seed: u64) {
    let (f, indices, opening) = tamper_fixture::<S>(seed);
    let n = 1usize << f.log_n;
    let widths = f.widths();
    let se = f.salt_elems();
    let check = |idx: &[usize], op: &MultiOpening<S>| f.verify(idx, op);

    // Sibling counts: one too few, one too many, none at all.
    let mut bad = opening.clone();
    bad.siblings.pop();
    assert_eq!(check(&indices, &bad), Err(MerkleError::SiblingCount));
    let mut bad = opening.clone();
    bad.siblings.push(opening.siblings[0].clone());
    assert_eq!(check(&indices, &bad), Err(MerkleError::SiblingCount));
    let mut bad = opening.clone();
    bad.siblings.clear();
    assert_eq!(check(&indices, &bad), Err(MerkleError::SiblingCount));
    // A sibling of the wrong length.
    for len in [0, S::DIGEST_LEN - 1, S::DIGEST_LEN + 1] {
        let mut bad = opening.clone();
        bad.siblings[0] = Digest(vec![S::F::ZERO; len]);
        assert_eq!(check(&indices, &bad), Err(MerkleError::DigestLength));
    }
    // Rows: a leaf missing, one too many, a short and a long leaf.
    let mut bad = opening.clone();
    bad.rows.pop();
    assert_eq!(check(&indices, &bad), Err(MerkleError::RowCount));
    let mut bad = opening.clone();
    bad.rows.push(opening.rows[0].clone());
    assert_eq!(check(&indices, &bad), Err(MerkleError::RowCount));
    let mut bad = opening.clone();
    bad.rows[1].pop();
    assert_eq!(check(&indices, &bad), Err(MerkleError::RowLength));
    let mut bad = opening.clone();
    bad.rows[1].push(S::F::ZERO);
    assert_eq!(check(&indices, &bad), Err(MerkleError::RowLength));
    // Salts: missing, extra, short, long, absent although expected.
    let mut bad = opening.clone();
    bad.salts.pop();
    assert_eq!(check(&indices, &bad), Err(MerkleError::SaltCount));
    let mut bad = opening.clone();
    bad.salts.push(opening.salts[0].clone());
    assert_eq!(check(&indices, &bad), Err(MerkleError::SaltCount));
    let mut bad = opening.clone();
    bad.salts[2].pop();
    assert_eq!(check(&indices, &bad), Err(MerkleError::SaltLength));
    let mut bad = opening.clone();
    bad.salts[2].push(S::F::ZERO);
    assert_eq!(check(&indices, &bad), Err(MerkleError::SaltLength));
    let mut bad = opening.clone();
    bad.salts.clear();
    assert_eq!(check(&indices, &bad), Err(MerkleError::SaltCount));
    // Salts sent to a verifier of a public tree.
    let public = verify_opening::<S>(&f.cap, n, f.coset, &indices, &opening, &widths, 0);
    assert_eq!(public, Err(MerkleError::SaltCount));

    // Indices: unsorted, duplicated, out of range, empty.
    let mut unsorted = indices.clone();
    unsorted.swap(0, 1);
    assert_eq!(check(&unsorted, &opening), Err(MerkleError::Indices));
    let mut dup = indices.clone();
    dup[1] = dup[0];
    assert_eq!(check(&dup, &opening), Err(MerkleError::Indices));
    let mut out = indices.clone();
    *out.last_mut().unwrap() = n; // leaves are N/2 here: far out of range
    assert_eq!(check(&out, &opening), Err(MerkleError::Indices));
    let mut out = indices.clone();
    *out.last_mut().unwrap() = n / 2;
    assert_eq!(check(&out, &opening), Err(MerkleError::Indices));
    let mut out = indices.clone();
    *out.last_mut().unwrap() = usize::MAX;
    assert_eq!(check(&out, &opening), Err(MerkleError::Indices));
    let empty = MultiOpening::<S> {
        rows: vec![],
        salts: vec![],
        siblings: vec![],
    };
    assert_eq!(check(&[], &empty), Err(MerkleError::Indices));

    // Shapes: a height that is not a power of two or not the tree's, an
    // arity that is not a power of two or exceeds the height, a cap that is
    // not 2^c' digests below the tree height, a cap digest of the wrong length.
    let v = |cap: &Cap<S>, height: usize, coset: Option<usize>| {
        verify_opening::<S>(cap, height, coset, &indices, &opening, &widths, se)
    };
    assert_eq!(v(&f.cap, n - 1, f.coset), Err(MerkleError::Shape));
    assert_eq!(v(&f.cap, 0, f.coset), Err(MerkleError::Shape));
    assert!(v(&f.cap, 2 * n, f.coset).is_err());
    assert!(v(&f.cap, n / 2, f.coset).is_err());
    assert_eq!(v(&f.cap, n, Some(3)), Err(MerkleError::Shape));
    assert_eq!(v(&f.cap, n, Some(0)), Err(MerkleError::Shape));
    assert_eq!(v(&f.cap, n, Some(2 * n)), Err(MerkleError::Shape));
    assert!(v(&f.cap, n, Some(4)).is_err());
    assert!(v(&f.cap, n, None).is_err());
    let mut three = f.cap.clone();
    three.pop();
    assert_eq!(v(&three, n, f.coset), Err(MerkleError::Shape));
    assert_eq!(v(&vec![], n, f.coset), Err(MerkleError::Shape));
    let huge = vec![f.cap[0].clone(); 2 * n];
    assert_eq!(v(&huge, n, f.coset), Err(MerkleError::Shape));
    let mut short = f.cap.clone();
    short[1].0.pop();
    assert_eq!(v(&short, n, f.coset), Err(MerkleError::DigestLength));
    // Widths that disagree with the rows.
    let wide: Vec<usize> = widths.iter().map(|w| w + 1).collect();
    assert_eq!(
        verify_opening::<S>(&f.cap, n, f.coset, &indices, &opening, &wide, se),
        Err(MerkleError::RowLength)
    );
}

#[test]
fn wrong_sibling_count_is_err_not_panic() {
    malformed::<GlP2>(33);
    malformed::<GlRpo>(34);
    malformed::<KbP2>(35);
    malformed::<KbRpo>(36);
}

/// A public tree (no salt) opens and verifies with `salt_elems = 0`, and
/// rejects a salt sent anyway.
#[test]
fn public_tree_has_no_salt() {
    let mut rng = StdRng::seed_from_u64(37);
    let f = Fixture::<KbP2>::new(&mut rng, 7, &[4], false, 1, Some(4));
    let indices = vec![3, 9, 31];
    let opening = f.tree.open(&indices);
    assert!(opening.salts.is_empty());
    f.verify(&indices, &opening).expect("public opening");
    let mut bad = opening.clone();
    bad.salts = vec![vec![]; indices.len()];
    assert_eq!(f.verify(&indices, &bad), Err(MerkleError::SaltCount));
}

fn in_pool<T: Send>(threads: usize, f: impl FnOnce() -> T + Send) -> T {
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .expect("thread pool")
        .install(f)
}

fn parallel_serial<S: Suite>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let n = 1 << 12;
    let mats = [
        random_mat::<S::F>(&mut rng, n, 5),
        random_mat(&mut rng, n, 9),
    ];
    let salts = random_mat::<S::F>(&mut rng, n / 2, salt_elems::<S>());
    let mats = [Arc::new(mats[0].clone()), Arc::new(mats[1].clone())];
    let run = || commit::<S>(&mats, Some(salts.clone()), 3, Some(2));
    let (cap1, tree1) = in_pool(1, run);
    let (cap16, tree16) = in_pool(16, run);
    assert_eq!(cap1, cap16);
    assert!(tree1 == tree16, "1 and 16 threads differ");
}

#[test]
fn parallel_commit_equals_serial() {
    parallel_serial::<GlP2>(38);
    parallel_serial::<GlRpo>(39);
    parallel_serial::<KbP2>(40);
    parallel_serial::<KbRpo>(41);
    parallel_serial::<GlRpoP2>(48);
    parallel_serial::<KbRpoP2>(49);
}

/// An extension matrix is committed as its base coordinates (spec §12.3):
/// element `c` of a row becomes coordinates `c·k … c·k + k − 1`, in
/// `BasedVectorSpace` order.
fn ext_coordinates<S: Suite, EF: BasedVectorSpace<S::F> + Copy + Send + Sync>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let k = EF::DIMENSION;
    let (n, width) = (8, 3);
    let ext: Vec<EF> = (0..n * width)
        .map(|_| EF::from_basis_coefficients_fn(|_| elem(&mut rng)))
        .collect();
    let m = Mat::new(ext.clone(), width);
    let flat = mat::flatten_ext::<S::F, EF>(&m);
    assert_eq!(flat.width, width * k);
    for r in 0..n {
        for c in 0..width {
            assert_eq!(
                &flat.values[r * width * k + c * k..r * width * k + (c + 1) * k],
                ext[r * width + c].as_basis_coefficients_slice()
            );
        }
    }
    let (cap, tree) = commit::<S>(&[Arc::new(flat.clone())], None, 0, None);
    let opening = tree.open(&[5]);
    verify_opening::<S>(&cap, n, None, &[5], &opening, &[width * k], 0).expect("valid");
    let coords: Vec<S::F> = (0..width)
        .flat_map(|c| {
            ext[rev(5, 3) * width + c]
                .as_basis_coefficients_slice()
                .to_vec()
        })
        .collect();
    assert_eq!(opening.rows[0], coords);
}

#[test]
fn ext_matrix_is_committed_as_coordinates() {
    ext_coordinates::<GlP2, Gl3>(42);
    ext_coordinates::<KbRpo, Kb5>(43);
    ext_coordinates::<KbP2, Kb6>(50);
}

#[test]
#[should_panic(expected = "power of two")]
fn commit_refuses_non_power_of_two_height() {
    let m = Mat::new(vec![Goldilocks::ZERO; 6], 2);
    let _ = commit::<GlP2>(&[Arc::new(m)], None, 0, None);
}

#[test]
#[should_panic(expected = "salt")]
fn commit_refuses_salts_of_another_height() {
    let m = Mat::new(vec![KoalaBear::ZERO; 16], 2);
    let salts = Mat::new(vec![KoalaBear::ZERO; 5 * 8], 5);
    // Coset leaves of 2 rows: 4 leaves, but 8 salt rows.
    let _ = commit::<KbP2>(&[Arc::new(m)], Some(salts), 0, Some(2));
}

/// Opening no leaf gives the empty opening (no rows, salts or siblings),
/// which the verifier rejects: an opening names at least one leaf.
fn open_empty<S: Suite>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let m = random_mat::<S::F>(&mut rng, 16, 3);
    let salts = random_mat::<S::F>(&mut rng, 16, salt_elems::<S>());
    let (cap, tree) = commit::<S>(&[Arc::new(m)], Some(salts), 1, None);
    let opening = tree.open(&[]);
    assert!(opening.rows.is_empty() && opening.salts.is_empty() && opening.siblings.is_empty());
    assert_eq!(
        verify_opening::<S>(&cap, 16, None, &[], &opening, &[3], salt_elems::<S>()),
        Err(MerkleError::Indices)
    );
}

#[test]
fn open_empty_is_empty() {
    open_empty::<GlP2>(1);
    open_empty::<KbRpo>(2);
}
