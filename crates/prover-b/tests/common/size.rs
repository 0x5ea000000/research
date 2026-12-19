//! The size of a proof against `pq_security::prover_b_size`'s model: the
//! exact length of every part of the encoding (spec §12.4), from the proof's
//! shape and the leaves its queries open, and the model's bytes for that
//! shape.

use p3_field::{BasedVectorSpace, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::Suite;
use pq_prover_b::ProofShape;
use pq_prover_b::encode::elem_bytes;
use pq_prover_b::field::BExt;
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::fri::{Fri, FriParams, FriProof, layers};
use pq_prover_b::iopp::stir::{self, Stir, StirParams, StirProof};
use pq_prover_b::iopp::whir::{self, Whir, WhirParams, WhirProof};
use pq_prover_b::merkle::{MultiOpening, expected_siblings};
use pq_prover_b::stark::{BParams, Prepared};
use pq_security::prover_b::Instance;
use pq_security::prover_b_size::{self, ProofSize};
use pq_security::{Error, Extension, HashConfig};

use super::{index_draws, sorted, split_draws, whir_split_draws};

/// The bytes of a LEB128 length.
pub fn leb_len(mut n: usize) -> usize {
    let mut bytes = 1;
    while n >= 0x80 {
        n >>= 7;
        bytes += 1;
    }
    bytes
}

/// The encoded length of a multi-opening (§12.4).
pub fn encoded_len<S: Suite>(o: &MultiOpening<S>) -> usize {
    let eb = elem_bytes::<S::F>();
    let contents: usize = o
        .rows
        .iter()
        .zip(o.salts.iter().map(Vec::len).chain(core::iter::repeat(0)))
        .map(|(r, s)| r.len() + s)
        .sum();
    leb_len(o.rows.len())
        + contents * eb
        + leb_len(o.siblings.len())
        + o.siblings.len() * S::DIGEST_LEN * eb
}

/// The §12.3 sibling count of the sorted, deduplicated leaf set `leaves` in
/// a tree of `2^log_leaves` leaves below a cap of height `cap`.
pub fn siblings(leaves: &[usize], log_leaves: usize, cap: usize) -> usize {
    let mut path = leaves.to_vec();
    let mut count = 0;
    for _ in 0..log_leaves - cap.min(log_leaves) {
        let mut next = Vec::new();
        let mut k = 0;
        while k < path.len() {
            let i = path[k];
            if i.is_multiple_of(2) && path.get(k + 1) == Some(&(i + 1)) {
                k += 2;
            } else {
                count += 1;
                k += 1;
            }
            next.push(i >> 1);
        }
        next.dedup();
        path = next;
    }
    count
}

/// The encoded length of an opening of `leaves` (sorted, deduplicated) in a
/// tree of `2^log_leaves` leaves of `leaf_len` elements plus `salt` salt
/// elements, below a cap of height `cap`.
pub fn model_len<S: Suite>(
    leaves: &[usize],
    log_leaves: usize,
    leaf_len: usize,
    salt: usize,
    cap: usize,
) -> usize {
    let eb = elem_bytes::<S::F>();
    let sib = siblings(leaves, log_leaves, cap);
    leb_len(leaves.len())
        + leaves.len() * (leaf_len + salt) * eb
        + leb_len(sib)
        + sib * S::DIGEST_LEN * eb
}

/// What the model expects of multi-openings of uniform leaf indices, in
/// bytes.
#[derive(Default)]
struct Expected {
    /// The opened leaves' contents.
    values: f64,
    /// Their salts.
    salts: f64,
    /// The sibling digests.
    merkle: f64,
    /// The LEB128 counts.
    lengths: f64,
}

impl Expected {
    /// Adds an opening at `queries` indices of a tree of `2^log_leaves`
    /// leaves of `leaf_len` elements plus `salt` salt elements, below a cap
    /// of height `cap`: `L·(1 − (1 − 1/L)^q)` distinct leaves and
    /// [`expected_siblings`] siblings.
    fn add<S: Suite>(
        &mut self,
        queries: usize,
        log_leaves: usize,
        leaf_len: usize,
        salt: usize,
        cap: usize,
    ) {
        let eb = elem_bytes::<S::F>() as f64;
        let l = (1u64 << log_leaves) as f64;
        let leaves = l * (1.0 - (1.0 - 1.0 / l).powi(queries as i32));
        let siblings = expected_siblings(log_leaves, cap.min(log_leaves), queries);
        self.values += leaves * leaf_len as f64 * eb;
        self.salts += leaves * salt as f64 * eb;
        self.merkle += siblings * S::DIGEST_LEN as f64 * eb;
        self.lengths +=
            (leb_len(leaves.round() as usize) + leb_len(siblings.round() as usize)) as f64;
    }
}

/// The leaves a proof's queries open in one of the IOPP's trees.
pub struct Opened {
    /// `log2` of the tree's leaves.
    log_leaves: usize,
    /// The extension elements of a leaf.
    points: usize,
    /// Each query's leaf, in query order, repeats included.
    indices: Vec<usize>,
}

/// A candidate as `pq_security::prover_b_size` sizes it.
pub trait Modelled<S: AirSuite, EF: BExt<S::F>>: Iopp<S, EF>
where
    S::F: TwoAdicField + Ord,
{
    /// The calculator's size model.
    fn model(
        inst: &Instance,
        b: &BParams,
        p: &Self::Params,
        ext: Extension,
        hash: &HashConfig,
    ) -> Result<ProofSize, Error>;

    /// The proof's multi-openings, in order.
    fn openings(proof: &Self::Proof) -> &[MultiOpening<S>];

    /// The leaf of each query among the indices `draws`: the input trees',
    /// then each of the IOPP's trees'.
    fn opened(
        b: &BParams,
        p: &Self::Params,
        shape: &ProofShape,
        draws: &[(usize, usize)],
    ) -> (Vec<usize>, Vec<Opened>);
}

impl<S: AirSuite, EF: BExt<S::F>> Modelled<S, EF> for Fri
where
    S::F: TwoAdicField + Ord,
{
    fn model(
        inst: &Instance,
        b: &BParams,
        p: &FriParams,
        ext: Extension,
        hash: &HashConfig,
    ) -> Result<ProofSize, Error> {
        prover_b_size::size(inst, b, p, ext, hash)
    }

    fn openings(proof: &FriProof<S, EF>) -> &[MultiOpening<S>] {
        &proof.openings
    }

    /// Each query's index, folded down the schedule.
    fn opened(
        _: &BParams,
        p: &FriParams,
        shape: &ProofShape,
        draws: &[(usize, usize)],
    ) -> (Vec<usize>, Vec<Opened>) {
        let below = |log: usize| draws.iter().map(|&(_, j)| j & ((1 << log) - 1)).collect();
        let trees = layers(shape.log_committed, shape.log_degree, p)
            .into_iter()
            .filter(|l| l.committed)
            .map(|l| Opened {
                log_leaves: l.log_leaves(),
                points: 1 << l.log_arity,
                indices: below(l.log_leaves()),
            })
            .collect();
        let a = shape.input_leaf_arity.trailing_zeros() as usize;
        (below(shape.log_committed - a), trees)
    }
}

/// The trees of STIR's and WHIR's rounds, `(log2 leaves, log2 points per
/// leaf)` each, opened at the indices of the round after theirs; the input
/// trees at the first round's.
fn round_trees(
    draws: &[Vec<(usize, usize)>],
    trees: impl Iterator<Item = (usize, usize)>,
) -> (Vec<usize>, Vec<Opened>) {
    let leaves = |round: &[(usize, usize)]| round.iter().map(|&(_, j)| j).collect();
    let opened: Vec<Opened> = trees
        .zip(&draws[1..])
        .map(|((log_leaves, log_points), round)| Opened {
            log_leaves,
            points: 1 << log_points,
            indices: leaves(round),
        })
        .collect();
    (leaves(&draws[0]), opened)
}

impl<S: AirSuite, EF: BExt<S::F>> Modelled<S, EF> for Stir
where
    S::F: TwoAdicField + Ord,
{
    fn model(
        inst: &Instance,
        b: &BParams,
        p: &StirParams,
        ext: Extension,
        hash: &HashConfig,
    ) -> Result<ProofSize, Error> {
        prover_b_size::size_stir(inst, b, p, ext, hash)
    }

    fn openings(proof: &StirProof<S, EF>) -> &[MultiOpening<S>] {
        &proof.openings
    }

    fn opened(
        b: &BParams,
        p: &StirParams,
        shape: &ProofShape,
        draws: &[(usize, usize)],
    ) -> (Vec<usize>, Vec<Opened>) {
        let rounds = stir::rounds(shape.log_committed, shape.log_degree, p);
        round_trees(
            &split_draws(b, p, draws),
            rounds[1..].iter().map(|r| (r.log_leaves(), r.log_fold)),
        )
    }
}

impl<S: AirSuite, EF: BExt<S::F>> Modelled<S, EF> for Whir
where
    S::F: TwoAdicField + Ord,
{
    fn model(
        inst: &Instance,
        b: &BParams,
        p: &WhirParams,
        ext: Extension,
        hash: &HashConfig,
    ) -> Result<ProofSize, Error> {
        prover_b_size::size_whir(inst, b, p, ext, hash)
    }

    fn openings(proof: &WhirProof<S, EF>) -> &[MultiOpening<S>] {
        &proof.openings
    }

    fn opened(
        _: &BParams,
        p: &WhirParams,
        shape: &ProofShape,
        draws: &[(usize, usize)],
    ) -> (Vec<usize>, Vec<Opened>) {
        let rounds = whir::rounds(shape.log_committed, shape.log_degree, p);
        round_trees(
            &whir_split_draws(p, draws),
            rounds[1..].iter().map(|r| (r.log_leaves(), r.log_fold)),
        )
    }
}

/// `proof`, which must verify, and the calculator's model of its size agree,
/// part by part:
///
/// - what the shape alone fixes (the caps, the proof of work, the openings
///   at `ζ` and `ζ·g`, the IOPP's caps and replies, the final polynomial)
///   has the model's bytes exactly, compared as one sum;
/// - each multi-opening of the proof has exactly the bytes of its leaf's
///   width and salt and of the siblings (§12.3) for the leaves the queries
///   open. The model gives no such figure for one proof, only expectations;
/// - those expectations (the contents, the salts and the siblings of the
///   input trees and of the IOPP's, and the LEB128 counts) are the ones
///   [`Expected`] gives for the same trees, widths, salts and query counts,
///   to a relative `1e-9`, which only allows for the rounding of `f64`
///   sums.
///
/// Not checked here: the model's two counts (`merkle_digests`,
/// `opened_leaves`), and that the expectations are the means of real proofs.
/// [`Expected`] restates the model's count of distinct leaves and calls the
/// same `expected_siblings` (tested in `tests/merkle.rs`); `pq-security`'s
/// `*size_model_within_1_5_percent` tests compare the total with real proofs.
pub fn assert_size_is_the_models<S, EF, I>(
    what: &str,
    prepared: &Prepared<S, EF, I>,
    publics: &[S::F],
    byte_inputs: &[&[u8]],
    proof: &[u8],
) where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Modelled<S, EF>,
{
    let k = <EF as BasedVectorSpace<S::F>>::DIMENSION;
    let (b, p) = (prepared.params(), prepared.iopp_params());
    let ext = Extension::of(<S::F as PrimeField64>::ORDER_U64, k).expect("a known extension");
    let shape = ProofShape::of(prepared);
    let inst = Instance::from_shape(&shape);
    let model = I::model(&inst, b, p, ext, &HashConfig::of_suite::<S>())
        .unwrap_or_else(|e| panic!("{what}: the model refuses the configuration: {e}"));

    let (result, log) = prepared.verify_logged(publics, byte_inputs, proof);
    result.unwrap_or_else(|e| panic!("{what}: {e}"));
    let (input, trees) = I::opened(b, p, &shape, &index_draws(&log));
    let parts = prepared.parts(proof).expect("parts");

    let a = shape.input_leaf_arity;
    let log_input = shape.log_committed - a.trailing_zeros() as usize;
    let input_trees = inst.input_trees(k, shape.quotient_chunks, b.salt_elems);
    let input_openings: Vec<&MultiOpening<S>> = parts
        .prep
        .iter()
        .chain([&parts.round1])
        .chain(&parts.aux)
        .chain([&parts.quotient])
        .collect();
    assert_eq!(input_openings.len(), input_trees.len(), "{what}: inputs");
    let iopp_openings = I::openings(&parts.iopp);
    assert_eq!(iopp_openings.len(), trees.len(), "{what}: IOPP trees");
    let opened = sorted(input.clone());
    let mut openings = 0;
    let (mut by_input, mut by_iopp) = (Expected::default(), Expected::default());
    for (i, (o, t)) in input_openings.iter().zip(&input_trees).enumerate() {
        let (leaf, salt) = (a * t.width, t.salt_elems);
        let len = model_len::<S>(&opened, log_input, leaf, salt, b.cap_height);
        assert_eq!(encoded_len(o), len, "{what}: input tree {i}");
        openings += len;
        by_input.add::<S>(input.len(), log_input, leaf, salt, b.cap_height);
    }
    for (i, (o, t)) in iopp_openings.iter().zip(&trees).enumerate() {
        let (leaf, salt) = (t.points * k, b.salt_elems);
        let leaves = sorted(t.indices.clone());
        let len = model_len::<S>(&leaves, t.log_leaves, leaf, salt, b.cap_height);
        assert_eq!(encoded_len(o), len, "{what}: IOPP tree {i}");
        openings += len;
        by_iopp.add::<S>(t.indices.len(), t.log_leaves, leaf, salt, b.cap_height);
    }

    let fixed =
        model.caps + model.pow + model.ood + model.fri_caps + model.iopp_replies + model.final_poly;
    assert_eq!(
        (proof.len() - openings) as f64,
        fixed,
        "{what}: the parts the shape fixes"
    );
    for (part, modelled, expected) in [
        ("input contents", model.input_values, by_input.values),
        ("input salts", model.input_salts, by_input.salts),
        ("input siblings", model.input_merkle, by_input.merkle),
        ("IOPP contents", model.fri_values, by_iopp.values),
        ("IOPP salts", model.fri_salts, by_iopp.salts),
        ("IOPP siblings", model.fri_merkle, by_iopp.merkle),
        ("lengths", model.lengths, by_input.lengths + by_iopp.lengths),
    ] {
        assert!(
            (modelled - expected).abs() <= 1e-9 * expected,
            "{what}: {part}: the model's {modelled:.3} bytes, {expected:.3} expected"
        );
    }
}
