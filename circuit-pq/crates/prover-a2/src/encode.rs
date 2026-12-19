//! An A2 proof's parts ([`A2Proof`]) and their canonical encoding (spec
//! §13.4): base elements at a fixed width, little-endian and canonical, an
//! extension element its `k` coordinates, a digest its `D` elements, a cap
//! exactly `2^{c'}` digests, a proof-of-work witness one element at every
//! site, a variable length a minimal LEB128 integer (prover B's
//! `pq_prover_b::encode`). Lengths the statement and the configuration fix
//! are not encoded ([`ProofShape`]). [`crate::decode`] reads the structure
//! back.

use p3_field::BasedVectorSpace;
use pq_primitives::Suite;
use pq_prover_b::encode::Writer;
use pq_security::prover_a2::{A2Dims, A2Params};

/// A Merkle cap or a sibling list: digests of `D` elements.
pub type Digests<F, const D: usize> = Vec<[F; D]>;

/// One input tree's openings (spec §13.4, item 11): for each query, in draw
/// order, the opened row and its salt; then the pruned siblings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputOpening<F, const D: usize> {
    /// The opened rows, one per query (the tree's width).
    pub rows: Vec<Vec<F>>,
    /// Their salts, one per query (`SALT_ELEMS` elements).
    pub salts: Vec<Vec<F>>,
    /// The sibling digests, in Plonky3's order for a pruned multi-opening.
    pub siblings: Digests<F, D>,
}

/// One FRI layer's openings (spec §13.4, item 12): for each query, in draw
/// order, the `2^r − 1` sibling values of the queried leaf and the leaf's
/// salt; then the pruned siblings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerOpening<F, EF, const D: usize> {
    /// The sibling values, one list per query.
    pub values: Vec<Vec<EF>>,
    /// The leaves' salts, one per query.
    pub salts: Vec<Vec<F>>,
    /// The sibling digests.
    pub siblings: Digests<F, D>,
}

/// An A2 proof, item by item in the order of spec §13.4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct A2Proof<F, EF, const D: usize> {
    /// 1. The main cap.
    pub main_cap: Digests<F, D>,
    /// 2. The lookup witness.
    pub lookup_witness: F,
    /// 3. The LogUp cap (with bus interactions).
    pub logup_cap: Option<Digests<F, D>>,
    /// 4. The quotient cap.
    pub quotient_cap: Digests<F, D>,
    /// 5. The out-of-domain witness.
    pub ood_witness: F,
    /// 6. The opened values: per opened tree (preprocessed, main, LogUp,
    ///    quotient), per point, one value per base column.
    pub opened: Vec<Vec<Vec<EF>>>,
    /// 7. The batch witness.
    pub batch_witness: F,
    /// 8. Each FRI round's layer cap.
    pub layer_caps: Vec<Digests<F, D>>,
    /// 8. Each FRI round's commit witness.
    pub commit_witnesses: Vec<F>,
    /// 9. The final polynomial's coefficients, ascending.
    pub final_poly: Vec<EF>,
    /// 10. The query witness.
    pub query_witness: F,
    /// 11. The input openings, per opened tree in the order of item 6.
    pub input_openings: Vec<InputOpening<F, D>>,
    /// 12. The layer openings, per FRI round.
    pub layer_openings: Vec<LayerOpening<F, EF, D>>,
}

impl<F, EF, const D: usize> A2Proof<F, EF, D> {
    /// The (base column, opening point) pairs of the opened values: the
    /// terms of Plonky3's DEEP batch (spec §13.6).
    pub fn batched_terms(&self) -> usize {
        self.opened.iter().flatten().map(Vec::len).sum()
    }
}

/// An opened input tree's shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TreeShape {
    /// Its width in base columns.
    pub width: usize,
    /// Its opening points.
    pub points: usize,
}

/// An FRI layer tree's shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayerShape {
    /// `log2` of the round's arity.
    pub log_arity: usize,
    /// Its cap's digests, `2^{c'}`.
    pub cap: usize,
    /// The bound on its sibling count, `num_queries·(log2 L − c')`.
    pub max_siblings: usize,
}

/// What the statement and the configuration fix of an A2 proof (spec
/// §13.4): the lengths it does not encode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofShape {
    /// The input trees' cap, `2^{c'}` digests.
    pub input_cap: usize,
    /// The bound on an input tree's sibling count.
    pub input_max_siblings: usize,
    /// Whether the proof has a LogUp tree.
    pub logup: bool,
    /// The opened trees in the order of item 6.
    pub trees: Vec<TreeShape>,
    /// The FRI rounds.
    pub layers: Vec<LayerShape>,
    /// The final polynomial's coefficients.
    pub final_len: usize,
    /// FRI's queries.
    pub num_queries: usize,
    /// `SALT_ELEMS`.
    pub salt_elems: usize,
}

impl ProofShape {
    /// The shape of a proof under `params` with the sizes `dims`.
    pub fn new(dims: &A2Dims, params: &A2Params) -> Self {
        let q = params.num_queries;
        let mut trees = Vec::with_capacity(4);
        if dims.prep_width > 0 {
            trees.push(TreeShape {
                width: dims.prep_width,
                points: dims.prep_points,
            });
        }
        trees.push(TreeShape {
            width: dims.main_width,
            points: 2,
        });
        if dims.logup_width > 0 {
            trees.push(TreeShape {
                width: dims.logup_width,
                points: 2,
            });
        }
        trees.push(TreeShape {
            width: dims.quotient_width,
            points: 1,
        });
        let layers = dims
            .fold_schedule
            .iter()
            .zip(dims.layer_log_leaves())
            .map(|(&log_arity, log_leaves)| {
                let cap = params.cap_height.min(log_leaves);
                LayerShape {
                    log_arity,
                    cap: 1 << cap,
                    max_siblings: q * (log_leaves - cap),
                }
            })
            .collect();
        Self {
            input_cap: 1 << dims.cap_height,
            input_max_siblings: q * (dims.log_lde - dims.cap_height),
            logup: dims.logup_width > 0,
            trees,
            layers,
            final_len: 1 << params.log_final_len,
            num_queries: q,
            salt_elems: params.salt_elems,
        }
    }
}

/// The encoding of `proof` (spec §13.4).
pub fn encode<S, EF, const D: usize>(proof: &A2Proof<S::F, EF, D>) -> Vec<u8>
where
    S: Suite,
    EF: BasedVectorSpace<S::F>,
{
    let mut w = Writer::<S>::new();
    let digests = |w: &mut Writer<S>, ds: &[[S::F; D]]| ds.iter().for_each(|d| w.elems(d));
    digests(&mut w, &proof.main_cap);
    w.elem(proof.lookup_witness);
    if let Some(cap) = &proof.logup_cap {
        digests(&mut w, cap);
    }
    digests(&mut w, &proof.quotient_cap);
    w.elem(proof.ood_witness);
    for value in proof.opened.iter().flatten().flatten() {
        w.ext(value);
    }
    w.elem(proof.batch_witness);
    for (cap, &witness) in proof.layer_caps.iter().zip(&proof.commit_witnesses) {
        digests(&mut w, cap);
        w.elem(witness);
    }
    proof.final_poly.iter().for_each(|c| w.ext(c));
    w.elem(proof.query_witness);
    for opening in &proof.input_openings {
        for (row, salt) in opening.rows.iter().zip(&opening.salts) {
            w.elems(row);
            w.elems(salt);
        }
        w.len(opening.siblings.len() as u64);
        digests(&mut w, &opening.siblings);
    }
    for opening in &proof.layer_openings {
        for (values, salt) in opening.values.iter().zip(&opening.salts) {
            values.iter().for_each(|v| w.ext(v));
            w.elems(salt);
        }
        w.len(opening.siblings.len() as u64);
        digests(&mut w, &opening.siblings);
    }
    w.finish()
}
