//! An A2 proof's parts ([`A2Proof`]) and their canonical encoding (spec
//! §13.4): base elements at a fixed width, little-endian and canonical, an
//! extension element its `k` coordinates, a digest its `D` elements, a cap
//! exactly `2^{c'}` digests, a proof-of-work witness one element at every
//! site, a variable length a minimal LEB128 integer (prover B's
//! `pq_prover_b::encode`). Lengths the statement and the configuration fix
//! are not encoded ([`ProofShape`]).
//!
//! [`decode`] reads the structure back at a configuration's shape; it
//! rejects a short input, a non-canonical element, a non-minimal or
//! over-long length, a sibling count above `num_queries·(log2 L − c')` and
//! trailing bytes, and never panics on its input.

use p3_field::BasedVectorSpace;
use pq_primitives::Suite;
use pq_prover_b::encode::{DecodeError, Reader, Writer};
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

/// `n` digests.
fn read_digests<S: Suite, const D: usize>(
    r: &mut Reader<'_, S>,
    n: usize,
) -> Result<Digests<S::F, D>, DecodeError> {
    (0..n)
        .map(|_| {
            let d = r.elems(D)?;
            Ok(core::array::from_fn(|i| d[i]))
        })
        .collect()
}

/// `n` extension elements.
fn read_exts<S: Suite, EF: BasedVectorSpace<S::F>>(
    r: &mut Reader<'_, S>,
    n: usize,
) -> Result<Vec<EF>, DecodeError> {
    (0..n).map(|_| r.ext()).collect()
}

/// The proof `bytes` encodes at the shape `shape` (spec §13.4).
///
/// # Errors
///
/// A [`DecodeError`]: the bytes end early, an element is not canonical, a
/// length is not minimal or exceeds 64 bits, a sibling count exceeds its
/// bound, or bytes remain after the last item.
pub fn decode<S, EF, const D: usize>(
    bytes: &[u8],
    shape: &ProofShape,
) -> Result<A2Proof<S::F, EF, D>, DecodeError>
where
    S: Suite,
    EF: BasedVectorSpace<S::F>,
{
    let q = shape.num_queries;
    let mut r = Reader::<S>::new(bytes);
    let main_cap = read_digests(&mut r, shape.input_cap)?;
    let lookup_witness = r.elem()?;
    let logup_cap = if shape.logup {
        Some(read_digests(&mut r, shape.input_cap)?)
    } else {
        None
    };
    let quotient_cap = read_digests(&mut r, shape.input_cap)?;
    let ood_witness = r.elem()?;
    let opened = shape
        .trees
        .iter()
        .map(|t| {
            (0..t.points)
                .map(|_| read_exts(&mut r, t.width))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let batch_witness = r.elem()?;
    let mut layer_caps = Vec::with_capacity(shape.layers.len());
    let mut commit_witnesses = Vec::with_capacity(shape.layers.len());
    for layer in &shape.layers {
        layer_caps.push(read_digests(&mut r, layer.cap)?);
        commit_witnesses.push(r.elem()?);
    }
    let final_poly = read_exts(&mut r, shape.final_len)?;
    let query_witness = r.elem()?;
    let mut input_openings = Vec::with_capacity(shape.trees.len());
    for t in &shape.trees {
        let mut rows = Vec::with_capacity(q);
        let mut salts = Vec::with_capacity(q);
        for _ in 0..q {
            rows.push(r.elems(t.width)?);
            salts.push(r.elems(shape.salt_elems)?);
        }
        let n = r.count(shape.input_max_siblings)?;
        let siblings = read_digests(&mut r, n)?;
        input_openings.push(InputOpening {
            rows,
            salts,
            siblings,
        });
    }
    let mut layer_openings = Vec::with_capacity(shape.layers.len());
    for layer in &shape.layers {
        let siblings_per_query = (1usize << layer.log_arity) - 1;
        let mut values = Vec::with_capacity(q);
        let mut salts = Vec::with_capacity(q);
        for _ in 0..q {
            values.push(read_exts(&mut r, siblings_per_query)?);
            salts.push(r.elems(shape.salt_elems)?);
        }
        let n = r.count(layer.max_siblings)?;
        let siblings = read_digests(&mut r, n)?;
        layer_openings.push(LayerOpening {
            values,
            salts,
            siblings,
        });
    }
    r.finish()?;
    Ok(A2Proof {
        main_cap,
        lookup_witness,
        logup_cap,
        quotient_cap,
        ood_witness,
        opened,
        batch_witness,
        layer_caps,
        commit_witnesses,
        final_poly,
        query_witness,
        input_openings,
        layer_openings,
    })
}
