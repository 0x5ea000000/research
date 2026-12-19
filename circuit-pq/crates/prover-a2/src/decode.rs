//! The decoder of A2's proof encoding (spec §13.4): [`decode`] reads an
//! [`A2Proof`] at the shape the statement and the configuration fix
//! ([`ProofShape`]), so every length of the decoded proof but the sibling
//! counts is the configuration's, the number of roots of each Merkle cap
//! included.
//!
//! It rejects a short input, a non-canonical element, a non-minimal or
//! over-long length, a sibling count above `num_queries·(log2 L − c')` and
//! trailing bytes, and never panics on its input. Each list is checked
//! against the bytes that remain before anything is allocated for it, and
//! nothing is hashed.

use p3_field::BasedVectorSpace;
use pq_primitives::Suite;
use pq_prover_b::encode::{DecodeError, Reader, elem_bytes};

use crate::encode::{A2Proof, Digests, InputOpening, LayerOpening, ProofShape};

/// `n` digests.
fn digests<S: Suite, const D: usize>(
    r: &mut Reader<'_, S>,
    n: usize,
) -> Result<Digests<S::F, D>, DecodeError> {
    r.room(n, D * elem_bytes::<S::F>())?;
    (0..n)
        .map(|_| {
            let d = r.elems(D)?;
            Ok(core::array::from_fn(|i| d[i]))
        })
        .collect()
}

/// `n` extension elements.
fn exts<S: Suite, EF: BasedVectorSpace<S::F>>(
    r: &mut Reader<'_, S>,
    n: usize,
) -> Result<Vec<EF>, DecodeError> {
    r.room(n, EF::DIMENSION * elem_bytes::<S::F>())?;
    (0..n).map(|_| r.ext()).collect()
}

/// `q` opened leaves, each what `contents` reads (`len` base elements), then
/// a salt of `salt` elements; then at most `max_siblings` sibling digests.
#[allow(clippy::type_complexity)]
fn opening<'a, S: Suite, T, const D: usize>(
    r: &mut Reader<'a, S>,
    q: usize,
    len: usize,
    salt: usize,
    max_siblings: usize,
    contents: impl Fn(&mut Reader<'a, S>) -> Result<Vec<T>, DecodeError>,
) -> Result<(Vec<Vec<T>>, Vec<Vec<S::F>>, Digests<S::F, D>), DecodeError> {
    r.room(q, (len + salt) * elem_bytes::<S::F>())?;
    let mut leaves = Vec::with_capacity(q);
    let mut salts = Vec::with_capacity(q);
    for _ in 0..q {
        leaves.push(contents(r)?);
        salts.push(r.elems(salt)?);
    }
    let n = r.count(max_siblings)?;
    Ok((leaves, salts, digests(r, n)?))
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
    let (q, salt) = (shape.num_queries, shape.salt_elems);
    let mut r = Reader::<S>::new(bytes);
    let main_cap = digests(&mut r, shape.input_cap)?;
    let lookup_witness = r.elem()?;
    let logup_cap = if shape.logup {
        Some(digests(&mut r, shape.input_cap)?)
    } else {
        None
    };
    let quotient_cap = digests(&mut r, shape.input_cap)?;
    let ood_witness = r.elem()?;
    let opened = shape
        .trees
        .iter()
        .map(|t| {
            (0..t.points)
                .map(|_| exts(&mut r, t.width))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let batch_witness = r.elem()?;
    let mut layer_caps = Vec::with_capacity(shape.layers.len());
    let mut commit_witnesses = Vec::with_capacity(shape.layers.len());
    for layer in &shape.layers {
        layer_caps.push(digests(&mut r, layer.cap)?);
        commit_witnesses.push(r.elem()?);
    }
    let final_poly = exts(&mut r, shape.final_len)?;
    let query_witness = r.elem()?;
    let input_openings = shape
        .trees
        .iter()
        .map(|t| {
            let (rows, salts, siblings) =
                opening(&mut r, q, t.width, salt, shape.input_max_siblings, |r| {
                    r.elems(t.width)
                })?;
            Ok(InputOpening {
                rows,
                salts,
                siblings,
            })
        })
        .collect::<Result<_, DecodeError>>()?;
    let layer_openings = shape
        .layers
        .iter()
        .map(|layer| {
            let n = (1usize << layer.log_arity) - 1;
            let len = n * EF::DIMENSION;
            let (values, salts, siblings) =
                opening(&mut r, q, len, salt, layer.max_siblings, |r| exts(r, n))?;
            Ok(LayerOpening {
                values,
                salts,
                siblings,
            })
        })
        .collect::<Result<_, DecodeError>>()?;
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
