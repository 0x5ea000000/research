//! The proof (spec §12.6, the proof layout) and its encoding (§12.4).

use std::sync::Arc;

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_primitives::Suite;

use super::Prepared;
use crate::encode::{DecodeError, Reader, Writer};
use crate::field::BExt;
use crate::iopp::Iopp;
use crate::merkle::{Cap, MultiOpening, Tree};
use crate::{Mat, Transcript};

/// The parts of a decoded proof (test entry points only).
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct Parts<S: Suite, EF, P> {
    /// Round 1's, the LogUp trace's (if any) and the quotient's caps.
    pub caps: Vec<Cap<S>>,
    /// The values at `ζ`, then at `ζ·g` (spec §12.6, step 10).
    pub zeta_values: Vec<EF>,
    /// The main columns' values at `ζ`.
    pub main_at_zeta: Vec<EF>,
    pub prep: Option<MultiOpening<S>>,
    pub round1: MultiOpening<S>,
    pub aux: Option<MultiOpening<S>>,
    pub quotient: MultiOpening<S>,
    /// The IOPP's proof.
    pub iopp: P,
}

/// A decoded proof (spec §12.6, the proof layout).
pub(super) struct Proof<S: Suite, EF, P> {
    pub(super) round1_cap: Cap<S>,
    pub(super) lookup_pow: S::F,
    pub(super) aux_cap: Option<Cap<S>>,
    pub(super) quotient_cap: Cap<S>,
    pub(super) ood_pow: S::F,
    /// Step 10's values: at `ζ`, then at `ζ·g`.
    pub(super) values: Vec<EF>,
    pub(super) batch_pow: S::F,
    pub(super) iopp: P,
    pub(super) prep_open: Option<MultiOpening<S>>,
    pub(super) round1_open: MultiOpening<S>,
    pub(super) aux_open: Option<MultiOpening<S>>,
    pub(super) quotient_open: MultiOpening<S>,
}

/// The preprocessed key: the columns' coefficients, their evaluations on
/// the evaluation domain (stored order) and their unsalted tree on `K`
/// (which shares the evaluations on `K`).
pub(super) struct PrepKey<S: Suite> {
    pub(super) coeffs: Mat<S::F>,
    pub(super) evals: Arc<Mat<S::F>>,
    pub(super) tree: Tree<S>,
}

/// Observes a cap: its digests in order.
pub(super) fn observe_cap<S: Suite>(t: &mut Transcript<S>, cap: &Cap<S>) {
    for digest in cap {
        t.observe_digest(digest);
    }
}

/// Writes a cap: its digests in order, no length (§12.4).
fn write_cap<S: Suite>(w: &mut Writer<S>, cap: &Cap<S>) {
    for digest in cap {
        w.digest(digest);
    }
}

impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// The proof's bytes (spec §12.6, the proof layout; §12.4).
    pub(super) fn encode(&self, proof: &Proof<S, EF, I::Proof>) -> Vec<u8> {
        let mut w = Writer::<S>::new();
        write_cap(&mut w, &proof.round1_cap);
        w.elem(proof.lookup_pow);
        if let Some(cap) = &proof.aux_cap {
            write_cap(&mut w, cap);
        }
        write_cap(&mut w, &proof.quotient_cap);
        w.elem(proof.ood_pow);
        for v in &proof.values {
            w.ext(v);
        }
        w.elem(proof.batch_pow);
        I::encode(&proof.iopp, &mut w);
        for o in [
            proof.prep_open.as_ref(),
            Some(&proof.round1_open),
            proof.aux_open.as_ref(),
            Some(&proof.quotient_open),
        ]
        .into_iter()
        .flatten()
        {
            w.opening(o);
        }
        w.finish()
    }

    /// The input trees' base widths per row: preprocessed, round 1 (main,
    /// randomizer), LogUp, quotient.
    pub(super) fn widths(&self) -> [Vec<usize>; 4] {
        let k = EF::DIMENSION;
        [
            vec![self.program.prep().width],
            vec![self.program.main_width(), k],
            vec![k * self.layout.num_columns()],
            vec![k * self.dims.chunks],
        ]
    }

    /// Decodes a whole proof (§12.4: before any transcript permutation).
    pub(super) fn decode(&self, bytes: &[u8]) -> Result<Proof<S, EF, I::Proof>, DecodeError> {
        let d = &self.dims;
        let mut r = Reader::<S>::new(bytes);
        let cap_len = 1usize << d.cap_height;
        let read_cap = |r: &mut Reader<'_, S>| -> Result<Cap<S>, DecodeError> {
            (0..cap_len).map(|_| r.digest()).collect()
        };
        let round1_cap = read_cap(&mut r)?;
        let lookup_pow = r.elem()?;
        let aux_cap = if self.has_bus() {
            Some(read_cap(&mut r)?)
        } else {
            None
        };
        let quotient_cap = read_cap(&mut r)?;
        let ood_pow = r.elem()?;
        let (nz, nn) = self.num_openings();
        let values = (0..nz + nn)
            .map(|_| r.ext::<EF>())
            .collect::<Result<_, _>>()?;
        let batch_pow = r.elem()?;
        let iopp = I::decode(&self.params, &self.iopp, d.log_t, &mut r)?;
        let widths = self.widths();
        let max_leaves = self.params.num_queries;
        let max_siblings = max_leaves * (d.log_leaves() - d.cap_height);
        let mut opening = |t: usize, salt: usize| {
            let len = d.arity * widths[t].iter().sum::<usize>();
            r.opening(len, salt, max_leaves, max_siblings)
        };
        let salt = self.params.salt_elems;
        let prep_open = match &self.prep {
            Some(_) => Some(opening(0, 0)?),
            None => None,
        };
        let round1_open = opening(1, salt)?;
        let aux_open = if self.has_bus() {
            Some(opening(2, salt)?)
        } else {
            None
        };
        let quotient_open = opening(3, salt)?;
        r.finish()?;
        Ok(Proof {
            round1_cap,
            lookup_pow,
            aux_cap,
            quotient_cap,
            ood_pow,
            values,
            batch_pow,
            iopp,
            prep_open,
            round1_open,
            aux_open,
            quotient_open,
        })
    }
}
