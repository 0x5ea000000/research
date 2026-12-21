//! A proof's messages and their encoding (spec §14.4, in the order of
//! §14.6, *Protocol order*): the first oracle's cap, the reduction's
//! messages, then the stages' ([`iopp::encode`]).

use p3_field::TwoAdicField;
use pq_primitives::Suite;
use pq_prover_b::encode::{DecodeError, Reader, Writer};
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::Cap;

use crate::config::Dims;
use crate::iopp::{self, IoppProof};
pub use crate::outer::Reduction;

/// A proof of prover C.
pub struct CProof<S: Suite, EF> {
    /// The cap of oracle 1.
    pub cap: Cap<S>,
    /// The reduction's messages.
    pub reduction: Reduction<S::F, EF>,
    /// The stages' messages.
    pub iopp: IoppProof<S, EF>,
}

impl<S, EF> CProof<S, EF>
where
    S: Suite<F: TwoAdicField>,
    EF: BExt<S::F>,
{
    /// The proof's one encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::<S>::new();
        self.cap.iter().for_each(|d| w.digest(d));
        let r = &self.reduction;
        w.ext(&r.mask_sum);
        w.elem(r.zero_pow);
        r.rounds.as_flattened().iter().for_each(|c| w.ext(c));
        r.values.iter().for_each(|v| w.ext(v));
        w.elem(r.batch_pow);
        iopp::encode(&self.iopp, &mut w);
        w.finish()
    }

    /// The proof of the configuration `dims` that `bytes` encode, every
    /// length but the openings' from the configuration. For the lengths
    /// [`Dims::new`] gives ([`crate::CConfig::dims`]) it never panics,
    /// whatever the bytes; lengths set by hand are not checked.
    ///
    /// # Errors
    ///
    /// A [`DecodeError`] for bytes that are not a proof's encoding, trailing
    /// bytes included.
    pub fn from_bytes(dims: &Dims, bytes: &[u8]) -> Result<Self, DecodeError> {
        let mut r = Reader::<S>::new(bytes);
        let cap = (0..1usize << dims.stages[0].cap_height)
            .map(|_| r.digest())
            .collect::<Result<_, _>>()?;
        let mask_sum = r.ext()?;
        let zero_pow = r.elem()?;
        let rounds = (0..=dims.log_witness)
            .map(|_| Ok([r.ext()?, r.ext()?, r.ext()?, r.ext()?, r.ext()?]))
            .collect::<Result<_, _>>()?;
        let reduction = Reduction {
            mask_sum,
            zero_pow,
            rounds,
            values: [r.ext()?, r.ext()?, r.ext()?],
            batch_pow: r.elem()?,
        };
        let iopp = iopp::decode(dims, &mut r)?;
        r.finish()?;
        Ok(Self {
            cap,
            reduction,
            iopp,
        })
    }
}

// Clone without a bound on the suite marker `S`.
impl<S: Suite, EF: Clone> Clone for CProof<S, EF> {
    fn clone(&self) -> Self {
        Self {
            cap: self.cap.clone(),
            reduction: self.reduction.clone(),
            iopp: self.iopp.clone(),
        }
    }
}
