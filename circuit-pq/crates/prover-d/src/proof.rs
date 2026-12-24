//! A proof's messages and their encoding, in protocol order: the first
//! oracle's root, the reduction's messages, ring switching's 64 columns `ŝ`,
//! then the stages' ([`iopp::encode`]). [`crate::encode`] gives the elements'
//! and the openings' form.

use crate::config::Dims;
use crate::encode::{DecodeError, Reader, Writer};
use crate::field::EF;
use crate::iopp::{self, IoppProof};
use crate::merkle::Hash;
use crate::outer::Reduction;
use crate::ring_switch::COLUMNS;

/// A proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DProof {
    /// The root of oracle 1.
    pub root: Hash,
    /// The reduction's messages.
    pub reduction: Reduction,
    /// `ŝ`, ring switching's message.
    pub columns: Vec<EF>,
    /// The stages' messages.
    pub iopp: IoppProof,
}

impl DProof {
    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.hash(&self.root);
        let r = &self.reduction;
        w.efs(&[r.outer_mask_sum]);
        r.outer.iter().for_each(|round| w.efs(round));
        w.efs(&r.values);
        w.efs(&[r.inner_mask_sum]);
        r.inner.iter().for_each(|round| w.efs(round));
        w.efs(&self.columns);
        iopp::encode(&self.iopp, &mut w);
        w.into_bytes()
    }

    /// The proof of lengths `dims` that `bytes` encode. Never panics.
    ///
    /// # Errors
    ///
    /// A [`DecodeError`].
    pub fn from_bytes(dims: &Dims, bytes: &[u8]) -> Result<Self, DecodeError> {
        let mut r = Reader::new(bytes);
        let root = r.hash()?;
        let reduction = Reduction {
            outer_mask_sum: r.ef()?,
            outer: r.rounds(dims.nvar())?,
            values: r.array()?,
            inner_mask_sum: r.ef()?,
            inner: r.rounds(dims.nvar())?,
        };
        let columns = r.efs(COLUMNS)?;
        let iopp = iopp::decode(dims, &mut r)?;
        r.finish()?;
        Ok(Self {
            root,
            reduction,
            columns,
            iopp,
        })
    }
}
