//! The proof's byte encoding: a writer, a reader that never panics, and an
//! opening's form.
//!
//! An `EF` element is 24 bytes (its three `K` coordinates, 8 bytes each,
//! little-endian); every bit string is an element, so nothing is checked for
//! range. An opening is its leaf count (`u32` LE, between 1 and `t_i`), the
//! leaves, its sibling count (`u32` LE, at most `t_i·log2 m_i`) and the
//! siblings. Every other length is fixed by the configuration, so one byte
//! string decodes one way.

use core::fmt;

use crate::config::Stage;
use crate::field::{EF, K, PrimeCharacteristicRing, from_bytes, to_bytes};
use crate::merkle::{Hash, Opening};

/// Why bytes are not a proof's encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// The bytes end before the proof does.
    Truncated,
    /// Bytes are left after the proof.
    Trailing,
    /// A leaf or sibling count out of range.
    Count,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Truncated => "truncated",
            Self::Trailing => "trailing bytes",
            Self::Count => "a count out of range",
        })
    }
}

impl std::error::Error for DecodeError {}

/// The bytes written so far.
#[derive(Default)]
pub struct Writer(Vec<u8>);

impl Writer {
    pub(crate) fn hash(&mut self, h: &Hash) {
        self.0.extend(h);
    }

    pub(crate) fn nonce(&mut self, nonce: u64) {
        self.0.extend(nonce.to_le_bytes());
    }

    pub(crate) fn efs(&mut self, xs: &[EF]) {
        xs.iter().for_each(|&x| self.0.extend(to_bytes(x)));
    }

    fn count(&mut self, n: usize) {
        self.0.extend((n as u32).to_le_bytes());
    }

    pub(crate) fn opening(&mut self, opening: &Opening) {
        self.count(opening.leaves.len());
        let elems = opening.leaves.iter().flatten();
        elems.for_each(|k| self.0.extend(k.to_bits().to_le_bytes()));
        self.count(opening.siblings.len());
        opening.siblings.iter().for_each(|s| self.hash(s));
    }

    /// The bytes.
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

/// The bytes left to read.
pub struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    /// A reader of `bytes`.
    pub fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }

    fn take<const N: usize>(&mut self) -> Result<[u8; N], DecodeError> {
        let (head, tail) = self.0.split_first_chunk().ok_or(DecodeError::Truncated)?;
        self.0 = tail;
        Ok(*head)
    }

    pub(crate) fn hash(&mut self) -> Result<Hash, DecodeError> {
        self.take()
    }

    pub(crate) fn nonce(&mut self) -> Result<u64, DecodeError> {
        Ok(u64::from_le_bytes(self.take()?))
    }

    pub(crate) fn ef(&mut self) -> Result<EF, DecodeError> {
        Ok(from_bytes(&self.take()?))
    }

    pub(crate) fn efs(&mut self, n: usize) -> Result<Vec<EF>, DecodeError> {
        (0..n).map(|_| self.ef()).collect()
    }

    /// `rounds` rounds of `N` coefficients.
    pub(crate) fn rounds<const N: usize>(
        &mut self,
        rounds: usize,
    ) -> Result<Vec<[EF; N]>, DecodeError> {
        (0..rounds).map(|_| self.array()).collect()
    }

    pub(crate) fn array<const N: usize>(&mut self) -> Result<[EF; N], DecodeError> {
        let mut out = [EF::ZERO; N];
        for x in &mut out {
            *x = self.ef()?;
        }
        Ok(out)
    }

    fn count(&mut self, range: core::ops::RangeInclusive<usize>) -> Result<usize, DecodeError> {
        let n = u32::from_le_bytes(self.take()?) as usize;
        if range.contains(&n) {
            Ok(n)
        } else {
            Err(DecodeError::Count)
        }
    }

    /// An opening of `stage`'s oracle, whose sent leaves hold `leaf_len`
    /// elements.
    pub(crate) fn opening(
        &mut self,
        stage: &Stage,
        leaf_len: usize,
    ) -> Result<Opening, DecodeError> {
        let leaf = |r: &mut Self| {
            (0..leaf_len)
                .map(|_| Ok(K::new(u64::from_le_bytes(r.take()?))))
                .collect::<Result<Vec<K>, DecodeError>>()
        };
        let leaves = self.count(1..=stage.queries)?;
        let leaves = (0..leaves).map(|_| leaf(self)).collect::<Result<_, _>>()?;
        let siblings = self.count(0..=stage.queries * stage.log_domain)?;
        let siblings = (0..siblings)
            .map(|_| self.hash())
            .collect::<Result<_, _>>()?;
        Ok(Opening { leaves, siblings })
    }

    /// Refuses bytes left over.
    ///
    /// # Errors
    ///
    /// [`DecodeError::Trailing`].
    pub fn finish(self) -> Result<(), DecodeError> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(DecodeError::Trailing)
        }
    }
}
