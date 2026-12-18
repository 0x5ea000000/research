//! The proof encoding of spec §12.4: a proof is a byte string, the prover's
//! messages in the order of §12.6, each encoded as follows.
//!
//! - **Elements.** A base element is its canonical integer, little-endian,
//!   at a fixed width ([`elem_bytes`]: 8 bytes on Goldilocks, 4 on
//!   KoalaBear); the decoder rejects a value `≥ p`. An extension element is
//!   its `k` coordinates in `BasedVectorSpace` order, a digest its `D`
//!   elements, a cap its digests in order, a proof-of-work witness one base
//!   element.
//! - **Lengths.** A variable length is an unsigned LEB128 integer in its
//!   minimal form, at most 64 bits; the decoder rejects a non-minimal one
//!   (a last byte `0x00` after another byte) and one that does not fit 64
//!   bits. Lengths the statement and the configuration fix are not encoded;
//!   the query-dependent counts of a multi-opening are, each before the list
//!   it counts ([`Writer::opening`]): the number of opened leaves, the
//!   leaves (each its contents, then its salt), the number of siblings, the
//!   siblings.
//! - **Rejections.** A count above the configuration's bound is rejected
//!   ([`Reader::count`]) before anything is allocated, and so is a count the
//!   remaining bytes cannot hold; [`Reader::finish`] rejects trailing bytes.
//!   That each count *equals* the count the query positions give is the
//!   verifier's check once it has sampled them
//!   ([`crate::merkle::verify_opening`]).
//!
//! Every proof thus has one encoding, and a malformed proof is rejected
//! before any transcript permutation (the verifier decodes the whole proof
//! first).

use core::fmt;
use core::marker::PhantomData;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{Digest, Suite};

use crate::merkle::MultiOpening;

/// The fixed byte width of a base element of `F`: the bytes of `p − 1`
/// (8 on Goldilocks, 4 on KoalaBear).
pub fn elem_bytes<F: PrimeField64>() -> usize {
    (64 - (F::ORDER_U64 - 1).leading_zeros()).div_ceil(8) as usize
}

/// Why a byte string is not a proof's encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// The bytes end inside an item, or a count asks for more bytes than
    /// remain.
    Eof,
    /// An element's integer is `≥ p`.
    NonCanonical,
    /// A LEB128 length is not minimal (last byte `0x00` after another byte).
    NonMinimal,
    /// A LEB128 length does not fit 64 bits.
    Overflow,
    /// A count exceeds the configuration's bound, or a multi-opening's leaf
    /// (its elements and salt) is too long to be counted in bytes.
    TooLong,
    /// Bytes remain after the last item.
    TrailingBytes,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Eof => "unexpected end of the proof",
            Self::NonCanonical => "non-canonical field element",
            Self::NonMinimal => "non-minimal LEB128 length",
            Self::Overflow => "LEB128 length above 64 bits",
            Self::TooLong => "count above the configuration's bound",
            Self::TrailingBytes => "trailing bytes after the proof",
        })
    }
}

impl std::error::Error for DecodeError {}

/// The encoder of §12.4.
#[derive(Clone)]
pub struct Writer<S: Suite> {
    bytes: Vec<u8>,
    _suite: PhantomData<S>,
}

impl<S: Suite> Writer<S> {
    /// An empty encoding.
    pub fn new() -> Self {
        Self {
            bytes: Vec::new(),
            _suite: PhantomData,
        }
    }

    /// A base element: its canonical integer, little-endian, fixed width.
    pub fn elem(&mut self, x: S::F) {
        let width = elem_bytes::<S::F>();
        self.bytes
            .extend_from_slice(&x.as_canonical_u64().to_le_bytes()[..width]);
    }

    /// Base elements in order (a list of fixed length: no count).
    pub fn elems(&mut self, xs: &[S::F]) {
        xs.iter().for_each(|&x| self.elem(x));
    }

    /// An extension element: its coordinates in `BasedVectorSpace` order.
    pub fn ext<EF: BasedVectorSpace<S::F>>(&mut self, x: &EF) {
        self.elems(x.as_basis_coefficients_slice());
    }

    /// A digest: its `D` elements.
    ///
    /// # Panics
    ///
    /// If the digest does not have `D` elements.
    pub fn digest(&mut self, x: &Digest<S::F>) {
        assert_eq!(x.0.len(), S::DIGEST_LEN, "digest length");
        self.elems(&x.0);
    }

    /// A variable length: minimal unsigned LEB128.
    pub fn len(&mut self, mut n: u64) {
        loop {
            let group = (n & 0x7f) as u8;
            n >>= 7;
            if n == 0 {
                self.bytes.push(group);
                return;
            }
            self.bytes.push(group | 0x80);
        }
    }

    /// A multi-opening: the number of opened leaves, each leaf's contents
    /// then its salt (none in a public tree), the number of siblings, the
    /// siblings.
    ///
    /// # Panics
    ///
    /// If the opening has salts but not one per leaf.
    pub fn opening(&mut self, opening: &MultiOpening<S>) {
        let salted = !opening.salts.is_empty();
        assert!(
            !salted || opening.salts.len() == opening.rows.len(),
            "one salt per opened leaf"
        );
        self.len(opening.rows.len() as u64);
        for (k, row) in opening.rows.iter().enumerate() {
            self.elems(row);
            if salted {
                self.elems(&opening.salts[k]);
            }
        }
        self.len(opening.siblings.len() as u64);
        opening.siblings.iter().for_each(|s| self.digest(s));
    }

    /// The encoded bytes.
    pub fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

impl<S: Suite> Default for Writer<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S: Suite> fmt::Debug for Writer<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Writer")
            .field("bytes", &self.bytes)
            .finish()
    }
}

/// The decoder of §12.4: every read checks canonicity, minimality and
/// bounds, and [`Reader::finish`] rejects trailing bytes. It never panics on
/// its input.
#[derive(Clone)]
pub struct Reader<'a, S: Suite> {
    bytes: &'a [u8],
    _suite: PhantomData<S>,
}

impl<'a, S: Suite> Reader<'a, S> {
    /// A decoder of `bytes`.
    pub fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            _suite: PhantomData,
        }
    }

    /// The next `n` bytes.
    fn take(&mut self, n: usize) -> Result<&'a [u8], DecodeError> {
        if n > self.bytes.len() {
            return Err(DecodeError::Eof);
        }
        let (head, tail) = self.bytes.split_at(n);
        self.bytes = tail;
        Ok(head)
    }

    /// Fails unless `n` items of `size` bytes each can remain: the check to
    /// make before allocating for `n` items.
    ///
    /// # Errors
    ///
    /// [`DecodeError::Eof`].
    pub fn room(&self, n: usize, size: usize) -> Result<(), DecodeError> {
        match n.checked_mul(size) {
            Some(total) if total <= self.bytes.len() => Ok(()),
            _ => Err(DecodeError::Eof),
        }
    }

    /// A base element; rejects an integer `≥ p`.
    ///
    /// # Errors
    ///
    /// [`DecodeError::Eof`], [`DecodeError::NonCanonical`].
    pub fn elem(&mut self) -> Result<S::F, DecodeError> {
        let width = elem_bytes::<S::F>();
        let mut le = [0u8; 8];
        le[..width].copy_from_slice(self.take(width)?);
        let v = u64::from_le_bytes(le);
        if v >= S::F::ORDER_U64 {
            return Err(DecodeError::NonCanonical);
        }
        Ok(S::F::from_u64(v))
    }

    /// `n` base elements (a list of fixed length).
    ///
    /// # Errors
    ///
    /// As [`Self::elem`]; [`DecodeError::Eof`] before allocating if fewer
    /// than `n` elements remain.
    pub fn elems(&mut self, n: usize) -> Result<Vec<S::F>, DecodeError> {
        self.room(n, elem_bytes::<S::F>())?;
        (0..n).map(|_| self.elem()).collect()
    }

    /// An extension element (its `k` coordinates).
    ///
    /// # Errors
    ///
    /// As [`Self::elem`].
    pub fn ext<EF: BasedVectorSpace<S::F>>(&mut self) -> Result<EF, DecodeError> {
        let coords = self.elems(EF::DIMENSION)?;
        Ok(EF::from_basis_coefficients_fn(|i| coords[i]))
    }

    /// A digest (`D` elements).
    ///
    /// # Errors
    ///
    /// As [`Self::elem`].
    pub fn digest(&mut self) -> Result<Digest<S::F>, DecodeError> {
        self.elems(S::DIGEST_LEN).map(Digest)
    }

    /// A variable length: minimal unsigned LEB128 of at most 64 bits.
    ///
    /// # Errors
    ///
    /// [`DecodeError::Eof`], [`DecodeError::NonMinimal`],
    /// [`DecodeError::Overflow`].
    pub fn len_minimal(&mut self) -> Result<u64, DecodeError> {
        let mut value = 0u64;
        for i in 0..10 {
            let byte = self.take(1)?[0];
            let group = u64::from(byte & 0x7f);
            // The tenth byte holds bit 63 only.
            if i == 9 && group > 1 {
                return Err(DecodeError::Overflow);
            }
            value |= group << (7 * i);
            if byte & 0x80 == 0 {
                if i > 0 && byte == 0 {
                    return Err(DecodeError::NonMinimal);
                }
                return Ok(value);
            }
        }
        Err(DecodeError::Overflow)
    }

    /// A count bounded by the configuration: a length of at most `max`.
    ///
    /// # Errors
    ///
    /// As [`Self::len_minimal`]; [`DecodeError::TooLong`] above `max`.
    pub fn count(&mut self, max: usize) -> Result<usize, DecodeError> {
        let n = self.len_minimal()?;
        if n > max as u64 {
            return Err(DecodeError::TooLong);
        }
        Ok(n as usize)
    }

    /// A multi-opening ([`Writer::opening`]) of leaves of `leaf_len` base
    /// elements and `salt_elems` salt elements (`0`: a public tree), with at
    /// most `max_leaves` leaves (`num_queries`) and `max_siblings` siblings
    /// (`num_queries · (log2 L − c')`, §12.4).
    ///
    /// # Errors
    ///
    /// As [`Self::elem`] and [`Self::count`]; [`DecodeError::TooLong`] if a
    /// leaf's byte size overflows.
    pub fn opening(
        &mut self,
        leaf_len: usize,
        salt_elems: usize,
        max_leaves: usize,
        max_siblings: usize,
    ) -> Result<MultiOpening<S>, DecodeError> {
        let width = elem_bytes::<S::F>();
        let leaves = self.count(max_leaves)?;
        let per_leaf = leaf_len
            .checked_add(salt_elems)
            .and_then(|n| n.checked_mul(width))
            .ok_or(DecodeError::TooLong)?;
        self.room(leaves, per_leaf)?;
        let mut rows = Vec::with_capacity(leaves);
        let mut salts = Vec::with_capacity(if salt_elems > 0 { leaves } else { 0 });
        for _ in 0..leaves {
            rows.push(self.elems(leaf_len)?);
            if salt_elems > 0 {
                salts.push(self.elems(salt_elems)?);
            }
        }
        let count = self.count(max_siblings)?;
        self.room(count, S::DIGEST_LEN * width)?;
        let siblings = (0..count)
            .map(|_| self.digest())
            .collect::<Result<_, _>>()?;
        Ok(MultiOpening {
            rows,
            salts,
            siblings,
        })
    }

    /// Ends the decoding.
    ///
    /// # Errors
    ///
    /// [`DecodeError::TrailingBytes`] if bytes remain.
    pub fn finish(self) -> Result<(), DecodeError> {
        if self.bytes.is_empty() {
            Ok(())
        } else {
            Err(DecodeError::TrailingBytes)
        }
    }
}
