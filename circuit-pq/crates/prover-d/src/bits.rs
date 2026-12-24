//! Tables that a sumcheck reads and binds: of `EF` elements, or of bits.
//!
//! A table of bits is not expanded to `EF` before [`LAZY`] of its variables
//! are bound: its entries after `j` challenges are one of the `2^{2^j}` sums of
//! `eq(r, ·)`, read from a small table. The full tables of the rounds that
//! cost the most memory are never written.

use rayon::prelude::*;

use crate::code::eq_table;
use crate::field::{EF, PAR_MIN, Packed, PrimeCharacteristicRing, WIDTH, load, pack_with};

/// The first variables of a table of bits that [`Bits`] binds without
/// expanding it.
pub(crate) const LAZY: usize = 4;

/// A table whose first variable is the most significant bit of its index.
pub(crate) trait Table: Sync {
    /// Entry `i`.
    fn at(&self, i: usize) -> EF;
    /// Entries `i..i + WIDTH`, `i` a multiple of [`WIDTH`].
    fn packed(&self, i: usize) -> Packed;
}

impl Table for [EF] {
    #[inline(always)]
    fn at(&self, i: usize) -> EF {
        self[i]
    }
    #[inline(always)]
    fn packed(&self, i: usize) -> Packed {
        load(self, i)
    }
}

/// A table of `2^n` bits, `n ≥ LAZY + 2`, with up to [`LAZY`] variables bound.
pub(crate) struct Bits {
    /// Bit `s` of word `p` is entry `s·2^{n − LAZY} + p` of the table.
    pub(crate) words: Vec<u16>,
    /// The challenges so far.
    bound: Vec<EF>,
    /// Entry `x` is `Σ_{b ∈ x} eq(bound, b)`.
    sums: Vec<EF>,
}

/// Entry `x` is the sum of the `weights` that the bits of `x` select.
pub(crate) fn subset_sums(weights: &[EF]) -> Vec<EF> {
    let mut out = vec![EF::ZERO; 1 << weights.len()];
    for x in 1..out.len() {
        out[x] = out[x & (x - 1)] + weights[x.trailing_zeros() as usize];
    }
    out
}

impl Bits {
    pub(crate) fn new(bits: &[bool]) -> Self {
        let len = bits.len() >> LAZY;
        assert!(bits.len().is_power_of_two() && len >= WIDTH);
        let mut words = vec![0u16; len];
        words
            .par_chunks_mut(PAR_MIN)
            .enumerate()
            .for_each(|(c, words)| {
                for (s, part) in bits.chunks(len).enumerate() {
                    for (w, &b) in words.iter_mut().zip(&part[c * PAR_MIN..]) {
                        *w |= u16::from(b) << s;
                    }
                }
            });
        Self {
            words,
            bound: Vec::new(),
            sums: subset_sums(&[EF::ONE]),
        }
    }

    /// Binds the first free variable to `r`.
    pub(crate) fn bind(&mut self, r: EF) {
        assert!(self.bound.len() + 1 < LAZY, "expand instead");
        self.bound.push(r);
        self.sums = subset_sums(&eq_table(&self.bound));
    }

    /// The table with its `LAZY`-th variable bound to `r`.
    pub(crate) fn expand(mut self, r: EF) -> Vec<EF> {
        self.bound.push(r);
        assert_eq!(self.bound.len(), LAZY, "bind first");
        let eq = eq_table(&self.bound);
        let (lo, hi) = eq.split_at(8);
        let (lo, hi) = (subset_sums(lo), subset_sums(hi));
        let entry = |w: &u16| lo[usize::from(w & 0xff)] + hi[usize::from(w >> 8)];
        let words = self.words.par_iter().with_min_len(PAR_MIN);
        words.map(entry).collect()
    }

    /// The bits of `w` that belong to one entry: every `2^{LAZY − j}`-th from
    /// bit 0, moved together.
    #[inline(always)]
    fn index(&self, w: u16) -> usize {
        let w = usize::from(w);
        match self.bound.len() {
            0 => w & 1,
            1 => (w & 1) | (w >> 7 & 2),
            2 => (w & 1) | (w >> 3 & 2) | (w >> 6 & 4) | (w >> 9 & 8),
            _ => {
                let w = w & 0x5555;
                let w = (w | w >> 1) & 0x3333;
                let w = (w | w >> 2) & 0x0f0f;
                (w | w >> 4) & 0xff
            }
        }
    }
}

impl Table for Bits {
    #[inline(always)]
    fn at(&self, i: usize) -> EF {
        let len = self.words.len();
        self.sums[self.index(self.words[i & (len - 1)] >> (i / len))]
    }
    #[inline(always)]
    fn packed(&self, i: usize) -> Packed {
        let len = self.words.len();
        let words = &self.words[i & (len - 1)..][..WIDTH];
        let s = i / len;
        pack_with(|lane| self.sums[self.index(words[lane] >> s)])
    }
}

#[cfg(test)]
mod tests {
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    use super::*;
    use crate::rng::ef;
    use crate::stage::bind;

    /// The entries of a lazily bound table are those of the expanded one, at
    /// every round.
    #[test]
    fn lazy_binding_matches_the_expanded_table() {
        let mut rng = StdRng::seed_from_u64(1);
        for n in [6, 9] {
            let bits: Vec<bool> = (0..1 << n).map(|_| rng.random()).collect();
            let mut full: Vec<EF> = bits.iter().map(|&b| EF::from_bool(b)).collect();
            let mut lazy = Bits::new(&bits);
            for j in 0..LAZY {
                for (i, &x) in full.iter().enumerate() {
                    assert_eq!(lazy.at(i), x, "round {j}");
                }
                for i in (0..full.len()).step_by(WIDTH) {
                    assert_eq!(lazy.packed(i), load(&full, i));
                }
                let r = ef(&mut rng);
                bind(&mut full, r);
                if j + 1 < LAZY {
                    lazy.bind(r);
                } else {
                    assert_eq!(lazy.expand(r), full);
                    break;
                }
            }
        }
    }
}
