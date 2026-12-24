//! The constraint system as the protocol reads it: the rank-1 rows of a
//! statement's circuit laid out over `z`, and the evaluation of its matrices.
//!
//! **Layout.** `z` has `2ℓ` bits, `ℓ = 2^n`: the input half `(1, publics, 0…)`
//! then the witness half `(variables, 0…)`. `A`, `B`, `C` are `2ℓ × 2ℓ` over
//! GF(2), rows after the last constraint zero. Every table's first variable
//! is the most significant bit of its index, so the first column variable
//! selects the half (prover C puts the half in the last coordinate; the
//! difference is a relabelling).

use std::borrow::{Borrow, Cow};

use rayon::prelude::*;

use crate::circuit::r1cs::R1cs;
use crate::code::eq_table;
use crate::field::{EF, PAR_MIN, PrimeCharacteristicRing};
use crate::ring_switch::MASK;

/// A constraint system over GF(2) in the layout above: per constraint, the
/// `z` indices of the non-zero entries of its rows of `A`, `B`, `C`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    /// `n`: each half of `z` has `2^n` bits.
    pub log_half: usize,
    /// The public values.
    pub num_public: usize,
    /// The witness bits.
    pub num_witness: usize,
    /// The constraints.
    pub rows: Vec<[Vec<u32>; 3]>,
}

/// A constraint system's matrices, as the protocol reads them.
///
/// [`Instance`] reads every non-zero and is the reference.
/// [`crate::circuit::blocks::Blocked`] reads a repeated block once, in time
/// `nnz(block) + nnz(glue) + #copies`.
pub trait MatrixEval: Send + Sync {
    /// `[Ã(x, y), B̃(x, y), C̃(x, y)]`, `x` the row point and `y` the column
    /// point, each of `n + 1` coordinates.
    fn eval(&self, x: &[EF], y: &[EF]) -> [EF; 3];

    /// The prover's `τ = Σ_M ρ^M·Mᵀ·eq(α, ·)`, the inner sumcheck's table.
    fn tau(&self, alpha: &[EF], rho: EF) -> Vec<EF>;

    /// `[Az, Bz, Cz]`.
    fn products(&self, z: &[bool]) -> [Vec<bool>; 3];

    /// Every row.
    fn instance(&self) -> Cow<'_, Instance>;
}

/// The first row where `a ∘ b = c` fails, for `[Az, Bz, Cz]`.
pub(crate) fn first_violation([a, b, c]: &[Vec<bool>; 3]) -> Option<usize> {
    let chunks = (0..a.len().div_ceil(PAR_MIN)).into_par_iter();
    chunks.find_map_first(|chunk| {
        let from = chunk * PAR_MIN;
        (from..a.len().min(from + PAR_MIN)).find(|&r| (a[r] & b[r]) != c[r])
    })
}

/// `z = (1, publics, 0…; witness, 0…)`, halves of `2^{log_half}` bits.
pub(crate) fn assignment(log_half: usize, publics: &[bool], witness: &[bool]) -> Vec<bool> {
    let half = 1 << log_half;
    let mut z = vec![false; 2 * half];
    z[0] = true;
    z[1..1 + publics.len()].copy_from_slice(publics);
    z[half..half + witness.len()].copy_from_slice(witness);
    z
}

/// The input half's multilinear extension at `r'`: `Σ_i eq(r', i)·z_i` over
/// the constant and the public values (`publics` in `z` order).
pub(crate) fn input_eval(publics: &[bool], r: &[EF]) -> EF {
    // Only indices below 2^l are non-zero: eq(r, i) = Π_hi (1 + r_k)·eq(r_lo, i).
    let l = (publics.len() + 1).next_power_of_two().trailing_zeros() as usize;
    let (hi, lo) = r.split_at(r.len() - l.min(r.len()));
    let zero_hi = hi.iter().fold(EF::ONE, |a, &x| a * (EF::ONE + x));
    let sum: EF = core::iter::once(true)
        .chain(publics.iter().copied())
        .zip(eq_table(lo))
        .filter(|(b, _)| *b)
        .map(|(_, e)| e)
        .sum();
    zero_hi * sum
}

impl MatrixEval for Instance {
    fn eval(&self, x: &[EF], y: &[EF]) -> [EF; 3] {
        let (ex, ey) = (eq_table(x), eq_table(y));
        let mut out = [EF::ZERO; 3];
        for (row, m) in self.rows.iter().enumerate() {
            for (o, cols) in out.iter_mut().zip(m) {
                let s: EF = cols.iter().map(|&c| ey[c as usize]).sum();
                *o += ex[row] * s;
            }
        }
        out
    }

    fn tau(&self, alpha: &[EF], rho: EF) -> Vec<EF> {
        let lambda = eq_table(alpha);
        let mut tau = vec![EF::ZERO; 2 << self.log_half];
        for (m, &l) in self.rows.iter().zip(&lambda) {
            for (w, cols) in [EF::ONE, rho, rho * rho].iter().zip(m) {
                let x = *w * l;
                cols.iter().for_each(|&c| tau[c as usize] += x);
            }
        }
        tau
    }

    fn products(&self, z: &[bool]) -> [Vec<bool>; 3] {
        core::array::from_fn(|k| {
            let row = |m: &[Vec<u32>; 3]| m[k].iter().fold(false, |a, &c| a ^ z[c as usize]);
            let mut out: Vec<bool> = self.rows.par_iter().map(row).collect();
            out.resize(2 << self.log_half, false);
            out
        })
    }

    fn instance(&self) -> Cow<'_, Instance> {
        Cow::Borrowed(self)
    }
}

impl Instance {
    /// The variables of `z`.
    pub fn nvar(&self) -> usize {
        self.log_half + 1
    }

    /// The first row where `Az ∘ Bz = Cz` fails.
    pub fn first_violation(&self, z: &[bool]) -> Option<usize> {
        first_violation(&self.products(z))
    }
}

impl Instance {
    /// The instance of a circuit built with `store`, and its assignment split
    /// into the public values and the witness, both in allocation order. The
    /// half is `2^n` with `n ≥ 6` the least that holds the witness and then
    /// the ring-switching mask ([`MASK`] packed elements),
    /// the constant with the public values, and half the rows.
    pub fn from_r1cs(cs: &R1cs) -> (Instance, Vec<bool>, Vec<bool>) {
        let vals = cs.assignment();
        let num_public = cs.num_public();
        let num_witness = cs.num_witness();
        let rows = cs.constraints().len();
        let need = (64 * (num_witness.div_ceil(64) + MASK))
            .max(1 + num_public)
            .max(rows.div_ceil(2))
            .max(1);
        let log_half = (need.next_power_of_two().trailing_zeros() as usize).max(6);
        let half = 1u32 << log_half;
        let mut map = vec![0u32; vals.len()];
        let mut is_public = vec![false; vals.len()];
        for (j, &v) in cs.public_vars().iter().enumerate() {
            map[v as usize] = 1 + j as u32;
            is_public[v as usize] = true;
        }
        let (mut publics, mut witness) = (
            Vec::with_capacity(num_public),
            Vec::with_capacity(num_witness),
        );
        for v in 1..vals.len() {
            if is_public[v] {
                publics.push(vals[v]);
            } else {
                map[v] = half + witness.len() as u32;
                witness.push(vals[v]);
            }
        }
        let rows = cs
            .constraints()
            .iter()
            .map(|abc| {
                core::array::from_fn(|m| {
                    let mut cols: Vec<u32> = abc[m].iter().map(|&v| map[v as usize]).collect();
                    cols.sort_unstable();
                    cols
                })
            })
            .collect();
        (
            Instance {
                log_half,
                num_public,
                num_witness,
                rows,
            },
            publics,
            witness,
        )
    }

    /// `z = (1, publics, 0…; witness, 0…)`.
    pub fn z(&self, publics: &[bool], witness: &[bool]) -> Vec<bool> {
        assignment(self.log_half, publics, witness)
    }

    /// The digest the transcript absorbs: BLAKE3 (`derive_key` mode) over the
    /// dimensions and every row, all integers little-endian (`u64` for the
    /// four dimensions, `u32` for a row's length and indices).
    pub fn digest(&self) -> [u8; 32] {
        let dims = [self.log_half, self.num_public, self.num_witness];
        digest(dims, self.rows.len(), self.rows.iter())
    }
}

/// [`Instance::digest`] from the rows one at a time; `dims` are `log_half`,
/// `num_public` and `num_witness`.
pub(crate) fn digest(
    dims: [usize; 3],
    num_rows: usize,
    rows: impl Iterator<Item: Borrow<[Vec<u32>; 3]>>,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("logos prover-d v0 r1cs digest");
    for d in dims.into_iter().chain([num_rows]) {
        h.update(&(d as u64).to_le_bytes());
    }
    let mut bytes = Vec::new();
    for row in rows {
        bytes.clear();
        for cols in row.borrow() {
            bytes.extend((cols.len() as u32).to_le_bytes());
            bytes.extend(cols.iter().flat_map(|c| c.to_le_bytes()));
        }
        h.update(&bytes);
    }
    *h.finalize().as_bytes()
}
