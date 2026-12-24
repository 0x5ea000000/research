//! Ring switching (Diamond–Posen, ePrint 2024/504, Construction 3.1): from the claim `w̃(r') = s` on the
//! witness bits to a linear claim `⟨A, w'⟩ = μ` on the packed witness `w' ∈
//! K^{2^{n−6}}`, with `w'_i = Σ_v w[64i + v]·x^v`.
//!
//! Split `r' = (r_hi, r_lo)`, `r_lo` the last 6 coordinates (the bit inside
//! an element). The prover sends the 64 partial evaluations
//!
//! `ŝ_v = Σ_i eq(r_hi, i)·w[64i + v] ∈ EF`, `v < 64`,
//!
//! the columns of DP's `ŝ ∈ EF ⊗ K`. The verifier checks `s = Σ_v eq(r_lo,
//! v)·ŝ_v`. Read across, the same 64 × 192 bit matrix gives the rows
//! `ŝ'_u ∈ K` (bit `v` of `ŝ'_u` is GF(2)-coordinate `u` of `ŝ_v`), and the
//! honest rows are `ŝ'_u = Σ_i e_{i,u}·w'_i` with `e_{i,u}` coordinate `u` of
//! `eq(r_hi, i)`: K-linear in `w'`, with coefficients in GF(2). The verifier
//! batches the 192 row claims by `ρ ← EF`:
//!
//! `μ = Σ_u ρ^u·ŝ'_u = ⟨A, w'⟩`, `A_i = Σ_u ρ^u·e_{i,u}`.
//!
//! If every row claim holds, the columns are the true partial evaluations
//! (the bit matrix is the same), so `s` is `w̃(r')`; a false row claim
//! survives the batching with probability at most `191/|EF|`. This is DP's
//! argument with the batching by powers of `ρ` instead of `eq(r'', ·)`.
//!
//! **Masking `ŝ`** (prover D's own: ePrint 2026/391 has no ring switching). The
//! [`MASK`] packed elements after the witness, at `S = [W, W + MASK)`, hold
//! uniform bits, and no constraint reads them. Column `v` of `ŝ` is then its
//! witness part plus `Σ_{i∈S} eq(r_hi, i)·bit_v(R_i)`, so `ŝ` is uniform on
//! `EF^64` and independent of everything else exactly when the values
//! `eq(r_hi, i)`, `i ∈ S`, span `EF` over GF(2) ([`mask_spans`]). That event
//! depends on the public `r'` alone; the prover restarts the attempt when it
//! fails, as prover C does for `α_nvar ∈ {0, 1}`. `w̃(r')` itself is never
//! sent: the verifier reads it as the column check of `ŝ`.

use crate::circuit::instance::input_eval;
use crate::code::eq_table;
use crate::config::DConfig;
use crate::field::{EF, K, PrimeCharacteristicRing, dot, powers, to_bytes};
use crate::outer::Outcome;
use crate::stage::Claim;
use crate::transcript::Transcript;

/// The columns of `ŝ`, one per bit of a packed element.
pub const COLUMNS: usize = 64;

/// Coordinates of an `EF` element over GF(2).
const ROWS: usize = 192;

/// Packed elements of the ring-switching mask.
pub const MASK: usize = 256;

/// Whether `eq(r_hi, i)` for `i ∈ [at, at + MASK)` span `EF` over GF(2).
pub fn mask_spans(r: &[EF], at: usize) -> bool {
    let (r_hi, _) = r.split_at(r.len() - 6);
    let eq = eq_table(r_hi);
    // Gaussian elimination on 192-bit vectors, pivots by leading bit.
    let mut basis: Vec<[u64; 3]> = Vec::new();
    for e in &eq[at..at + MASK] {
        let mut v = e.coefficients().map(K::to_bits);
        for b in &basis {
            let lead = lead(b);
            if v[lead / 64] >> (lead % 64) & 1 == 1 {
                (0..3).for_each(|c| v[c] ^= b[c]);
            }
        }
        if v != [0; 3] {
            basis.push(v);
            basis.sort_by_key(|b| core::cmp::Reverse(lead(b)));
        }
    }
    basis.len() == ROWS
}

fn lead(v: &[u64; 3]) -> usize {
    (0..3)
        .rev()
        .find(|&c| v[c] != 0)
        .map(|c| 64 * c + 63 - v[c].leading_zeros() as usize)
        .unwrap_or(0)
}

/// The prover's message `ŝ` (64 columns), from the witness bits as packed
/// (a prefix of the half; the rest is zero).
pub fn columns(packed: &[K], r: &[EF]) -> Vec<EF> {
    let (r_hi, _) = r.split_at(r.len() - 6);
    let eq = eq_table(r_hi);
    assert!(eq.len() >= packed.len());
    let mut s = vec![EF::ZERO; COLUMNS];
    for (&e, w) in eq.iter().zip(packed) {
        let mut bits = w.to_bits();
        while bits != 0 {
            let v = bits.trailing_zeros() as usize;
            s[v] += e;
            bits &= bits - 1;
        }
    }
    s
}

/// `Σ_v eq(r_lo, v)·ŝ_v`, which must equal the claimed `w̃(r')`.
pub fn column_check(s_hat: &[EF], r: &[EF]) -> EF {
    dot(&eq_table(&r[r.len() - 6..]), s_hat)
}

/// `μ = Σ_u ρ^u·ŝ'_u`.
pub fn batched_rows(s_hat: &[EF], rho: EF) -> EF {
    let p = powers(rho, ROWS);
    (0..ROWS)
        .map(|u| {
            let bit = |v: usize| s_hat[v].coefficients()[u / 64].to_bits() >> (u % 64) & 1;
            let row = K::new((0..64).fold(0u64, |acc, v| acc | bit(v) << v));
            p[u] * row
        })
        .sum()
}

/// The form `A` on the first `len` packed elements.
pub fn form(r: &[EF], rho: EF, len: usize) -> Vec<EF> {
    let (r_hi, _) = r.split_at(r.len() - 6);
    let p = powers(rho, ROWS);
    // Σ_{u: bit u of e} ρ^u by bytes: table b holds the sums over the 256
    // subsets of bits 8b…8b + 7.
    let tables: Vec<[EF; 256]> = (0..ROWS / 8)
        .map(|b| {
            let mut t = [EF::ZERO; 256];
            for x in 1..256usize {
                let low = x.trailing_zeros() as usize;
                t[x] = t[x & (x - 1)] + p[8 * b + low];
            }
            t
        })
        .collect();
    eq_table(r_hi)[..len]
        .iter()
        .map(|e| {
            to_bytes(*e)
                .iter()
                .zip(&tables)
                .map(|(&x, t)| t[usize::from(x)])
                .sum()
        })
        .collect()
}

/// Packs bits, 64 an element, bit `v` of element `i` being `bits[64i + v]`.
pub fn pack(bits: &[bool]) -> Vec<K> {
    bits.chunks(64)
        .map(|c| {
            K::new(
                c.iter()
                    .enumerate()
                    .fold(0u64, |a, (v, &b)| a | (b as u64) << v),
            )
        })
        .collect()
}

impl DConfig {
    /// The first stage's claim, computed by the prover and the verifier: ring
    /// switching's `⟨A, w'⟩ = Σ_u ρ_rs^u·ŝ'_u` plus the reduction's claims on
    /// the auxiliary block ([`Outcome::aux_claim`]), with `z̃(r) = (1 +
    /// r_0)·ṽ(r') + r_0·w̃(r')` and `w̃(r')` the column check of `ŝ`.
    pub(crate) fn first_claim(
        &self,
        publics: &[bool],
        outcome: &Outcome,
        columns: &[EF],
        transcript: &mut Transcript,
    ) -> Claim {
        let rho = transcript.sample();
        let lambda = transcript.sample();
        let (r0, point) = (outcome.r[0], &outcome.r[1..]);
        let w_eval = column_check(columns, point);
        let z_eval = (EF::ONE + r0) * input_eval(publics, point) + r0 * w_eval;
        let (aux, aux_value) = outcome.aux_claim(z_eval, lambda);
        let mut form = form(point, rho, self.dims.shape.witness_len + MASK);
        form.extend(aux);
        Claim {
            form,
            value: batched_rows(columns, rho) + aux_value,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    use crate::rng::ef as re;

    /// The column check gives the bit-level evaluation, and the batched rows
    /// equal the packed linear form; a wrong column breaks the latter.
    #[test]
    fn packed_claim_equals_bit_claim() {
        let mut rng = StdRng::seed_from_u64(1);
        let n = 10;
        let bits: Vec<bool> = (0..1 << n).map(|_| rng.random()).collect();
        let packed = pack(&bits);
        let r: Vec<EF> = (0..n).map(|_| re(&mut rng)).collect();
        let bit_claim: EF = eq_table(&r)
            .iter()
            .zip(&bits)
            .filter(|(_, b)| **b)
            .map(|(&e, _)| e)
            .sum();
        let s_hat = columns(&packed, &r);
        assert_eq!(column_check(&s_hat, &r), bit_claim);
        let rho = re(&mut rng);
        let a = form(&r, rho, packed.len());
        let packed_ef: Vec<EF> = packed.iter().map(|&k| EF::from(k)).collect();
        assert_eq!(batched_rows(&s_hat, rho), dot(&a, &packed_ef));
        let mut bad = s_hat.clone();
        bad[5] += EF::ONE;
        assert_ne!(batched_rows(&bad, rho), dot(&a, &packed_ef));
    }

    /// The mask's eq values span `EF` for random points (the restart is
    /// rare), and a degenerate point is caught.
    #[test]
    fn mask_spans_for_random_points() {
        let mut rng = StdRng::seed_from_u64(2);
        for n in [15, 16, 21] {
            for at in [0, 165, 30438 % (1 << (n - 6)) / 2] {
                let r: Vec<EF> = (0..n).map(|_| re(&mut rng)).collect();
                assert!(mask_spans(&r, at), "n {n} at {at}");
            }
        }
        let mut r: Vec<EF> = (0..15).map(|_| re(&mut rng)).collect();
        r[3] = EF::ZERO;
        r[4] = EF::ONE;
        assert!(
            !mask_spans(&r, 0),
            "eq(r_hi, ·) is supported on half the cube at most"
        );
    }
}
