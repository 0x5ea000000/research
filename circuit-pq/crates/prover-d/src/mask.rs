//! Sumcheck masks in the product form of CFW26 (ePrint 2026/391) Definition
//! 6.1, as prover C uses them: from `σ ∈ (EF^E)^{k+1}`,
//!
//! `ŝ_e(X_1, …, X_k) = Σ_{j=0}^{k} σ_{j,e}·X_{j+1}···X_k`, `e < E`,
//!
//! and the mask polynomial `U = Σ_e ŝ_e·pow_e` with `pow_0 = 1` and `pow_e =
//! X_1^e + … + X_k^e`, of degree at most `E` in each variable. `X_1` is the
//! first variable a sumcheck binds (the most significant bit of a table
//! index, [`crate::stage`]).
//!
//! `E = 2` hides a degree-2 sumcheck (the stages', the inner one), `E = 5` the
//! outer zerocheck of degree 5 (`d_r1cs = 6`). The product form stays full
//! rank over a binary field, where Libra's sum of univariate masks does not
//! (`tests/zk.rs`).
//!
//! On the cube, `X_u^e = X_u`, so `pow_e(b)` is the parity of `b` for `e ≥ 1`,
//! and `Π_{u>j} b_u = 1` iff the `k − j` low bits of `b` are ones.

use rand::rngs::StdRng;

use crate::field::{EF, K, PrimeCharacteristicRing};
use crate::rng;

/// A mask tuple. Secret, so without `Debug`.
#[derive(Clone)]
pub struct Mask {
    /// `σ_{j,e}`, `j = 0, …, k`.
    pub sigma: Vec<Vec<EF>>,
}

impl Mask {
    /// A fresh tuple for `k` variables and `e` terms, drawn in the order `(j, e)`.
    pub fn draw(rng: &mut StdRng, k: usize, e: usize) -> Mask {
        Mask {
            sigma: (0..=k)
                .map(|_| (0..e).map(|_| rng::ef(rng)).collect())
                .collect(),
        }
    }

    pub fn vars(&self) -> usize {
        self.sigma.len() - 1
    }

    pub fn terms(&self) -> usize {
        self.sigma[0].len()
    }

    /// `(ŝ_e(x))_e`; at the folding challenges it is the fold of the rows'.
    pub fn at(&self, x: &[EF]) -> Vec<EF> {
        assert_eq!(x.len(), self.vars());
        // Horner: ((σ_0·x_1 + σ_1)·x_2 + σ_2)·x_3 + …
        let mut acc = self.sigma[0].clone();
        for (&x, s) in x.iter().zip(&self.sigma[1..]) {
            for (a, &s) in acc.iter_mut().zip(s) {
                *a = *a * x + s;
            }
        }
        acc
    }

    /// `(ŝ_e(b))_e` for every `b` of the cube, in index order.
    pub fn rows(&self) -> Vec<Vec<EF>> {
        let k = self.vars();
        // suffix[j] = Σ_{j' ≥ j} σ_{j'}.
        let mut suffix = vec![vec![EF::ZERO; self.terms()]; k + 2];
        for j in (0..=k).rev() {
            suffix[j] = suffix[j + 1]
                .iter()
                .zip(&self.sigma[j])
                .map(|(&a, &b)| a + b)
                .collect();
        }
        (0..1usize << k)
            .map(|b| suffix[k - (b.trailing_ones() as usize).min(k)].clone())
            .collect()
    }

    /// `µ̃ = Σ_b U(b)`.
    pub fn sum(&self) -> EF {
        if self.vars() >= 1 {
            // h(0) + h(1) of the first round: every coefficient but h_0.
            return MaskRounds::new(self).round()[1..].iter().copied().sum();
        }
        let odd = |b: usize| b.count_ones() % 2 == 1;
        self.rows()
            .iter()
            .enumerate()
            .map(|(b, s)| {
                if odd(b) {
                    s.iter().copied().sum()
                } else {
                    s[0]
                }
            })
            .sum()
    }

    /// The coefficient of `σ_{j,e}` in `U(x)`, in the order `(j, e)`: `U(x)`
    /// as a linear form on the tuple.
    pub fn form(x: &[EF], e: usize) -> Vec<EF> {
        let k = x.len();
        let pow: Vec<EF> = (0..e)
            .map(|e| {
                if e == 0 {
                    EF::ONE
                } else {
                    x.iter().map(|&v| pow_n(v, e)).sum()
                }
            })
            .collect();
        let mut out = vec![EF::ZERO; (k + 1) * e];
        let mut tail = EF::ONE; // Π_{u > j} x_u
        for j in (0..=k).rev() {
            for (t, &p) in pow.iter().enumerate() {
                out[j * e + t] = p * tail;
            }
            if j > 0 {
                tail *= x[j - 1];
            }
        }
        out
    }

    /// The tuple's coordinates over `K`, in the order `(j, e)`, 3 per element.
    pub fn coords(&self) -> Vec<K> {
        self.sigma
            .iter()
            .flatten()
            .flat_map(|x| x.coefficients())
            .collect()
    }
}

/// `x^n`.
pub fn pow_n(x: EF, n: usize) -> EF {
    (0..n).fold(EF::ONE, |a, _| a * x)
}

/// The mask polynomial through a sumcheck's rounds, in `O(k·E)` per round
/// from the product form (no table of the cube).
///
/// Round `j` (variables `γ_1…γ_j` bound, `X` free, `a` over the `m = k − j −
/// 1` remaining) sums `ŝ_e(γ, X, a)·pow_e(γ, X, a)` with `pow_e = G_e + X^e +
/// parity(a)` for `e ≥ 1`. The terms `j' ≤ j` of `ŝ_e` share the factor
/// `X·Π a`, with coefficient `A_e = Σ_{j' ≤ j} σ_{j',e}·γ_{j'+1}···γ_j`
/// (Horner in the challenges); a term `j' > j` has the suffix product of
/// `a` of length `k − j'`. Counted modulo 2 over the cube, `Σ_a Π_{last L} a`
/// is 1 iff `L = m`, and `Σ_a Π_{last L} a·parity(a)` is 1 iff `L = m − 1`,
/// or `L = m` and `m` is odd. So only `σ_{j+1}` and `σ_{j+2}` enter besides
/// `A`.
pub struct MaskRounds {
    sigma: Vec<Vec<EF>>,
    /// `A_e` for the variables bound so far.
    acc: Vec<EF>,
    /// `G_e = Σ_{bound} γ^e`, `e ≥ 1` (index 0 unused).
    bound: Vec<EF>,
    j: usize,
}

impl MaskRounds {
    pub fn new(mask: &Mask) -> MaskRounds {
        let e = mask.terms();
        MaskRounds {
            sigma: mask.sigma.clone(),
            acc: mask.sigma[0].clone(),
            bound: vec![EF::ZERO; e],
            j: 0,
        }
    }

    /// The `E + 1` coefficients of `Σ_a U(γ_{<j}, X, a)`.
    pub fn round(&self) -> Vec<EF> {
        let (e_count, k, j) = (self.bound.len(), self.sigma.len() - 1, self.j);
        let m = k - j - 1;
        let odd = EF::from_bool(m % 2 == 1);
        let mut out = vec![EF::ZERO; e_count + 1];
        let next = &self.sigma[j + 1];
        for e in 0..e_count {
            let a = self.acc[e];
            if e == 0 {
                out[1] += a;
                out[0] += next[0];
                continue;
            }
            // A_e·X·(G_e + m mod 2 + X^e) + σ_{j+1,e}·(G_e + m mod 2 + X^e) + σ_{j+2,e}.
            let c = self.bound[e] + odd;
            out[1] += a * c;
            out[e + 1] += a;
            out[0] += next[e] * c;
            out[e] += next[e];
            if m >= 1 {
                out[0] += self.sigma[j + 2][e];
            }
        }
        out
    }

    /// Binds the next variable to `gamma`.
    pub fn fold(&mut self, gamma: EF) {
        self.j += 1;
        for (a, &s) in self.acc.iter_mut().zip(&self.sigma[self.j]) {
            *a = *a * gamma + s;
        }
        for (e, g) in self.bound.iter_mut().enumerate().skip(1) {
            *g += pow_n(gamma, e);
        }
    }
}

/// The message sent for a round polynomial of coefficients `h`: all but the
/// linear one, which the verifier recovers from the round's check.
pub fn sent(h: &[EF]) -> Vec<EF> {
    core::iter::once(h[0])
        .chain(h[2..].iter().copied())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;

    /// The tables, the sum, the rounds and the form agree with `U` evaluated
    /// from its definition.
    #[test]
    fn rounds_match_the_definition() {
        let mut g = StdRng::seed_from_u64(5);
        for (k, e) in [(1, 2), (3, 2), (4, 5), (2, 5)] {
            let m = Mask::draw(&mut g, k, e);
            let u = |x: &[EF]| -> EF {
                Mask::form(x, e)
                    .iter()
                    .zip(m.sigma.iter().flatten())
                    .map(|(&a, &s)| a * s)
                    .sum()
            };
            let bits = |b: usize, n: usize| -> Vec<EF> {
                (0..n)
                    .map(|i| EF::from_bool(b >> (n - 1 - i) & 1 == 1))
                    .collect()
            };
            let cube = |b: usize| bits(b, k);
            for b in 0..1 << k {
                assert_eq!(m.rows()[b], m.at(&cube(b)));
            }
            assert_eq!(m.sum(), (0..1 << k).map(|b| u(&cube(b))).sum::<EF>());
            let mut r = MaskRounds::new(&m);
            let mut gam = Vec::new();
            for j in 0..k {
                let h = r.round();
                let x = rng::ef(&mut g);
                let direct: EF = (0..1usize << (k - j - 1))
                    .map(|a| {
                        let mut p = gam.clone();
                        p.push(x);
                        p.extend(bits(a, k - j - 1));
                        u(&p)
                    })
                    .sum();
                assert_eq!(
                    h.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c),
                    direct,
                    "k {k} e {e} round {j}"
                );
                let c = rng::ef(&mut g);
                r.fold(c);
                gam.push(c);
            }
        }
    }
}
