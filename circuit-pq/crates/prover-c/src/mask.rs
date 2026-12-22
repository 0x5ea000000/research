//! A stage's sumcheck masks (spec §14.6, *The first oracle*; ePrint
//! 2026/391, Definition 6.1 with `d_s = 3`): from the tuple
//! `σ ∈ (EF²)^{k+1}`, the multilinear polynomials
//!
//! `ŝ_e(X_1, …, X_k) = Σ_{j=0}^{k} σ_{j,e}·X_{j+1}···X_k`, `e ∈ {0, 1}`,
//!
//! whose values at `b ∈ {0,1}^k` are row `b`'s mask, and the mask polynomial
//! `U = ŝ_0 + ŝ_1·(X_1 + … + X_k)`, of degree at most 2 in each variable,
//! that hides the stage's sumcheck.

use p3_field::{BasedVectorSpace, Field};
use pq_primitives::Suite;
use pq_prover::ProofRng;

use crate::rng::draw;

/// A stage's mask tuple. Secret, so without `Debug`.
#[derive(Clone)]
pub struct StageMask<EF> {
    /// `σ_{j,e}`, `j = 0, …, k`.
    sigma: Vec<[EF; 2]>,
}

impl<EF: Field> StageMask<EF> {
    /// The mask of the tuple `sigma`, of `k + 1 ≥ 1` pairs.
    ///
    /// # Panics
    ///
    /// If `sigma` is empty.
    pub fn new(sigma: Vec<[EF; 2]>) -> Self {
        assert!(!sigma.is_empty(), "k + 1 pairs");
        Self { sigma }
    }

    /// A fresh tuple for `2^log_fold` rows, drawn in the order `(j, e)`.
    pub fn draw<S: Suite>(rng: &mut ProofRng<S>, log_fold: usize) -> Self
    where
        EF: BasedVectorSpace<S::F>,
    {
        let flat: Vec<EF> = draw(rng, 2 * (log_fold + 1));
        Self::new(flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
    }

    /// A mask of zeros for `2^log_fold` rows: no mask at all (feature
    /// `test-config`), to show what a zero-knowledge test catches.
    #[cfg(feature = "test-config")]
    pub(crate) fn zeroed(log_fold: usize) -> Self {
        Self::new(vec![[EF::ZERO; 2]; log_fold + 1])
    }

    /// `k`, the variables: the mask is for `2^k` rows.
    pub fn log_rows(&self) -> usize {
        self.sigma.len() - 1
    }

    /// `(ŝ_0(x), ŝ_1(x))`; at the folding challenges it is the fold of the
    /// row masks.
    ///
    /// # Panics
    ///
    /// If `x` does not have `k` coordinates.
    pub fn at(&self, x: &[EF]) -> [EF; 2] {
        assert_eq!(x.len(), self.log_rows(), "k coordinates");
        // Horner: ((σ_0·x_1 + σ_1)·x_2 + σ_2)·x_3 + …
        let mut acc = self.sigma[0];
        for (&x, s) in x.iter().zip(&self.sigma[1..]) {
            acc = [acc[0] * x + s[0], acc[1] * x + s[1]];
        }
        acc
    }

    /// Every row's mask, in row order.
    pub fn rows(&self) -> Vec<[EF; 2]> {
        let k = self.log_rows();
        (0..1usize << k)
            .map(|b| {
                let x: Vec<EF> = (1..=k)
                    .map(|u| EF::from_bool(b >> (k - u) & 1 == 1))
                    .collect();
                self.at(&x)
            })
            .collect()
    }

    /// `µ̃ = Σ_b U(b)`.
    pub fn sum(&self) -> EF {
        self.rows()
            .iter()
            .enumerate()
            .map(|(b, s)| s[0] + s[1] * EF::from_u32(b.count_ones()))
            .sum()
    }

    /// The mask slots of a stage `i ≥ 2`, row by row: `ŝ_0(b)`, `ŝ_1(b)`.
    pub fn slots(&self) -> Vec<EF> {
        self.rows().into_iter().flatten().collect()
    }

    /// The `2k` base mask slots of a stage-1 row, row by row: the
    /// coordinates of `ŝ_0(b)`, then those of `ŝ_1(b)`.
    pub fn base_slots<F: Field>(&self) -> Vec<F>
    where
        EF: BasedVectorSpace<F>,
    {
        self.slots()
            .iter()
            .flat_map(|s| s.as_basis_coefficients_slice().iter().copied())
            .collect()
    }
}

/// The mask polynomial through the sumcheck's rounds: `ŝ_0` and `ŝ_1` on the
/// cube, their leading variables bound to the challenges so far.
pub(crate) struct MaskRounds<EF> {
    table: Vec<[EF; 2]>,
    /// The sum of the challenges so far.
    bound: EF,
}

impl<EF: Field> MaskRounds<EF> {
    pub(crate) fn new(mask: &StageMask<EF>) -> Self {
        Self {
            table: mask.rows(),
            bound: EF::ZERO,
        }
    }

    /// The constant and quadratic coefficients of `Σ_a U(γ_{<j}, X, a)`.
    pub(crate) fn round(&self) -> [EF; 2] {
        let (lo, hi) = self.table.split_at(self.table.len() / 2);
        let mut out = [EF::ZERO; 2];
        for (a, (l, h)) in lo.iter().zip(hi).enumerate() {
            out[0] += l[0] + l[1] * (self.bound + EF::from_u32(a.count_ones()));
            out[1] += h[1] - l[1];
        }
        out
    }

    /// Binds the next variable to `gamma`.
    pub(crate) fn fold(&mut self, gamma: EF) {
        let (lo, hi) = self.table.split_at(self.table.len() / 2);
        self.table = lo
            .iter()
            .zip(hi)
            .map(|(l, h)| [0, 1].map(|e| l[e] + gamma * (h[e] - l[e])))
            .collect();
        self.bound += gamma;
    }
}
