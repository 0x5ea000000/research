//! Tests of B's evaluation domains (`Coset`) on Goldilocks and KoalaBear,
//! at base-field and extension-field points:
//!
//! - the vanishing polynomial is zero exactly on the coset, and `contains`
//!   agrees (the other cosets of the doubled subgroup, `0` and random points
//!   are outside);
//! - the first- and last-row selectors are the Lagrange polynomials of the
//!   coset's first and last points (`shift` and `shift · ω^{-1}`), computed
//!   as `∏_{k≠j} (x − x_k)/(x_j − x_k)`, at the coset's own points and at
//!   random points.

use p3_field::{ExtensionField, Field, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_prover_b::Coset;
use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb6, Kb8};
use rand::distr::{Distribution, StandardUniform};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

/// The cosets tested: sizes `2^0 … 2^6`, shifts `1`, the field generator and
/// a random element.
fn cosets<F: TwoAdicField>(rng: &mut StdRng) -> Vec<Coset<F>>
where
    StandardUniform: Distribution<F>,
{
    let mut out = Vec::new();
    for log_n in 0..=6 {
        for shift in [F::ONE, F::GENERATOR, rng.random::<F>()] {
            out.push(Coset::new(log_n, shift));
        }
    }
    out
}

fn vanishing<F: TwoAdicField, EF: ExtensionField<F>>(seed: u64)
where
    StandardUniform: Distribution<F> + Distribution<EF>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    for coset in cosets::<F>(&mut rng) {
        let n = 1usize << coset.log_n();
        let elements = coset.elements();
        assert_eq!(elements.len(), n);
        assert_eq!(elements[0], coset.shift());
        assert_eq!(coset.generator(), F::two_adic_generator(coset.log_n()));
        for (i, &x) in elements.iter().enumerate() {
            assert_eq!(x, coset.shift() * coset.generator().exp_u64(i as u64));
            assert_eq!(coset.vanishing_at(x), F::ZERO);
            assert_eq!(coset.vanishing_at(EF::from(x)), EF::ZERO);
            assert!(coset.contains(x) && coset.contains(EF::from(x)));
        }
        // The other half of the doubled subgroup's coset: not in the coset.
        let half = F::two_adic_generator(coset.log_n() + 1);
        for &x in &elements {
            let y = x * half;
            assert_ne!(coset.vanishing_at(y), F::ZERO);
            assert!(!coset.contains(y));
        }
        assert_ne!(coset.vanishing_at(F::ZERO), F::ZERO);
        assert!(!coset.contains(F::ZERO));
        // Random points (outside with overwhelming probability).
        for _ in 0..8 {
            let x: F = rng.random();
            assert_eq!(coset.vanishing_at(x) == F::ZERO, coset.contains(x));
            assert_eq!(coset.contains(x), elements.contains(&x));
            let z: EF = rng.random();
            assert_ne!(coset.vanishing_at(z), EF::ZERO);
            assert!(!coset.contains(z));
        }
    }
}

#[test]
fn vanishing_is_zero_exactly_on_coset() {
    vanishing::<Goldilocks, Gl3>(1);
    vanishing::<Goldilocks, Gl5>(2);
    vanishing::<KoalaBear, Kb5>(3);
    vanishing::<KoalaBear, Kb8>(4);
    vanishing::<KoalaBear, Kb6>(9);
}

/// The Lagrange polynomial of `points[j]` over `points`, at `x`.
fn lagrange<F: Field, EF: ExtensionField<F>>(points: &[F], j: usize, x: EF) -> EF {
    points
        .iter()
        .enumerate()
        .filter(|&(k, _)| k != j)
        .fold(EF::ONE, |acc, (_, &xk)| {
            acc * (x - xk) * (points[j] - xk).inverse()
        })
}

fn selectors<F: TwoAdicField, EF: ExtensionField<F>>(seed: u64)
where
    StandardUniform: Distribution<F> + Distribution<EF>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    for coset in cosets::<F>(&mut rng) {
        let points = coset.elements();
        let last = points.len() - 1;
        let mut xs: Vec<EF> = points.iter().map(|&p| EF::from(p)).collect();
        xs.extend((0..8).map(|_| rng.random::<EF>()));
        for x in xs {
            assert_eq!(coset.first_row_selector_at(x), lagrange(&points, 0, x));
            assert_eq!(coset.last_row_selector_at(x), lagrange(&points, last, x));
        }
        // Base-field points, in and out of the coset.
        let mut xs = points.clone();
        xs.extend((0..4).map(|_| rng.random::<F>()));
        for x in xs {
            assert_eq!(coset.first_row_selector_at(x), lagrange(&points, 0, x));
            assert_eq!(coset.last_row_selector_at(x), lagrange(&points, last, x));
        }
    }
}

#[test]
fn selectors_match_lagrange() {
    selectors::<Goldilocks, Gl3>(5);
    selectors::<Goldilocks, Gl5>(6);
    selectors::<KoalaBear, Kb5>(7);
    selectors::<KoalaBear, Kb8>(8);
    selectors::<KoalaBear, Kb6>(10);
}
