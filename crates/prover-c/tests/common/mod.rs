//! Shared helpers: random elements, and parameters by hand for small
//! witnesses. No security claim is made on these parameters.

#![allow(dead_code)]

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use pq_prover_b::zk::salt_elems;
use pq_prover_c::config::{CParams, PowSites};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

pub fn rng(seed: u64) -> StdRng {
    StdRng::seed_from_u64(seed)
}

/// `n` uniform elements of `T`, the base field or an extension of it.
pub fn random<F: PrimeField64, T: BasedVectorSpace<F>>(rng: &mut StdRng, n: usize) -> Vec<T> {
    (0..n)
        .map(|_| T::from_basis_coefficients_fn(|_| F::from_u64(rng.random_range(0..F::ORDER_U64))))
        .collect()
}

/// `x^e` by repeated multiplication, for the reference computations.
pub fn pow<R: PrimeCharacteristicRing + Copy>(x: R, e: usize) -> R {
    (0..e).fold(R::ONE, |acc, _| acc * x)
}

/// The bits `b_1, …, b_k` of a row index, `b_1` the most significant.
pub fn bits(b: usize, k: usize) -> Vec<usize> {
    (1..=k).map(|u| (b >> (k - u)) & 1).collect()
}

/// `eq(b, γ)` by its definition.
pub fn eq<EF: PrimeCharacteristicRing + Copy>(b: usize, gamma: &[EF]) -> EF {
    bits(b, gamma.len())
        .iter()
        .zip(gamma)
        .fold(EF::ONE, |acc, (&bit, &g)| {
            acc * if bit == 1 { g } else { EF::ONE - g }
        })
}

/// Parameters with the least `a_1` and `log2 m_i` the least that holds a
/// row, plus `log_blowup`.
pub fn params<F: PrimeField64>(
    k: usize,
    log_witness: usize,
    foldings: &[usize],
    queries: &[usize],
    log_blowup: usize,
) -> CParams {
    let first_aux = (k * (5 * log_witness + 13)).div_ceil(1 << foldings[0]);
    let (mut main, mut aux) = (1usize << log_witness, first_aux);
    let mut log_domains = Vec::new();
    for (i, (&fold, &t)) in foldings.iter().zip(queries).enumerate() {
        main >>= fold;
        let mask = if i == 0 { 2 * k } else { 2 };
        let degree: usize = main + aux + mask + t;
        log_domains.push(degree.next_power_of_two().ilog2() as usize + log_blowup);
        if let Some(&next) = foldings.get(i + 1) {
            aux = (aux + mask + t + 1).div_ceil(1 << next);
        }
    }
    CParams {
        aux: first_aux,
        foldings: foldings.to_vec(),
        log_domains,
        queries: queries.to_vec(),
        pow: PowSites {
            zero: 0,
            ood: 1,
            batch: 2,
            query: 3,
            fold: 4,
        },
        cap_height: 2,
        salt_elems: salt_elems::<F>(),
    }
}
