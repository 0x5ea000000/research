//! WHIR's algebra (spec §12.9; ePrint 2024/1586, Definition 4.2, Claim
//! 4.15, Construction 5.1), each checked against a direct computation:
//!
//! - `pow_point_matches_univariate`: a polynomial of `2^m` coefficients at
//!   `z` is its multilinear view at `pow(z, m)`;
//! - `round_poly_sums_to_the_claim`: a sumcheck round's `h(0) + h(1)` is
//!   `Σ_b f̂(b)·W(b)`, and `h` is the restriction of that sum to the first
//!   variable at `0`, `1` and `2`, by brute force for `m ≤ 6`;
//! - `fold_coeffs_matches_fold_coset`: fixing the first variable to `α`, `k`
//!   times, equals the coset fold of the evaluations with `α_1, …, α_k`, and
//!   the whole word's fold with them;
//! - `weight_eval_matches_naive`: the weight at random points and on the
//!   hypercube, after additions and folds, equals the sum of its terms;
//! - `ood_sample_resamples_on_domain_hits`: STIR's sampler with WHIR's
//!   excluded set skips `L_i`, `L_{i−1}^{(2^{k_{i−1}})}` and repeats.

use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_prover_b::field::{BExt, Gl3, Kb5, Kb6};
use pq_prover_b::iopp::fold::fold_coset_with;
use pq_prover_b::iopp::stir::ood;
use pq_prover_b::iopp::whir::sumcheck::{
    fold_coeffs, hypercube_evals, interpolate_quadratic, round_poly,
};
use pq_prover_b::iopp::whir::weight::{Weight, eq_eval, pow_point};
use pq_prover_b::iopp::whir::{self, WhirParams};
use pq_prover_b::{Coset, Mat, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

fn random_ext<F: PrimeField64, EF: BasedVectorSpace<F>>(rng: &mut StdRng) -> EF {
    EF::from_basis_coefficients_fn(|_| F::from_u64(rng.random_range(0..F::ORDER_U64)))
}

fn random_vec<F: PrimeField64, EF: BasedVectorSpace<F>>(rng: &mut StdRng, n: usize) -> Vec<EF> {
    (0..n).map(|_| random_ext::<F, EF>(rng)).collect()
}

/// `f(x)` from the coefficients (Horner).
fn horner<EF: Field>(coeffs: &[EF], x: EF) -> EF {
    coeffs.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c)
}

/// `f̂(x)` from the coefficients: `Σ_e c_e·Π_{l: bit l−1 of e} x_l`.
fn multilinear<EF: Field>(coeffs: &[EF], x: &[EF]) -> EF {
    coeffs
        .iter()
        .enumerate()
        .map(|(e, &c)| {
            x.iter()
                .enumerate()
                .filter(|(l, _)| e >> l & 1 == 1)
                .fold(c, |acc, (_, &xl)| acc * xl)
        })
        .sum()
}

/// The hypercube point `b` as field values: coordinate `l` is bit `l`.
fn bits<EF: Field>(b: usize, m: usize) -> Vec<EF> {
    (0..m).map(|l| EF::from_bool(b >> l & 1 == 1)).collect()
}

fn pow_point_matches<F: PrimeField64, EF: BExt<F>>() {
    let mut rng = StdRng::seed_from_u64(1);
    for m in 0..=7 {
        let coeffs: Vec<EF> = random_vec::<F, EF>(&mut rng, 1 << m);
        for _ in 0..4 {
            let z: EF = random_ext::<F, EF>(&mut rng);
            let p = pow_point(z, m);
            assert_eq!(p.len(), m);
            assert_eq!(multilinear(&coeffs, &p), horner(&coeffs, z), "m = {m}");
        }
    }
}

#[test]
fn pow_point_matches_univariate() {
    pow_point_matches::<Goldilocks, Gl3>();
    pow_point_matches::<KoalaBear, Kb5>();
    pow_point_matches::<KoalaBear, Kb6>();
}

/// A weight of `m` variables with `n` random terms.
fn random_weight<F: PrimeField64, EF: BExt<F>>(rng: &mut StdRng, m: usize, n: usize) -> Weight<EF> {
    let mut w = Weight::new(m);
    for _ in 0..n {
        w.add(random_ext::<F, EF>(rng), random_ext::<F, EF>(rng));
    }
    w
}

fn round_poly_sums<F: PrimeField64, EF: BExt<F>>() {
    let mut rng = StdRng::seed_from_u64(2);
    for m in 1..=6 {
        let coeffs: Vec<EF> = random_vec::<F, EF>(&mut rng, 1 << m);
        let w = random_weight::<F, EF>(&mut rng, m, 5);
        let total: EF = (0..1usize << m)
            .map(|b| {
                let x = bits::<EF>(b, m);
                multilinear(&coeffs, &x) * w.eval(&x)
            })
            .sum();
        let h = round_poly(&coeffs, &w);
        assert_eq!(h[0] + h[1], total, "m = {m}: h(0) + h(1)");
        // h(c) = Σ_{b'} f̂(c, b')·W(c, b') at c = 0, 1, 2.
        for (c, &hc) in h.iter().enumerate() {
            let at: EF = (0..1usize << (m - 1))
                .map(|b| {
                    let mut x = vec![EF::from_u64(c as u64)];
                    x.extend(bits::<EF>(b, m - 1));
                    multilinear(&coeffs, &x) * w.eval(&x)
                })
                .sum();
            assert_eq!(hc, at, "m = {m}: h({c})");
        }
        // The quadratic through h(0), h(1), h(2) at a random point.
        let alpha: EF = random_ext::<F, EF>(&mut rng);
        let at: EF = (0..1usize << (m - 1))
            .map(|b| {
                let mut x = vec![alpha];
                x.extend(bits::<EF>(b, m - 1));
                multilinear(&coeffs, &x) * w.eval(&x)
            })
            .sum();
        assert_eq!(interpolate_quadratic(h, alpha), at, "m = {m}: h(α)");
        // Folding both: the next round's sum is h(α).
        let folded = fold_coeffs(&coeffs, alpha);
        let mut wf = w.clone();
        wf.fold(alpha);
        let next = round_poly(&folded, &wf);
        if m > 1 {
            assert_eq!(next[0] + next[1], at, "m = {m}: the next claim");
        }
    }
}

#[test]
fn round_poly_sums_to_the_claim() {
    round_poly_sums::<Goldilocks, Gl3>();
    round_poly_sums::<KoalaBear, Kb5>();
    round_poly_sums::<KoalaBear, Kb6>();
}

/// The word of `coeffs` on `shift·⟨ω⟩` of `2^log_n` points, stored order.
fn word<F: TwoAdicField + Ord, EF: BExt<F>>(coeffs: &[EF], log_n: usize, shift: F) -> Vec<EF> {
    let k = EF::DIMENSION;
    let mut flat: Vec<F> = coeffs
        .iter()
        .flat_map(|c| c.as_basis_coefficients_slice().to_vec())
        .collect();
    flat.resize(k << log_n, F::ZERO);
    ntt::evals_on_coset(Mat::new(flat, k), 0, shift)
        .values
        .chunks_exact(k)
        .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}

fn rev(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

fn fold_matches<F: TwoAdicField + Ord + PrimeField64, EF: BExt<F>>() {
    let mut rng = StdRng::seed_from_u64(3);
    let (log_d, log_n) = (8, 10);
    let shift = F::GENERATOR;
    let coeffs: Vec<EF> = random_vec::<F, EF>(&mut rng, 1 << log_d);
    let w = word::<F, EF>(&coeffs, log_n, shift);
    let coset = Coset::<F>::new(log_n, shift);
    for k in 1..=4 {
        let alphas: Vec<EF> = random_vec::<F, EF>(&mut rng, k);
        let folded = alphas
            .iter()
            .fold(coeffs.clone(), |c, &a| fold_coeffs(&c, a));
        assert_eq!(folded.len(), 1 << (log_d - k));
        // Leaf j of a tree of 2^k-row coset leaves: position u is the point
        // of natural index j + rev(u)·N/2^k (§12.3); its fold is the folded
        // polynomial at the leaf's point to the 2^k.
        let stride = 1usize << (log_n - k);
        for j in [0, 1, stride / 3, stride - 1] {
            let values: Vec<EF> = (0..1usize << k)
                .map(|u| w[rev(j + rev(u, k) * stride, log_n)])
                .collect();
            let x = coset.shift() * coset.generator().exp_u64(j as u64);
            let got = fold_coset_with(values, x, &alphas);
            let want = horner(&folded, EF::from(x.exp_power_of_2(k)));
            assert_eq!(got, want, "k = {k}, leaf {j}");
        }
        // The whole word's fold is the folded polynomial's word.
        let whole = pq_prover_b::iopp::fold::fold_word_with(w.clone(), log_n, shift, &alphas);
        assert_eq!(
            whole,
            word::<F, EF>(&folded, log_n - k, shift.exp_power_of_2(k)),
            "k = {k}: the word's fold"
        );
    }
}

#[test]
fn fold_coeffs_matches_fold_coset() {
    fold_matches::<Goldilocks, Gl3>();
    fold_matches::<KoalaBear, Kb5>();
    fold_matches::<KoalaBear, Kb6>();
}

fn weight_matches<F: PrimeField64, EF: BExt<F>>() {
    let mut rng = StdRng::seed_from_u64(4);
    let m = 6;
    let mut w = Weight::<EF>::new(m);
    // terms[i] = (coefficient, coordinates still free, product of the fixed
    // coordinates' eq factors).
    let mut naive: Vec<(EF, Vec<EF>)> = Vec::new();
    let mut vars = m;
    for step in 0..4 {
        for _ in 0..3 {
            let (z, c): (EF, EF) = (random_ext::<F, EF>(&mut rng), random_ext::<F, EF>(&mut rng));
            w.add(z, c);
            naive.push((c, pow_point(z, vars)));
        }
        let check = |w: &Weight<EF>, naive: &[(EF, Vec<EF>)], vars: usize, rng: &mut StdRng| {
            for _ in 0..3 {
                let x: Vec<EF> = random_vec::<F, EF>(rng, vars);
                let want: EF = naive.iter().map(|(c, p)| *c * eq_eval(p, &x)).sum();
                assert_eq!(w.eval(&x), want);
            }
            let table = w.table();
            assert_eq!(table.len(), 1 << vars);
            for (b, &t) in table.iter().enumerate() {
                assert_eq!(t, w.eval(&bits::<EF>(b, vars)), "table entry {b}");
            }
        };
        check(&w, &naive, vars, &mut rng);
        if step < 3 {
            let alpha: EF = random_ext::<F, EF>(&mut rng);
            w.fold(alpha);
            for (c, p) in &mut naive {
                *c *= eq_eval(&p[..1], &[alpha]);
                p.remove(0);
            }
            vars -= 1;
            assert_eq!(w.vars(), vars);
        }
    }
}

#[test]
fn weight_eval_matches_naive() {
    weight_matches::<Goldilocks, Gl3>();
    weight_matches::<KoalaBear, Kb5>();
    weight_matches::<KoalaBear, Kb6>();
}

#[test]
fn hypercube_evals_are_the_multilinear_view() {
    let mut rng = StdRng::seed_from_u64(5);
    for m in 0..=6 {
        let coeffs: Vec<Gl3> = random_vec::<Goldilocks, Gl3>(&mut rng, 1 << m);
        let evals = hypercube_evals(&coeffs);
        for (b, &e) in evals.iter().enumerate() {
            assert_eq!(e, multilinear(&coeffs, &bits::<Gl3>(b, m)));
        }
    }
}

/// WHIR's excluded set for round 1 of a small configuration: points of
/// `L_1` and of `L_0^{(2^{k_0})}` handed to the sampler are skipped, as are
/// repeats; the kept points are the next ones, in draw order.
#[test]
fn ood_sample_resamples_on_domain_hits() {
    type F = Goldilocks;
    type EF = Gl3;
    let p = WhirParams {
        log_first_folding: 2,
        log_folding: 2,
        log_final_len: 1,
        ood_samples: 3,
        round_queries: vec![1, 1, 1],
    };
    let (log_degree, log_lde) = (7, 8);
    let rounds = whir::rounds(log_lde, log_degree, &p);
    let l0 = whir::domain::<F>(log_lde, 0, &rounds);
    let l1 = whir::domain::<F>(log_lde, 1, &rounds);
    let folded0 = Coset::<F>::new(
        rounds[0].log_leaves(),
        l0.shift().exp_power_of_2(rounds[0].log_fold),
    );
    let in_l1 = EF::from(l1.elements()[3]);
    let in_folded = EF::from(folded0.elements()[5]);
    let (a, b, c) = (
        EF::from_u64(7) + EF::GENERATOR,
        EF::from_u64(9) * EF::GENERATOR,
        EF::GENERATOR.square(),
    );
    let mut draws = vec![in_l1, a, in_folded, a, b, in_l1, c, EF::ONE].into_iter();
    let excluded = |x: &EF| l1.contains(*x) || folded0.contains(*x);
    assert!(excluded(&in_l1) && excluded(&in_folded) && !excluded(&a));
    let got = ood::sample(|| draws.next().expect("enough draws"), 3, excluded);
    assert_eq!(got, vec![a, b, c]);
    assert_eq!(draws.next(), Some(EF::ONE), "no draw past the third kept");
}
