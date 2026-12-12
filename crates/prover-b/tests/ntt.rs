//! Tests of B's FFT wrapper (`ntt`) on Goldilocks and KoalaBear:
//!
//! - the low-degree extension equals the naive evaluation of random
//!   polynomials of degree `< 2^k` (`k` ∈ {1, 5, 12}) on the coset
//!   `shift · H'`, row `r` holding the point `shift · ω'^{rev(r)}` (bit-reversed
//!   row order);
//! - interpolation and evaluation are inverse to each other, and the LDE is
//!   their composition;
//! - in the bit-reversed output, every run of `a` consecutive rows is a FRI
//!   fold coset and holds the coset leaf of spec §12.3 in its position order;
//! - one thread and sixteen give bit-identical outputs (with the `parallel`
//!   feature; without it both are serial).

use p3_field::{Field, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_prover_b::{Mat, ntt};
use rand::distr::{Distribution, StandardUniform};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

/// `log2 x`'s bit reversal of `i`.
fn rev(i: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        i.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

fn horner<F: Field>(coeffs: &[F], x: F) -> F {
    coeffs.iter().rev().fold(F::ZERO, |acc, &c| acc * x + c)
}

/// A random `2^log_n × width` matrix: column `c` the coefficients of
/// polynomial `c`, constant term in row 0.
fn random_coeffs<F: Field>(rng: &mut StdRng, log_n: usize, width: usize) -> Mat<F>
where
    StandardUniform: Distribution<F>,
{
    let values = (0..(width << log_n)).map(|_| rng.random()).collect();
    Mat::new(values, width)
}

/// The column-`c` coefficient vector of `m`.
fn column<F: Field>(m: &Mat<F>, c: usize) -> Vec<F> {
    (0..m.values.len() / m.width)
        .map(|r| m.values[r * m.width + c])
        .collect()
}

/// The evaluations of every column of `coeffs` at `points`, row `r` at
/// `points[r]`.
fn naive<F: Field>(coeffs: &Mat<F>, points: &[F]) -> Mat<F> {
    let cols: Vec<Vec<F>> = (0..coeffs.width).map(|c| column(coeffs, c)).collect();
    let values = points
        .iter()
        .flat_map(|&x| cols.iter().map(move |col| horner(col, x)))
        .collect();
    Mat::new(values, coeffs.width)
}

/// The subgroup `H` of order `2^log_n` in natural order.
fn subgroup<F: TwoAdicField>(log_n: usize) -> Vec<F> {
    F::two_adic_generator(log_n)
        .powers()
        .take(1 << log_n)
        .collect()
}

/// The coset `shift · H'` (`|H'| = 2^log_m`) in bit-reversed order.
fn coset_bitrev<F: TwoAdicField>(log_m: usize, shift: F) -> Vec<F> {
    let w = F::two_adic_generator(log_m);
    (0..1usize << log_m)
        .map(|r| shift * w.exp_u64(rev(r, log_m) as u64))
        .collect()
}

fn lde_matches_naive<F: TwoAdicField + Ord>(seed: u64)
where
    StandardUniform: Distribution<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    for (log_n, log_blowup, width) in [(1, 1, 3), (1, 3, 2), (5, 1, 3), (5, 2, 4), (12, 1, 2)] {
        let coeffs = random_coeffs::<F>(&mut rng, log_n, width);
        let evals = naive(&coeffs, &subgroup(log_n));
        for shift in [F::GENERATOR, F::ONE, rng.random::<F>()] {
            let expected = naive(&coeffs, &coset_bitrev(log_n + log_blowup, shift));
            let lde = ntt::lde_batch(evals.clone(), log_blowup, shift);
            assert_eq!(lde, expected, "lde_batch k={log_n} b={log_blowup}");
            let direct = ntt::evals_on_coset(coeffs.clone(), log_blowup, shift);
            assert_eq!(direct, expected, "evals_on_coset k={log_n} b={log_blowup}");
        }
    }
}

#[test]
fn lde_matches_naive_evaluation() {
    lde_matches_naive::<Goldilocks>(1);
    lde_matches_naive::<KoalaBear>(2);
}

fn roundtrip<F: TwoAdicField + Ord>(seed: u64)
where
    StandardUniform: Distribution<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    for log_n in [0, 1, 4, 9] {
        let coeffs = random_coeffs::<F>(&mut rng, log_n, 3);
        let evals = naive(&coeffs, &subgroup(log_n));
        // Interpolation recovers the coefficients.
        let back = ntt::coeffs_from_evals(evals.clone());
        assert_eq!(back, coeffs, "coeffs_from_evals k={log_n}");
        // Evaluating on H itself (no blowup, shift 1) gives the evaluations,
        // bit-reversed.
        let mut evals_bitrev = Mat::new(vec![F::ZERO; evals.values.len()], 3);
        for r in 0..1usize << log_n {
            let src = rev(r, log_n) * 3;
            evals_bitrev.values[r * 3..r * 3 + 3].copy_from_slice(&evals.values[src..src + 3]);
        }
        assert_eq!(ntt::evals_on_coset(back, 0, F::ONE), evals_bitrev);
        // The LDE is interpolation followed by evaluation on the coset.
        let shift = ntt::default_shift::<F>();
        assert_eq!(shift, F::GENERATOR);
        for log_blowup in [1, 2] {
            assert_eq!(
                ntt::lde_batch(evals.clone(), log_blowup, shift),
                ntt::evals_on_coset(ntt::coeffs_from_evals(evals.clone()), log_blowup, shift),
            );
        }
    }
}

#[test]
fn ntt_roundtrip() {
    roundtrip::<Goldilocks>(3);
    roundtrip::<KoalaBear>(4);
}

/// The bit-reversed layout puts each fold coset in consecutive rows. Over a
/// domain of `N = 2^m` points and arity `a = 2^s`, stored chunk `c` (rows
/// `a·c … a·c + a − 1`) holds, at position `u`, the natural-order row
/// `j + rev_s(u)·N/a` with `j = rev_{m−s}(c)`: the leaf `j` of spec §12.3.
/// Its points share their `a`-th power, and positions `2v`, `2v + 1` are a
/// pair `±x`.
fn coset_leaves<F: TwoAdicField + Ord>(seed: u64)
where
    StandardUniform: Distribution<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let (log_n, log_blowup, width) = (6, 2, 2);
    let m = log_n + log_blowup;
    let n = 1usize << m;
    let coeffs = random_coeffs::<F>(&mut rng, log_n, width);
    let shift = ntt::default_shift::<F>();
    let stored = ntt::lde_batch(naive(&coeffs, &subgroup(log_n)), log_blowup, shift);
    let natural_points: Vec<F> = F::two_adic_generator(m)
        .shifted_powers(shift)
        .take(n)
        .collect();
    let natural = naive(&coeffs, &natural_points);
    let stored_points = coset_bitrev(m, shift);
    for s in 1..=3 {
        let a = 1usize << s;
        for c in 0..n / a {
            let j = rev(c, m - s);
            let power = stored_points[a * c].exp_u64(a as u64);
            for u in 0..a {
                let row = a * c + u;
                let nat = j + rev(u, s) * (n / a);
                assert_eq!(
                    stored.values[row * width..(row + 1) * width],
                    natural.values[nat * width..(nat + 1) * width],
                    "a={a} leaf {j} position {u}"
                );
                assert_eq!(stored_points[row], natural_points[nat]);
                assert_eq!(stored_points[row].exp_u64(a as u64), power);
                if u % 2 == 1 {
                    assert_eq!(stored_points[row], -stored_points[row - 1]);
                }
            }
        }
    }
}

#[test]
fn coset_leaves_are_contiguous() {
    coset_leaves::<Goldilocks>(7);
    coset_leaves::<KoalaBear>(8);
}

fn in_pool<T: Send>(threads: usize, f: impl FnOnce() -> T + Send) -> T {
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .expect("thread pool")
        .install(f)
}

fn parallel_serial<F: TwoAdicField + Ord>(seed: u64)
where
    StandardUniform: Distribution<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let coeffs = random_coeffs::<F>(&mut rng, 14, 8);
    let shift = ntt::default_shift::<F>();
    let run = || {
        let lde = ntt::lde_batch(coeffs.clone(), 2, shift);
        let interpolated = ntt::coeffs_from_evals(coeffs.clone());
        let evals = ntt::evals_on_coset(coeffs.clone(), 1, shift);
        (lde, interpolated, evals)
    };
    let one = in_pool(1, run);
    let sixteen = in_pool(16, run);
    assert!(one == sixteen, "1 and 16 threads differ");
}

/// One thread against sixteen. Without the `parallel` feature (`cargo test
/// --no-default-features`) both runs take the serial path, so the test then
/// compares serial against serial and checks nothing about threads.
#[test]
fn parallel_equals_serial() {
    parallel_serial::<Goldilocks>(5);
    parallel_serial::<KoalaBear>(6);
}
