//! STIR's algebra (spec §12.8; ePrint 2024/390, Section 4), on Goldilocks
//! and KoalaBear with each permitted extension:
//!
//! - `poly_fold_is_the_coset_fold`: for `f̂` of degree `< 2^10` and `k ∈
//!   {2, 4, 8, 16}`, the coset fold of `f` on `L` (Def 4.8, §12.7's
//!   `fold_coset`) equals `PolyFold(f̂, k, r)` (Def 4.7) at every point of
//!   `L^k`;
//! - `quotient_matches_naive`: for `|G| ∈ {1, 5, 40}`, the quotient times
//!   `V̂_G` plus `Âns` is `f̂` (Def 4.3); a wrong answer at one point leaves
//!   a nonzero remainder (Lemma 4.4's premise);
//! - `deg_cor_matches_definition`: the degree correction is the product with
//!   `Σ_{ℓ≤e}(rX)^ℓ` (Def 4.12), `e ∈ {0, 1, 37}`;
//! - `virtual_value_matches_the_polynomial`: on a round's domain `L_1`, the
//!   verifier's virtual value from `g(x)` (Defs 4.2 and 4.12) is the
//!   prover's polynomial `DegCor(PolyQuotient(ĝ, G))` at `x`;
//! - `deg_cor_branch_at_x_r_one`: at `x·r = 1` the virtual value is `(e +
//!   1)` times the quotient's value, and equals the polynomial's value;
//! - `ans_refuses_repeated_points`, `ans_interpolates_like_lagrange`: the
//!   answers' interpolant and vanishing polynomial;
//! - `ood_sample_skips_excluded_and_repeated`: the out-of-domain draw keeps
//!   exactly the fresh points, in order.

use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::fold::fold_coset;
use pq_prover_b::iopp::stir::poly::{Ans, deg_cor, eval_ext, poly_fold, quotient, virtual_value};
use pq_prover_b::iopp::stir::{self, ood};
use pq_prover_b::{BParams, Batching, Coset, PowSites, StirParams, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

/// Runs `$test::<F, EF>` for every permitted `(F, EF)`.
macro_rules! every_field {
    ($test:ident) => {
        $test::<Goldilocks, Gl3>(1);
        $test::<Goldilocks, Gl5>(2);
        $test::<KoalaBear, Kb5>(3);
        $test::<KoalaBear, Kb8>(4);
        $test::<KoalaBear, Kb6>(5);
    };
}

fn random_ext<F: PrimeField64, EF: BasedVectorSpace<F>>(rng: &mut StdRng) -> EF {
    EF::from_basis_coefficients_fn(|_| F::from_u64(rng.random_range(0..F::ORDER_U64)))
}

fn random_poly<F: PrimeField64, EF: BasedVectorSpace<F>>(rng: &mut StdRng, len: usize) -> Vec<EF> {
    (0..len).map(|_| random_ext::<F, EF>(rng)).collect()
}

/// `n` distinct random points of `EF`.
fn distinct_points<F: PrimeField64, EF: ExtensionField<F>>(rng: &mut StdRng, n: usize) -> Vec<EF> {
    let mut out: Vec<EF> = Vec::with_capacity(n);
    while out.len() < n {
        let x = random_ext::<F, EF>(rng);
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

/// The reversal of the low `bits` bits of `x`.
fn rev(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// `p(x)`, by the definition `Σ c_i·x^i`.
fn eval<EF: Field>(coeffs: &[EF], x: EF) -> EF {
    let mut pow = EF::ONE;
    let mut acc = EF::ZERO;
    for &c in coeffs {
        acc += c * pow;
        pow *= x;
    }
    acc
}

/// The schoolbook product.
fn mul<EF: Field>(a: &[EF], b: &[EF]) -> Vec<EF> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![EF::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

fn add<EF: Field>(a: &[EF], b: &[EF]) -> Vec<EF> {
    let mut out = vec![EF::ZERO; a.len().max(b.len())];
    for (i, &x) in a.iter().enumerate() {
        out[i] += x;
    }
    for (i, &y) in b.iter().enumerate() {
        out[i] += y;
    }
    out
}

/// Drops the leading zero coefficients.
fn trim<EF: Field>(mut a: Vec<EF>) -> Vec<EF> {
    while a.last().is_some_and(|c| c.is_zero()) {
        a.pop();
    }
    a
}

/// `V̂_G = Π_{x∈G}(X − x)`.
fn vanishing<EF: Field>(points: &[EF]) -> Vec<EF> {
    points
        .iter()
        .fold(vec![EF::ONE], |acc, &x| mul(&acc, &[-x, EF::ONE]))
}

/// `Âns`, by Lagrange's formula: `Σ_j a_j·Π_{m≠j}(X − x_m)/(x_j − x_m)`.
fn lagrange<EF: Field>(points: &[EF], answers: &[EF]) -> Vec<EF> {
    let mut out = vec![EF::ZERO; points.len()];
    for (j, (&xj, &aj)) in points.iter().zip(answers).enumerate() {
        let mut basis = vec![EF::ONE];
        let mut denom = EF::ONE;
        for (m, &xm) in points.iter().enumerate() {
            if m != j {
                basis = mul(&basis, &[-xm, EF::ONE]);
                denom *= xj - xm;
            }
        }
        let scale = aj * denom.inverse();
        for (o, b) in out.iter_mut().zip(basis) {
            *o += b * scale;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Folding.

fn poly_fold_is_the_coset_fold_on<F, EF>(seed: u64)
where
    F: PrimeField64 + TwoAdicField,
    EF: BExt<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let (log_n, log_d) = (11, 10);
    let n = 1usize << log_n;
    let coeffs = random_poly::<F, EF>(&mut rng, 1 << log_d);
    let l = Coset::new(log_n, ntt::default_shift::<F>());
    let points = l.elements();
    let values: Vec<EF> = points.iter().map(|&x| eval(&coeffs, EF::from(x))).collect();
    for log_k in 1..=4 {
        let k = 1usize << log_k;
        let r = random_ext::<F, EF>(&mut rng);
        let folded = poly_fold(&coeffs, log_k, r);
        assert_eq!(
            folded.len(),
            (1 << log_d) / k,
            "PolyFold has d/k coefficients"
        );
        for j in 0..n / k {
            // The fiber of y = x^k: x·ω_k^{rev(u)}, natural index j + rev(u)·n/k.
            let coset: Vec<EF> = (0..k)
                .map(|u| values[j + rev(u, log_k) * (n / k)])
                .collect();
            let x = points[j];
            let y = x.exp_power_of_2(log_k);
            assert_eq!(
                fold_coset(coset, x, r),
                eval(&folded, EF::from(y)),
                "k = {k}, point {j} of L^k"
            );
        }
    }
}

#[test]
fn poly_fold_is_the_coset_fold() {
    every_field!(poly_fold_is_the_coset_fold_on);
}

// ---------------------------------------------------------------------------
// Quotient and degree correction.

fn quotient_matches_naive_on<F, EF>(seed: u64)
where
    F: PrimeField64,
    EF: ExtensionField<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let len = 64;
    let f = random_poly::<F, EF>(&mut rng, len);
    for n in [1, 5, 40] {
        let points = distinct_points::<F, EF>(&mut rng, n);
        let answers: Vec<EF> = points.iter().map(|&x| eval(&f, x)).collect();
        let ans = Ans::new(&points, &answers).expect("distinct points");
        let q = quotient(&f, &ans);
        assert_eq!(q.len(), len - n, "|G| = {n}: len − |G| coefficients");
        let v = vanishing(&points);
        let interp = lagrange(&points, &answers);
        assert_eq!(
            trim(add(&mul(&q, &v), &interp)),
            trim(f.clone()),
            "|G| = {n}: quotient·V̂_G + Âns = f̂"
        );

        // One wrong answer: no polynomial quotient (f̂ − Âns ∉ (V̂_G)).
        let mut wrong = answers.clone();
        wrong[n / 2] += EF::ONE;
        let ans = Ans::new(&points, &wrong).expect("distinct points");
        let q = quotient(&f, &ans);
        let back = add(&mul(&q, &v), &lagrange(&points, &wrong));
        assert_ne!(
            trim(back),
            trim(f.clone()),
            "|G| = {n}: a wrong answer leaves a remainder"
        );
    }
}

#[test]
fn quotient_matches_naive() {
    every_field!(quotient_matches_naive_on);
}

fn deg_cor_matches_definition_on<F, EF>(seed: u64)
where
    F: PrimeField64,
    EF: ExtensionField<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let f = random_poly::<F, EF>(&mut rng, 50);
    for e in [0, 1, 37] {
        let r = random_ext::<F, EF>(&mut rng);
        let series: Vec<EF> = r.powers().take(e + 1).collect();
        let got = deg_cor(&f, r, e);
        assert_eq!(got.len(), f.len() + e, "e = {e}: len + e coefficients");
        assert_eq!(got, mul(&f, &series), "e = {e}");
    }
}

#[test]
fn deg_cor_matches_definition() {
    every_field!(deg_cor_matches_definition_on);
}

/// A STIR round's setting: `L_1`, the shift points of `L_0^{k_0}` and the
/// degree `d_1`, for `|K| = 2^10`, `T = 2^8`, `k = 4`.
fn round_one<F: TwoAdicField>() -> (Coset<F>, Vec<F>, usize) {
    let p = StirParams {
        log_first_folding: 2,
        log_folding: 2,
        log_final_len: 2,
        ood_samples: 3,
        round_queries: vec![4, 4],
    };
    let (log_lde, log_degree) = (10, 8);
    let rounds = stir::rounds(log_lde, log_degree, &p);
    let l0 = stir::domain::<F>(log_lde, 0, &rounds);
    let l1 = stir::domain::<F>(log_lde, 1, &rounds);
    let r0 = rounds[0].log_fold;
    let folded = Coset::new(l0.log_n() - r0, l0.shift().exp_power_of_2(r0));
    let shifts = folded.elements().into_iter().step_by(13).take(4).collect();
    (l1, shifts, 1 << rounds[1].log_degree)
}

/// `G` of three out-of-domain points and four shift points, with `ĝ`'s
/// answers; `ĝ` of degree `< d_1`.
fn round_one_answers<F, EF>(rng: &mut StdRng) -> (Coset<F>, Vec<EF>, Ans<EF>)
where
    F: PrimeField64 + TwoAdicField,
    EF: ExtensionField<F>,
{
    let (l1, shifts, d1) = round_one::<F>();
    let g = random_poly::<F, EF>(rng, d1);
    let points: Vec<EF> = distinct_points::<F, EF>(rng, 3)
        .into_iter()
        .chain(shifts.into_iter().map(EF::from))
        .collect();
    let answers: Vec<EF> = points.iter().map(|&x| eval(&g, x)).collect();
    let ans = Ans::new(&points, &answers).expect("distinct points");
    (l1, g, ans)
}

fn virtual_value_matches_the_polynomial_on<F, EF>(seed: u64)
where
    F: PrimeField64 + TwoAdicField,
    EF: ExtensionField<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let (l1, g, ans) = round_one_answers::<F, EF>(&mut rng);
    let e = ans.len();
    let r = random_ext::<F, EF>(&mut rng);
    let f = deg_cor(&quotient(&g, &ans), r, e);
    assert_eq!(f.len(), g.len(), "the corrected quotient has degree < d_1");
    for x in l1.elements() {
        let g_x = eval(&g, EF::from(x));
        assert_eq!(
            virtual_value(g_x, x, &ans, r, e),
            eval(&f, EF::from(x)),
            "x = {x}"
        );
    }
}

#[test]
fn virtual_value_matches_the_polynomial() {
    every_field!(virtual_value_matches_the_polynomial_on);
}

fn deg_cor_branch_at_x_r_one_on<F, EF>(seed: u64)
where
    F: PrimeField64 + TwoAdicField,
    EF: ExtensionField<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let (l1, g, ans) = round_one_answers::<F, EF>(&mut rng);
    let e = ans.len();
    let q = quotient(&g, &ans);
    for x in l1.elements().into_iter().step_by(37) {
        let r = EF::from(x.inverse());
        let g_x = eval(&g, EF::from(x));
        let got = virtual_value(g_x, x, &ans, r, e);
        assert_eq!(
            got,
            eval(&q, EF::from(x)) * F::from_usize(e + 1),
            "(e + 1)·quotient(x) at x·r = 1"
        );
        assert_eq!(got, eval(&deg_cor(&q, r, e), EF::from(x)), "x = {x}");
    }
}

#[test]
fn deg_cor_branch_at_x_r_one() {
    every_field!(deg_cor_branch_at_x_r_one_on);
}

// ---------------------------------------------------------------------------
// The answers.

fn ans_refuses_repeated_points_on<F, EF>(seed: u64)
where
    F: PrimeField64,
    EF: ExtensionField<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let p = distinct_points::<F, EF>(&mut rng, 3);
    let a = random_poly::<F, EF>(&mut rng, 3);
    assert!(Ans::new(&p, &a).is_some());
    assert!(
        Ans::new(&[p[0], p[1], p[0]], &a).is_none(),
        "repeated point"
    );
    assert!(Ans::new(&[p[2], p[2]], &a[..2]).is_none(), "repeated point");
    assert!(Ans::new(&p, &a[..2]).is_none(), "one answer per point");
}

#[test]
fn ans_refuses_repeated_points() {
    every_field!(ans_refuses_repeated_points_on);
}

fn ans_interpolates_like_lagrange_on<F, EF>(seed: u64)
where
    F: PrimeField64,
    EF: ExtensionField<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    for n in [1, 5, 40] {
        let points = distinct_points::<F, EF>(&mut rng, n);
        let answers = random_poly::<F, EF>(&mut rng, n);
        let ans = Ans::new(&points, &answers).expect("distinct points");
        assert_eq!(ans.len(), n);
        let interp = lagrange(&points, &answers);
        let v = vanishing(&points);
        for _ in 0..10 {
            let x = random_ext::<F, EF>(&mut rng);
            assert_eq!(ans.interpolant_at(x), eval(&interp, x), "n = {n}");
            assert_eq!(ans.vanishing_at(x), eval(&v, x), "n = {n}");
        }
        for (&x, &a) in points.iter().zip(&answers) {
            assert_eq!(ans.interpolant_at(x), a, "n = {n}: at a point of G");
            assert_eq!(ans.vanishing_at(x), EF::ZERO, "n = {n}: at a point of G");
        }
    }
}

#[test]
fn ans_interpolates_like_lagrange() {
    every_field!(ans_interpolates_like_lagrange_on);
}

#[test]
fn eval_ext_is_horner() {
    let mut rng = StdRng::seed_from_u64(9);
    let p = random_poly::<Goldilocks, Gl5>(&mut rng, 33);
    let x = random_ext::<Goldilocks, Gl5>(&mut rng);
    assert_eq!(eval_ext(&p, x), eval(&p, x));
    assert_eq!(eval_ext::<Gl5>(&[], x), Gl5::ZERO);
}

// ---------------------------------------------------------------------------
// Out-of-domain samples.

fn ood_sample_skips_excluded_and_repeated_on<F, EF>(seed: u64)
where
    F: PrimeField64 + TwoAdicField,
    EF: ExtensionField<F>,
{
    let mut rng = StdRng::seed_from_u64(seed);
    let p = StirParams {
        log_first_folding: 2,
        log_folding: 2,
        log_final_len: 2,
        ood_samples: 3,
        round_queries: vec![4, 4],
    };
    let b = BParams {
        log_blowup: 2,
        num_queries: 4,
        pow: PowSites {
            lookup: 0,
            ood: 0,
            batch: 0,
            commit: 0,
            query: 0,
        },
        batching: Batching::Independent,
        cap_height: 0,
        salt_elems: 0,
    };
    stir::check(&b, &p, 8, 10).expect("a configuration STIR accepts");
    let rounds = stir::rounds(10, 8, &p);
    let l0 = stir::domain::<F>(10, 0, &rounds);
    let l1 = stir::domain::<F>(10, 1, &rounds);
    let r0 = rounds[0].log_fold;
    let folded = Coset::new(l0.log_n() - r0, l0.shift().exp_power_of_2(r0));
    let excluded = |x: &EF| l1.contains(*x) || folded.contains(*x);

    let fresh = distinct_points::<F, EF>(&mut rng, 3);
    let script: Vec<EF> = vec![
        EF::from(l1.elements()[5]),
        fresh[0],
        EF::from(folded.elements()[7]),
        fresh[0],
        fresh[1],
        EF::from(l1.elements()[0]),
        fresh[1],
        fresh[2],
        // Never drawn: the sample stops at s points.
        random_ext::<F, EF>(&mut rng),
    ];
    let mut drawn = 0;
    let mut next = || {
        drawn += 1;
        script[drawn - 1]
    };
    assert_eq!(ood::sample(&mut next, 3, excluded), fresh);
    assert_eq!(drawn, 8, "draws stop at the third fresh point");

    let mut none = || -> EF { panic!("s = 0 draws nothing") };
    assert!(ood::sample(&mut none, 0, excluded).is_empty());
}

#[test]
fn ood_sample_skips_excluded_and_repeated() {
    every_field!(ood_sample_skips_excluded_and_repeated_on);
}
