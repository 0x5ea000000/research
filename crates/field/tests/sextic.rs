//! KB⁶ against Plonky3's field test suites, a schoolbook reference and, lane
//! by lane, its packing.
//!
//! - `field_suite`, `packed_suite`: Plonky3's macros on [`Kb6`] and
//!   [`PackedKb6`], with the factorization of `p⁶ − 1`.
//! - `reduction_matches_schoolbook`: products and squares against a
//!   polynomial product followed by a long division by `X⁶ + X³ + 1`.
//! - `polynomial_is_irreducible`: Rabin's test.
//! - `frobenius_is_the_power_p`: the coordinate map against `x ↦ x^p`.
//! - `packed_matches_scalar`, `packed_powers_match_scalar`: every lane.
//! - `inverse_of_subfields`: `F_{p²}`, `F_{p³}`, and zero.
//! - `two_adic_generators`, `base_conversions`, `encoding`, `identity_and_display`.
//! - `timings` (ignored): nanoseconds per operation next to KB⁵ and KB⁸.

use std::hint::black_box;
use std::time::Instant;

use num_bigint::BigUint;
use p3_field::extension::{BinomialExtensionField, HasFrobenius, QuinticTrinomialExtensionField};
use p3_field::{
    AlgebraIdentity, BasedVectorSpace, ExtensionField, Field, PackedFieldExtension, PackedValue,
    PrimeCharacteristicRing, PrimeField32, TwoAdicField,
};
use p3_koala_bear::KoalaBear;
use pq_field::{Kb6, PackedKb6};
use rand::distr::{Distribution, StandardUniform};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

type F = KoalaBear;
type P = <F as Field>::Packing;

const ORDER: u64 = F::ORDER_U32 as u64;

mod field_suite {
    use p3_field_testing::{
        test_extension_field, test_field, test_frobenius, test_two_adic_extension_field,
    };

    use super::*;

    // Montgomery-form elements have a single representation.
    const ZEROS: [Kb6; 1] = [Kb6::ZERO];
    const ONES: [Kb6; 1] = [Kb6::ONE];

    /// The factorization of `p⁶ − 1`.
    fn factorization() -> [(BigUint, u32); 9] {
        [
            (BigUint::from(2u8), 25),
            (BigUint::from(3u8), 2),
            (BigUint::from(7u8), 1),
            (BigUint::from(67u8), 1),
            (BigUint::from(127u8), 1),
            (BigUint::from(283u16), 1),
            (BigUint::from(1_254_833u32), 1),
            (BigUint::from(9_679_978_477_096_567u64), 1),
            (BigUint::from(1_513_303_300_498_959_019u64), 1),
        ]
    }

    test_field!(
        super::Kb6,
        &super::ZEROS,
        &super::ONES,
        &super::factorization()
    );
    test_extension_field!(super::F, super::Kb6);
    test_two_adic_extension_field!(super::F, super::Kb6);
    test_frobenius!(super::F, super::Kb6);
}

mod packed_suite {
    use p3_field_testing::test_packed_extension_field;

    use super::*;

    const ZEROS: [PackedKb6; 1] = [PackedKb6::ZERO];
    const ONES: [PackedKb6; 1] = [PackedKb6::ONE];

    test_packed_extension_field!(
        super::F,
        super::Kb6,
        super::PackedKb6,
        &super::ZEROS,
        &super::ONES
    );
}

/// The coordinates of an element.
fn coords(x: Kb6) -> [F; 6] {
    x.as_basis_coefficients_slice().try_into().unwrap()
}

/// The 729 elements whose coordinates all lie in `{0, 1, p − 1}`.
fn corners() -> Vec<Kb6> {
    let values = [F::ZERO, F::ONE, F::NEG_ONE];
    (0..729usize)
        .map(|n| {
            Kb6::new(std::array::from_fn(|i| {
                values[n / 3usize.pow(i as u32) % 3]
            }))
        })
        .collect()
}

/// `a · b` by the polynomial product and a long division by `X⁶ + X³ + 1`.
fn schoolbook(a: Kb6, b: Kb6) -> Kb6 {
    let modulus = [1u32, 0, 0, 1, 0, 0, 1].map(F::from_u32);
    let mut r = [F::ZERO; 11];
    for (i, x) in coords(a).into_iter().enumerate() {
        for (j, y) in coords(b).into_iter().enumerate() {
            r[i + j] += x * y;
        }
    }
    for top in (6..11).rev() {
        let quotient = r[top];
        for (j, m) in modulus.into_iter().enumerate() {
            r[top - 6 + j] -= quotient * m;
        }
    }
    assert!(r[6..].iter().all(F::is_zero));
    Kb6::new(std::array::from_fn(|i| r[i]))
}

#[test]
fn reduction_matches_schoolbook() {
    let mut rng = SmallRng::seed_from_u64(1);
    for _ in 0..10_000 {
        let (a, b): (Kb6, Kb6) = (rng.random(), rng.random());
        assert_eq!(a * b, schoolbook(a, b), "({a}) · ({b})");
        assert_eq!(a.square(), schoolbook(a, a), "({a})²");
    }
    for a in corners() {
        let b: Kb6 = rng.random();
        assert_eq!(a * b, schoolbook(a, b), "({a}) · ({b})");
        assert_eq!(a.square(), schoolbook(a, a), "({a})²");
    }
}

/// Rabin's test: `X^(p⁶) = X`, and `X^(p^d) − X` is a unit for the proper
/// divisors `d` of 6. That it is nonzero would not be enough: a product of
/// factors of degrees 1, 2 and 3 passes too.
#[test]
fn polynomial_is_irreducible() {
    let x = <Kb6 as BasedVectorSpace<F>>::ith_basis_element(1).unwrap();
    let mut power = x;
    for d in 1..=6 {
        power = power.exp_u64(ORDER);
        if d <= 3 {
            assert_ne!(power, x, "d = {d}");
            let difference = power - x;
            let inverse = difference.try_inverse().expect("a nonzero element");
            assert_eq!(schoolbook(difference, inverse), Kb6::ONE, "d = {d}");
        }
    }
    assert_eq!(power, x);
}

#[test]
fn frobenius_is_the_power_p() {
    let mut rng = SmallRng::seed_from_u64(2);
    for _ in 0..100 {
        let x: Kb6 = rng.random();
        assert_eq!(x.frobenius(), x.exp_u64(ORDER));
        let mut power = x;
        for count in 0..=12 {
            assert_eq!(x.repeated_frobenius(count), power, "count = {count}");
            power = power.exp_u64(ORDER);
        }
        let orbit = x.galois_orbit();
        assert_eq!(orbit.len(), 6);
        assert!((0..6).all(|i| orbit[i] == x.repeated_frobenius(i)));
    }
}

/// The lanes of a packed element.
fn lanes_of(x: PackedKb6) -> Vec<Kb6> {
    <PackedKb6 as PackedFieldExtension<F, Kb6>>::to_ext_iter([x]).collect()
}

/// Every packed operation on `a`, `b` and the base elements `c`, lane by lane.
fn check_lanes(a: &[Kb6], b: &[Kb6], c: &[F]) {
    let (pa, pb) = (PackedKb6::from_ext_slice(a), PackedKb6::from_ext_slice(b));
    let pc = *P::from_slice(c);
    let lanes = |name: &str, got: PackedKb6, want: &dyn Fn(usize) -> Kb6| {
        for (l, lane) in lanes_of(got).into_iter().enumerate() {
            assert_eq!(lane, want(l), "{name}, lane {l}: {}, {}", a[l], b[l]);
        }
    };
    lanes("from_ext_slice", pa, &|l| a[l]);
    lanes("+", pa + pb, &|l| a[l] + b[l]);
    lanes("−", pa - pb, &|l| a[l] - b[l]);
    lanes("neg", -pa, &|l| -a[l]);
    lanes("·", pa * pb, &|l| a[l] * b[l]);
    lanes("square", pa.square(), &|l| a[l].square());
    lanes("+ base", pa + pc, &|l| a[l] + c[l]);
    lanes("− base", pa - pc, &|l| a[l] - c[l]);
    lanes("· base", pa * pc, &|l| a[l] * c[l]);
    lanes("+ scalar", pa + b[0], &|l| a[l] + b[0]);
    lanes("− scalar", pa - b[0], &|l| a[l] - b[0]);
    lanes("· scalar", pa * b[0], &|l| a[l] * b[0]);
}

#[test]
fn packed_matches_scalar() {
    let width = P::WIDTH;
    let mut rng = SmallRng::seed_from_u64(3);
    for _ in 0..2_000 {
        let a: Vec<Kb6> = (0..width).map(|_| rng.random()).collect();
        let b: Vec<Kb6> = (0..width).map(|_| rng.random()).collect();
        let c: Vec<F> = (0..width).map(|_| rng.random()).collect();
        check_lanes(&a, &b, &c);
    }
    // Every corner, against every corner it meets in 16 rotations of the list.
    let corners = corners();
    let n = corners.len();
    let bases = [F::ZERO, F::ONE, F::NEG_ONE];
    for rotation in (0..n).step_by(n / 15) {
        for start in (0..n).step_by(width) {
            let a: Vec<Kb6> = (0..width).map(|l| corners[(start + l) % n]).collect();
            let b: Vec<Kb6> = (0..width)
                .map(|l| corners[(start + l + rotation) % n])
                .collect();
            let c: Vec<F> = (0..width).map(|l| bases[(start + l) % 3]).collect();
            check_lanes(&a, &b, &c);
        }
    }
}

#[test]
fn packed_powers_match_scalar() {
    let mut rng = SmallRng::seed_from_u64(4);
    let bases = corners().into_iter().chain((0..100).map(|_| rng.random()));
    for base in bases {
        let packed = PackedKb6::packed_ext_powers(base)
            .take(4)
            .flat_map(lanes_of);
        let mut power = Kb6::ONE;
        for (i, got) in packed.enumerate() {
            assert_eq!(got, power, "({base})^{i}");
            power *= base;
        }
    }
}

#[test]
fn inverse_of_subfields() {
    let mut rng = SmallRng::seed_from_u64(5);
    let check = |x: Kb6, degree: usize| {
        let conjugate = (0..degree).fold(x, |y, _| y.exp_u64(ORDER));
        assert_eq!(conjugate, x, "{x} is in the subfield of degree {degree}");
        let inverse = x.try_inverse().expect("a nonzero element");
        assert_eq!(schoolbook(x, inverse), Kb6::ONE, "1 / ({x})");
        assert_eq!(x.pseudo_inv(), inverse);
    };
    for _ in 0..200 {
        // ⟨1, X³⟩, then the traces y + y^(p³), then the base field.
        let mut quadratic = [F::ZERO; 6];
        (quadratic[0], quadratic[3]) = (rng.random(), rng.random());
        check(Kb6::new(quadratic), 2);
        let y: Kb6 = rng.random();
        check(y + y.exp_u64(ORDER).exp_u64(ORDER).exp_u64(ORDER), 3);
        check(Kb6::from(rng.random::<F>()), 1);
    }
    for x in corners().into_iter().filter(|x| !x.is_zero()) {
        assert_eq!(schoolbook(x, x.inverse()), Kb6::ONE, "1 / ({x})");
    }
    assert_eq!(Kb6::ZERO.try_inverse(), None);
    assert_eq!(Kb6::ZERO.pseudo_inv(), Kb6::ZERO);
}

#[test]
fn two_adic_generators() {
    assert_eq!(Kb6::TWO_ADICITY, 25);
    for bits in 0..=24 {
        assert_eq!(
            Kb6::two_adic_generator(bits),
            Kb6::from(F::two_adic_generator(bits))
        );
    }
    let root = Kb6::two_adic_generator(25);
    assert!(!ExtensionField::<F>::is_in_basefield(&root));
    assert_eq!(root.square(), Kb6::two_adic_generator(24));
}

#[test]
#[should_panic(expected = "at most 25 bits")]
fn two_adic_generator_past_the_two_adicity() {
    let _ = Kb6::two_adic_generator(26);
}

#[test]
fn base_conversions() {
    let mut rng = SmallRng::seed_from_u64(6);
    for len in [0, 1, 7, 1000] {
        let values: Vec<Kb6> = (0..len).map(|_| rng.random()).collect();
        let flat: Vec<F> = values.iter().flat_map(|&x| coords(x)).collect();
        let got: Vec<F> = Kb6::flatten_to_base(values.clone());
        assert_eq!(got, flat);
        assert_eq!(Kb6::reconstitute_from_base(flat), values);

        let packed: Vec<PackedKb6> = (0..len).map(|_| rng.random()).collect();
        let flat: Vec<P> = packed
            .iter()
            .flat_map(|x| x.as_basis_coefficients_slice().to_vec())
            .collect();
        let got: Vec<P> = PackedKb6::flatten_to_base(packed.clone());
        assert_eq!(got, flat);
        assert_eq!(PackedKb6::reconstitute_from_base(flat), packed);
    }
    let coefficients = [F::ONE; 7];
    assert!(Kb6::from_basis_coefficients_slice(&coefficients[..5]).is_none());
    assert!(Kb6::from_basis_coefficients_slice(&coefficients[..6]).is_some());
    assert!(Kb6::from_basis_coefficients_slice(&coefficients).is_none());
}

#[test]
#[should_panic(expected = "a multiple of 6")]
fn reconstitute_refuses_a_partial_element() {
    let _ = Kb6::reconstitute_from_base(vec![F::ONE; 13]);
}

#[test]
fn encoding() {
    let mut rng = SmallRng::seed_from_u64(7);
    let x: Kb6 = rng.random();
    let json = serde_json::to_string(&x).unwrap();
    assert_eq!(serde_json::from_str::<Kb6>(&json).unwrap(), x);

    // A coordinate equal to p, and five coordinates, are refused.
    let encode = |c: &[u32]| {
        let mut value = serde_json::to_value(x).unwrap();
        value["value"] = c.into();
        serde_json::from_value::<Kb6>(value)
    };
    assert!(encode(&[0, 0, 0, 0, 0, F::ORDER_U32 - 1]).is_ok());
    assert!(encode(&[0, 0, 0, 0, 0, F::ORDER_U32]).is_err());
    assert!(encode(&[0; 5]).is_err());
}

#[test]
fn identity_and_display() {
    assert_eq!(
        <Kb6 as AlgebraIdentity<F>>::algebra_id(),
        b"pq-power-basis-v1:X^6+X^3+1"
    );
    assert_eq!(Kb6::order(), BigUint::from(ORDER).pow(6));
    assert_eq!(<Kb6 as BasedVectorSpace<F>>::DIMENSION, 6);
    let show = |c: [u32; 6]| Kb6::new(c.map(F::from_u32)).to_string();
    assert_eq!(show([0; 6]), "0");
    assert_eq!(show([1, 0, 0, 0, 0, 0]), "1");
    assert_eq!(show([2, 1, 0, 2, 0, 1]), "2 + X + 2 X^3 + X^5");
    assert_eq!(Kb6::GENERATOR.to_string(), "2 + X");
}

/// Best time of 7 runs of `f`, in nanoseconds per each of its `n` operations.
/// Its input is built before the clock starts.
fn time<T>(n: usize, input: impl Fn() -> T, mut f: impl FnMut(T)) -> f64 {
    (0..7)
        .map(|_| {
            let input = input();
            let start = Instant::now();
            f(input);
            start.elapsed().as_nanos() as f64 / n as f64
        })
        .fold(f64::INFINITY, f64::min)
}

/// One table row per operation of `EF`, scalar and packed. A packed operation
/// is one operation on `WIDTH` elements.
fn time_field<EF>(name: &str)
where
    EF: ExtensionField<F>,
    StandardUniform: Distribution<EF> + Distribution<F>,
{
    type Pack<EF> = <EF as ExtensionField<F>>::ExtensionPacking;
    // Short enough for the operands and the results to stay in the first-level cache.
    const LEN: usize = 1 << 5;
    const ROUNDS: usize = 1 << 14;
    let mut rng = SmallRng::seed_from_u64(8);
    let width = P::WIDTH;
    let a: Vec<EF> = (0..LEN * width).map(|_| rng.random()).collect();
    let b: Vec<EF> = (0..LEN * width).map(|_| rng.random()).collect();
    let pack =
        |v: &[EF]| -> Vec<Pack<EF>> { v.chunks(width).map(Pack::<EF>::from_ext_slice).collect() };
    let (pa, pb) = (pack(&a), pack(&b));
    let c: Vec<P> = (0..LEN)
        .map(|_| P::from_fn(|_| rng.random::<F>()))
        .collect();
    let row = |operation: &str, ns: f64| println!("{name:4} {operation:24} {ns:9.2} ns");

    // Throughput: independent operations, the results written to a buffer.
    let mut out = a[..LEN].to_vec();
    let mut scalar = |operation: &str, f: &dyn Fn(EF, EF) -> EF| {
        let ns = time(
            LEN * ROUNDS,
            || (),
            |()| {
                for _ in 0..ROUNDS {
                    for ((o, &x), &y) in out.iter_mut().zip(&a).zip(&b) {
                        *o = f(x, y);
                    }
                    black_box(&mut out);
                }
            },
        );
        row(operation, ns);
    };
    scalar("scalar, call only", &|x, _| x);
    scalar("scalar ·", &|x, y| x * y);
    scalar("scalar square", &|x, _| x.square());
    scalar("scalar inverse", &|x, _| x.inverse());
    let mut out = pa.clone();
    let mut packed = |operation: &str, f: &dyn Fn(usize) -> Pack<EF>| {
        let ns = time(
            LEN * ROUNDS,
            || (),
            |()| {
                for _ in 0..ROUNDS {
                    for (i, o) in out.iter_mut().enumerate() {
                        *o = f(i);
                    }
                    black_box(&mut out);
                }
            },
        );
        row(operation, ns);
    };
    packed("packed, call only", &|i| pa[i]);
    packed("packed ·", &|i| pa[i] * pb[i]);
    packed("packed square", &|i| pa[i].square());
    packed("packed · base", &|i| pa[i] * c[i]);
    packed("packed from_ext_slice", &|i| {
        Pack::<EF>::from_ext_slice(&a[i * width..][..width])
    });

    // Operations on a whole vector, per element.
    const BIG: usize = 1 << 18;
    let big: Vec<EF> = (0..BIG).map(|_| rng.random()).collect();
    let flat = EF::flatten_to_base(big.clone());
    let ns = time(
        BIG,
        || big.clone(),
        |v| drop(black_box(EF::flatten_to_base(v))),
    );
    row("flatten_to_base", ns);
    let ns = time(
        BIG,
        || flat.clone(),
        |v| drop(black_box(EF::reconstitute_from_base(v))),
    );
    row("reconstitute_from_base", ns);
    let ns = time(BIG, || (), |()| drop(black_box(EF::zero_vec(BIG))));
    row("zero_vec", ns);
    let ns = time(
        BIG,
        || big.clone(),
        |mut v| {
            EF::add_slices(&mut v, &big);
            black_box(v);
        },
    );
    row("add_slices", ns);
}

/// Run alone, optimized, on one core of an idle machine:
/// `cargo test --release -p pq-field --test sextic timings -- --ignored --nocapture`.
#[test]
#[ignore = "a measurement"]
fn timings() {
    println!("packing width {}", P::WIDTH);
    time_field::<QuinticTrinomialExtensionField<F>>("KB5");
    time_field::<Kb6>("KB6");
    time_field::<BinomialExtensionField<F, 8>>("KB8");
}
