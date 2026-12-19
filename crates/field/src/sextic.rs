//! The scalar field and the coordinate formulas it shares with its packing.

use core::array;
use core::fmt::{self, Display, Formatter};
use core::iter::{Product, Sum};
use core::ops::{Add, Div, DivAssign, Mul, Neg, Sub};

use num_bigint::BigUint;
use p3_field::extension::HasFrobenius;
use p3_field::{
    Algebra, AlgebraIdentity, BasedVectorSpace, ExtensionField, Field, Packable,
    PrimeCharacteristicRing, RawDataSerializable, TwoAdicField, field_to_array,
};
use p3_koala_bear::KoalaBear;
use rand::Rng;
use rand::distr::{Distribution, StandardUniform};
use serde::{Deserialize, Serialize};

use crate::packed::PackedKb6;

/// The degree of the extension.
pub(crate) const D: usize = 6;

/// The product of `a` and `b` modulo `X⁶ + X³ + 1`.
///
/// With `r_k = Σ_{i+j=k} a_i b_j`, the reduction `X⁶ = −X³ − 1`, `X⁹ = 1`
/// gives `(r_0 − r_6 + r_9, r_1 − r_7 + r_10, r_2 − r_8, r_3 − r_6, r_4 − r_7,
/// r_5 − r_8)`. Coordinate `k` is gathered by the `a_i` into one dot product
/// with the coordinates `k` of the `X^i·b`, so it is reduced once.
#[inline]
pub(crate) fn mul<R: PrimeCharacteristicRing + Copy>(a: &[R; D], b: &[R; D]) -> [R; D] {
    let [b0, b1, b2, b3, b4, b5] = *b;
    let (n1, n2, n3, n4, n5) = (-b1, -b2, -b3, -b4, -b5);
    let (d03, d14, d25) = (b0 - b3, b1 - b4, b2 - b5);
    let (d41, d52) = (b4 - b1, b5 - b2);
    [
        R::dot_product(a, &[b0, n5, n4, n3, d52, d41]),
        R::dot_product(a, &[b1, b0, n5, n4, n3, d52]),
        R::dot_product(a, &[b2, b1, b0, n5, n4, n3]),
        R::dot_product(a, &[b3, d25, d14, d03, n2, n1]),
        R::dot_product(a, &[b4, b3, d25, d14, d03, n2]),
        R::dot_product(a, &[b5, b4, b3, d25, d14, d03]),
    ]
}

/// The square of `a` modulo `X⁶ + X³ + 1`: [`mul`] with the equal cross
/// products merged, three or four products per coordinate.
#[inline]
pub(crate) fn square<R: PrimeCharacteristicRing + Copy>(a: &[R; D]) -> [R; D] {
    let [a0, a1, a2, a3, a4, a5] = *a;
    let [t0, t1, t2, t3, t4, t5] = a.map(|x| x.double());
    [
        // a0² − 2·a1·a5 − 2·a2·a4 − a3² + 2·a4·a5
        R::dot_product(&[a0, a5, a2, a3], &[a0, t4 - t1, -t4, -a3]),
        // 2·a0·a1 − 2·a2·a5 − 2·a3·a4 + a5²
        R::dot_product(&[a1, a5, a3], &[t0, a5 - t2, -t4]),
        // 2·a0·a2 + a1² − 2·a3·a5 − a4²
        R::dot_product(&[a2, a1, a3, a4], &[t0, a1, -t5, -a4]),
        // 2·a0·a3 + 2·a1·a2 − 2·a1·a5 − 2·a2·a4 − a3²
        R::dot_product(&[a3, a1, a2], &[t0 - a3, t2 - t5, -t4]),
        // 2·a0·a4 + 2·a1·a3 + a2² − 2·a2·a5 − 2·a3·a4
        R::dot_product(&[a4, a3, a2], &[t0 - t3, t1, a2 - t5]),
        // 2·a0·a5 + 2·a1·a4 + 2·a2·a3 − 2·a3·a5 − a4²
        R::dot_product(&[a5, a4, a3], &[t0 - t3, t1 - a4, t2]),
    ]
}

/// `Σ_i a_i · f_i` for base ring elements `f_i`: one dot product per
/// coordinate.
#[inline]
pub(crate) fn mixed_dot_product<R: PrimeCharacteristicRing + Copy, const N: usize>(
    a: [[R; D]; N],
    f: &[R; N],
) -> [R; D] {
    array::from_fn(|k| R::dot_product(&array::from_fn(|i| a[i][k]), f))
}

/// The elements whose coordinates are the consecutive groups of 6 of `flat`.
#[inline]
pub(crate) fn from_flat<R: Copy, T>(flat: &[R], new: impl Fn([R; D]) -> T) -> Vec<T> {
    let (elements, rest) = flat.as_chunks::<D>();
    assert!(rest.is_empty(), "the length must be a multiple of {D}");
    elements.iter().map(|&value| new(value)).collect()
}

/// An element `a_0 + a_1·X + … + a_5·X⁵` of `F_p[X]/(X⁶ + X³ + 1)`, `p` the
/// order of KoalaBear.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[must_use]
pub struct Kb6 {
    pub(crate) value: [KoalaBear; D],
}

impl Kb6 {
    /// The element with coordinates `value`, constant first.
    #[inline]
    pub const fn new(value: [KoalaBear; D]) -> Self {
        Self { value }
    }
}

impl From<KoalaBear> for Kb6 {
    #[inline]
    fn from(x: KoalaBear) -> Self {
        Self::new(field_to_array(x))
    }
}

impl Distribution<Kb6> for StandardUniform {
    #[inline]
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> Kb6 {
        Kb6::new(array::from_fn(|_| self.sample(rng)))
    }
}

impl Neg for Kb6 {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        Self::new(self.value.map(KoalaBear::neg))
    }
}

impl Add for Kb6 {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::new(array::from_fn(|i| self.value[i] + rhs.value[i]))
    }
}

impl Sub for Kb6 {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self::new(array::from_fn(|i| self.value[i] - rhs.value[i]))
    }
}

impl Mul for Kb6 {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self::new(mul(&self.value, &rhs.value))
    }
}

impl Add<KoalaBear> for Kb6 {
    type Output = Self;

    #[inline]
    fn add(mut self, rhs: KoalaBear) -> Self {
        self.value[0] += rhs;
        self
    }
}

impl Sub<KoalaBear> for Kb6 {
    type Output = Self;

    #[inline]
    fn sub(mut self, rhs: KoalaBear) -> Self {
        self.value[0] -= rhs;
        self
    }
}

impl Mul<KoalaBear> for Kb6 {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: KoalaBear) -> Self {
        Self::new(self.value.map(|x| x * rhs))
    }
}

impl Div for Kb6 {
    type Output = Self;

    #[allow(clippy::suspicious_arithmetic_impl)]
    #[inline]
    fn div(self, rhs: Self) -> Self {
        self * rhs.inverse()
    }
}

impl DivAssign for Kb6 {
    #[inline]
    fn div_assign(&mut self, rhs: Self) {
        *self = *self / rhs;
    }
}

assign_ops!([] Kb6, Kb6);
assign_ops!([] Kb6, KoalaBear);

impl Sum for Kb6 {
    #[inline]
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.reduce(|acc, x| acc + x).unwrap_or(Self::ZERO)
    }
}

impl Product for Kb6 {
    #[inline]
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.reduce(|acc, x| acc * x).unwrap_or(Self::ONE)
    }
}

impl PrimeCharacteristicRing for Kb6 {
    type PrimeSubfield = KoalaBear;

    const ZERO: Self = Self::new([KoalaBear::ZERO; D]);
    const ONE: Self = Self::new(field_to_array(KoalaBear::ONE));
    const TWO: Self = Self::new(field_to_array(KoalaBear::TWO));
    const NEG_ONE: Self = Self::new(field_to_array(KoalaBear::NEG_ONE));

    #[inline]
    fn from_prime_subfield(f: KoalaBear) -> Self {
        f.into()
    }

    #[inline]
    fn halve(&self) -> Self {
        Self::new(self.value.map(|x| x.halve()))
    }

    #[inline]
    fn square(&self) -> Self {
        Self::new(square(&self.value))
    }

    #[inline]
    fn mul_2exp_u64(&self, exp: u64) -> Self {
        Self::new(self.value.map(|x| x.mul_2exp_u64(exp)))
    }

    #[inline]
    fn div_2exp_u64(&self, exp: u64) -> Self {
        Self::new(self.value.map(|x| x.div_2exp_u64(exp)))
    }
}

impl Algebra<KoalaBear> for Kb6 {
    #[inline]
    fn mixed_dot_product<const N: usize>(a: &[Self; N], f: &[KoalaBear; N]) -> Self {
        Self::new(mixed_dot_product(a.map(|x| x.value), f))
    }
}

impl BasedVectorSpace<KoalaBear> for Kb6 {
    const DIMENSION: usize = D;

    #[inline]
    fn as_basis_coefficients_slice(&self) -> &[KoalaBear] {
        &self.value
    }

    #[inline]
    fn from_basis_coefficients_fn<Fn: FnMut(usize) -> KoalaBear>(f: Fn) -> Self {
        Self::new(array::from_fn(f))
    }

    #[inline]
    fn from_basis_coefficients_iter<I: ExactSizeIterator<Item = KoalaBear>>(
        mut iter: I,
    ) -> Option<Self> {
        (iter.len() == D).then(|| Self::new(array::from_fn(|_| iter.next().unwrap())))
    }

    // The default allocates once per element.
    #[inline]
    fn flatten_to_base(vec: Vec<Self>) -> Vec<KoalaBear> {
        let coordinates: Vec<[KoalaBear; D]> = vec.into_iter().map(|x| x.value).collect();
        coordinates.into_flattened()
    }

    #[inline]
    fn reconstitute_from_base(vec: Vec<KoalaBear>) -> Vec<Self> {
        from_flat(&vec, Self::new)
    }
}

impl AlgebraIdentity<KoalaBear> for Kb6 {
    fn algebra_id() -> Vec<u8> {
        b"pq-power-basis-v1:X^6+X^3+1".to_vec()
    }
}

impl RawDataSerializable for Kb6 {
    const NUM_BYTES: usize = KoalaBear::NUM_BYTES * D;

    #[inline]
    fn into_bytes(self) -> impl IntoIterator<Item = u8> {
        self.value.into_iter().flat_map(|x| x.into_bytes())
    }
}

impl Packable for Kb6 {}

impl Field for Kb6 {
    type Packing = Self;

    /// `X + 2`.
    const GENERATOR: Self = Self::new([
        KoalaBear::TWO,
        KoalaBear::ONE,
        KoalaBear::ZERO,
        KoalaBear::ZERO,
        KoalaBear::ZERO,
        KoalaBear::ZERO,
    ]);

    #[inline]
    fn try_inverse(&self) -> Option<Self> {
        (!self.is_zero()).then(|| self.pseudo_inv())
    }

    #[inline]
    fn order() -> BigUint {
        KoalaBear::order().pow(D as u32)
    }
}

impl ExtensionField<KoalaBear> for Kb6 {
    type ExtensionPacking = PackedKb6;

    #[inline]
    fn is_in_basefield(&self) -> bool {
        self.value[1..].iter().all(KoalaBear::is_zero)
    }

    #[inline]
    fn as_base(&self) -> Option<KoalaBear> {
        <Self as ExtensionField<KoalaBear>>::is_in_basefield(self).then(|| self.value[0])
    }
}

impl HasFrobenius<KoalaBear> for Kb6 {
    /// `X^p = X²`, so `(X², X³, X⁴, X⁵)` goes to `(X⁴, −X³ − 1, −X⁵ − X², X)`.
    #[inline]
    fn frobenius(&self) -> Self {
        let [a0, a1, a2, a3, a4, a5] = self.value;
        Self::new([a0 - a3, a5, a1 - a4, -a3, a2, -a4])
    }

    #[inline]
    fn repeated_frobenius(&self, count: usize) -> Self {
        (0..count % D).fold(*self, |x, _| x.frobenius())
    }

    /// `a^(p + … + p⁵)` over the norm `a^(1 + p + … + p⁵)`, which lies in
    /// `F_p`.
    #[inline]
    fn pseudo_inv(&self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        // a^(1 + p), a^(1 + p + p² + p³), then a^(p + … + p⁵).
        let two = *self * self.frobenius();
        let four = two * two.repeated_frobenius(2);
        let conjugates = (*self * four.frobenius()).frobenius();

        // The constant coordinate of a · conjugates, as in `mul`.
        let [b0, b1, b2, b3, b4, b5] = conjugates.value;
        let norm = KoalaBear::dot_product(&self.value, &[b0, -b5, -b4, -b3, b5 - b2, b4 - b1]);
        debug_assert_eq!(Self::from(norm), *self * conjugates);
        conjugates * norm.inverse()
    }
}

impl TwoAdicField for Kb6 {
    // `p⁶ − 1 = (p³ − 1)(p³ + 1)`, with 2²⁴ in the first factor and 2 in the
    // second.
    const TWO_ADICITY: usize = 25;

    fn two_adic_generator(bits: usize) -> Self {
        assert!(bits <= Self::TWO_ADICITY, "at most 25 bits, not {bits}");
        if bits < Self::TWO_ADICITY {
            return KoalaBear::two_adic_generator(bits).into();
        }
        let mut value = [KoalaBear::ZERO; D];
        value[0] = KoalaBear::new(926_406_269);
        value[3] = KoalaBear::new(1_852_812_538);
        Self::new(value)
    }
}

impl Display for Kb6 {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let mut separator = "";
        for (i, x) in self.value.iter().enumerate().filter(|(_, x)| !x.is_zero()) {
            write!(f, "{separator}")?;
            match (i, x.is_one()) {
                (0, _) => write!(f, "{x}")?,
                (1, true) => write!(f, "X")?,
                (1, false) => write!(f, "{x} X")?,
                (_, true) => write!(f, "X^{i}")?,
                (_, false) => write!(f, "{x} X^{i}")?,
            }
            separator = " + ";
        }
        Ok(())
    }
}
