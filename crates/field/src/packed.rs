//! The packed field: KoalaBear's packing in each coordinate.

use core::array;
use core::iter::{Product, Sum};
use core::ops::{Add, Div, DivAssign, Mul, Neg, Sub};

use p3_field::{
    Algebra, BasedVectorSpace, Field, PackedField, PackedFieldExtension, PackedValue, Powers,
    PrimeCharacteristicRing, field_to_array, invert_packed_extension,
};
use p3_koala_bear::KoalaBear;
use rand::Rng;
use rand::distr::{Distribution, StandardUniform};

use crate::sextic::{D, Kb6, from_flat, mixed_dot_product, mul, square};

/// One [`Kb6`] per lane of KoalaBear's own packing.
pub type PackedKb6 = PackedSextic<<KoalaBear as Field>::Packing>;

/// One [`Kb6`] per lane of the packing `P` of KoalaBear: the coordinate `i`
/// of every lane in the `i`-th packed element.
///
/// Generic because the compiler's coherence check does not resolve
/// `<KoalaBear as Field>::Packing` outside Plonky3, and would see the
/// operations on `P` and those on the type itself overlap. Only [`PackedKb6`]
/// is used.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[must_use]
pub struct PackedSextic<P> {
    value: [P; D],
}

impl<P> PackedSextic<P> {
    /// The elements with packed coordinates `value`, constant first.
    #[inline]
    pub const fn new(value: [P; D]) -> Self {
        Self { value }
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Default for PackedSextic<P> {
    #[inline]
    fn default() -> Self {
        Self::ZERO
    }
}

impl<P: PackedField<Scalar = KoalaBear>> From<Kb6> for PackedSextic<P> {
    #[inline]
    fn from(x: Kb6) -> Self {
        Self::new(x.value.map(P::from))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> From<P> for PackedSextic<P> {
    #[inline]
    fn from(x: P) -> Self {
        Self::new(field_to_array(x))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Distribution<PackedSextic<P>> for StandardUniform
where
    Self: Distribution<P>,
{
    #[inline]
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> PackedSextic<P> {
        PackedSextic::new(array::from_fn(|_| self.sample(rng)))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Neg for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn neg(self) -> Self {
        Self::new(self.value.map(P::neg))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Add for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::new(array::from_fn(|i| self.value[i] + rhs.value[i]))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Sub for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self::new(array::from_fn(|i| self.value[i] - rhs.value[i]))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Mul for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self::new(mul(&self.value, &rhs.value))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Add<Kb6> for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Kb6) -> Self {
        self + Self::from(rhs)
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Sub<Kb6> for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Kb6) -> Self {
        self - Self::from(rhs)
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Mul<Kb6> for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Kb6) -> Self {
        self * Self::from(rhs)
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Add<P> for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn add(mut self, rhs: P) -> Self {
        self.value[0] += rhs;
        self
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Sub<P> for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn sub(mut self, rhs: P) -> Self {
        self.value[0] -= rhs;
        self
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Mul<P> for PackedSextic<P> {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: P) -> Self {
        Self::new(self.value.map(|x| x * rhs))
    }
}

impl Div for PackedKb6 {
    type Output = Self;

    #[allow(clippy::suspicious_arithmetic_impl)]
    #[inline]
    fn div(self, rhs: Self) -> Self {
        self * invert_packed_extension::<KoalaBear, Kb6>(rhs)
    }
}

impl DivAssign for PackedKb6 {
    #[inline]
    fn div_assign(&mut self, rhs: Self) {
        *self = *self / rhs;
    }
}

assign_ops!([P: PackedField<Scalar = KoalaBear>] PackedSextic<P>, PackedSextic<P>);
assign_ops!([P: PackedField<Scalar = KoalaBear>] PackedSextic<P>, Kb6);
assign_ops!([P: PackedField<Scalar = KoalaBear>] PackedSextic<P>, P);

impl<P: PackedField<Scalar = KoalaBear>> Sum for PackedSextic<P> {
    #[inline]
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.reduce(|acc, x| acc + x).unwrap_or(Self::ZERO)
    }
}

impl<P: PackedField<Scalar = KoalaBear>> Product for PackedSextic<P> {
    #[inline]
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.reduce(|acc, x| acc * x).unwrap_or(Self::ONE)
    }
}

impl<P: PackedField<Scalar = KoalaBear>> PrimeCharacteristicRing for PackedSextic<P> {
    type PrimeSubfield = P::PrimeSubfield;

    const ZERO: Self = Self::new([P::ZERO; D]);
    const ONE: Self = Self::new(field_to_array(P::ONE));
    const TWO: Self = Self::new(field_to_array(P::TWO));
    const NEG_ONE: Self = Self::new(field_to_array(P::NEG_ONE));

    #[inline]
    fn from_prime_subfield(f: P::PrimeSubfield) -> Self {
        P::from_prime_subfield(f).into()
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

impl<P: PackedField<Scalar = KoalaBear>> Algebra<Kb6> for PackedSextic<P> {}

impl<P: PackedField<Scalar = KoalaBear>> Algebra<P> for PackedSextic<P> {
    const BATCHED_LC_CHUNK: usize = P::DOT_PRODUCT_BLOCK;

    #[inline]
    fn mixed_dot_product<const N: usize>(a: &[Self; N], f: &[P; N]) -> Self {
        Self::new(mixed_dot_product(a.map(|x| x.value), f))
    }
}

impl<P: PackedField<Scalar = KoalaBear>> BasedVectorSpace<P> for PackedSextic<P> {
    const DIMENSION: usize = D;

    #[inline]
    fn as_basis_coefficients_slice(&self) -> &[P] {
        &self.value
    }

    #[inline]
    fn from_basis_coefficients_fn<Fn: FnMut(usize) -> P>(f: Fn) -> Self {
        Self::new(array::from_fn(f))
    }

    #[inline]
    fn from_basis_coefficients_iter<I: ExactSizeIterator<Item = P>>(mut iter: I) -> Option<Self> {
        (iter.len() == D).then(|| Self::new(array::from_fn(|_| iter.next().unwrap())))
    }

    // The default allocates once per element.
    #[inline]
    fn flatten_to_base(vec: Vec<Self>) -> Vec<P> {
        let coordinates: Vec<[P; D]> = vec.into_iter().map(|x| x.value).collect();
        coordinates.into_flattened()
    }

    #[inline]
    fn reconstitute_from_base(vec: Vec<P>) -> Vec<Self> {
        from_flat(&vec, Self::new)
    }
}

impl PackedFieldExtension<KoalaBear, Kb6> for PackedKb6 {
    #[inline]
    fn from_ext_fn(f: impl Fn(usize) -> Kb6) -> Self {
        Self::new(<KoalaBear as Field>::Packing::pack_columns_fn(|lane| {
            f(lane).value
        }))
    }

    #[inline]
    fn add_assign_lane(&mut self, lane: usize, value: Kb6) {
        for (coordinate, x) in self.value.iter_mut().zip(value.value) {
            coordinate.as_slice_mut()[lane] += x;
        }
    }

    #[inline]
    fn packed_ext_powers(base: Kb6) -> Powers<Self> {
        let width = <KoalaBear as Field>::Packing::WIDTH;
        let powers = base.powers().collect_n(width + 1);
        Powers {
            base: powers[width].into(),
            current: Self::from_ext_slice(&powers[..width]),
        }
    }
}
