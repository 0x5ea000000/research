//! KB⁶, the degree-6 extension `F_p[X]/(X⁶ + X³ + 1)` of KoalaBear
//! (`p = 2³¹ − 2²⁴ + 1`), which Plonky3 does not provide.
//!
//! - [`Kb6`]: an element, implementing Plonky3's field traits.
//! - [`PackedKb6`]: one element per SIMD lane of KoalaBear's own packing,
//!   its [`ExtensionField::ExtensionPacking`].
//!
//! `X⁶ + X³ + 1` is the 9th cyclotomic polynomial. It is irreducible over
//! `F_p` because `p ≡ 2 (mod 9)` has order 6 modulo 9. Its reduction needs
//! additions only, and `X^p = X²` makes the Frobenius map free of
//! multiplications. No binomial `X⁶ − w` is irreducible, since 3 does not
//! divide `p − 1`.
//!
//! [`ExtensionField::ExtensionPacking`]: p3_field::ExtensionField::ExtensionPacking

#![forbid(unsafe_code)]

/// Implements `+=`, `−=` and `·=` by `$rhs` for `$type`, through `+`, `−` and
/// `·`. The impls' generics come first, in brackets.
macro_rules! assign_ops {
    ([$($generics:tt)*] $type:ty, $rhs:ty) => {
        $crate::assign_ops!(@ [$($generics)*] $type, $rhs, AddAssign, add_assign, +);
        $crate::assign_ops!(@ [$($generics)*] $type, $rhs, SubAssign, sub_assign, -);
        $crate::assign_ops!(@ [$($generics)*] $type, $rhs, MulAssign, mul_assign, *);
    };
    (@ [$($generics:tt)*] $type:ty, $rhs:ty, $assign:ident, $method:ident, $op:tt) => {
        impl<$($generics)*> core::ops::$assign<$rhs> for $type {
            #[inline]
            fn $method(&mut self, rhs: $rhs) {
                *self = *self $op rhs;
            }
        }
    };
}
use assign_ops;

mod packed;
mod sextic;

pub use packed::{PackedKb6, PackedSextic};
pub use sextic::Kb6;
