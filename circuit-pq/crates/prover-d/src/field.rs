//! The fields of prover D, Plonky3's, and the loops over them.
//!
//! - [`K`] = GF(2^64) = `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, an element the
//!   `u64` of its coefficients (bit `v` is the coefficient of `x^v`). The
//!   witness is packed into it, 64 bits an element, by that basis.
//! - [`EF`] = `K[y]/(y^3 + y + 1)`, 192 bits, the challenge field. An element
//!   is `c_0 + c_1·y + c_2·y²`; its GF(2)-coordinate `u = 64·c + v` is bit `v`
//!   of `c_c`.
//!
//! Every bit string of the right width is an element, so the fixed-width
//! little-endian encoding is canonical without a range check.
//!
//! The instructions are chosen when the crate is compiled: without
//! `-C target-cpu=native` (or `pclmulqdq`, `vpclmulqdq` and `avx2`) products
//! run in software, with the same results.

use rayon::prelude::*;

pub use p3_binary_field::{Poly64 as K, Poly192 as EF};
pub use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing};
use p3_field::{ExtensionField, PackedFieldExtension, PackedValue};

/// [`WIDTH`] elements of [`EF`], in vector registers.
pub(crate) type Packed = <EF as ExtensionField<K>>::ExtensionPacking;

/// The elements of a [`Packed`].
pub(crate) const WIDTH: usize = <<K as Field>::Packing as PackedValue>::WIDTH;

/// Tables at least this long are split across rayon's threads. Sums in
/// characteristic 2 are XORs, so no result depends on the split.
pub(crate) const PAR_MIN: usize = 1 << 12;

/// The encoding of `x`: its coordinates over `K`, 8 bytes each.
pub fn to_bytes(x: EF) -> [u8; 24] {
    let mut out = [0u8; 24];
    for (o, c) in out.chunks_exact_mut(8).zip(x.coefficients()) {
        o.copy_from_slice(&c.to_bits().to_le_bytes());
    }
    out
}

/// The element that [`to_bytes`] encodes as `b`.
pub fn from_bytes(b: &[u8; 24]) -> EF {
    EF::new(core::array::from_fn(|i| {
        K::new(u64::from_le_bytes(
            b[8 * i..8 * i + 8].try_into().expect("8 bytes"),
        ))
    }))
}

/// `(1, ρ, ρ², …)`, `n` powers.
pub fn powers(rho: EF, n: usize) -> Vec<EF> {
    rho.powers().take(n).collect()
}

// Without vector instructions `Packed` is `EF`, which packs over itself too:
// the base field has to be named.

/// The [`Packed`] of [`WIDTH`] elements.
#[inline(always)]
fn pack(t: &[EF]) -> Packed {
    <Packed as PackedFieldExtension<K, EF>>::from_ext_slice(t)
}

/// The [`Packed`] of `f(0), …, f(WIDTH − 1)`.
#[inline(always)]
pub(crate) fn pack_with(f: impl Fn(usize) -> EF) -> Packed {
    <Packed as PackedFieldExtension<K, EF>>::from_ext_fn(f)
}

/// Writes the elements of `x`.
#[inline(always)]
fn unpack(x: Packed, out: &mut [EF]) {
    <Packed as PackedFieldExtension<K, EF>>::to_ext_slice(&x, out);
}

/// The [`Packed`] of `t[at..at + WIDTH]`.
#[inline(always)]
pub(crate) fn load(t: &[EF], at: usize) -> Packed {
    pack(&t[at..at + WIDTH])
}

/// `Σ_i f(i)` over `0..n` in steps of [`WIDTH`]: `packed` gives the terms of
/// `WIDTH` indices from its argument, `scalar` the term of one, for a tail.
#[inline(always)]
pub(crate) fn sum_packed<const N: usize>(
    n: usize,
    packed: impl Fn(usize) -> [Packed; N],
    scalar: impl Fn(usize) -> [EF; N],
) -> [EF; N] {
    let mut acc = [Packed::ZERO; N];
    let whole = n / WIDTH * WIDTH;
    for at in (0..whole).step_by(WIDTH) {
        acc.iter_mut().zip(packed(at)).for_each(|(a, x)| *a += x);
    }
    let mut out = acc.map(|a| {
        let mut lanes = [EF::ZERO; WIDTH];
        unpack(a, &mut lanes);
        lanes.into_iter().sum()
    });
    for at in whole..n {
        add(&mut out, scalar(at));
    }
    out
}

/// `a += b`, coordinate by coordinate.
pub(crate) fn add<const N: usize>(a: &mut [EF; N], b: [EF; N]) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
}

/// `Σ_c f(c)` over `0..n` in parallel, for `f` a chunk's sum.
pub(crate) fn par_sum<const N: usize>(
    n: usize,
    f: impl Fn(usize) -> [EF; N] + Sync + Send,
) -> [EF; N] {
    (0..n).into_par_iter().map(f).reduce(
        || [EF::ZERO; N],
        |mut a, b| {
            add(&mut a, b);
            a
        },
    )
}

/// `Σ_j t[j]·u[j]`.
///
/// # Panics
///
/// If the lengths differ.
pub fn dot(t: &[EF], u: &[EF]) -> EF {
    assert_eq!(t.len(), u.len(), "one coefficient per element");
    let [sum] = sum_packed(t.len(), |i| [load(t, i) * load(u, i)], |i| [t[i] * u[i]]);
    sum
}

/// `out[i] += c·x[i]`.
///
/// # Panics
///
/// If the lengths differ.
pub(crate) fn add_scaled(out: &mut [EF], c: EF, x: &[EF]) {
    assert_eq!(out.len(), x.len(), "one term per element");
    let packed = Packed::from(c);
    let (outs, out_tail) = out.split_at_mut(x.len() / WIDTH * WIDTH);
    let (xs, x_tail) = x.split_at(outs.len());
    for (o, x) in outs.chunks_exact_mut(WIDTH).zip(xs.chunks_exact(WIDTH)) {
        unpack(pack(o) + packed * pack(x), o);
    }
    for (o, &x) in out_tail.iter_mut().zip(x_tail) {
        *o += c * x;
    }
}

/// `x[i] *= c`, in parallel.
pub(crate) fn scale(x: &mut [EF], c: EF) {
    x.par_chunks_mut(PAR_MIN).for_each(|x| {
        let packed = Packed::from(c);
        let mut chunks = x.chunks_exact_mut(WIDTH);
        for x in &mut chunks {
            unpack(packed * pack(x), x);
        }
        chunks.into_remainder().iter_mut().for_each(|x| *x *= c);
    });
}

/// `lo[i] += r·(lo[i] + hi[i])`: a table's halves with its first variable
/// bound to `r`.
pub(crate) fn fold(lo: &mut [EF], hi: &[EF], r: EF) {
    let run = |(lo, hi): (&mut [EF], &[EF])| {
        let packed = Packed::from(r);
        let (los, lo_tail) = lo.split_at_mut(hi.len() / WIDTH * WIDTH);
        let (his, hi_tail) = hi.split_at(los.len());
        for (l, h) in los.chunks_exact_mut(WIDTH).zip(his.chunks_exact(WIDTH)) {
            let (a, b) = (pack(l), pack(h));
            unpack(a + packed * (a + b), l);
        }
        for (l, &h) in lo_tail.iter_mut().zip(hi_tail) {
            *l += r * (*l + h);
        }
    };
    assert_eq!(lo.len(), hi.len(), "two halves");
    if lo.len() >= PAR_MIN {
        let chunks = lo.par_chunks_mut(PAR_MIN).zip(hi.par_chunks(PAR_MIN));
        chunks.for_each(run);
    } else {
        run((lo, hi));
    }
}

/// A form on `EF` elements as a form on their `K` coordinates: `κ` on `x =
/// Σ_c θ_c·x_c` is `κ·θ_c` on `x_c`, `θ = (1, y, y²)`.
pub fn coord_form(form: &[EF]) -> Vec<EF> {
    let (o, i) = (K::ZERO, K::ONE);
    let theta = [[i, o, o], [o, i, o], [o, o, i]].map(EF::new);
    form.iter().flat_map(|&k| theta.map(|t| k * t)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::rng::{ef, efs, k};

    /// `a·b` from the definition: shift and add, then the modulus bit by bit.
    fn naive(a: K, b: K) -> K {
        let mut wide = (0..64)
            .filter(|i| b.to_bits() >> i & 1 == 1)
            .fold(0u128, |acc, i| acc ^ (a.to_bits() as u128) << i);
        for bit in (64..128).rev() {
            if wide >> bit & 1 == 1 {
                wide ^= ((1u128 << 64) | 0b11011) << (bit - 64);
            }
        }
        K::new(wide as u64)
    }

    /// The dependency's fields are the documented ones: the moduli `x^64 + x^4 +
    /// x^3 + x + 1` and `y^3 + y + 1`, and the encoding.
    #[test]
    fn the_fields_are_the_documented_ones() {
        let mut rng = StdRng::seed_from_u64(1);
        for _ in 0..1000 {
            let (a, b) = (k(&mut rng), k(&mut rng));
            assert_eq!(a * b, naive(a, b));
            let (x, y) = (ef(&mut rng), ef(&mut rng));
            let ([a0, a1, a2], [b0, b1, b2]) = (x.coefficients(), y.coefficients());
            // Degrees 3 and 4 by y^3 = y + 1 and y^4 = y² + y.
            let (d3, d4) = (a1 * b2 + a2 * b1, a2 * b2);
            let want = [
                a0 * b0 + d3,
                a0 * b1 + a1 * b0 + d3 + d4,
                a0 * b2 + a1 * b1 + a2 * b0 + d4,
            ];
            assert_eq!(x * y, EF::new(want));
            assert_eq!(x * x.inverse(), EF::ONE);
            assert_eq!(from_bytes(&to_bytes(x)), x);
            assert_eq!(to_bytes(x)[..8], a0.to_bits().to_le_bytes());
        }
    }

    /// The packed loops agree with the scalar ones at every length around a
    /// register, and above the parallel threshold.
    #[test]
    fn packed_loops_match_scalar_ones() {
        let mut rng = StdRng::seed_from_u64(2);
        for n in (0..20).chain([2 * PAR_MIN + 3]) {
            let (a, b, r) = (efs(&mut rng, n), efs(&mut rng, n), ef(&mut rng));
            let pairs = || a.iter().zip(&b);
            assert_eq!(dot(&a, &b), pairs().map(|(&x, &y)| x * y).sum());
            let mut out = a.clone();
            add_scaled(&mut out, r, &b);
            assert!(out.iter().zip(pairs()).all(|(&o, (&x, &y))| o == x + r * y));
            let mut out = a.clone();
            scale(&mut out, r);
            assert!(out.iter().zip(&a).all(|(&o, &x)| o == r * x));
            let mut out = a.clone();
            fold(&mut out, &b, r);
            assert!(
                out.iter()
                    .zip(pairs())
                    .all(|(&o, (&x, &y))| o == x + r * (x + y))
            );
        }
    }
}
