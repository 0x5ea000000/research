//! The challenge fields of prover B: exactly four extensions, GL³, GL⁵, KB⁵
//! and KB⁸. GL² and KB⁴ are refused (too small for 128 bits), and so is KB⁶
//! until a change adds it.

use core::any::TypeId;

use p3_field::extension::{
    BinomialExtensionField, CubicTrinomialExtensionField, QuinticTrinomialExtensionField,
};
use p3_field::{ExtensionField, Field, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;

use crate::ConfigError;

/// GL³: Goldilocks' cubic extension by the trinomial of `p3-field`.
pub type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
/// GL⁵: Goldilocks' quintic binomial extension.
pub type Gl5 = BinomialExtensionField<Goldilocks, 5>;
/// KB⁵: KoalaBear's quintic extension by the trinomial of `p3-field`.
pub type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;
/// KB⁸: KoalaBear's octic binomial extension.
pub type Kb8 = BinomialExtensionField<KoalaBear, 8>;

/// The seal of [`BExt`]: a supertrait no other crate can name, so no other
/// crate can implement [`BExt`].
mod sealed {
    /// Implemented for the four permitted extensions only.
    pub trait Sealed {}
}

impl sealed::Sealed for Gl3 {}
impl sealed::Sealed for Gl5 {}
impl sealed::Sealed for Kb5 {}
impl sealed::Sealed for Kb8 {}

/// A permitted challenge field of B over the base field `F`: implemented
/// for the four permitted extensions only ([`Gl3`], [`Gl5`] over Goldilocks;
/// [`Kb5`], [`Kb8`] over KoalaBear), and sealed (`tests/deps.rs` checks the
/// implementations). [`permitted`] refuses any other extension at
/// configuration time as well.
pub trait BExt<F: Field>: ExtensionField<F> + TwoAdicField + sealed::Sealed {}

impl BExt<Goldilocks> for Gl3 {}
impl BExt<Goldilocks> for Gl5 {}
impl BExt<KoalaBear> for Kb5 {}
impl BExt<KoalaBear> for Kb8 {}

/// The permitted `(base field, degree)` pairs.
const PERMITTED: [(&str, usize); 4] = [
    ("Goldilocks", 3),
    ("Goldilocks", 5),
    ("KoalaBear", 5),
    ("KoalaBear", 8),
];

/// The name of the base field `F` (`"other"` for any field but Goldilocks
/// and KoalaBear).
fn base_name<F: 'static>() -> &'static str {
    let id = TypeId::of::<F>();
    if id == TypeId::of::<Goldilocks>() {
        "Goldilocks"
    } else if id == TypeId::of::<KoalaBear>() {
        "KoalaBear"
    } else {
        "other"
    }
}

/// The degree rule: `degree` over `base` is one of the permitted pairs.
fn permitted_degree(base: &'static str, degree: usize) -> Result<(), ConfigError> {
    if PERMITTED.contains(&(base, degree)) {
        Ok(())
    } else {
        Err(ConfigError::Extension { base, degree })
    }
}

/// Checks, at configuration time, that `EF` over `F` is one of the four
/// permitted extensions: its degree over its base field is permitted, and it
/// is that extension's exact type (so another polynomial of the same degree
/// is refused too). GL², KB⁴, KB⁶ and every other degree are refused.
pub fn permitted<F: Field, EF: ExtensionField<F>>() -> Result<(), ConfigError> {
    let base = base_name::<F>();
    let degree = EF::DIMENSION;
    permitted_degree(base, degree)?;
    let exact = [
        TypeId::of::<Gl3>(),
        TypeId::of::<Gl5>(),
        TypeId::of::<Kb5>(),
        TypeId::of::<Kb8>(),
    ];
    if exact.contains(&TypeId::of::<EF>()) {
        Ok(())
    } else {
        Err(ConfigError::Extension { base, degree })
    }
}

/// `Σ e_i · coords[i]`, `e_i` the `i`-th basis element of `EF` over `F` in
/// `p3-field`'s basis order (`BasedVectorSpace`): the extension element
/// whose coordinates are `coords`. B's randomizer is such a combination of
/// `k` base-field columns (spec §12.3), so that it is uniform over the
/// extension, not only over the base field.
///
/// # Panics
///
/// If `coords` does not have `EF`'s degree as length.
pub fn combine_basis<F: Field, EF: ExtensionField<F>>(coords: &[F]) -> EF {
    assert_eq!(
        coords.len(),
        EF::DIMENSION,
        "combine_basis: {} coordinates for an extension of degree {}",
        coords.len(),
        EF::DIMENSION
    );
    EF::from_basis_coefficients_fn(|i| coords[i])
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;

    use super::*;

    #[test]
    fn refuses_small_extensions() {
        // GL² and KB⁴: real Plonky3 types, too small.
        assert_eq!(
            permitted::<Goldilocks, BinomialExtensionField<Goldilocks, 2>>(),
            Err(ConfigError::Extension {
                base: "Goldilocks",
                degree: 2
            })
        );
        assert_eq!(
            permitted::<KoalaBear, BinomialExtensionField<KoalaBear, 4>>(),
            Err(ConfigError::Extension {
                base: "KoalaBear",
                degree: 4
            })
        );
        // KB⁶ has no type in Plonky3 at the pinned revision: its refusal,
        // until a change adds it, is pinned on the degree rule.
        assert_eq!(
            permitted_degree("KoalaBear", 6),
            Err(ConfigError::Extension {
                base: "KoalaBear",
                degree: 6
            })
        );
        // A base field is not an extension of itself.
        assert!(permitted::<Goldilocks, Goldilocks>().is_err());
        assert!(permitted::<KoalaBear, KoalaBear>().is_err());
        // Degrees permitted over the other field only.
        assert!(permitted_degree("Goldilocks", 8).is_err());
        assert!(permitted_degree("KoalaBear", 3).is_err());
        assert!(permitted_degree("other", 5).is_err());
        // The four permitted extensions.
        assert_eq!(permitted::<Goldilocks, Gl3>(), Ok(()));
        assert_eq!(permitted::<Goldilocks, Gl5>(), Ok(()));
        assert_eq!(permitted::<KoalaBear, Kb5>(), Ok(()));
        assert_eq!(permitted::<KoalaBear, Kb8>(), Ok(()));
    }

    fn combine<F: Field, EF: BExt<F>>() {
        let coords: Vec<F> = (0..EF::DIMENSION)
            .map(|i| F::from_u64(7 + 11 * i as u64))
            .collect();
        let expected = coords.iter().enumerate().fold(EF::ZERO, |acc, (i, &c)| {
            acc + EF::ith_basis_element(i).expect("basis element") * c
        });
        let got: EF = combine_basis(&coords);
        assert_eq!(got, expected);
        assert_eq!(got.as_basis_coefficients_slice(), coords.as_slice());
    }

    #[test]
    fn combine_basis_is_the_basis_combination() {
        combine::<Goldilocks, Gl3>();
        combine::<Goldilocks, Gl5>();
        combine::<KoalaBear, Kb5>();
        combine::<KoalaBear, Kb8>();
    }

    #[test]
    #[should_panic(expected = "combine_basis")]
    fn combine_basis_checks_length() {
        let _: Gl3 = combine_basis(&[Goldilocks::ONE; 2]);
    }
}
