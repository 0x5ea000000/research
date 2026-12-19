//! Configurations prover B refuses, at configuration time.

use core::fmt;

/// A configuration prover B refuses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConfigError {
    /// The challenge field is not one of the permitted extensions (GL³, GL⁵,
    /// KB⁵, KB⁶, KB⁸): `base` its base field, `degree` its degree over it.
    Extension { base: &'static str, degree: usize },
    /// A parameter out of range (`what` names it).
    Parameter { what: &'static str },
    /// A domain beyond the field's two-adicity, or query indices of more
    /// bits than permitted (`what` names it; `log_size` its size, `max`
    /// the limit).
    Domain {
        what: &'static str,
        log_size: usize,
        max: usize,
    },
    /// The proof of work of `site` asks for `bits`, above the field's cap
    /// `max` (24 on KoalaBear, 57 on Goldilocks; spec §12.6).
    PowCap {
        site: &'static str,
        bits: usize,
        max: usize,
    },
    /// The leakage budget (spec §12.6): the mask of `polynomial` must cover
    /// `needed` functionals, and at most `available` fit. `needed` is
    /// `usize::MAX` when the count overflows `usize`.
    LeakageBudget {
        polynomial: &'static str,
        needed: usize,
        available: usize,
    },
    /// The salt rule (D4, spec §12.6): `salt_bits < 128 + log2 leaves`.
    Salt { salt_bits: usize, leaves: u64 },
    /// LogUp's multiplicities may wrap around `p`: `|H| · Σ count_weight ≥
    /// p` (spec §12.6).
    LogUpWeight { height: usize, weight: u64 },
    /// The IOPP refuses the configuration.
    Iopp(&'static str),
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Extension { base, degree } => write!(
                f,
                "extension of degree {degree} over {base} is not permitted \
                 (GL³, GL⁵, KB⁵, KB⁶, KB⁸ only)"
            ),
            Self::Parameter { what } => write!(f, "parameter out of range: {what}"),
            Self::Domain {
                what,
                log_size,
                max,
            } => write!(f, "{what}: 2^{log_size} beyond 2^{max}"),
            Self::PowCap { site, bits, max } => {
                write!(
                    f,
                    "{bits} proof-of-work bits at the {site} site, above {max}"
                )
            }
            Self::LeakageBudget {
                polynomial,
                needed,
                available,
            } => write!(
                f,
                "leakage budget: the {polynomial} mask must cover {needed} functionals, {available} fit"
            ),
            Self::Salt { salt_bits, leaves } => write!(
                f,
                "salt rule: {salt_bits} salt bits below 128 + log2 of {leaves} leaves"
            ),
            Self::LogUpWeight { height, weight } => write!(
                f,
                "LogUp multiplicities: {height} rows of weight {weight} reach p"
            ),
            Self::Iopp(why) => write!(f, "IOPP: {why}"),
        }
    }
}

impl std::error::Error for ConfigError {}
