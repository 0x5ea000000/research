//! The zero-knowledge terms of prover A (design target D4; spec §1.5,
//! ChaCha12 accepted as a PRG).
//!
//! **Target (D4).** Distinguishing advantage `≤ Q_P·(ε_HVZK + q·L/2^s)` over
//! `Q_P` proofs, `q` random-oracle queries of the distinguisher (not the FRI
//! queries) and `L` salted Merkle leaves of `s` salt bits, at
//! most `2^−128` with `Q_P = q = 1`, i.e. `s ≥ 128 + log2 L` and
//! `ε_HVZK ≤ 2^−128`. The terms are per proof:
//!
//! - **Salts**: `L/2^s`, `L` every salted leaf of the private trees (the
//!   randomizer, main, quotient and LogUp permutation trees and every FRI
//!   layer; the preprocessed tree's salts are public), `s = ⌊SALT·log2 p⌋`.
//! - **HVZK**: Plonky3's hiding PCS masks every private column with `h`
//!   values, enough while `h ≥ 2·(q_F + D·points)`, `q_F` the FRI queries
//!   (its own budget check, after eprint 2024/1037 §4.2); within the budget
//!   the masking is perfect. The factor 2 is load-bearing: each quotient
//!   chunk `q_k + v_{H_k}·t_k` is unmasked on its own chunk domain `H_k`,
//!   where a FRI query lands with probability 1 at blowups 2 and 4 (1/2 at 8,
//!   1/4 at 16). The raw quotient value there reads the trace and LogUp
//!   columns at `x·g`, so their masks must cover `{x_i} ∪ {x_i·g}` and the
//!   conjugates of `ζ` and `ζ·g`: `2·q_F + D·points ≤ h`, which the factor-2
//!   budget implies. The two remaining events are
//!   - the subfield event, `α` in a proper subfield (the randomizer then masks a subspace
//!     only): `p^{d}/p^{D}`, `d` the largest proper subfield's degree;
//!   - the domain event, `ζ = 0` or `ζ` in the committed trace domain or the LDE coset
//!     (real rows opened, or the prover's panic): `(1 + |H′| + |LDE|)/|F|`.
//!
//!   Prover A's replay-and-retry loop rejects both events and re-proves with
//!   fresh randomness, so no released proof has them: with
//!   [`ZkShape::retry_mitigated`] they are reported but kept out of the
//!   statistical total, and the abort term below takes their place.
//! - **LogUp zero denominator**: the
//!   retry loop recognizes the `ζ` rejection by Plonky3's generic
//!   "Tried to invert zero" panic, which the LogUp batch inversion also raises
//!   when the lookup challenge `α_L` hits the combination of a witness tuple.
//!   That rejection depends on the witness, so the released `α_L` is
//!   conditioned on a witness-dependent set: statistical distance at most
//!   `h·w_LogUp/|EF|`, with `h` the trace height before the ZK doubling and
//!   `w_LogUp` the LogUp count weight per row ([`crate::LogUp::count_weight`],
//!   at least the interactions per row), over the exact `log2 |EF|`. In the
//!   total.
//! - **Abort** (with the retry): `Pr[bad]^MAX_ATTEMPTS`, every attempt
//!   rejected ([`pq_prover::retry::MAX_ATTEMPTS`]; the prover returns
//!   `TooManyRetries`), `Pr[bad]` the sum of the subfield and domain terms. It is the
//!   only cost of rejecting those two events (argument below).
//! - **ChaCha12** (accepted as a PRG, spec §1.5): the hiding PCS draws the trace randomization,
//!   the random codewords and the quotient masks from ChaCha12 keyed by the
//!   proof's generator. Zero knowledge is statistical up to ChaCha12's
//!   advantage as a PRG, one term per key: a computational assumption with no
//!   number attached, never added to the statistical total.
//!
//! **Why the rejected `α` and `ζ` cost nothing but the abort.** The HVZK
//! simulator samples `α` and `ζ` uniformly from the good set (`α` in no
//! proper subfield, `ζ` not `0` and neither in `H′` nor in the LDE coset) and programs
//! the random oracle with them. The honest retry loop releases `α` and `ζ`
//! distributed as random-oracle outputs conditioned on that same good set:
//! each attempt draws fresh randomness, and a rejected attempt is never
//! released. The two distributions are equal, so the two events contribute no
//! statistical distance. The probability of those two events is a function
//! of the configuration alone; the LogUp zero denominator, retried by the same
//! panic, is not, and is counted separately (above). The number of attempts
//! is not in the proof. What remains for `α` and `ζ` is the abort after
//! [`pq_prover::retry::MAX_ATTEMPTS`] rejected attempts, which a simulator
//! that never aborts does not match: `Pr[bad]^MAX_ATTEMPTS`, about `2^−990`
//! on KB⁵ and KB⁸, reported as [`ZkTerms::abort`] and added to the
//! statistical total. The written ZK proof owes this argument in full.
//!
//! **Convention.** The total is evaluated per proof and per random-oracle
//! query (`Q_P = q = 1`, `q` the distinguisher's random-oracle queries):
//! the salt rule `s ≥ 128 + log2 L`. Over `Q_P` proofs and `q` queries the
//! bound degrades by the factor `Q_P·q`, paid from the salt margin
//! `s − log2 L − 128` ([`ZkTerms::salts`] minus 128).

use pq_primitives::Suite;
use pq_prover::retry::MAX_ATTEMPTS;
use pq_prover::{ZkParams, salt_elems};

use crate::{BaseField, Error, Extension, FriShape, Instance, TARGET_BITS};

/// The computational assumption of the zero-knowledge claim (spec §1.5).
pub const CHACHA12_ASSUMPTION: &str = "ChaCha12 is a secure PRG: Plonky3's hiding PCS draws the \
     trace randomization, the random codewords and the quotient masks from ChaCha12 keyed by the \
     proof's generator; computational, one term per key, not part of the statistical total";

/// The zero-knowledge part of a configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ZkShape {
    /// Salt elements per Merkle leaf (`SALT_ELEMS`: 3 on Goldilocks, 5 on
    /// KoalaBear).
    pub salt_elems: usize,
    /// Random codewords of the hiding PCS (at least the extension degree).
    pub num_random_codewords: usize,
    /// Whether the prover rejects `α` in a proper subfield, `ζ = 0` and `ζ`
    /// in the trace domain or the LDE coset (prover A's retry loop does).
    pub retry_mitigated: bool,
}

impl ZkShape {
    /// Prover A's zero-knowledge shape for suite `S` with `params`: the
    /// suite's salt length, the configured random codewords, the retry loop
    /// rejecting the bad `α` and `ζ`.
    pub fn of<S: Suite>(params: &ZkParams) -> Self {
        Self {
            salt_elems: salt_elems::<S>(),
            num_random_codewords: params.num_random_codewords,
            retry_mitigated: true,
        }
    }
}

/// The salt check of D4 ([`salt_check`]).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SaltCheck {
    /// `s = ⌊SALT·log2 p⌋`.
    pub salt_bits: f64,
    /// `s − log2 L`, the salt term's bits.
    pub margin_bits: f64,
    /// `s ≥ 128 + log2 L`.
    pub ok: bool,
}

/// The zero-knowledge terms of one configuration, in bits (`−log2` of a
/// probability; `+∞` for an event that cannot happen).
#[derive(Clone, Debug, PartialEq)]
pub struct ZkTerms {
    /// `ε_HVZK`: 0 bits outside the masking budget, `+∞` within it when the
    /// retry rejects the subfield and domain events, their sum otherwise.
    pub hvzk: f64,
    /// The salt term `L/2^s`.
    pub salts: f64,
    /// `s`, the salt bits per leaf.
    pub salt_bits: f64,
    /// `log2 L`, the salted leaves of the private trees.
    pub log2_leaves: f64,
    /// `s ≥ 128 + log2 L`.
    pub salts_ok: bool,
    /// The subfield event: `α` in a proper subfield.
    pub alpha_subfield: f64,
    /// The domain event: `ζ = 0` or in the trace domain or the LDE coset.
    pub zeta_domain: f64,
    /// Whether the subfield and domain events are rejected by the prover (and
    /// so not in `hvzk`).
    pub retry_mitigated: bool,
    /// The LogUp zero denominator, `h·w_LogUp/|EF|` (module documentation;
    /// `+∞` without lookups). In the total.
    pub logup_zero_denominator: f64,
    /// The abort: every one of the retry loop's `MAX_ATTEMPTS` attempts
    /// rejected, `Pr[bad]^MAX_ATTEMPTS` with `Pr[bad]` the sum of the two events
    /// (`+∞` without the retry, which never aborts). In the total.
    pub abort: f64,
    /// Whether every private matrix is within Plonky3's masking budget.
    pub budget_ok: bool,
    /// The statistical total `ε_HVZK + L/2^s + abort + h·w_LogUp/|EF|` (one
    /// proof, one query: module documentation, *Convention*).
    pub total: f64,
    /// `total ≥ 128`, the salt check and the budget.
    pub passes_128: bool,
    /// The computational assumption ([`CHACHA12_ASSUMPTION`]).
    pub chacha12: &'static str,
    /// ChaCha12 keys per proof: the main trace's, the quotient's and the
    /// LogUp permutation trace's (spec §1.5).
    pub chacha12_keys: usize,
}

/// `log2 L`: every leaf of the private trees of one proof (the randomizer,
/// main, quotient and, with lookups, LogUp permutation trees at the LDE
/// height; every FRI layer at its folded height). The preprocessed tree is
/// excluded: its salts are public.
pub fn log2_leaves(instance: &Instance, fri: &FriShape) -> f64 {
    let log_lde = instance.log_trace + fri.log_blowup;
    let input_trees = 3 + usize::from(instance.lookups.is_some());
    let mut leaves = input_trees as f64 * (log_lde as f64).exp2();
    let mut height = log_lde;
    for log_arity in fri.fold_schedule(log_lde) {
        height -= log_arity;
        leaves += (height as f64).exp2();
    }
    leaves.log2()
}

/// D4's salt check: `s = ⌊SALT·log2 p⌋ ≥ 128 + log2 L`.
pub fn salt_check(field: BaseField, salt_elems: usize, log2_leaves: f64) -> SaltCheck {
    let salt_bits = (salt_elems as f64 * field.log2_order()).floor();
    SaltCheck {
        salt_bits,
        margin_bits: salt_bits - log2_leaves,
        ok: salt_bits >= TARGET_BITS + log2_leaves,
    }
}

/// `−log2(Σ 2^−b)`.
pub(crate) fn sum_bits(bits: &[f64]) -> f64 {
    -bits.iter().map(|b| (-b).exp2()).sum::<f64>().log2()
}

/// The zero-knowledge terms of a configuration.
///
/// # Errors
///
/// [`Error::InvalidShape`] without salts or with fewer random codewords than
/// the extension degree (Plonky3's hiding PCS refuses both).
pub fn terms(
    instance: &Instance,
    fri: &FriShape,
    ext: Extension,
    zk: &ZkShape,
) -> Result<ZkTerms, Error> {
    if zk.salt_elems == 0 {
        return Err(Error::InvalidShape("hiding Merkle trees need salts".into()));
    }
    if zk.num_random_codewords < ext.degree {
        return Err(Error::InvalidShape(format!(
            "{} random codewords, below the extension degree {}",
            zk.num_random_codewords, ext.degree
        )));
    }
    let lp = ext.field.log2_order();
    let log2_leaves = log2_leaves(instance, fri);
    let salt = salt_check(ext.field, zk.salt_elems, log2_leaves);
    let alpha_subfield = (ext.degree - ext.largest_proper_subfield()) as f64 * lp;
    let lt = instance.log_trace as f64;
    // `log2 |EF|` floored (`Extension::modulus_bits`, as the soundness
    // terms); the LogUp term below is on the exact size.
    let zeta_domain =
        ext.modulus_bits() as f64 - (1.0 + lt.exp2() + (lt + fri.log_blowup as f64).exp2()).log2();
    // Plonky3's budget: mask height h (the trace before the ZK doubling) at
    // least 2·(q_F + D·points), the factor 2 for the quotient chunks' raw
    // values at `x·g`.
    let mask_height = (instance.log_rows() as f64).exp2();
    let budget_ok =
        mask_height >= 2.0 * (fri.num_queries + ext.degree * instance.opening_points) as f64;
    let bad = sum_bits(&[alpha_subfield, zeta_domain]);
    // With the retry, the released `α` and `ζ` are the simulator's (uniform
    // on the good set, the oracle programmed): the two events cost no statistical
    // distance, and the abort after `MAX_ATTEMPTS` rejected attempts is the
    // only residual (module documentation).
    let (hvzk, abort) = if !budget_ok {
        (0.0, f64::INFINITY)
    } else if zk.retry_mitigated {
        (f64::INFINITY, MAX_ATTEMPTS as f64 * bad)
    } else {
        (bad, f64::INFINITY)
    };
    let logup_zero_denominator = instance.lookups.map_or(f64::INFINITY, |l| {
        let weight = l.count_weight.max(l.interactions) as f64;
        ext.exact_bits() - instance.log_rows() as f64 - weight.log2()
    });
    let total = sum_bits(&[hvzk, salt.margin_bits, abort, logup_zero_denominator]);
    Ok(ZkTerms {
        hvzk,
        salts: salt.margin_bits,
        salt_bits: salt.salt_bits,
        log2_leaves,
        salts_ok: salt.ok,
        alpha_subfield,
        zeta_domain,
        retry_mitigated: zk.retry_mitigated,
        logup_zero_denominator,
        abort,
        budget_ok,
        total,
        passes_128: budget_ok && salt.ok && total >= TARGET_BITS,
        chacha12: CHACHA12_ASSUMPTION,
        chacha12_keys: 2 + usize::from(instance.lookups.is_some()),
    })
}
