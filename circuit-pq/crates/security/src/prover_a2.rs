//! The calculator of prover A2 (spec §13: Plonky3's `TwoAdicFriPcs` and
//! Merkle trees, unpatched, around A2's own masks, randomizer, quotient
//! chunks and encoding): its configuration and refusals ([`dims_for`]),
//! soundness and zero knowledge ([`evaluate`]), the parameter search
//! ([`tune`]) and, in [`crate::prover_a2_size`], the proof size.
//!
//! **Shape.** [`A2Shape::from_circuit`] reads what does not depend on the
//! configuration from the circuit: `|H|`, the constraints and their largest
//! degree `D_C` with the lookups packed as prover A packs them for zero
//! knowledge, the columns, which preprocessed columns are read on the next
//! row, the LogUp argument, and the suite's proof hash. [`dims_for`]
//! derives the rest for an [`A2Params`] as §13.6 does, and refuses what
//! §13.6 refuses, in its order ([`Refusal`]); prover A2 calls it, so the
//! calculator and the prover refuse the same configurations.
//!
//! - The tested degree is `T = 2·|H|` and every committed matrix holds
//!   polynomials of degree `< T` on the coset `K` of `|K| = T·2^{log_blowup}`
//!   points (one committed height: no multi-height penalty). Each input tree
//!   has `|K|` leaves, one row per leaf.
//! - `n_D = num_queries` (each query opens one leaf of every input tree);
//!   the trace masks have `h_w = 2·(k + n_D)` coefficients and the quotient
//!   masks `h_q = k + n_D` (Plonky3 opens each of a chunk's `k` base columns
//!   at `ζ`); the quotient has at most `K_q = D_C·(|H| + h_w − 1) − |H| + 1`
//!   coefficients, split into `d = ⌈K_q/k̂⌉` chunks of span `k̂ = T − h_q`
//!   (Haböck–Al Kindi, ePrint 2024/1037, §4.1).
//! - The DEEP batch is Plonky3's: one power of the batching challenge per
//!   committed base column and opening point, `N = w_prep·n_P + 2·w_main +
//!   2·k·(n_L + 1) + (d + 1)·k` terms: the preprocessed tree at `ζ` (and
//!   `ζ·g` if read), the main and LogUp trees at `ζ` and `ζ·g`, the quotient
//!   tree `[q̂_0, …, q̂_{d−1} ‖ R]` at `ζ`, the randomizer's `k` columns
//!   included.
//!
//! **Soundness** ([`evaluate`]). The terms are [`crate::regimes`]'s (the
//! same `Ctx` as prover A's and B's) with the powers of one challenge on
//! the constraints and the batch ([`Batching::Powers`]), on the shape
//! [`soundness_shape`]: `log_trace = log2 T`, `N`, `C`, `D_C`, the chunks
//! rounded up to a power of two for DEEP's chunked-quotient factor (as for
//! B, conservative), two opening points, one height. The fold term is
//! charged at the largest fold of Plonky3's schedule
//! (`p3_fri::fold_schedule`). Each grind is credited exactly at its own
//! site, and the level composes with the suite's hash term additively.
//!
//! **Zero knowledge** ([`zk_terms`], §13.5 and §13.6): within the leakage
//! budget, which [`dims_for`] enforces, the masking is perfect
//! (`ε_HVZK = 0`); the salt term `L/2^s` over every private leaf (the main,
//! LogUp and quotient trees, `|K|` each, and FRI's layer trees); a zero
//! LogUp fingerprint `|H|·I/|EF|`; the abort `Pr[bad]^8`, `Pr[bad]` the
//! probability that an attempt restarts: `α` in a proper subfield
//! (`Σ_q p^{k/q}/p^k` over the primes `q | k`), `ζ ∈ {0} ∪ H′ ∪ K`
//! (`(1 + T + |K|)/|EF|`) or a zero fingerprint. The six bulk generators of
//! an attempt are computational terms ([`BULK_RNG_ASSUMPTION`]); A2 has no
//! ChaCha12 key inside a PCS.

use pq_air::AirSuite;
use pq_circuit::Circuit;
use pq_prover_b::Batching;

use crate::composition::required_algebraic_bits;
use crate::hash::{HashConfig, HashTerm};
use crate::regimes::{self, Ctx, Report, TuneTarget, validate_instance};
use crate::zk::{ZkTerms, salt_check, sum_bits};
use crate::{BaseField, Columns, Error, Extension, FriShape, Grinding, Regime, TARGET_BITS};

/// Rejected attempts after which the prover returns an error (§13.5).
pub const MAX_ATTEMPTS: usize = 8;

/// The computational assumption of A2's zero knowledge (spec §13.5).
pub const BULK_RNG_ASSUMPTION: &str = "the bulk generators are secure PRGs: an attempt forks six \
     (trace masks, LogUp trace masks, quotient masks, the randomizer, the input salts, FRI's layer \
     salts), each counter-mode Poseidon2 or ChaCha12 seeded from the hedged root (spec §13.5); \
     computational, one term per generator, not part of the statistical total; no ChaCha12 key \
     inside a PCS";

/// The LogUp argument of an A2 instance: Plonky3's `LogUpGadget` over the
/// lookups packed as prover A packs them for zero knowledge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct A2LogUp {
    /// Packed lookups `n_L`: the LogUp trace has `n_L + 1` extension
    /// columns (the accumulator first).
    pub lookups: usize,
    /// Tuples per row over all packed lookups, `I`.
    pub interactions: usize,
    /// The widest tuple, `W`.
    pub max_message_width: usize,
    /// Of [`Self::interactions`], the row-0 tuples of the wire bus: the
    /// same fingerprint on every row.
    pub row0_interactions: usize,
    /// `Σ_i w_i`, the AIR's declared per-row multiplicity bounds.
    pub count_weight: u64,
}

/// What of an A2 instance does not depend on the configuration: the
/// statement's AIR on one suite.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct A2Shape {
    /// `log2 |H|`.
    pub log_h: usize,
    /// `D_C`, the largest constraint degree (the AIR's and the LogUp
    /// gadget's, a trace cell, a periodic column and a selector each of
    /// degree 1).
    pub degree: usize,
    /// `C`, the constraints (the AIR's and the LogUp gadget's).
    pub n_constraints: usize,
    /// Preprocessed columns `w_prep` (a public tree; 0 without).
    pub prep_width: usize,
    /// Whether a constraint reads a preprocessed column on the next row
    /// (the preprocessed tree is then opened at `ζ·g` too).
    pub prep_next: bool,
    /// Main columns `w_main`.
    pub main_width: usize,
    /// The LogUp argument, if the AIR has bus interactions.
    pub logup: Option<A2LogUp>,
    /// The suite's proof hash (its digest length and hash term).
    pub hash: HashConfig,
}

impl A2Shape {
    /// The shape of `circuit` on its suite: the constraint system with the
    /// lookups packed for zero knowledge (`Circuit::constraint_shape(true)`,
    /// spec §13.6, *LogUp*).
    pub fn from_circuit<S: AirSuite>(circuit: &Circuit<S>) -> Self {
        let shape = circuit.shape();
        let cs = circuit.constraint_shape(true);
        Self {
            log_h: shape.rows.trailing_zeros() as usize,
            degree: cs.max_degree,
            n_constraints: cs.constraints,
            prep_width: shape.prep,
            prep_next: cs.preprocessed_next,
            main_width: shape.main,
            logup: (cs.lookups > 0).then(|| A2LogUp {
                lookups: cs.lookups,
                interactions: cs.interactions,
                max_message_width: cs.max_message_width,
                row0_interactions: circuit.row0_tuples(),
                count_weight: circuit.logup_count_weight(),
            }),
            hash: HashConfig::of_suite::<S>(),
        }
    }

    /// `log2 T = log2 |H| + 1`.
    pub fn log_degree(&self) -> usize {
        self.log_h + 1
    }
}

/// An A2 configuration: the extension and the values of §13.2's
/// configuration list.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct A2Params {
    /// The challenge field `EF`, of degree `k`.
    pub ext: Extension,
    /// `log2` of the blowup.
    pub log_blowup: usize,
    /// FRI's queries.
    pub num_queries: usize,
    /// Proof-of-work bits per site: lookup, out-of-domain, batch, commit
    /// (every FRI round), query.
    pub grinding: Grinding,
    /// Plonky3's `max_log_arity`.
    pub log_arity: usize,
    /// Plonky3's `log_final_poly_len`.
    pub log_final_len: usize,
    /// The Merkle cap height `c` of every tree.
    pub cap_height: usize,
    /// `SALT_ELEMS`.
    pub salt_elems: usize,
}

impl A2Params {
    /// §13.2's configuration list, in its order: `[k, log_blowup,
    /// num_queries, pow_lookup, pow_ood, pow_batch, pow_commit, pow_query,
    /// log_arity, log_final_len, cap_height, salt_elems]`.
    pub fn config_list(&self) -> [u64; 12] {
        let g = &self.grinding;
        [
            self.ext.degree,
            self.log_blowup,
            self.num_queries,
            g.lookup,
            g.ood,
            g.batch,
            g.commit_per_round,
            g.query,
            self.log_arity,
            self.log_final_len,
            self.cap_height,
            self.salt_elems,
        ]
        .map(|v| v as u64)
    }
}

/// Why A2 refuses a configuration (spec §13.6, *Refusals*), in the order
/// it checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A value of the configuration list not below `p`.
    ConfigValue {
        /// Its position in [`A2Params::config_list`].
        index: usize,
        /// The value.
        value: u64,
    },
    /// An extension other than GL³, GL⁵ on Goldilocks, KB⁵, KB⁸ on
    /// KoalaBear (or over another field than the suite's). KB⁶ is prover B's
    /// alone (spec §12.2), so A2 refuses it on a KoalaBear suite too.
    Extension {
        /// The extension asked for.
        ext: Extension,
        /// The suite's field.
        field: BaseField,
    },
    /// `log_blowup = 0`.
    Blowup,
    /// `num_queries = 0`.
    NoQueries,
    /// A grinding site above the field's proof-of-work cap.
    Grinding {
        /// The site.
        site: &'static str,
        /// Its bits.
        bits: usize,
        /// The cap: 24 on KoalaBear, 57 on Goldilocks.
        cap: usize,
    },
    /// `log_arity = 0` or `log_arity > log2 T`.
    Arity {
        /// `log_arity`.
        log_arity: usize,
        /// `log2 T`.
        log_degree: usize,
    },
    /// `log_final_len ≥ log2 T`: no fold.
    FinalLength {
        /// `log_final_len`.
        log_final_len: usize,
        /// `log2 T`.
        log_degree: usize,
    },
    /// `|K|` or the quotient domain beyond the two-adicity of `F`.
    Domain {
        /// Which domain.
        what: &'static str,
        /// `log2` of its size.
        log_size: usize,
        /// The two-adicity.
        two_adicity: usize,
    },
    /// On KoalaBear, query indices of more than 24 bits.
    QueryIndices {
        /// `log2 |K|`.
        bits: usize,
    },
    /// The leakage budget `2·(k + n_D) ≤ |H|`, `1 + n_D ≤ |H|`.
    LeakageBudget {
        /// `n_D`.
        revealed: usize,
        /// `h_w = 2·(k + n_D)`.
        trace_mask: usize,
        /// `|H|`.
        rows: usize,
    },
    /// The salt rule `⌊SALT_ELEMS·log2 p⌋ ≥ 128 + log2 L`.
    SaltRule {
        /// `⌊SALT_ELEMS·log2 p⌋`.
        salt_bits: u64,
        /// `L`, every private leaf of one proof.
        private_leaves: u64,
    },
    /// `SALT_ELEMS` other than the suites' (§1.5: 3 on Goldilocks, 5 on
    /// KoalaBear), although the salt rule holds.
    SaltElems {
        /// The salt elements asked for.
        salt_elems: usize,
        /// The suites'.
        expected: usize,
    },
    /// LogUp's multiplicities may wrap: `|H|·Σ_i w_i ≥ p`.
    LogUpMultiplicities {
        /// `|H|`.
        rows: usize,
        /// `Σ_i w_i`.
        count_weight: u64,
    },
}

impl core::fmt::Display for Refusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ConfigValue { index, value } => {
                write!(f, "configuration value {index} ({value}) not below p")
            }
            Self::Extension { ext, field } => write!(
                f,
                "A2 takes GL³, GL⁵, KB⁵ and KB⁸ over the suite's field ({field:?}), not \
                 {:?} of degree {}",
                ext.field, ext.degree
            ),
            Self::Blowup => write!(f, "log_blowup must be at least 1 (|K| > T)"),
            Self::NoQueries => write!(f, "num_queries must be at least 1"),
            Self::Grinding { site, bits, cap } => {
                write!(f, "{site} grinding of {bits} bits exceeds the cap of {cap}")
            }
            Self::Arity {
                log_arity,
                log_degree,
            } => write!(
                f,
                "log_arity {log_arity} must be in 1..={log_degree} (log2 T)"
            ),
            Self::FinalLength {
                log_final_len,
                log_degree,
            } => write!(
                f,
                "log_final_len {log_final_len} must be below log2 T = {log_degree} (one fold)"
            ),
            Self::Domain {
                what,
                log_size,
                two_adicity,
            } => write!(
                f,
                "{what} of 2^{log_size} points exceeds the two-adicity 2^{two_adicity}"
            ),
            Self::QueryIndices { bits } => {
                write!(f, "query indices of {bits} bits exceed KoalaBear's 24")
            }
            Self::LeakageBudget {
                revealed,
                trace_mask,
                rows,
            } => write!(
                f,
                "the leakage budget: n_D = {revealed} opened points, masks of 2·(k + n_D) = \
                 {trace_mask} coefficients exceed |H| = {rows}"
            ),
            Self::SaltRule {
                salt_bits,
                private_leaves,
            } => write!(
                f,
                "the salt rule: {salt_bits} salt bits below 128 + log2 {private_leaves}"
            ),
            Self::SaltElems {
                salt_elems,
                expected,
            } => write!(
                f,
                "{salt_elems} salt elements per leaf, the field's suites have {expected}"
            ),
            Self::LogUpMultiplicities { rows, count_weight } => write!(
                f,
                "LogUp's multiplicities may wrap: |H|·Σw = {rows}·{count_weight} ≥ p"
            ),
        }
    }
}

impl std::error::Error for Refusal {}

/// What a configuration derives for an [`A2Shape`] (spec §13.3, §13.6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct A2Dims {
    /// The challenge field.
    pub ext: Extension,
    /// The proof hash's digest, in base elements.
    pub digest_elems: usize,
    /// `log2 |H|`.
    pub log_h: usize,
    /// `log2 T`.
    pub log_degree: usize,
    /// `log2 |K|`, every input tree's leaves.
    pub log_lde: usize,
    /// `log2` of the prover's quotient domain,
    /// `max(⌈log2(K_q + |H|)⌉, log2 T)`.
    pub log_quotient_domain: usize,
    /// `min(c, log2 |K|)`, the input trees' cap height.
    pub cap_height: usize,
    /// `n_D = num_queries`.
    pub revealed: usize,
    /// `h_w = 2·(k + n_D)`.
    pub trace_mask: usize,
    /// `h_q = k + n_D`.
    pub quotient_mask: usize,
    /// `K_q`.
    pub quotient_coeffs: usize,
    /// `k̂ = T − h_q`.
    pub chunk_span: usize,
    /// `d`.
    pub chunks: usize,
    /// `w_prep`, the preprocessed tree's width (0 without).
    pub prep_width: usize,
    /// `n_P`, the preprocessed tree's opening points (1 or 2).
    pub prep_points: usize,
    /// `w_main`.
    pub main_width: usize,
    /// The LogUp tree's base columns, `k·(n_L + 1)` (0 without).
    pub logup_width: usize,
    /// The quotient tree's base columns, `(d + 1)·k`: the chunks, then the
    /// randomizer's `k`.
    pub quotient_width: usize,
    /// `N`, the DEEP batch's terms.
    pub n_batched: usize,
    /// The log-arity of every FRI round (`p3_fri::fold_schedule`).
    pub fold_schedule: Vec<usize>,
    /// `L`, every salted private leaf of one proof.
    pub private_leaves: u64,
}

impl A2Dims {
    /// `log2` of the leaves of each FRI layer tree, in round order:
    /// `log2 |K| − (r_0 + … + r_i)`.
    pub fn layer_log_leaves(&self) -> Vec<usize> {
        let mut height = self.log_lde;
        self.fold_schedule
            .iter()
            .map(|r| {
                height -= r;
                height
            })
            .collect()
    }

    /// The widths of the input trees in commitment order: the preprocessed
    /// tree (public salts; if the AIR has one), main, LogUp (with bus
    /// interactions), quotient. Every one is salted and opened at every
    /// query.
    pub fn input_trees(&self) -> Vec<usize> {
        let mut trees = Vec::with_capacity(4);
        if self.prep_width > 0 {
            trees.push(self.prep_width);
        }
        trees.push(self.main_width);
        if self.logup_width > 0 {
            trees.push(self.logup_width);
        }
        trees.push(self.quotient_width);
        trees
    }
}

/// `⌈log2 x⌉`, `x ≥ 1`.
fn ceil_log2(x: usize) -> usize {
    x.checked_next_power_of_two()
        .map_or(usize::BITS as usize, |p| p.trailing_zeros() as usize)
}

/// The sizes `params` derives for `shape`, with the refusals of spec §13.6
/// in its order: a configuration value not below `p`; the extension; the
/// blowup; no query; the grinding cap; the fold arity and the final length; `|K|` and
/// the quotient domain within the two-adicity; KoalaBear's 24-bit query
/// indices; the leakage budget; the salt rule; the suites' salt length;
/// LogUp's multiplicities.
///
/// # Errors
///
/// The first [`Refusal`].
pub fn dims_for(shape: &A2Shape, params: &A2Params) -> Result<A2Dims, Refusal> {
    let field = shape.hash.field;
    let p = field.order();
    if let Some((index, &value)) = params
        .config_list()
        .iter()
        .enumerate()
        .find(|(_, v)| **v >= p)
    {
        return Err(Refusal::ConfigValue { index, value });
    }
    let ext = params.ext;
    if ext.field != field
        || !matches!(
            (ext.field, ext.degree),
            (BaseField::Goldilocks, 3 | 5) | (BaseField::KoalaBear, 5 | 8)
        )
    {
        return Err(Refusal::Extension { ext, field });
    }
    if params.log_blowup == 0 {
        return Err(Refusal::Blowup);
    }
    if params.num_queries == 0 {
        return Err(Refusal::NoQueries);
    }
    let cap = field.max_pow_bits();
    let g = &params.grinding;
    for (site, bits) in [
        ("lookup", g.lookup),
        ("ood", g.ood),
        ("batch", g.batch),
        ("commit", g.commit_per_round),
        ("query", g.query),
    ] {
        if bits > cap {
            return Err(Refusal::Grinding { site, bits, cap });
        }
    }
    let log_t = shape.log_degree();
    if params.log_arity == 0 || params.log_arity > log_t {
        return Err(Refusal::Arity {
            log_arity: params.log_arity,
            log_degree: log_t,
        });
    }
    if params.log_final_len >= log_t {
        return Err(Refusal::FinalLength {
            log_final_len: params.log_final_len,
            log_degree: log_t,
        });
    }

    let k = ext.degree;
    let n = 1usize << shape.log_h;
    let t = 1usize << log_t;
    let revealed = params.num_queries;
    let trace_mask = revealed.saturating_add(k).saturating_mul(2);
    let quotient_mask = revealed.saturating_add(k);
    let quotient_coeffs = shape
        .degree
        .saturating_mul(n.saturating_add(trace_mask).saturating_sub(1))
        .saturating_sub(n - 1)
        .max(1);
    let log_lde = log_t.saturating_add(params.log_blowup);
    let log_q = ceil_log2(quotient_coeffs.saturating_add(n)).max(log_t);
    let two_adicity = field.two_adicity();
    for (what, log_size) in [("the LDE coset K", log_lde), ("the quotient domain", log_q)] {
        if log_size > two_adicity {
            return Err(Refusal::Domain {
                what,
                log_size,
                two_adicity,
            });
        }
    }
    if field == BaseField::KoalaBear && log_lde > 24 {
        return Err(Refusal::QueryIndices { bits: log_lde });
    }
    if trace_mask > n || revealed.saturating_add(1) > n {
        return Err(Refusal::LeakageBudget {
            revealed,
            trace_mask,
            rows: n,
        });
    }

    let chunk_span = t - quotient_mask;
    let chunks = quotient_coeffs.div_ceil(chunk_span);
    let fold_schedule = p3_fri::fold_schedule(
        &[log_lde],
        params.log_final_len + params.log_blowup,
        params.log_arity,
    );
    let logup_width = shape.logup.map_or(0, |l| k * (l.lookups + 1));
    let private_trees = 2 + u64::from(logup_width > 0);
    let mut private_leaves = private_trees << log_lde;
    let mut height = log_lde;
    for r in &fold_schedule {
        height -= r;
        private_leaves += 1u64 << height;
    }
    let salt = salt_check(field, params.salt_elems, (private_leaves as f64).log2());
    if !salt.ok {
        return Err(Refusal::SaltRule {
            salt_bits: salt.salt_bits as u64,
            private_leaves,
        });
    }
    let expected = match field {
        BaseField::Goldilocks => pq_prover::salt_elems::<pq_primitives::GlP2>(),
        BaseField::KoalaBear => pq_prover::salt_elems::<pq_primitives::KbP2>(),
    };
    if params.salt_elems != expected {
        return Err(Refusal::SaltElems {
            salt_elems: params.salt_elems,
            expected,
        });
    }
    let count_weight = shape.logup.map_or(0, |l| l.count_weight);
    if count_weight
        .checked_mul(n as u64)
        .is_none_or(|w| w >= field.order())
    {
        return Err(Refusal::LogUpMultiplicities {
            rows: n,
            count_weight,
        });
    }

    let prep_points = if shape.prep_next { 2 } else { 1 };
    let quotient_width = (chunks + 1) * k;
    Ok(A2Dims {
        ext,
        digest_elems: shape.hash.digest,
        log_h: shape.log_h,
        log_degree: log_t,
        log_lde,
        log_quotient_domain: log_q,
        cap_height: params.cap_height.min(log_lde),
        revealed,
        trace_mask,
        quotient_mask,
        quotient_coeffs,
        chunk_span,
        chunks,
        prep_width: shape.prep_width,
        prep_points,
        main_width: shape.main_width,
        logup_width,
        quotient_width,
        n_batched: shape.prep_width * prep_points
            + 2 * shape.main_width
            + 2 * logup_width
            + quotient_width,
        fold_schedule,
        private_leaves,
    })
}

/// The soundness shape under `dims`, in the shared calculator's terms:
/// `log_trace = log2 T`, one height, two opening points, `N`, `C`, `D_C`,
/// the chunks rounded up to a power of two (module documentation).
pub fn soundness_shape(shape: &A2Shape, dims: &A2Dims) -> crate::Instance {
    crate::Instance {
        log_trace: dims.log_degree,
        n_constraints: shape.n_constraints,
        degree: shape.degree,
        quotient_chunks: dims.chunks.next_power_of_two(),
        opening_points: 2,
        heights: vec![dims.log_degree],
        lookups: shape.logup.map(|l| crate::LogUp {
            columns: l.lookups,
            interactions: l.interactions,
            max_message_width: l.max_message_width,
            row0_interactions: l.row0_interactions,
            count_weight: usize::try_from(l.count_weight).unwrap_or(usize::MAX),
        }),
        columns: Columns::Batched(dims.n_batched),
    }
}

/// The FRI shape the soundness terms read: the fold term is charged at the
/// largest fold of `dims`' schedule.
pub fn fri_shape(params: &A2Params, dims: &A2Dims) -> FriShape {
    FriShape {
        log_blowup: params.log_blowup,
        num_queries: params.num_queries,
        log_folding_factor: dims
            .fold_schedule
            .iter()
            .copied()
            .max()
            .unwrap_or(params.log_arity),
        log_final_poly_len: params.log_final_len,
        cap_height: params.cap_height,
        grinding: params.grinding,
    }
}

/// The primes dividing `k`.
fn prime_divisors(k: usize) -> Vec<usize> {
    (2..=k)
        .filter(|q| k.is_multiple_of(*q) && (2..*q).all(|r| !q.is_multiple_of(r)))
        .collect()
}

/// The zero-knowledge terms of an accepted configuration (module
/// documentation): every term in bits, `+∞` for an event that cannot
/// happen.
pub fn zk_terms(shape: &A2Shape, dims: &A2Dims, params: &A2Params) -> ZkTerms {
    let ext = dims.ext;
    let k = ext.degree;
    let lp = ext.field.log2_order();
    let log2_leaves = (dims.private_leaves as f64).log2();
    let salt = salt_check(ext.field, params.salt_elems, log2_leaves);
    // α in a proper subfield: the maximal ones, of degree k/q.
    let alpha_subfield = sum_bits(
        &prime_divisors(k)
            .into_iter()
            .map(|q| (k - k / q) as f64 * lp)
            .collect::<Vec<_>>(),
    );
    // ζ ∈ {0} ∪ H′ ∪ K, on the floored log2 |EF|.
    let t = (dims.log_degree as f64).exp2();
    let lde = (dims.log_lde as f64).exp2();
    let zeta_domain = ext.modulus_bits() as f64 - (1.0 + t + lde).log2();
    // A zero fingerprint: |H|·I/|EF|, on the exact log2 |EF|.
    let logup_zero_denominator = shape.logup.map_or(f64::INFINITY, |l| {
        ext.exact_bits() - shape.log_h as f64 - (l.interactions.max(1) as f64).log2()
    });
    // Within the budget the masking is perfect; the restarts cost the abort
    // after MAX_ATTEMPTS rejected attempts (the simulator samples α and ζ
    // from the good sets).
    let bad = sum_bits(&[alpha_subfield, zeta_domain, logup_zero_denominator]);
    let hvzk = f64::INFINITY;
    let abort = MAX_ATTEMPTS as f64 * bad;
    let total = sum_bits(&[hvzk, salt.margin_bits, abort, logup_zero_denominator]);
    ZkTerms {
        hvzk,
        salts: salt.margin_bits,
        salt_bits: salt.salt_bits,
        log2_leaves,
        salts_ok: salt.ok,
        alpha_subfield,
        zeta_domain,
        retry_mitigated: true,
        logup_zero_denominator,
        abort,
        budget_ok: true,
        total,
        passes_128: salt.ok && total >= TARGET_BITS,
        chacha12: BULK_RNG_ASSUMPTION,
        chacha12_keys: 0,
    }
}

/// The suite's hash term, over the extension's field.
fn hash_term(shape: &A2Shape, params: &A2Params) -> Result<HashTerm, Error> {
    let term = shape.hash.hash_term()?;
    if shape.hash.field != params.ext.field {
        return Err(Error::NoHashTerm(
            "the hash configuration is over another field",
        ));
    }
    Ok(term)
}

/// The soundness context of an accepted configuration.
fn ctx(shape: &A2Shape, dims: &A2Dims, params: &A2Params) -> Result<Ctx, Error> {
    let instance = soundness_shape(shape, dims);
    validate_instance(&instance)?;
    let fs = fri_shape(params, dims);
    Ok(Ctx::with(
        &instance,
        &fs,
        params.ext,
        dims.n_batched,
        Batching::Powers,
        true,
    ))
}

/// Assesses one configuration of prover A2: a [`Report`] per regime, in
/// [`Regime::ALL`]'s order, each with the zero-knowledge terms.
///
/// # Errors
///
/// [`Error::InvalidShape`] for a configuration [`dims_for`] refuses (its
/// [`Refusal`] as the reason) or an instance the shared calculator cannot
/// score; [`Error::NoHashTerm`] for a hash configuration without one.
pub fn evaluate(shape: &A2Shape, params: &A2Params) -> Result<Vec<Report>, Error> {
    let dims = dims_for(shape, params).map_err(|r| Error::InvalidShape(r.to_string()))?;
    let hash_term = hash_term(shape, params)?;
    let zk = zk_terms(shape, &dims, params);
    let ctx = ctx(shape, &dims, params)?;
    Ok(regimes::reports(
        &ctx,
        params.grinding,
        params.ext,
        &hash_term,
        &zk,
    ))
}

/// The outcome of [`tune`].
#[derive(Clone, Debug, PartialEq)]
pub enum A2Tuned {
    /// The fewest queries, then the least proof of work, composing to 128
    /// bits in the target regime, accepted by [`dims_for`]; `report` is
    /// [`evaluate`]'s.
    Feasible {
        /// The configuration.
        params: A2Params,
        /// Its report in the target regime.
        report: Box<Report>,
    },
    /// No query count and grinding within the cap gives an accepted
    /// configuration that composes to 128 bits with zero knowledge.
    Infeasible {
        /// Why.
        reason: String,
    },
}

/// The fewest queries composing to 128 bits in `target.regime`, then the
/// least honest proof-of-work work, as [`crate::tune`] for prover A (each
/// site ground to its minimum at its exact credit, every admissible `m` in
/// proven-JB), with A2's shape at the query count found (the chunks and the
/// batch grow with `n_D`) and A2's refusals; confirmed by [`evaluate`].
///
/// # Errors
///
/// As [`evaluate`] for the target at one query.
pub fn tune(
    shape: &A2Shape,
    target: &TuneTarget,
    ext: Extension,
    salt_elems: usize,
) -> Result<A2Tuned, Error> {
    let at = |num_queries: usize, grinding: Grinding| A2Params {
        ext,
        log_blowup: target.log_blowup,
        num_queries,
        grinding,
        log_arity: target.log_folding_factor,
        log_final_len: target.log_final_poly_len,
        cap_height: target.cap_height,
        salt_elems,
    };
    let query_only = Grinding {
        query: target.query_pow,
        ..Grinding::NONE
    };
    // Validates everything once, before searching.
    evaluate(shape, &at(1, query_only))?;
    let hash_term = hash_term(shape, &at(1, query_only))?;
    let infeasible = |reason: String| Ok(A2Tuned::Infeasible { reason });
    let required = required_algebraic_bits(&hash_term);
    if !required.is_finite() {
        return infeasible(format!(
            "the hash term alone composes below 128 bits ({:.2} bits, {})",
            hash_term.bits, hash_term.binding
        ));
    }
    let cap = target.max_grinding.min(ext.field.max_pow_bits());
    // The terms without grinding at `q` queries, or A2's refusal there.
    let raw = |q: usize| -> Result<Result<(Ctx, A2Dims), Refusal>, Error> {
        let params = at(q, Grinding::NONE);
        match dims_for(shape, &params) {
            Ok(dims) => Ok(Ok((ctx(shape, &dims, &params)?, dims))),
            Err(r) => Ok(Err(r)),
        }
    };
    let (raw1, dims1) = raw(1)?.map_err(|r| Error::InvalidShape(r.to_string()))?;
    let rounds = dims1.fold_schedule.len();
    let candidates: Vec<Option<usize>> = match target.regime {
        Regime::ProvenJb => raw1.jb_candidates().map(Some).collect(),
        _ => vec![None],
    };
    if candidates.is_empty() {
        return infeasible("no admissible Johnson multiplicity".into());
    }
    let mut best: Option<(usize, f64, Grinding)> = None;
    let mut last_reason = String::new();
    for m in candidates {
        // The query count reads the query term alone, which the shape does
        // not change; the other sites' grinding is read at that count.
        let queries = match regimes::tune_at(&raw1, target, m, cap, required) {
            Ok((queries, _)) => queries,
            Err(reason) => {
                last_reason = reason;
                continue;
            }
        };
        let raw_q = match raw(queries)? {
            Ok((ctx, _)) => ctx,
            Err(refusal) => {
                last_reason = format!("at {queries} queries: {refusal}");
                continue;
            }
        };
        match regimes::tune_at(&raw_q, target, m, cap, required) {
            Ok((q, grinding)) => {
                debug_assert_eq!(q, queries, "the query term does not depend on the shape");
                let work = grinding.work(rounds, shape.logup.is_some());
                let better = best
                    .as_ref()
                    .is_none_or(|&(bq, w, _)| q < bq || (q == bq && work < w));
                if better {
                    best = Some((q, work, grinding));
                }
            }
            Err(reason) => last_reason = reason,
        }
    }
    let Some((queries, _, grinding)) = best else {
        return infeasible(last_reason);
    };
    let params = at(queries, grinding);
    let report = evaluate(shape, &params)?
        .into_iter()
        .find(|r| r.regime == target.regime)
        .expect("a report per regime");
    if !report.passes_128 || !report.zk.passes_128 {
        return infeasible(format!(
            "the tuned configuration does not confirm: {:.4} composed bits ({}), zero \
             knowledge {:.2} bits",
            report.composed_bits, report.binding_term, report.zk.total
        ));
    }
    Ok(A2Tuned::Feasible {
        params,
        report: Box::new(report),
    })
}
