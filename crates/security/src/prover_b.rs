//! The calculator of prover B with its first candidate, FRI (`pq-prover-b`,
//! spec §12.6 and §12.7): soundness ([`assess_fri`]), zero knowledge
//! ([`zk_terms`]), the parameter search ([`tune_fri`]) and, in
//! [`crate::prover_b_size`], the proof size. The second candidate, STIR,
//! shares the shape and zero-knowledge terms ([`Instance::dims_for`],
//! [`zk_terms_for`]); its soundness is [`crate::prover_b_stir`]'s. So do
//! the third, WHIR, whose soundness is [`crate::prover_b_whir`]'s.
//!
//! **Shape.** [`Instance::from_shape`] reads what does not depend on the
//! configuration from the prover's [`ProofShape`]: `|H|`, the constraints
//! and their degree `D`, the columns, the LogUp argument.
//! [`Instance::dims`] derives the rest for a configuration as the prover's
//! `configure` does (spec §12.6), and refuses what the prover refuses, in
//! the prover's order: the extension (GL³, GL⁵, KB⁵, KB⁶, KB⁸), the blowup, the
//! queries, the salts, the proof-of-work cap, the domains, FRI's own checks
//! (it calls [`pq_prover_b::iopp::fri::check`]), and, once the budget and the
//! salt rule pass, the quotient domain, LogUp's multiplicities and the
//! configuration values below `p`. The leakage budget and the salt rule are
//! reported ([`ZkTerms::budget_ok`], [`ZkTerms::salts_ok`]), not errors.
//!
//! - The tested degree is `T = 2·|H|`: a cheating prover's trace and
//!   quotient polynomials are bounded only by what FRI tests, so every term
//!   takes `T` as its trace length (`log_trace = log2 T`), never
//!   `|H| + h_w`. The LDE coset `K` has `|K| = T·2^{log_blowup}` points, the
//!   rate is `ρ = 2^{−log_blowup}`.
//! - With `n_D = num_queries·a` (`a` the input leaf arity), the masks are
//!   `h_w = 2·(k + n_D)` and `h_q = 1 + n_D`; the quotient has at most
//!   `K_q = D·(|H| + h_w − 1) − |H| + 1` coefficients, split into
//!   `d = ⌈K_q/k̂⌉` chunks of span `k̂ = T − h_q` (HAK §4.1).
//! - The DEEP batch has `N = n_batched` words, one per opening at `ζ` and
//!   `ζ·g` (spec §12.6, steps 10–12); the randomizer `R_EF` enters with
//!   coefficient 1, an affine offset, not a word of its own.
//!
//! **Soundness** ([`assess_fri`], [`soundness`]). The terms are
//! [`crate::regimes`]'s (the same `Ctx` as prover A's), on the shape
//! [`Instance::shape`] (`log_trace = log2 T`, `N`, `C`, `D`, the chunks):
//!
//! - **ALI**, by [`Batching`]: powers `C·L/|F|`; independent `L/|F|` (one
//!   uniform linear form of the constraint values), except on KoalaBear's
//!   proven-JB, charged as the powers ([`crate::regimes`], *Batching*). `L`
//!   is 1 in UDR and the conjectured regime, `(m + ½)/√ρ` in proven-JB
//!   (BCIKS20, ePrint 2020/654, Johnson list size; as 2024/1553 Thm 2).
//! - **DEEP** (site `ood`): `L^{e}·max(D·(T + 1) + T − 1, (d′ + 1)·T + 1)/|F|`
//!   with `e = 1` (UDR, conjectured) or 2 (proven-JB, 2024/1553 Thm 2): the
//!   ethSTARK factor (2021/582) and
//!   the chunked-quotient factor, `p3-security`'s `deep_ali_error` (after
//!   Haböck, 2022/1216 Thm 8). `d′` is `d` rounded up to a power of two, as
//!   that function requires: the factor grows with `d′`, so the rounding is
//!   conservative. B's own quotient identity (spec §12.6) has degree at most
//!   `max(D·T, |H| + (d − 1)·k̂ + T) ≤` that factor.
//! - **Batch** (site `batch`), by [`Batching`]: powers `(N − 1)·B/|F|`, a
//!   curve of degree `N − 1` (BCIKS20 correlated agreement for curves,
//!   Thm 5.1 in the Johnson regime; DKT26 on KoalaBear's proven-JB);
//!   independent `B/|F|`, a uniform point of the affine space
//!   `R_EF + span(u_1, …, u_N)` (BCIKS20 Thm 1.6, correlated agreement over
//!   affine spaces at Thm 1.2's `ε`), except on KoalaBear's proven-JB, where
//!   DKT26 counts lines and curves only and the batch is charged as the
//!   powers'. `B` is
//!   the regime's count: `|K|` in UDR and conjectured, BCIKS20's
//!   `(m + ½)^7·|K|²/(3ρ^{3/2})` on Goldilocks' proven-JB, DKT26's
//!   `8|K|(m + ½)³/(3ρ⁻)` on KoalaBear's.
//! - **Fold** (site `commit`, each round), at the largest arity of the
//!   schedule ([`pq_prover_b::iopp::fri::fold_schedule`]): `p3-security`'s
//!   `(a − 1)(|K| + 1)/|F|` in UDR and conjectured, BCIKS20 Thm 8.3 /
//!   DKT26 in proven-JB ([`crate::regimes`]). B commits every matrix on one
//!   coset `K`, so the multi-height penalty (Plonky3's FRI bounds assume one
//!   committed height) is 0.
//! - **Query** (site `query`): `α^q`, `α = (1 + ρ⁺)/2` (UDR),
//!   `(1 + 1/2m)·√ρ` (proven-JB), the random-words `ρ + η` (conjectured,
//!   DG25, ePrint 2025/2010, §1.5).
//! - **LogUp** (site `lookup`): `L·N_I·(W + 2)/|EF|` (Haböck 2022/1530;
//!   `p3-security`'s `fingerprint_error`), `N_I = (I − I₀)·|H| + I₀`, `W` the
//!   widest tuple: B's fingerprint `α_L − (b_i + Σ_j β_L^j·f_{i,j})` is monic
//!   in `α_L` and of degree `W` in `β_L` (spec §12.6), as Plonky3's, and the
//!   `I₀` row-0 tuples have the same fingerprint on every row and count
//!   once.
//!
//! Each grind is credited exactly ([`crate::pow::credit_bits`]) at its own
//! site, and the level composes with the hash term additively
//! ([`crate::composition`]). B's proof hash is §1.5's, as A's
//! ([`HashConfig::of_suite`]).
//!
//! **Zero knowledge** ([`zk_terms`], spec §12.6): HAK (ePrint 2024/1037)
//! within the budget `2·(k + n_D) ≤ |H|`, so `ε_HVZK = 0`; the salt term
//! `L/2^s` over every private leaf (round 1, the LogUp trace and the
//! quotient chunks, `|K|/a` leaves each, and every leaf of FRI's committed
//! layers); LogUp's zero fingerprint `|H|·max(Σ_i w_i, I)/|EF|`; the abort
//! `Pr[bad]^8`, `Pr[bad]` the probability that an attempt restarts (`ζ ∈ H′ ∪
//! K`, `(T + |K|)/|EF|`, or a zero fingerprint). B has no `α` event (its
//! randomizer is a genuine extension polynomial) and no ChaCha12 key inside
//! a PCS ([`ZkTerms::chacha12_keys`] is 0).

use pq_prover_b::iopp::fri::{self, FriParams, Layer, fold_schedule, layers};
use pq_prover_b::iopp::stir::{self, StirParams};
use pq_prover_b::iopp::whir::{self, WhirParams};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::zk::retry::MAX_ATTEMPTS;
use pq_prover_b::{Batching, ProofShape};

use crate::composition::required_algebraic_bits;
use crate::hash::{HashConfig, HashTerm};
use crate::regimes::{self, Ctx, Report, TuneTarget, validate_instance};
use crate::zk::{ZkTerms, salt_check, sum_bits};
use crate::{BaseField, Columns, Error, Extension, FriShape, Grinding, Regime, TARGET_BITS};

/// The computational assumption of B's zero knowledge (spec §12.5).
pub const BULK_RNG_ASSUMPTION: &str = "the bulk generators are secure PRGs: an attempt forks \
     five (trace masks, quotient masks, the randomizer, the input salts, the IOPP's salts), each \
     counter-mode Poseidon2 or ChaCha12 seeded from the hedged root (spec §12.5); computational, \
     one term per generator, not part of the statistical total; no ChaCha12 key inside a PCS";

/// The LogUp argument of a prover-B instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LogUp {
    /// Bus interactions per row, `I`.
    pub interactions: usize,
    /// The widest tuple, `W`.
    pub max_message_width: usize,
    /// Of [`Self::interactions`], the row-0 tuples of the wire bus, `I₀`: the
    /// same fingerprint on every row.
    pub row0_interactions: usize,
    /// `Σ_i w_i`, the AIR's declared per-row multiplicity bounds.
    pub count_weight: u64,
}

/// What of a prover-B instance does not depend on the configuration (read
/// from the prover's [`ProofShape`]).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Instance {
    /// `log2 |H|`.
    pub log_h: usize,
    /// `D`, the largest constraint degree (the AIR's and LogUp's, spec §12.6).
    pub degree: usize,
    /// `C`, the constraints (the AIR's and LogUp's).
    pub n_constraints: usize,
    /// Preprocessed columns (a public tree; 0 without).
    pub prep_width: usize,
    /// Main columns.
    pub main_width: usize,
    /// The LogUp trace's extension columns (fractions and `φ`; 0 without).
    pub aux_ext_cols: usize,
    /// The openings at `ζ·g`.
    pub next_openings: usize,
    /// The LogUp argument, if the AIR has bus interactions.
    pub logup: Option<LogUp>,
}

/// What a configuration derives for an [`Instance`], as the prover's
/// `configure` derives it (spec §12.6, §12.7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dims {
    /// `log2 T`.
    pub log_degree: usize,
    /// `log2 |K|`.
    pub log_lde: usize,
    /// The input leaf arity `a`.
    pub arity: usize,
    /// `log2(|K|/a)`, the input trees' leaves.
    pub log_leaves: usize,
    /// `min(c, log2(|K|/a))`, the input caps' height.
    pub cap_height: usize,
    /// `n_D = num_queries·a`.
    pub revealed: usize,
    /// `h_w = 2·(k + n_D)`.
    pub trace_mask: usize,
    /// `h_q = 1 + n_D`.
    pub quotient_mask: usize,
    /// `K_q`.
    pub quotient_coeffs: usize,
    /// `k̂ = T − h_q`.
    pub chunk_span: usize,
    /// `d`.
    pub chunks: usize,
    /// `N`, the openings at `ζ` and `ζ·g`.
    pub n_batched: usize,
    /// FRI's layers (`pq_prover_b::iopp::fri::layers`); empty with STIR
    /// and WHIR.
    pub layers: Vec<Layer>,
    /// The leaf counts of the IOPP's own trees, which the salt rule counts:
    /// FRI's committed layers', STIR's round trees' `|L_i|/k_i`
    /// (`pq_prover_b::iopp::stir::tree_leaves`), WHIR's `|L_i|/2^{k_i}`
    /// (`pq_prover_b::iopp::whir::tree_leaves`).
    pub iopp_tree_leaves: Vec<usize>,
    /// `L`, every salted leaf of one proof.
    pub private_leaves: u64,
    /// The leakage budget: `h_w ≤ |H|` (then `h_q ≤ |H|` too).
    pub budget_ok: bool,
    /// The salt rule D4: `⌊SALT_ELEMS·log2 p⌋ ≥ 128 + log2 L`.
    pub salts_ok: bool,
}

/// One input tree of a proof, committed on `K` with `|K|/a` leaves (spec
/// §12.6, step 14).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InputTree {
    /// Base elements per row (a leaf holds `a` rows).
    pub width: usize,
    /// Salt elements per leaf; 0 for the public preprocessed tree.
    pub salt_elems: usize,
}

/// Prover B's IOPP and its parameters.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum IoppChoice {
    /// FRI (spec §12.7).
    Fri(FriParams),
    /// STIR (spec §12.8).
    Stir(StirParams),
    /// WHIR (spec §12.9).
    Whir(WhirParams),
}

/// `⌈log2 x⌉`, `x ≥ 1`.
fn ceil_log2(x: usize) -> usize {
    x.checked_next_power_of_two()
        .map_or(usize::BITS as usize, |p| p.trailing_zeros() as usize)
}

impl Instance {
    /// The instance of a prepared statement's shape (`ProofShape::of`).
    ///
    /// # Panics
    ///
    /// If the shape is not one of prover B's: `T ≠ 2·|H|`, the openings
    /// inconsistent with the columns, or the input trees not all committed
    /// on one coset `K` above `T` (B's single height: no multi-height
    /// penalty applies).
    pub fn from_shape(shape: &ProofShape) -> Self {
        assert_eq!(shape.log_degree, shape.log_h + 1, "T = 2·|H|");
        assert!(
            shape.log_committed > shape.log_degree,
            "every input tree on one coset K above T"
        );
        assert_eq!(
            shape.widths.len(),
            2 + usize::from(shape.aux_ext_cols > 0),
            "round 1, the LogUp trace if any, the quotient: one height"
        );
        assert_eq!(
            shape.openings_zeta,
            shape.prep_width + shape.main_width + shape.aux_ext_cols + shape.quotient_chunks,
            "every column opened at ζ"
        );
        assert_eq!(shape.n_batched, shape.openings_zeta + shape.openings_next);
        assert_eq!(shape.logup.is_some(), shape.aux_ext_cols > 0);
        Self {
            log_h: shape.log_h,
            degree: shape.degree,
            n_constraints: shape.n_constraints,
            prep_width: shape.prep_width,
            main_width: shape.main_width,
            aux_ext_cols: shape.aux_ext_cols,
            next_openings: shape.openings_next,
            logup: shape.logup.as_ref().map(|l| LogUp {
                interactions: l.interactions,
                max_message_width: l.max_message_width,
                row0_interactions: shape.row0_interactions,
                count_weight: l.count_weight,
            }),
        }
    }

    /// `log2 T = log2 |H| + 1`.
    pub fn log_degree(&self) -> usize {
        self.log_h + 1
    }

    /// The input trees of a proof, in its order: the preprocessed tree
    /// (public, if the AIR has preprocessed columns), round 1 (the main
    /// columns and the randomizer's `k`), the LogUp trace (its `k`-wide
    /// columns, if the AIR has a bus) and the quotient's `chunks` (`k` wide
    /// each), the private ones salted with `salt_elems`. The salt rule's
    /// leaf count ([`Dims::private_leaves`]) and the size model
    /// ([`crate::prover_b_size`]) both read it.
    pub fn input_trees(&self, k: usize, chunks: usize, salt_elems: usize) -> Vec<InputTree> {
        let mut trees = Vec::with_capacity(4);
        if self.prep_width > 0 {
            trees.push(InputTree {
                width: self.prep_width,
                salt_elems: 0,
            });
        }
        trees.push(InputTree {
            width: self.main_width + k,
            salt_elems,
        });
        if self.logup.is_some() {
            trees.push(InputTree {
                width: k * self.aux_ext_cols,
                salt_elems,
            });
        }
        trees.push(InputTree {
            width: k.saturating_mul(chunks),
            salt_elems,
        });
        trees
    }

    /// The sizes `params` and `fri` derive, with the prover's checks
    /// (module documentation). It mirrors the prover's `configure` (the
    /// checks, their order, the budget, `K_q`, the chunks, the salted
    /// leaves); `b_refusals_agree_with_prover` (`tests/prover_b.rs`) keeps
    /// the two equal.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidShape`] for a configuration the prover refuses for
    /// another reason than its leakage budget or salt rule.
    pub fn dims(&self, params: &BParams, fri: &FriParams, ext: Extension) -> Result<Dims, Error> {
        self.dims_for(params, &IoppChoice::Fri(*fri), ext)
    }

    /// The sizes `params` and the IOPP `iopp` derive, with the prover's
    /// checks in the prover's order ([`Self::dims`] for FRI; for STIR the
    /// input leaf arity is `k_0`, the IOPP's checks are
    /// [`pq_prover_b::iopp::stir::check`], `n_D` is
    /// [`pq_prover_b::iopp::stir::revealed_functionals`] and the salt rule
    /// counts every round tree's leaves; for WHIR likewise, with
    /// `a = 2^{k_0}` and [`pq_prover_b::iopp::whir::check`]).
    /// `stir_refusals_agree_with_prover` (`tests/prover_b_stir.rs`) and
    /// `whir_refusals_agree_with_prover` (`tests/prover_b_whir.rs`) keep it
    /// equal to the prover's.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidShape`] for a configuration the prover refuses for
    /// another reason than its leakage budget or salt rule.
    pub fn dims_for(
        &self,
        params: &BParams,
        iopp: &IoppChoice,
        ext: Extension,
    ) -> Result<Dims, Error> {
        let fail = |why: String| Err(Error::InvalidShape(why));
        let field = ext.field;
        if !matches!(
            (field, ext.degree),
            (BaseField::Goldilocks, 3 | 5) | (BaseField::KoalaBear, 5 | 6 | 8)
        ) {
            return fail(format!(
                "prover B takes GL³, GL⁵, KB⁵, KB⁶ and KB⁸, not {field:?} of degree {}",
                ext.degree
            ));
        }
        if params.log_blowup == 0 {
            return fail("log_blowup must be at least 1 (|K| > T)".into());
        }
        if params.num_queries == 0 {
            return fail("at least one query".into());
        }
        if params.salt_elems == 0 {
            return fail("every private tree is salted".into());
        }
        let max = field.max_pow_bits();
        for (site, bits) in params.pow.sites() {
            if bits > max {
                return fail(format!(
                    "{site} grinding of {bits} bits exceeds {field:?}'s cap of {max}"
                ));
            }
        }
        let two_adicity = field.two_adicity();
        let n = 1usize << self.log_h;
        let log_t = self.log_degree();
        let log_lde = log_t + params.log_blowup;
        if log_lde > two_adicity {
            return fail(format!(
                "the LDE coset 2^{log_lde} exceeds the two-adicity 2^{two_adicity}"
            ));
        }
        let log_a = match iopp {
            IoppChoice::Fri(fri) if fri.input_coset_leaves => fri.log_arity,
            IoppChoice::Fri(_) => 0,
            IoppChoice::Stir(p) => p.log_first_folding,
            IoppChoice::Whir(p) => p.log_first_folding,
        };
        if log_a > log_lde {
            return fail("the input leaf arity exceeds the LDE coset".into());
        }
        let arity = 1usize << log_a;
        let log_leaves = log_lde - log_a;
        if field == BaseField::KoalaBear && log_leaves > 24 {
            return fail(format!(
                "query indices of {log_leaves} bits exceed KoalaBear's 24"
            ));
        }
        match iopp {
            IoppChoice::Fri(fri) => fri::check(fri, log_t),
            IoppChoice::Stir(p) => stir::check(params, p, log_t, log_lde),
            IoppChoice::Whir(p) => whir::check(params, p, log_t, log_lde),
        }
        .map_err(|e| Error::InvalidShape(e.to_string()))?;

        // The leakage budget (HAK §4.1 eqs. (9), (10)).
        let k = ext.degree;
        let revealed = match iopp {
            IoppChoice::Fri(_) => params.num_queries.saturating_mul(arity),
            IoppChoice::Stir(p) => stir::revealed_functionals(params, p, log_t),
            IoppChoice::Whir(p) => whir::revealed_functionals(params, p, log_t),
        };
        let trace_mask = revealed.saturating_add(k).saturating_mul(2);
        let quotient_mask = revealed.saturating_add(1);
        let budget_ok = trace_mask <= n && quotient_mask <= n;

        // The quotient: K_q coefficients at most, d chunks of span k̂.
        let quotient_coeffs = self
            .degree
            .saturating_mul(n.saturating_add(trace_mask).saturating_sub(1))
            .saturating_sub(n - 1)
            .max(1);
        // The prover's quotient domain: `≥ K_q + |H|` points (its
        // satisfiability check is complete there), `≥ T`.
        let log_q = ceil_log2(quotient_coeffs.saturating_add(n)).max(log_t);
        if budget_ok && log_q > two_adicity {
            return fail(format!(
                "the quotient domain 2^{log_q} exceeds the two-adicity 2^{two_adicity}"
            ));
        }
        let t = 1usize << log_t;
        let chunk_span = t.saturating_sub(quotient_mask).max(1);
        let chunks = quotient_coeffs.div_ceil(chunk_span);

        // D4: every salted leaf of one proof.
        let (layers, iopp_tree_leaves) = match iopp {
            IoppChoice::Fri(fri) => {
                let layers = layers(log_lde, log_t, fri);
                let leaves = layers
                    .iter()
                    .filter(|l| l.committed)
                    .map(|l| 1usize << l.log_leaves())
                    .collect();
                (layers, leaves)
            }
            IoppChoice::Stir(p) => (Vec::new(), stir::tree_leaves(params, p, log_t)),
            IoppChoice::Whir(p) => (Vec::new(), whir::tree_leaves(params, p, log_t)),
        };
        let input_trees = self
            .input_trees(k, chunks, params.salt_elems)
            .iter()
            .filter(|t| t.salt_elems > 0)
            .count() as u64;
        let private_leaves = iopp_tree_leaves
            .iter()
            .fold(input_trees << log_leaves, |sum, &l| {
                sum.saturating_add(l as u64)
            });
        let salts_ok = salt_check(field, params.salt_elems, (private_leaves as f64).log2()).ok;

        if budget_ok && salts_ok {
            // LogUp's multiplicities stay below p over the whole trace.
            let weight = self.logup.map_or(0, |l| l.count_weight);
            if weight
                .checked_mul(n as u64)
                .is_none_or(|w| w >= field.order())
            {
                return fail(format!(
                    "LogUp's multiplicities may wrap: |H|·Σw = {n}·{weight} ≥ p"
                ));
            }
            // Every configuration value of the binding is below p (§12.2).
            let mut values = vec![
                params.log_blowup as u64,
                params.num_queries as u64,
                params.salt_elems as u64,
                params.cap_height as u64,
            ];
            match iopp {
                IoppChoice::Fri(fri) => {
                    values.extend([fri.log_arity as u64, fri.log_final_len as u64]);
                }
                IoppChoice::Stir(p) => values.extend(stir::config_elems_u64(p)),
                IoppChoice::Whir(p) => values.extend(whir::config_elems_u64(p)),
            }
            if values.iter().any(|&v| v >= field.order()) {
                return fail("a configuration value not below p".into());
            }
        }

        Ok(Dims {
            log_degree: log_t,
            log_lde,
            arity,
            log_leaves,
            cap_height: params.cap_height.min(log_leaves),
            revealed,
            trace_mask,
            quotient_mask,
            quotient_coeffs,
            chunk_span,
            chunks,
            n_batched: self.prep_width
                + self.main_width
                + self.aux_ext_cols
                + chunks
                + self.next_openings,
            layers,
            iopp_tree_leaves,
            private_leaves,
            budget_ok,
            salts_ok,
        })
    }

    /// The soundness shape under `dims`, in the shared calculator's terms:
    /// `log_trace = log2 T`, one height, the `N` openings, `C`, `D`, the
    /// chunks rounded up to a power of two (module documentation).
    pub fn shape(&self, dims: &Dims) -> crate::Instance {
        crate::Instance {
            log_trace: dims.log_degree,
            n_constraints: self.n_constraints,
            degree: self.degree,
            // Saturated at the largest power of two: an over-budget
            // configuration's chunk count can overflow.
            quotient_chunks: dims
                .chunks
                .checked_next_power_of_two()
                .unwrap_or(1 << (usize::BITS - 1)),
            opening_points: if self.next_openings > 0 { 2 } else { 1 },
            heights: vec![dims.log_degree],
            lookups: self.logup.map(|l| crate::LogUp {
                columns: self.aux_ext_cols.saturating_sub(1),
                interactions: l.interactions,
                max_message_width: l.max_message_width,
                row0_interactions: l.row0_interactions,
                count_weight: usize::try_from(l.count_weight).unwrap_or(usize::MAX),
            }),
            columns: Columns::Batched(dims.n_batched),
        }
    }
}

/// B's proof-of-work sites as the shared calculator's [`Grinding`].
pub fn grinding(pow: &PowSites) -> Grinding {
    Grinding {
        lookup: pow.lookup,
        ood: pow.ood,
        batch: pow.batch,
        commit_per_round: pow.commit,
        query: pow.query,
    }
}

/// The FRI shape the soundness terms read for a tested degree
/// `2^log_degree`: the fold term is charged at the largest fold of
/// [`fold_schedule`].
pub fn fri_shape(params: &BParams, fri: &FriParams, log_degree: usize) -> FriShape {
    FriShape {
        log_blowup: params.log_blowup,
        num_queries: params.num_queries,
        log_folding_factor: fold_schedule(log_degree, fri.log_arity, fri.log_final_len)
            .into_iter()
            .max()
            .unwrap_or(fri.log_arity),
        log_final_poly_len: fri.log_final_len,
        cap_height: params.cap_height,
        grinding: grinding(&params.pow),
    }
}

/// The hash term, over `ext`'s field.
pub(crate) fn hash_term(hash: &HashConfig, ext: Extension) -> Result<HashTerm, Error> {
    let term = hash.hash_term()?;
    if hash.field != ext.field {
        return Err(Error::NoHashTerm(
            "the hash configuration is over another field",
        ));
    }
    Ok(term)
}

/// The soundness reports (one per regime, [`Regime::ALL`]'s order) of a
/// prover-B proof whose soundness shape is `shape` ([`Instance::shape`]),
/// with `params`' batching and grinding and `fri`'s folds, `zk` its
/// zero-knowledge terms.
///
/// # Errors
///
/// [`Error::NoHashTerm`] as [`crate::assess`]; [`Error::InvalidShape`] for a
/// shape of several heights (B commits every matrix on one coset) or a
/// configuration FRI or the shared calculator refuses.
pub fn soundness(
    shape: &crate::Instance,
    params: &BParams,
    fri: &FriParams,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkTerms,
) -> Result<Vec<Report>, Error> {
    let hash_term = hash_term(hash, ext)?;
    validate_instance(shape)?;
    if shape.multi_height() {
        return Err(Error::InvalidShape(
            "prover B commits every matrix at one height".into(),
        ));
    }
    fri::check(fri, shape.log_trace).map_err(|e| Error::InvalidShape(e.to_string()))?;
    let fs = fri_shape(params, fri, shape.log_trace);
    fs.validate(shape.log_trace, ext.field)?;
    let ctx = Ctx::with(
        shape,
        &fs,
        ext,
        shape.n_batched(ext.degree, 0),
        params.batching,
        true,
    );
    Ok(regimes::reports(&ctx, fs.grinding, ext, &hash_term, zk))
}

/// The zero-knowledge terms of a configuration (module documentation).
pub(crate) fn zk_of(instance: &Instance, dims: &Dims, params: &BParams, ext: Extension) -> ZkTerms {
    let log2_leaves = (dims.private_leaves as f64).log2();
    let salt = salt_check(ext.field, params.salt_elems, log2_leaves);
    let t = (dims.log_degree as f64).exp2();
    let lde = (dims.log_lde as f64).exp2();
    // ζ ∈ H′ ∪ K, on the floored log2 |EF| (`Extension::modulus_bits`, as the
    // soundness terms); the LogUp term below is on the exact size.
    let zeta_domain = ext.modulus_bits() as f64 - (t + lde).log2();
    let logup_zero_denominator = instance.logup.map_or(f64::INFINITY, |l| {
        let weight = (l.count_weight as f64).max(l.interactions as f64);
        ext.exact_bits() - instance.log_h as f64 - weight.log2()
    });
    // Within the budget HAK's masking is perfect; the restarts (ζ, a zero
    // fingerprint) cost the abort after MAX_ATTEMPTS rejected attempts.
    let bad = sum_bits(&[zeta_domain, logup_zero_denominator]);
    let (hvzk, abort) = if dims.budget_ok {
        (f64::INFINITY, MAX_ATTEMPTS as f64 * bad)
    } else {
        (0.0, f64::INFINITY)
    };
    let total = sum_bits(&[hvzk, salt.margin_bits, abort, logup_zero_denominator]);
    ZkTerms {
        hvzk,
        salts: salt.margin_bits,
        salt_bits: salt.salt_bits,
        log2_leaves,
        salts_ok: salt.ok,
        alpha_subfield: f64::INFINITY,
        zeta_domain,
        retry_mitigated: true,
        logup_zero_denominator,
        abort,
        budget_ok: dims.budget_ok,
        total,
        passes_128: dims.budget_ok && salt.ok && total >= TARGET_BITS,
        chacha12: BULK_RNG_ASSUMPTION,
        chacha12_keys: 0,
    }
}

/// The zero-knowledge terms of `instance` under `params` and `fri` (spec
/// §12.6; module documentation): `budget_ok` is the prover's leakage
/// budget, `salts_ok` its salt rule.
///
/// # Errors
///
/// As [`Instance::dims`].
pub fn zk_terms(
    instance: &Instance,
    params: &BParams,
    fri: &FriParams,
    ext: Extension,
) -> Result<ZkTerms, Error> {
    zk_terms_for(instance, params, &IoppChoice::Fri(*fri), ext)
}

/// The zero-knowledge terms of `instance` under `params` and the IOPP
/// `iopp` ([`zk_terms`] for any candidate): STIR's `n_D = t_0·k_0` and
/// WHIR's `t_0·2^{k_0}`, and salts over every private leaf, the round trees
/// included.
///
/// # Errors
///
/// As [`Instance::dims_for`].
pub fn zk_terms_for(
    instance: &Instance,
    params: &BParams,
    iopp: &IoppChoice,
    ext: Extension,
) -> Result<ZkTerms, Error> {
    let dims = instance.dims_for(params, iopp, ext)?;
    Ok(zk_of(instance, &dims, params, ext))
}

/// Assesses one configuration of prover B with FRI: a [`Report`] per regime,
/// in [`Regime::ALL`]'s order, each with the zero-knowledge terms.
///
/// # Errors
///
/// As [`Instance::dims`] and [`soundness`].
pub fn assess_fri(
    instance: &Instance,
    params: &BParams,
    fri: &FriParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<Vec<Report>, Error> {
    hash_term(hash, ext)?;
    let dims = instance.dims(params, fri, ext)?;
    let zk = zk_of(instance, &dims, params, ext);
    soundness(&instance.shape(&dims), params, fri, ext, hash, &zk)
}

/// B's zero-knowledge configuration beyond [`BParams`]: the salt length
/// [`tune_fri`] sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ZkShape {
    /// `SALT_ELEMS` (3 on Goldilocks, 5 on KoalaBear).
    pub salt_elems: usize,
}

/// What [`tune_fri`] searches over: A's [`TuneTarget`] (regime, blowup,
/// fold arity, final length, cap, query proof of work, the grinding cap of
/// the other sites) with B's batching and input coset leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BTuneTarget {
    /// The regime and the FRI shape but the queries and the grinding.
    pub base: TuneTarget,
    /// How the constraint combination and the DEEP batch draw their
    /// coefficients.
    pub batching: Batching,
    /// Whether the input trees' leaves are the first fold's cosets.
    pub coset_leaves: bool,
}

/// The outcome of [`tune_fri`].
#[derive(Clone, Debug, PartialEq)]
pub enum BTuned {
    /// The fewest queries, then the least proof of work, composing to 128
    /// bits in the target regime, within the leakage budget and the salt
    /// rule (the prover accepts it); `report` is [`assess_fri`]'s.
    Feasible {
        /// The shared parameters.
        params: BParams,
        /// FRI's.
        fri: FriParams,
        /// Its report in the target regime.
        report: Box<Report>,
    },
    /// No query count and grinding within the cap gives a configuration
    /// that composes to 128 bits with zero knowledge.
    Infeasible {
        /// Why.
        reason: String,
    },
}

/// The fewest queries composing to 128 bits in `target.base.regime`, then
/// the least honest proof-of-work work, as [`crate::tune`] for prover A
/// (each site ground to its minimum at its exact credit, every admissible
/// `m` in proven-JB), with B's shape at the query count found (the chunks
/// and the batch grow with `n_D`), the leakage budget and the salt rule
/// required; confirmed by [`assess_fri`].
///
/// # Errors
///
/// As [`assess_fri`] for the target at one query.
pub fn tune_fri(
    instance: &Instance,
    target: &BTuneTarget,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<BTuned, Error> {
    let t = &target.base;
    let fri = FriParams {
        log_arity: t.log_folding_factor,
        log_final_len: t.log_final_poly_len,
        input_coset_leaves: target.coset_leaves,
    };
    let at = |num_queries: usize, pow: PowSites| BParams {
        log_blowup: t.log_blowup,
        num_queries,
        pow,
        batching: target.batching,
        cap_height: t.cap_height,
        salt_elems: zk.salt_elems,
    };
    let query_only = PowSites {
        query: t.query_pow,
        ..PowSites::default()
    };
    // Validates everything once, before searching.
    assess_fri(instance, &at(1, query_only), &fri, ext, hash)?;
    let hash_term = hash_term(hash, ext)?;
    let infeasible = |reason: String| Ok(BTuned::Infeasible { reason });
    let required = required_algebraic_bits(&hash_term);
    if !required.is_finite() {
        return infeasible(format!(
            "the hash term alone composes below 128 bits ({:.2} bits, {})",
            hash_term.bits, hash_term.binding
        ));
    }
    let cap = t.max_grinding.min(ext.field.max_pow_bits());
    // The terms without grinding at `q` queries, and the shape there.
    let raw = |q: usize| -> Result<(Ctx, Dims), Error> {
        let params = at(q, PowSites::default());
        let dims = instance.dims(&params, &fri, ext)?;
        let shape = instance.shape(&dims);
        let fs = fri_shape(&params, &fri, dims.log_degree);
        let ctx = Ctx::with(&shape, &fs, ext, dims.n_batched, target.batching, true);
        Ok((ctx, dims))
    };
    let (raw1, _) = raw(1)?;
    let rounds = fold_schedule(instance.log_degree(), fri.log_arity, fri.log_final_len).len();
    let candidates: Vec<Option<usize>> = match t.regime {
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
        let queries = match regimes::tune_at(&raw1, t, m, cap, required) {
            Ok((queries, _)) => queries,
            Err(reason) => {
                last_reason = reason;
                continue;
            }
        };
        let (raw_q, dims) = raw(queries)?;
        if !dims.budget_ok {
            last_reason = format!(
                "the leakage budget: {queries} queries open n_D = {} input points, masks of \
                 2·(k + n_D) = {} coefficients exceed |H| = {}",
                dims.revealed,
                dims.trace_mask,
                1usize << instance.log_h
            );
            continue;
        }
        if !dims.salts_ok {
            last_reason = format!(
                "the salt rule: {} salt elements for {} leaves",
                zk.salt_elems, dims.private_leaves
            );
            continue;
        }
        match regimes::tune_at(&raw_q, t, m, cap, required) {
            Ok((q, grinding)) => {
                debug_assert_eq!(q, queries, "the query term does not depend on the shape");
                let work = grinding.work(rounds, instance.logup.is_some());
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
    let Some((queries, _, g)) = best else {
        return infeasible(last_reason);
    };
    let params = at(
        queries,
        PowSites {
            lookup: g.lookup,
            ood: g.ood,
            batch: g.batch,
            commit: g.commit_per_round,
            query: g.query,
        },
    );
    let report = assess_fri(instance, &params, &fri, ext, hash)?
        .into_iter()
        .find(|r| r.regime == t.regime)
        .expect("a report per regime");
    if !report.passes_128 || !report.zk.passes_128 {
        return infeasible(format!(
            "the tuned configuration does not confirm: {:.4} composed bits ({}), zero \
             knowledge {:.2} bits",
            report.composed_bits, report.binding_term, report.zk.total
        ));
    }
    Ok(BTuned::Feasible {
        params,
        fri,
        report: Box::new(report),
    })
}
