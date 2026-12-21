//! The three soundness regimes ([`assess`]) and the parameter search
//! ([`tune`]).
//!
//! Each regime's algebraic level is the minimum over labelled terms, every
//! term `−log2 ε_r + credit(g_r)` with the grinding `g_r` sited immediately
//! before its challenge (grinding on one site does not help another) and
//! credited exactly ([`crate::pow::credit_bits`]). The
//! reported level composes it with the hash term additively
//! ([`crate::composition`]). The term formulas are `p3-security`'s at the
//! pinned revision unless stated; the fold and query phases are kept as two
//! terms (their minimum is Plonky3's low-degree-test term) so that each
//! carries its own site.
//!
//! - **Proven-UDR**: list size 1; batch `(N − 1)·n/|F|`; fold
//!   `(a − 1)(n + 1)/|F|`; query `((1 + ρ⁺)/2)^q`.
//! - **Proven-JB** at multiplicity `m`: list size `L = (m + ½)/√ρ` on ALI and
//!   LogUp, `L²` on DEEP (2024/1553 Thm 2); query `((1 + 1/2m)·√ρ)^q`. The batch and fold terms follow the
//!   field's [`JbBound`]:
//!   - [`JbBound::Bciks20Curves`] (Goldilocks), with
//!     `BC = (m + ½)^7·n²/(3ρ^{3/2})` (BCIKS20 Thm 5.1, as 2024/1553 Thm 2's
//!     `ε₃`): batch `(N − 1)·BC/|F|`; fold
//!     `((a − 1)·BC + a(2m + 1)(n + 1)/√ρ)/|F|`, the sum of 2020/654
//!     Thm 8.3;
//!   - [`JbBound::Dkt26CurveExtension`] (KoalaBear), `p3-security`'s: batch
//!     `(N − 1)·8n(m + ½)³/(3ρ⁻)/|F|`; fold the larger of `(a − 1)` times
//!     that count and 2020/654 Lemma 8.2's `a(2m + 1)(n + 1)/(√ρ·|F|)`, not
//!     their sum. DKT26 proves full agreement sets: outside the exceptional
//!     challenges the folded word agrees exactly where all its parts agree,
//!     which gives the weighted agreement Lemma 8.2 pays for, so the curve
//!     count alone bounds the round (`p3-security`'s `fri.rs`). Summing
//!     costs at most 0.01 bit on the published rows.
//!
//!   The report takes the `m ∈ [3, LDR_M_CAP]` of the best algebraic level,
//!   as Plonky3's `proven_security_report` does. On KoalaBear it also gives
//!   the BCIKS20 level at its own best `m` ([`Report::bciks20_bits`]).
//! - **Conjectured** (random words): list size 1; batch and fold at the
//!   unique-decoding counts; query `ρ + ρ·log2(e/ρ)/log2|F|` per query.
//!
//! The LogUp term counts `N_I = (I − I₀)·h + I₀` denominators: the `I₀`
//! row-0 tuples have the same denominator on every row and count once, and
//! the sum ranges over the `h` rows before the ZK doubling; `p3-security`'s `fingerprint_error` takes them as
//! its per-proof interactions.
//!
//! The fold term loses `log2(a/(a − 1))` when the FRI inputs have several
//! heights (Plonky3's FRI bounds assume one committed height); the batch
//! STARK commits every matrix of one
//! instance at one height, so the circuits pay nothing, and so does prover B,
//! which commits every matrix on one LDE coset.
//!
//! **Batching** (the mode changes the batch and combination terms by
//! `log2(N − 1)` and `log2 C` bits, which depend on the instance). The
//! constraint combination and the
//! opening batch draw their coefficients per [`Batching`]:
//! - [`Batching::Powers`] (prover A, and prover B's `batching = 0`): the
//!   powers of one challenge. The `C` constraints combine as a polynomial of
//!   degree `C − 1` in it: ALI charges `C·L/|F|` (`p3-security`'s
//!   `composition_error`). The `N` batched words form a curve of degree
//!   `N − 1`: the batch term charges `(N − 1)` times the regime's count
//!   (BCIKS20, ePrint 2020/654, correlated agreement for curves, Thm 5.1
//!   in the Johnson regime; DKT26 for KoalaBear's proven-JB).
//! - [`Batching::Independent`] (prover B's `batching = 1`): one independent
//!   challenge per term. ALI is one uniform linear form of the constraint
//!   values, nonzero on a non-satisfying list element: `L/|F|`. The batch is
//!   a uniform point of the affine space `u_0 + span(u_1, …, u_N)`: BCIKS20's
//!   correlated agreement over affine spaces (ePrint 2020/654, Thm 1.6,
//!   proved in §6.3 from Lemma 6.3 and Thm 1.4) holds at Thm 1.2's `ε`,
//!   `n/|F|` below the unique-decoding radius and eq. (1.2) up to `1 − √ρ`,
//!   whatever the dimension (Thm 1.5, for curves, pays `l·ε`): one count, as
//!   a line. The credit applies in unique decoding, the conjectured regime
//!   and proven-JB on BCIKS20's bound (Goldilocks, and the BCIKS20 level
//!   reported next to a KoalaBear figure). On DKT26's bound (KoalaBear's
//!   proven-JB) it does not: DKT26 counts lines and curves only, so both
//!   terms are charged as the powers' (`Ctx::charged`).

use p3_security::air::composition_error;
use p3_security::assumption::SecurityAssumption;
use p3_security::deep::deep_ali_error;
use p3_security::fri::{
    FriRegime, commit_phase_error_ldr_m, commit_phase_error_udr, conjectured_commit_phase_error,
    conjectured_error, query_phase_error,
};
use p3_security::logup::LOGUP_LABEL;
use p3_security::logup::{LogUpAir, fingerprint_error};
use p3_security::proximity::{
    LDR_M_CAP, alpha_ldr_m, alpha_udr, compute_upper_m, gamma_ldr_m, list_size_ldr_m,
};
use p3_security::report::{
    ALI_LABEL, BATCH_LABEL, COLLISION_LABEL, DEEP_LABEL, LDT_COMMIT_LABEL, LDT_QUERY_LABEL,
};
use p3_security::shape::{InstanceShape, StarkAirParams};
use pq_prover_b::Batching;

use crate::composition::{self, composed_bits, required_algebraic_bits};
use crate::hash::{HashConfig, HashTerm};
use crate::pow::credit_bits;
use crate::zk::{self, ZkShape, ZkTerms};
use crate::{
    BaseField, Error, Extension, FriShape, Grinding, Instance, JbBound, Regime, TARGET_BITS,
    bciks20, quantum,
};

/// Label of the proven-JB regime's only term when no multiplicity `m` is
/// admissible for the instance.
pub const NO_ADMISSIBLE_M_LABEL: &str = "no-admissible-m";

/// One labelled term of a regime.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Term {
    /// `p3-security`'s label (`air-composition`, `deep-ali`,
    /// `batch-combination`, `ldt-commit-phase`, `ldt-query-phase`,
    /// `logup-fingerprint`, `commitment-collision`).
    pub label: &'static str,
    /// `−log2 ε + credit(g)`, the grinding included at its exact credit.
    pub bits: f64,
    /// The grinding bits credited in `bits`.
    pub grinding: usize,
    /// The IOPP round the term belongs to (STIR's per-round terms,
    /// [`crate::prover_b_stir`]); `None` for the STARK-level terms and for
    /// prover A's and FRI's.
    pub round: Option<usize>,
}

/// The assessment of one configuration in one regime.
#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    /// The regime.
    pub regime: Regime,
    /// The regime's label on this field ([`Regime::label_for`]).
    pub label: &'static str,
    /// The reported level: [`Self::algebraic_bits`] composed with the hash
    /// term ([`composition::composed_bits`]), capped at the permutations'
    /// design level.
    pub composed_bits: f64,
    /// The minimum over the algebraic terms (every term but the hash term).
    pub algebraic_bits: f64,
    /// The label of the binding term: `commitment-collision` when the hash
    /// term sets the composed level (its share of the bound is at least the
    /// algebraic one, or the design cap binds), the smallest algebraic term
    /// otherwise.
    pub binding_term: &'static str,
    /// Every algebraic term, then the hash term (`commitment-collision`, at
    /// [`HashTerm::bits`], for reference: it composes, it is not a minimum).
    pub terms: Vec<Term>,
    /// The Johnson multiplicity `m` the report is evaluated at (proven-JB
    /// only).
    pub m: Option<usize>,
    /// The proximity bound of the batch and fold terms (proven-JB only).
    pub jb_bound: Option<JbBound>,
    /// The composed level under the BCIKS20 Johnson curve bound, at its own
    /// best `m`, next to a [`JbBound::Dkt26CurveExtension`] figure
    /// (proven-JB on KoalaBear only).
    pub bciks20_bits: Option<f64>,
    /// STIR's multiplicities `m_1, …, m_M` of rounds `1, …, M` in proven-JB
    /// ([`crate::prover_b_stir`]), WHIR's `m_1, …, m_{M−1}`
    /// ([`crate::prover_b_whir`]); empty otherwise (prover A, FRI).
    pub round_m: Vec<usize>,
    /// WHIR's proven-JB level with BCHKS25 (ePrint 2025/2055, Thm 4.6;
    /// preprint, proof sketched) in place of BCGM26 for WHIR's folds, at the
    /// same multiplicities ([`crate::prover_b_whir`]); `None` otherwise.
    pub bchks25_bits: Option<f64>,
    /// The grinding bits per site of the configuration.
    pub per_site: Grinding,
    /// The quantum estimate ([`quantum::QUANTUM_LABEL`]); reported, not
    /// binding.
    pub quantum_bits: f64,
    /// The zero-knowledge terms (the same in every regime).
    pub zk: ZkTerms,
    /// `composed_bits ≥ 128`, never rounded.
    pub passes_128: bool,
}

/// What a report is evaluated at, beyond its terms.
pub(crate) struct Evaluation {
    pub(crate) regime: Regime,
    pub(crate) field: BaseField,
    pub(crate) m: Option<usize>,
    pub(crate) bciks20_bits: Option<f64>,
    /// STIR's or WHIR's round multiplicities (proven-JB); empty for A and
    /// FRI.
    pub(crate) round_m: Vec<usize>,
    /// WHIR's BCHKS25 level (proven-JB); `None` otherwise.
    pub(crate) bchks25_bits: Option<f64>,
}

impl Report {
    pub(crate) fn new(
        at: Evaluation,
        terms: Vec<Term>,
        per_site: Grinding,
        hash: &HashTerm,
        zk: &ZkTerms,
    ) -> Self {
        let mut terms = terms;
        let quantum_bits = quantum::quantum_bits(terms.iter().map(|t| t.bits), hash);
        let smallest = terms
            .iter()
            .copied()
            .reduce(|a, b| if b.bits < a.bits { b } else { a })
            .expect("at least one algebraic term");
        let algebraic_bits = smallest.bits;
        let composed = composed_bits(algebraic_bits, hash);
        terms.push(Term {
            label: COLLISION_LABEL,
            bits: hash.bits,
            grinding: 0,
            round: None,
        });
        Self {
            regime: at.regime,
            label: at.regime.label_for(at.field),
            composed_bits: composed,
            algebraic_bits,
            binding_term: if composition::hash_binds(algebraic_bits, hash) {
                COLLISION_LABEL
            } else {
                smallest.label
            },
            terms,
            m: at.m,
            jb_bound: (at.regime == Regime::ProvenJb).then(|| JbBound::for_field(at.field)),
            bciks20_bits: at.bciks20_bits,
            round_m: at.round_m,
            bchks25_bits: at.bchks25_bits,
            per_site,
            quantum_bits,
            zk: zk.clone(),
            passes_128: composed >= TARGET_BITS,
        }
    }
}

/// One instance and FRI shape in `p3-security`'s types, with the batching
/// of the constraint combination and the opening batch.
#[derive(Clone)]
pub(crate) struct Ctx {
    air: StarkAirParams,
    shape: InstanceShape,
    fri: FriRegime,
    grinding: Grinding,
    field: BaseField,
    logup: Option<LogUpAir>,
    /// The LogUp domain: the `h` rows before the ZK doubling.
    logup_shape: InstanceShape,
    /// The multi-height penalty on the fold term, in bits.
    height_penalty: f64,
    /// How the constraint combination and the opening batch draw their
    /// coefficients.
    batching: Batching,
}

impl Ctx {
    /// Prover A's: the powers of one challenge, the opening batch of the
    /// hiding PCS, the multi-height penalty when the instance has several heights.
    fn new(instance: &Instance, fri: &FriShape, ext: Extension, zk: &ZkShape) -> Self {
        Self::with(
            instance,
            fri,
            ext,
            instance.n_batched(ext.degree, zk.num_random_codewords),
            Batching::Powers,
            !instance.multi_height(),
        )
    }

    /// `instance` under `fri` and `ext` with `n_batched` words in the
    /// opening batch, `batching` and, unless `single_height`, the
    /// multi-height penalty.
    pub(crate) fn with(
        instance: &Instance,
        fri: &FriShape,
        ext: Extension,
        n_batched: usize,
        batching: Batching,
        single_height: bool,
    ) -> Self {
        let height_penalty = if single_height {
            0.0
        } else {
            let a = (fri.log_folding_factor as f64).exp2();
            (a / (a - 1.0)).log2()
        };
        let shape = InstanceShape {
            log_trace_length: instance.log_trace,
            modulus_bits: ext.modulus_bits(),
            // Unused by the terms below: the hash term is our own.
            collision_resistance: 0,
            num_batched_functions: n_batched,
        };
        Self {
            air: StarkAirParams {
                num_constraints: instance.n_constraints,
                max_constraint_degree: instance.degree,
                num_quotient_chunks: instance.quotient_chunks,
                max_combo: instance.opening_points,
            },
            shape,
            fri: FriRegime {
                log_blowup: fri.log_blowup,
                num_queries: fri.num_queries,
                log_final_poly_len: fri.log_final_poly_len,
                max_log_arity: fri.log_folding_factor,
                commit_pow_bits: fri.grinding.commit_per_round,
                query_pow_bits: fri.grinding.query,
            },
            grinding: fri.grinding,
            field: ext.field,
            logup: instance.lookups.map(|l| LogUpAir {
                num_interactions: l.interactions.saturating_sub(l.row0_interactions),
                num_interactions_per_proof: l.row0_interactions,
                max_message_width: l.max_message_width,
            }),
            logup_shape: InstanceShape {
                log_trace_length: instance.log_rows(),
                ..shape
            },
            height_penalty,
            batching,
        }
    }

    /// The admissible Johnson multiplicities, as Plonky3's `ldr_candidates`.
    pub(crate) fn jb_candidates(&self) -> core::ops::RangeInclusive<usize> {
        let upper = compute_upper_m(1usize << self.shape.log_trace_length, self.air.max_combo)
            .min(LDR_M_CAP);
        3..=upper
    }

    /// Whether the low-degree test's precondition fails (Plonky3's
    /// `proven_error_udr` / `proven_error_ldr_m` then give 0 bits).
    fn ldt_degenerate(&self, agreement: f64) -> bool {
        let lt = self.shape.log_trace_length;
        if self.fri.log_blowup == 0 || lt == 0 || self.shape.modulus_bits == 0 {
            return true;
        }
        let lde = ((lt + self.fri.log_blowup) as f64).exp2();
        let k = (lt as f64).exp2();
        k + self.air.max_combo as f64 >= agreement * lde
    }

    /// The exact credit of `g` grinding bits.
    pub(crate) fn credit(&self, g: usize) -> f64 {
        credit_bits(self.field, g)
    }

    /// A `p3-security` term that already adds `g` bits: the exact credit
    /// instead (0 when the term was clamped at 0 before or after `g`).
    fn ground(&self, bits_with_g: f64, g: usize) -> f64 {
        (bits_with_g - g as f64 + self.credit(g)).max(0.0)
    }

    /// The constraints ALI charges and the words the batch term charges
    /// (`p3-security`'s helpers count `n − 1` curve degrees) at the
    /// Johnson multiplicity `jb` (proven-JB only) on `bound`: `C` and `N`
    /// with the powers; with independent challenges one linear form and one
    /// line, `(1, 2)`, except on DKT26's bound in proven-JB, which counts
    /// lines and curves only (module documentation, *Batching*).
    fn charged(&self, jb: Option<usize>, bound: JbBound) -> (usize, usize) {
        let all = (self.air.num_constraints, self.shape.num_batched_functions);
        match (self.batching, jb, bound) {
            (Batching::Powers, _, _)
            | (Batching::Independent, Some(_), JbBound::Dkt26CurveExtension) => all,
            (Batching::Independent, _, _) => (1, all.1.min(2)),
        }
    }

    /// The multiplicity `m` of `regime`'s terms: `Some` in proven-JB only.
    ///
    /// # Panics
    ///
    /// In proven-JB without a multiplicity.
    fn jb(regime: Regime, m: Option<usize>) -> Option<usize> {
        match (regime, m) {
            (Regime::ProvenJb, Some(m)) => Some(m),
            (Regime::ProvenJb, None) => panic!("proven-JB terms at a multiplicity"),
            _ => None,
        }
    }

    /// The STARK-level terms of `regime` (at multiplicity `m` and on `bound`
    /// for proven-JB), whatever the IOPP: the constraint combination (ALI),
    /// DEEP, the opening batch (when it has two words or more) and LogUp (when
    /// the instance has a bus), in this order.
    pub(crate) fn stark_terms(
        &self,
        regime: Regime,
        m: Option<usize>,
        bound: JbBound,
    ) -> Vec<Term> {
        let g = self.grinding;
        let lt = self.shape.log_trace_length;
        let lb = self.fri.log_blowup;
        let bits = self.shape.modulus_bits;
        let jb = Self::jb(regime, m);
        let list = jb.map_or(1.0, |m| list_size_ldr_m(lb, m));
        let (combined, n) = self.charged(jb, bound);
        let mut terms = vec![
            Term {
                label: ALI_LABEL,
                bits: composition_error(combined, list, bits).bits(),
                grinding: 0,
                round: None,
            },
            Term {
                label: DEEP_LABEL,
                bits: deep_ali_error(&self.air, &self.shape, list * list).bits()
                    + self.credit(g.ood),
                grinding: g.ood,
                round: None,
            },
        ];
        if n >= 2 {
            let batch = match (jb, bound) {
                (Some(m), JbBound::Bciks20Curves) => {
                    bits as f64 - ((n - 1) as f64).log2() - bciks20::count_log2(lt, lb, m)
                }
                (Some(m), JbBound::Dkt26CurveExtension) => {
                    SecurityAssumption::prox_gaps_error_jb_at_m(lt, lb, bits, n, m)
                }
                (None, _) => SecurityAssumption::UniqueDecoding.prox_gaps_error(lt, lb, bits, n),
            };
            terms.push(Term {
                label: BATCH_LABEL,
                bits: batch.max(0.0) + self.credit(g.batch),
                grinding: g.batch,
                round: None,
            });
        }
        if let Some(logup) = &self.logup {
            let fingerprint = fingerprint_error(logup, &self.logup_shape).bits() - list.log2();
            terms.push(Term {
                label: LOGUP_LABEL,
                bits: fingerprint.max(0.0) + self.credit(g.lookup),
                grinding: g.lookup,
                round: None,
            });
        }
        terms
    }

    /// The round terms of `regime` with FRI (at multiplicity `m` and on
    /// `bound` for proven-JB): [`Self::stark_terms`] with FRI's fold and
    /// query terms before LogUp's.
    pub(crate) fn terms(&self, regime: Regime, m: Option<usize>, bound: JbBound) -> Vec<Term> {
        let g = self.grinding;
        let lt = self.shape.log_trace_length;
        let lb = self.fri.log_blowup;
        let jb = Self::jb(regime, m);
        let mut terms = self.stark_terms(regime, m, bound);
        let logup = self.logup.as_ref().and_then(|_| terms.pop());
        let (commit, query) = match (regime, jb) {
            (Regime::Conjectured, _) => (
                conjectured_commit_phase_error(&self.fri, &self.shape)
                    .map(|b| self.ground(b.bits(), g.commit_per_round)),
                self.ground(conjectured_error(&self.fri, &self.shape).bits(), g.query),
            ),
            (_, None) => {
                let alpha = alpha_udr(lt, lb, self.air.max_combo);
                if self.ldt_degenerate(alpha) {
                    (Some(0.0), 0.0)
                } else {
                    (
                        commit_phase_error_udr(&self.fri, &self.shape)
                            .map(|b| self.ground(b.bits(), g.commit_per_round)),
                        self.query_bits(alpha),
                    )
                }
            }
            (_, Some(m)) => {
                let alpha = alpha_ldr_m(lb, m);
                let gamma = gamma_ldr_m(lb, m);
                if alpha >= 1.0 || gamma <= 0.0 || self.ldt_degenerate(1.0 - gamma) {
                    (Some(0.0), 0.0)
                } else {
                    let commit = match bound {
                        JbBound::Dkt26CurveExtension => {
                            commit_phase_error_ldr_m(&self.fri, &self.shape, m)
                                .map(|b| self.ground(b.bits(), g.commit_per_round))
                        }
                        JbBound::Bciks20Curves => self.bciks20_fold(m),
                    };
                    (commit, self.query_bits(alpha))
                }
            }
        };
        if let Some(commit) = commit {
            terms.push(Term {
                label: LDT_COMMIT_LABEL,
                bits: (commit - self.height_penalty).max(0.0),
                grinding: g.commit_per_round,
                round: None,
            });
        }
        terms.push(Term {
            label: LDT_QUERY_LABEL,
            bits: query,
            grinding: g.query,
            round: None,
        });
        terms.extend(logup);
        terms
    }

    /// The query term at agreement `alpha`, its grinding at the exact credit.
    fn query_bits(&self, alpha: f64) -> f64 {
        let g = self.grinding.query;
        self.ground(query_phase_error(alpha, self.fri.num_queries, g).bits(), g)
    }

    /// One fold round under the BCIKS20 Johnson curve bound (module
    /// documentation), its grinding at the exact credit; nothing without a
    /// fold.
    fn bciks20_fold(&self, m: usize) -> Option<f64> {
        bciks20::fold_bits(
            self.shape.modulus_bits,
            self.shape.log_trace_length,
            self.fri.log_blowup,
            self.fri.max_log_arity,
            m,
        )
        .map(|bits| bits + self.credit(self.grinding.commit_per_round))
    }

    /// The best proven-JB terms on `bound` over the admissible `m` (the
    /// largest `m` among equals), if any `m` is admissible.
    pub(crate) fn best_jb(&self, bound: JbBound) -> Option<(usize, Vec<Term>)> {
        self.jb_candidates()
            .map(|m| (m, self.terms(Regime::ProvenJb, Some(m), bound)))
            .reduce(|a, b| {
                if min_bits(&b.1) >= min_bits(&a.1) {
                    b
                } else {
                    a
                }
            })
    }

    /// The BCIKS20 composed level next to a KoalaBear proven-JB figure, at
    /// its own best `m` (`None` on Goldilocks, where it is the figure).
    pub(crate) fn bciks20_bits(&self, hash: &HashTerm) -> Option<f64> {
        match JbBound::for_field(self.field) {
            JbBound::Bciks20Curves => None,
            JbBound::Dkt26CurveExtension => Some(
                self.best_jb(JbBound::Bciks20Curves)
                    .map_or(0.0, |(_, t)| composed_bits(min_bits(&t), hash)),
            ),
        }
    }
}

impl Ctx {
    /// The grinding per site the terms credit.
    pub(crate) fn grinding(&self) -> Grinding {
        self.grinding
    }

    /// The agreement `1 − δ_0` of one query to the IOPP's input codeword in
    /// `regime` (at multiplicity `m` in proven-JB), FRI's: `(1 + ρ⁺)/2`
    /// (UDR), `(1 + 1/2m)·√ρ` (proven-JB), the random-words `ρ + η`
    /// (conjectured, `η = ρ·log2(e/ρ)/log2|F|`, DG25, ePrint 2025/2010,
    /// §1.5); `None` where FRI's terms are 0 (the low-degree test's
    /// precondition fails).
    pub(crate) fn input_alpha(&self, regime: Regime, m: Option<usize>) -> Option<f64> {
        let lt = self.shape.log_trace_length;
        let lb = self.fri.log_blowup;
        let alpha = match (regime, Self::jb(regime, m)) {
            (Regime::Conjectured, _) => {
                if lb == 0 || self.shape.modulus_bits == 0 {
                    return None;
                }
                random_words_alpha(lb, self.shape.modulus_bits)
            }
            (_, None) => {
                let alpha = alpha_udr(lt, lb, self.air.max_combo);
                if self.ldt_degenerate(alpha) {
                    return None;
                }
                alpha
            }
            (_, Some(m)) => {
                let alpha = alpha_ldr_m(lb, m);
                let gamma = gamma_ldr_m(lb, m);
                if alpha >= 1.0 || gamma <= 0.0 || self.ldt_degenerate(1.0 - gamma) {
                    return None;
                }
                alpha
            }
        };
        (alpha < 1.0).then_some(alpha)
    }

    /// The least grinding of the STARK-level sites (`ood`, `batch`,
    /// `lookup`) reaching `required` algebraic bits in `regime`, read from
    /// this context's terms without grinding, each at most `cap`; the
    /// constraint combination, which has no site, must reach it alone.
    ///
    /// # Errors
    ///
    /// Why no grinding within `cap` reaches `required`.
    pub(crate) fn stark_grinding(
        &self,
        regime: Regime,
        m: Option<usize>,
        bound: JbBound,
        cap: usize,
        required: f64,
    ) -> Result<Grinding, String> {
        let mut grinding = Grinding::NONE;
        for t in self.stark_terms(regime, m, bound) {
            match t.label {
                ALI_LABEL if t.bits < required => {
                    return Err(format!(
                        "the constraint combination has {:.2} bits and no grinding site, below the \
                         composed target ({required:.2} algebraic bits)",
                        t.bits
                    ));
                }
                DEEP_LABEL => {
                    grinding.ood = grinding_need(self.field, t.bits, required, cap, t.label)?
                }
                BATCH_LABEL => {
                    grinding.batch = grinding_need(self.field, t.bits, required, cap, t.label)?;
                }
                LOGUP_LABEL => {
                    grinding.lookup = grinding_need(self.field, t.bits, required, cap, t.label)?;
                }
                _ => {}
            }
        }
        Ok(grinding)
    }
}

/// The random-words agreement of one query to a code of rate
/// `2^{−log_inv_rate}` over a field of `modulus_bits` bits, `ρ + η` with
/// `η = ρ·log2(e/ρ)/log2|F|` (DG25, ePrint 2025/2010, §1.5), as `p3-security`'s
/// `conjectured_error` charges each query.
pub(crate) fn random_words_alpha(log_inv_rate: usize, modulus_bits: usize) -> f64 {
    random_words_alpha_at(log_inv_rate as f64, modulus_bits)
}

/// [`random_words_alpha`] at a real rate `ρ = 2^{−log_inv_rate}`, which
/// prover C's stages have (their row length is no power of two).
pub(crate) fn random_words_alpha_at(log_inv_rate: f64, modulus_bits: usize) -> f64 {
    let rho = (-log_inv_rate).exp2();
    let eta = (core::f64::consts::LOG2_E + log_inv_rate) * rho / modulus_bits as f64;
    rho + eta
}

/// `log2` of one degree of a curve's exceptional count in `regime` for the
/// Reed–Solomon code of degree `2^log_degree` on `n = 2^{log_degree +
/// log_blowup}` points (rate `ρ = 2^{−log_blowup}`): an `ℓ`-term
/// combination of such words costs `(ℓ − 1)` counts over `|F|`.
///
/// - Proven-UDR and conjectured: `n` (BCIKS20, ePrint 2020/654, unique
///   decoding; the conjectured regime keeps the unique-decoding counts).
/// - Proven-JB at multiplicity `m`, on [`JbBound::Bciks20Curves`]:
///   `(m + ½)^7·n²/(3ρ^{3/2})` (2020/654 Thm 5.1); on
///   [`JbBound::Dkt26CurveExtension`]: DKT26's `8n(m + ½)³/(3ρ⁻)`, as
///   `p3-security`'s `prox_gaps_error_jb_at_m` charges it (`+∞` where it
///   admits no `m`, so the term fails closed).
///
/// # Panics
///
/// In proven-JB without a multiplicity.
pub fn proximity_count_log2(
    regime: Regime,
    bound: JbBound,
    log_degree: usize,
    log_blowup: usize,
    m: Option<usize>,
) -> f64 {
    match (Ctx::jb(regime, m), bound) {
        (None, _) => (log_degree + log_blowup) as f64,
        (Some(m), JbBound::Bciks20Curves) => bciks20::count_log2(log_degree, log_blowup, m),
        (Some(m), JbBound::Dkt26CurveExtension) => {
            -SecurityAssumption::prox_gaps_error_jb_at_m(log_degree, log_blowup, 0, 2, m)
        }
    }
}

/// The least grinding `g ≤ cap` whose exact credit lifts a term of `bits`
/// to `required`.
///
/// # Errors
///
/// When it needs more than `cap` bits.
pub(crate) fn grinding_need(
    field: BaseField,
    bits: f64,
    required: f64,
    cap: usize,
    label: &str,
) -> Result<usize, String> {
    let short = required - bits;
    if short <= 0.0 {
        return Ok(0);
    }
    let mut g = short.ceil() as usize;
    while g <= cap && credit_bits(field, g) < short {
        g += 1;
    }
    if g > cap {
        Err(format!(
            "{label} needs {g} bits of grinding, above {cap}, for the composed target \
             ({required:.2} algebraic bits)"
        ))
    } else {
        Ok(g)
    }
}

fn min_bits(terms: &[Term]) -> f64 {
    terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min)
}

/// Assesses one configuration: a [`Report`] per regime, in
/// [`Regime::ALL`]'s order.
///
/// `instance` is the ZK-randomized shape, `fri` the FRI shape and every
/// grinding site, `ext` the challenge field, `hash` the proof-hash
/// configuration (the hash term is derived from it), `zk` the salts, random
/// codewords and whether the prover rejects the bad `α`, `ζ`.
///
/// # Errors
///
/// [`Error::NoHashTerm`] when the hash configuration has none (or is over
/// another field than `ext`), [`Error::InvalidShape`] for a FRI shape Plonky3
/// refuses or grinding above the field's proof-of-work cap.
pub fn assess(
    instance: &Instance,
    fri: &FriShape,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<Vec<Report>, Error> {
    let (hash_term, zk_terms) = validate(instance, fri, ext, hash, zk)?;
    let ctx = Ctx::new(instance, fri, ext, zk);
    Ok(reports(&ctx, fri.grinding, ext, &hash_term, &zk_terms))
}

/// A [`Report`] per regime of `ctx` (in [`Regime::ALL`]'s order), proven-JB
/// at its best multiplicity.
pub(crate) fn reports(
    ctx: &Ctx,
    grinding: Grinding,
    ext: Extension,
    hash_term: &HashTerm,
    zk_terms: &ZkTerms,
) -> Vec<Report> {
    let at = |regime, m, bciks20_bits| Evaluation {
        regime,
        field: ext.field,
        m,
        bciks20_bits,
        round_m: Vec::new(),
        bchks25_bits: None,
    };
    let bound = JbBound::for_field(ext.field);
    Regime::ALL
        .into_iter()
        .map(|regime| match regime {
            Regime::ProvenJb => {
                let bciks20 = ctx.bciks20_bits(hash_term);
                match ctx.best_jb(bound) {
                    Some((m, terms)) => Report::new(
                        at(regime, Some(m), bciks20),
                        terms,
                        grinding,
                        hash_term,
                        zk_terms,
                    ),
                    None => Report::new(
                        at(regime, None, bciks20),
                        vec![Term {
                            label: NO_ADMISSIBLE_M_LABEL,
                            bits: 0.0,
                            grinding: 0,
                            round: None,
                        }],
                        grinding,
                        hash_term,
                        zk_terms,
                    ),
                }
            }
            _ => Report::new(
                at(regime, None, None),
                ctx.terms(regime, None, bound),
                grinding,
                hash_term,
                zk_terms,
            ),
        })
        .collect()
}

/// The proven-JB report of one configuration at the multiplicity `m` rather
/// than at the best one (to reproduce a figure quoted at a given `m`).
///
/// # Errors
///
/// As [`assess`], and [`Error::InvalidShape`] for an `m` outside the
/// admissible range.
pub fn assess_jb_at_m(
    instance: &Instance,
    fri: &FriShape,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
    m: usize,
) -> Result<Report, Error> {
    let (hash_term, zk_terms) = validate(instance, fri, ext, hash, zk)?;
    let ctx = Ctx::new(instance, fri, ext, zk);
    if !ctx.jb_candidates().contains(&m) {
        return Err(Error::InvalidShape(format!(
            "multiplicity {m} outside the admissible {:?}",
            ctx.jb_candidates()
        )));
    }
    Ok(Report::new(
        Evaluation {
            regime: Regime::ProvenJb,
            field: ext.field,
            m: Some(m),
            bciks20_bits: ctx.bciks20_bits(&hash_term),
            round_m: Vec::new(),
            bchks25_bits: None,
        },
        ctx.terms(Regime::ProvenJb, Some(m), JbBound::for_field(ext.field)),
        fri.grinding,
        &hash_term,
        &zk_terms,
    ))
}

/// The checks every figure of `pq-security` runs first ([`assess`] and
/// [`crate::size`] alike): the hash term, the hash over the extension's
/// field, the instance, the FRI shape, the ZK shape (salts, random
/// codewords). Returns the hash and ZK terms.
pub(crate) fn validate(
    instance: &Instance,
    fri: &FriShape,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<(HashTerm, ZkTerms), Error> {
    let hash_term = hash.hash_term()?;
    if hash.field != ext.field {
        return Err(Error::NoHashTerm(
            "the hash configuration is over another field",
        ));
    }
    validate_instance(instance)?;
    fri.validate(instance.log_trace, ext.field)?;
    let zk_terms = zk::terms(instance, fri, ext, zk)?;
    Ok((hash_term, zk_terms))
}

pub(crate) fn validate_instance(instance: &Instance) -> Result<(), Error> {
    let fail = |why: &str| Err(Error::InvalidShape(why.into()));
    if instance.n_constraints == 0 || instance.degree == 0 {
        return fail("an instance without constraints");
    }
    if !instance.quotient_chunks.is_power_of_two() {
        return fail("the quotient chunk count must be a power of two");
    }
    if instance.opening_points == 0 || instance.heights.is_empty() {
        return fail("an instance without opening points or heights");
    }
    if instance.log_trace >= 48 {
        return fail("trace height beyond the calculator's range");
    }
    Ok(())
}

/// What [`tune`] searches over: the regime and the FRI shape but the queries
/// and the grinding, the query proof of work (an axis: each site is ground
/// separately)
/// and the largest grinding any other site may take.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TuneTarget {
    /// The regime that must reach 128 bits.
    pub regime: Regime,
    /// `log2` of the blowup.
    pub log_blowup: usize,
    /// `log2` of the folding arity.
    pub log_folding_factor: usize,
    /// `log2` of the final polynomial's length.
    pub log_final_poly_len: usize,
    /// Merkle cap height.
    pub cap_height: usize,
    /// Query proof-of-work bits.
    pub query_pow: usize,
    /// The most grinding bits any other site may take (also capped by the
    /// field's proof-of-work limit).
    pub max_grinding: usize,
}

/// The outcome of [`tune`].
#[derive(Clone, Debug, PartialEq)]
pub enum Tuned {
    /// The fewest queries, then the least proof-of-work, composing to 128
    /// bits in the target regime; `report` is [`assess`]'s for it.
    Feasible {
        /// The configuration.
        fri: FriShape,
        /// Its report in the target regime.
        report: Box<Report>,
    },
    /// No query count and grinding within the cap composes to 128 bits.
    Infeasible {
        /// Why.
        reason: String,
    },
}

/// The fewest queries composing to 128 bits in `target.regime`, then the
/// least honest proof-of-work work ([`Grinding::work`]), with every site
/// other than the queries ground to its minimum (security review §4.4);
/// confirmed by [`assess`].
///
/// Every term is tuned to the algebraic level that composes to 128 with the
/// hash term ([`required_algebraic_bits`]: about 129.0 on Goldilocks, 128.0
/// on KoalaBear), each grind at its exact credit.
///
/// In proven-JB every admissible multiplicity `m ∈ [3, LDR_M_CAP]` is tried.
/// At the 128 algebraic target this was one query below security review
/// §4.3's proven-JB column for GL³ / GL⁵ / KB⁸ (75 instead of 76 at ρ = 1/8,
/// query PoW 16): the review's driver reused the `m` of the g = 0 minimum at
/// every g.
///
/// # Errors
///
/// As [`assess`].
pub fn tune(
    instance: &Instance,
    target: &TuneTarget,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<Tuned, Error> {
    let hash_term = hash.hash_term()?;
    let mut fri = FriShape {
        log_blowup: target.log_blowup,
        num_queries: 1,
        log_folding_factor: target.log_folding_factor,
        log_final_poly_len: target.log_final_poly_len,
        cap_height: target.cap_height,
        grinding: Grinding {
            query: target.query_pow,
            ..Grinding::NONE
        },
    };
    // Validates everything once, before searching.
    assess(instance, &fri, ext, hash, zk)?;
    let infeasible = |reason: String| Ok(Tuned::Infeasible { reason });
    let required = required_algebraic_bits(&hash_term);
    if !required.is_finite() {
        return infeasible(format!(
            "the hash term alone composes below 128 bits ({:.2} bits, {})",
            hash_term.bits, hash_term.binding
        ));
    }
    let cap = target.max_grinding.min(ext.field.max_pow_bits());
    // The terms without any grinding: each site's need is read from them.
    let raw = Ctx::new(
        instance,
        &FriShape {
            grinding: Grinding::NONE,
            ..fri
        },
        ext,
        zk,
    );
    let rounds = fri.fold_schedule(instance.log_trace + fri.log_blowup).len();
    let candidates: Vec<Option<usize>> = match target.regime {
        Regime::ProvenJb => raw.jb_candidates().map(Some).collect(),
        _ => vec![None],
    };
    if candidates.is_empty() {
        return infeasible("no admissible Johnson multiplicity".into());
    }
    let mut best: Option<(usize, f64, Grinding)> = None;
    let mut last_reason = String::new();
    for m in candidates {
        match tune_at(&raw, target, m, cap, required) {
            Ok((queries, grinding)) => {
                let work = grinding.work(rounds, instance.lookups.is_some());
                let better = best
                    .as_ref()
                    .is_none_or(|&(q, w, _)| queries < q || (queries == q && work < w));
                if better {
                    best = Some((queries, work, grinding));
                }
            }
            Err(reason) => last_reason = reason,
        }
    }
    let Some((queries, _, grinding)) = best else {
        return infeasible(last_reason);
    };
    fri.num_queries = queries;
    fri.grinding = grinding;
    let report = assess(instance, &fri, ext, hash, zk)?
        .into_iter()
        .find(|r| r.regime == target.regime)
        .expect("a report per regime");
    if !report.passes_128 {
        return infeasible(format!(
            "the tuned configuration does not confirm: {:.4} composed bits ({})",
            report.composed_bits, report.binding_term
        ));
    }
    Ok(Tuned::Feasible {
        fri,
        report: Box::new(report),
    })
}

/// The fewest queries and the least grinding per site at multiplicity `m`
/// reaching `required` algebraic bits, read from the terms without grinding
/// (`raw`).
pub(crate) fn tune_at(
    raw: &Ctx,
    target: &TuneTarget,
    m: Option<usize>,
    cap: usize,
    required: f64,
) -> Result<(usize, Grinding), String> {
    let field = raw.field;
    let need = |bits: f64, label: &str| grinding_need(field, bits, required, cap, label);
    let bound = JbBound::for_field(field);
    let mut grinding = Grinding {
        query: target.query_pow,
        ..Grinding::NONE
    };
    for t in raw.terms(target.regime, m, bound) {
        match t.label {
            ALI_LABEL if t.bits < required => {
                return Err(format!(
                    "the constraint combination has {:.2} bits and no grinding site, below the \
                     composed target ({required:.2} algebraic bits)",
                    t.bits
                ));
            }
            DEEP_LABEL => grinding.ood = need(t.bits, t.label)?,
            BATCH_LABEL => grinding.batch = need(t.bits, t.label)?,
            LDT_COMMIT_LABEL => grinding.commit_per_round = need(t.bits, t.label)?,
            LOGUP_LABEL => grinding.lookup = need(t.bits, t.label)?,
            _ => {}
        }
    }
    // The query term without grinding, at `q` queries.
    let query_bits = |q: usize| -> f64 {
        let mut c = raw.clone();
        c.fri.num_queries = q;
        c.terms(target.regime, m, bound)
            .iter()
            .find(|t| t.label == LDT_QUERY_LABEL)
            .map_or(0.0, |t| t.bits)
    };
    let per_query = query_bits(1);
    if per_query <= 0.0 {
        return Err("the queries add no soundness".into());
    }
    let credit = credit_bits(field, target.query_pow);
    let mut queries = (((required - credit) / per_query).ceil() as usize).max(1);
    // Never short of the target by a rounding error of the division.
    while query_bits(queries) + credit < required {
        queries += 1;
    }
    Ok((queries, grinding))
}
