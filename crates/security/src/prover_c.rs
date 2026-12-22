//! The calculator of prover C (spec §14; Chiesa, Fenzi and Weissenberg,
//! ePrint 2026/391, *CFW*): the shape of a statement as a rank-1 constraint
//! system ([`CShape`]), the lengths of every stage ([`dims_for`]),
//! round-by-round soundness ([`evaluate`]), zero knowledge ([`zk_terms`]),
//! the parameter search ([`tune`]) and, in [`crate::prover_c_size`], the
//! proof size.
//!
//! C proves R1CS with CFW's zero-knowledge reduction (Construction 12.3)
//! composed with its zero-knowledge IOPP (Construction 11.1) over
//! Reed–Solomon codes. There is no AIR, no trace, no LogUp, no quotient and
//! no out-of-domain batching of committed columns: C commits one oracle per
//! stage and nothing else. Every figure comes from the configuration and the
//! R1CS shape; no bit count and no row count is entered by hand.
//!
//! # Shape and lengths ([`dims_for`])
//!
//! [`CShape::from_r1cs`] reads `log_witness`, the constraints and the public
//! values from [`pq_circuit::R1cs`]. For `n` stages with folding parameters
//! `k_1, …, k_n` and query counts `t_1, …, t_n` (spec §14.6, *The stage
//! layout*, CFW Equation 10):
//!
//! - `ℓ = 2^log_witness`, `ℓ_1 = ℓ/2^{k_1}`, `ℓ_{i+1} = ℓ_i/2^{k_{i+1}}`;
//! - `p_1 = 2k` mask slots (the two `EF` mask coordinates of a stage-1 row
//!   written as `k` base coordinates each: spec §14.6, *The first oracle*),
//!   `p_i = 2` later;
//! - seeds of `r_i = t_i` coordinates (salted leaves, not CFW Appendix B);
//! - `a_1 = ⌈k·(5·log_witness + 13)/2^{k_1}⌉`, the least auxiliary block
//!   that holds the reduction's masks (`ξ̄` and `ξ`, of `ℓzk_out =
//!   5·(log_witness + 2)` coordinates), which is the configuration's `a_1`:
//!   a larger one only lengthens the rows, so the calculator derives it
//!   rather than carrying it in [`CParams`], and §14's refusal of a short
//!   auxiliary block is kept as a guard;
//! - `a_{i+1} = ⌈(a_i + p_i + t_i + 1)/2^{k_{i+1}}⌉` and
//!   `r_ood,i = 2^{k_{i+1}}·a_{i+1} − (a_i + p_i + t_i) ≥ 1`;
//! - `deg_i = ℓ_i + a_i + p_i + t_i` and `log2 m_i = ⌈log2 deg_i⌉ +
//!   log_blowup`, the least supported domain of the configuration's blowup
//!   above the row length (CFW §10.1 rounds `m_i` to a supported size at
//!   least `ℓ_i + a_i + p_i + r_i`). The rate `ρ_i = deg_i/m_i` is the real
//!   row length over the real domain, masks and seeds included, never a
//!   power of two.
//!
//! # Soundness ([`evaluate`])
//!
//! One labelled term per entry of the round-by-round error vectors of CFW
//! Theorem 12.2 (the reduction), Theorem 9.12 (a stage `i < n`) and Theorem
//! 8.1 (the last stage), each `−log2 ε + credit(g)` with the grinding `g` of
//! the site that precedes its challenge (spec §14.6, *Protocol order*) and
//! credited exactly ([`crate::pow::credit_bits`]). The level is the minimum
//! over the terms, composed with the hash term additively
//! ([`crate::composition`]), and a row passes only at 128.00 bits, never
//! rounded. `|EF| = 2^{⌊log2 |EF|⌋}` is floored as in every other term of
//! this crate, and `ϵ_pil(C, n, d) ≤ n(d − 1)/|C|` is CFW Lemma 3.10.
//!
//! With `Λ_i = Λ(C_i^{≡2^{k_i}}, δ_i)` the interleaved list size at stage
//! `i` and `mca_i = ϵ_mca(C_i, δ_i)`:
//!
//! | Term | Error | CFW | Site |
//! |---|---|---|---|
//! | [`ZEROCHECK_LABEL`] | `Λ_1·(log_witness + 2)/\|EF\|` | Thm 12.2, coordinate 1 | `pow_zero` |
//! | [`SUMCHECK_LABEL`] | `Λ_1·(d_r1cs − 1)/\|EF\|` | Thm 12.2, coordinate 2 (`j ∈ [log ℓ]`) | none |
//! | [`SUMCHECK_LAST_LABEL`] | `Λ_1·(d_r1cs − 1)/(\|EF\| − 2)` | Thm 12.2, coordinate 3 | none |
//! | [`ZERO_EVADER_LABEL`] | `Λ_1·3/\|EF\|` | Thm 12.2, coordinate 4 | `pow_batch` |
//! | [`STAGE_MASK_LABEL`] | `Λ_i/\|EF\|` | Thm 9.12 / 8.1, coordinate 1 | none |
//! | [`STAGE_FOLD_LABEL`] | `mca_i + Λ_i·(d_s − 1)/\|EF\|` | Thm 9.12 / 8.1, coordinate 2 | `pow_fold` |
//! | [`STAGE_OOD_LABEL`] | `C(⌊Λ_{i+1}⌋, 2)·ε_ood,i` | Thm 9.12, coordinate 3 (Lemma 9.1) | `pow_ood` |
//! | [`STAGE_QUERY_LABEL`] | `(1 − δ_i)^{t_i}` | Thm 9.12 / 8.1, last coordinate | `pow_query` |
//! | [`STAGE_BATCH_LABEL`] | `Λ_{i+1}·ε_zero,i` | Thm 9.12, last coordinate | `pow_batch` |
//! | [`BASE_LABEL`] | `mca_n + Λ_n/\|EF\|` | Thm 8.1, coordinate 3 | `pow_batch` |
//!
//! - The `log ℓ` entries of Theorem 12.2's second coordinate have one bound,
//!   so they are one term; so do the `k_i` fold entries of a stage, each
//!   preceded by its own `pow_fold` witness (spec §14.6, *Protocol order*),
//!   once the interleaving is free (below). The stage-mask term has no site:
//!   `pow_fold` does not precede `ε_i`.
//! - Theorem 9.12's last coordinate is `(1 − δ_i)^{t_i} + Λ(C',δ')·ε_zero,i`,
//!   whose two summands belong to two rounds of §14.6 with two grinding
//!   sites (`pow_query` before the indices, `pow_batch` before `ρ_i`); each
//!   is a term of its own, as prover B keeps the fold and query phases
//!   apart so that each carries its own site.
//! - The fold entry of round `j` is the MCA error of `C_i^{≡K}`, `K =
//!   2^{k_i−j}`, which is `mca_i` whatever `K`: Jo26 (Sunghyeon Jo, ePrint
//!   2026/891, Thm 4.4 and Cor 4.5) proves `ε_G(C^{≡s}, δ) = ε_G(C, δ)` for
//!   every `F_q`-additive code `C`, every `s ≥ 1` and `δ ∈ (0, 1)`, when
//!   the generator `G` has at most `q` seeds, as the affine line `γ ↦ (1,
//!   γ)` over `F_q` has; its Definition 2.6 is CFW's Definition 3.19 (the
//!   combination and the rows tested on the same coordinate set). C meets
//!   it with `q = |EF|`: `γ_{i,j}` is drawn from all of `EF` (§14.6,
//!   *Notation*), every stage's code is `EF`-linear (stage 1 read as
//!   `RS_1^EF`, *What is C's own*), and the fold's generator `(1 − γ, γ)`
//!   has the error of `(1, γ)` (CFW, after Definition 3.19). CFW Lemma
//!   3.20's union bound `K·ϵ_mca` is not used.
//! - The out-of-domain term is Lemma 9.1's union bound over the pairs of
//!   distinct codewords of the list, `C(⌊Λ_{i+1}⌋, 2)` of them (as prover
//!   B's WHIR), with `⌊Λ_{i+1}⌋` taken exactly in integers (in proven-JB
//!   `Λ` is a rational of the lengths, often an integer), so it is `0`
//!   (`+∞` bits) where the list holds one codeword.
//! - `ε_ood,i = max{(deg_i − 1)/|EF|, 1/(|EF| − 1)}` (CFW Lemma 9.4: the
//!   Reed–Solomon generator row of degree `deg_i − 1`, padded to perfect
//!   privacy by a uniform nonzero `β_i`), `ε_zero,i = (t_i + 1)/|EF|` (the
//!   powers `1, ρ_i, …, ρ_i^{t_i+1}`) and the reduction's `ε_zero = 3/|EF|`
//!   (the zero-evader `(1, ρ, ρ², ρ³)`).
//!
//! **Radii and list sizes per regime**, those this crate uses for prover B
//! with WHIR ([`crate::prover_b_whir`]), at the real rate `ρ_i`:
//!
//! - **Proven-UDR**: `1 − δ_i = (1 + ρ_i + 1/m_i)/2`; `Λ_i = 1`, the
//!   interleaved code having the same minimum distance as `C_i` and
//!   `δ_i < δ(C_i)/2`; `mca_i = m_i/|EF|` (BCIKS20, ePrint 2020/654:
//!   correlated agreement below unique decoding, where it is mutual).
//! - **Proven-JB** at multiplicity `m′`: `1 − δ_i = (1 + 1/(2m′))·√ρ_i`
//!   and `mca_i = (m′ + ½)^7·m_i²/(3ρ_i^{3/2})/|EF|` (BCGM26, ePrint
//!   2025/2051, Thm 9.2 at `d = 1`, BCIKS20's Johnson count), with BCHKS25
//!   (ePrint 2025/2055, Thm 4.6) reported alongside
//!   ([`Report::bchks25_bits`]) as for B's WHIR folds. Every list of C's
//!   terms is of an interleaved code, and its size is the alphabet-independent
//!   Johnson bound (Guruswami, *List Decoding of Error-Correcting Codes*,
//!   LNCS 3282, 2004, Chapter 3), `Λ(C_i^{≡K}, δ_i) ≤ δ(C_i)/((1 − δ_i)² −
//!   (1 − δ(C_i)))`: it reads only the relative distance, which interleaving
//!   keeps, so it holds for every `K`, and it lies below the base code's
//!   Johnson list `m′/ρ_i` (ePrint 2024/390 Thm 3.4). It needs `(1 − δ_i)² >
//!   1 − δ(C_i)` strictly, which C's radius meets (`(1 − δ_i)² > ρ_i`) and
//!   which is checked with the range below.
//! - **Conjectured**: the random-words heuristic (DG25, ePrint 2025/2010,
//!   §1.5) as B's, `1 − δ_i = ρ_i + ρ_i·log2(e/ρ_i)/log2|EF|`, list size 1
//!   and the unique-decoding counts.
//!
//! Every stage needs `0 < δ_i < δ(C_i) = 1 − (deg_i − 1)/m_i` strictly (CFW
//! states each bound for `δ ∈ (0, δ(C_i))`, and §14's base-field argument
//! rests on it at stage 1), and in proven-JB the Johnson bound's `(1 − δ_i)²
//! > 1 − δ(C_i)`: where either fails the report carries one 0-bit term,
//! [`OUT_OF_RANGE_LABEL`], and fails closed.
//!
//! # What is C's own
//!
//! Three steps of §14 are the project's own, not CFW's, and every figure
//! here is a figure under them ([`C_OWN_STEPS`]): the base-field first
//! oracle (so **every stage-1 term** above is read over `EF` with
//! `RS[EF, L_1, deg_1]`, CFW's theorems assuming one ring), the salted
//! leaves in place of CFW Appendix B (so `r_i = t_i`), the joining of the
//! reduction and the first stage with `a_1 > 0`, and the non-interactive
//! compilation with the grinding sites and the restarts (so **every** term's
//! credit and the abort term of [`zk_terms`]). CFW's own proof of Theorem
//! 12.2 is a sketch (§14.6, *What is CFW's and what is C's own*).
//!
//! # Grinding
//!
//! Five sites ([`CPow`]): `pow_zero`, `pow_ood`, `pow_batch`, `pow_query`
//! and `pow_fold` (before every fold challenge `γ_{i,j}`), `3n + 1 + Σ k_i`
//! witnesses in a proof. A `g`-bit grind is credited `log2 p − log2(⌊(p −
//! 1)/2^g⌋ + 1)`, and `g` is refused above the field's cap
//! ([`crate::pow::max_pow_bits`]: `λ_g ≥ 89`, 24 bits on KoalaBear and 57 on
//! Goldilocks), which is §14's refusal. [`tune`] grinds no site beyond
//! [`TUNE_MAX_GRINDING`]. The shared [`Grinding`] of provers A and B has no
//! zerocheck site, so [`Report::per_site`] carries C's out-of-domain, batch,
//! query and fold bits (the last as the folding challenges' site,
//! [`Grinding::commit_per_round`]); every term carries its own credited bits
//! in [`Term::grinding`], the zerocheck's included, and [`CParams::pow`] is
//! the whole configuration.

use core::ops::RangeInclusive;

use p3_field::PrimeField64;
use p3_security::proximity::LDR_M_CAP;
use pq_circuit::R1cs;
use pq_prover_b::zk::retry::MAX_ATTEMPTS;

use crate::bciks20;
use crate::composition::{composed_bits, required_algebraic_bits};
use crate::hash::{HashConfig, HashTerm};
use crate::pow::credit_bits;
use crate::prover_b_whir::bchks25_log2_at;
use crate::regimes::{Evaluation, Report, Term, grinding_need, random_words_alpha_at};
use crate::zk::{ZkTerms, salt_check, sum_bits};
use crate::{BaseField, Error, Extension, Grinding, Regime, TARGET_BITS};

/// The reduction's masking degree (spec §14.2; CFW Thm 12.2 needs `≥ 6`).
pub const D_R1CS: usize = 6;
/// A stage's masking degree (spec §14.2; CFW Thm 10.2 needs `≥ 3`).
pub const D_S: usize = 3;
/// The draws of a resampled challenge before an attempt restarts (spec
/// §14.6, *Restarts*).
pub const MAX_RESAMPLES: usize = 8;

/// The zerocheck randomness, CFW Thm 12.2's first error coordinate (site
/// `pow_zero`).
pub const ZEROCHECK_LABEL: &str = "c-zerocheck";
/// A sumcheck round of the reduction, Thm 12.2's second coordinate (no
/// site).
pub const SUMCHECK_LABEL: &str = "c-sumcheck";
/// The last sumcheck round of the reduction, over `EF \ {0, 1}`, Thm 12.2's
/// third coordinate (no site).
pub const SUMCHECK_LAST_LABEL: &str = "c-sumcheck-last";
/// The reduction's zero-evader, Thm 12.2's fourth coordinate (site
/// `pow_batch`).
pub const ZERO_EVADER_LABEL: &str = "c-zero-evader";
/// A stage's mask sum and batching randomness, Thm 9.12's / 8.1's first
/// coordinate (no site).
pub const STAGE_MASK_LABEL: &str = "c-stage-mask-sum";
/// A stage's sumcheck folds, Thm 9.12's / 8.1's second coordinate (site
/// `pow_fold`).
pub const STAGE_FOLD_LABEL: &str = "c-stage-fold";
/// A code switch's out-of-domain sample, Thm 9.12's third coordinate (site
/// `pow_ood`).
pub const STAGE_OOD_LABEL: &str = "c-stage-out-of-domain";
/// A stage's in-domain queries, Thm 9.12's / 8.1's last coordinate (site
/// `pow_query`).
pub const STAGE_QUERY_LABEL: &str = "c-stage-query";
/// A code switch's batching, Thm 9.12's last coordinate (site `pow_batch`).
pub const STAGE_BATCH_LABEL: &str = "c-stage-batch";
/// The base case's combination, Thm 8.1's third coordinate (site
/// `pow_batch`).
pub const BASE_LABEL: &str = "c-base-case";
/// The only term of a configuration with a proximity parameter outside
/// `(0, δ(C_i))` at some stage: 0 bits.
pub const OUT_OF_RANGE_LABEL: &str = "c-proximity-out-of-range";

/// The steps of §14 that are the project's own, not CFW's: every figure of
/// this calculator is a figure under them (module documentation, *What is
/// C's own*).
pub const C_OWN_STEPS: [&str; 4] = [
    "the base-field first oracle: stage 1's code, encoding, oracle and leaves are over F while \
     the protocol's ring is EF, so every stage-1 term is CFW's analysis read over EF with \
     RS[EF, L_1, deg_1] (spec §14.6, The first oracle, points 1-3)",
    "salted Merkle leaves in place of CFW Appendix B: seeds of t_i coordinates, not t_i + 1",
    "the joining of the reduction and the first stage with a_1 > 0 and a stage-1 claim d_1, which \
     CFW Thm 10.2 carries and its §11 instantiation sets to zero",
    "the non-interactive compilation: the duplex of spec §1.5, the five grinding sites and the \
     restarts, as for provers A, A2 and B; and CFW's own proof of Thm 12.2 is a sketch",
];

/// The label of a proven-UDR report of C ([`Report::label`]).
pub const C_UDR_LABEL: &str = "proven-UDR (prover C: CFW26 round-by-round errors, ePrint \
     2026/391; BCIKS20 unique-decoding correlated agreement, interleaving-free by Jo26, ePrint \
     2026/891, Cor 4.5; list size 1; hash term additive)";
/// The label of a proven-JB report of C ([`Report::label`]). The
/// STARK-level bounds [`Regime::label_for`] names for provers A and B are
/// none of C's: C has no term of theirs and no out-of-domain step on
/// committed columns.
pub const C_JB_LABEL: &str = "proven-JB (prover C: CFW26 round-by-round errors, ePrint \
     2026/391; mutual correlated agreement from BCGM26, ePrint 2025/2051, Thm 9.2, with BCHKS25, \
     ePrint 2025/2055, Thm 4.6, alongside, interleaving-free by Jo26, ePrint 2026/891, Cor 4.5; \
     interleaved list sizes from the alphabet-independent Johnson bound, Guruswami, LNCS 3282, \
     2004, Chapter 3; hash \
     term additive)";
/// The label of a conjectured report of C ([`Report::label`]).
pub const C_CONJECTURED_LABEL: &str = "conjectured (prover C: random-words heuristic, DG25, \
     ePrint 2025/2010, §1.5, at the query radius; list size 1 and the unique-decoding counts; no \
     known attack, not a proof)";

/// The label of a report of C in `regime`.
pub const fn label(regime: Regime) -> &'static str {
    match regime {
        Regime::ProvenUdr => C_UDR_LABEL,
        Regime::ProvenJb => C_JB_LABEL,
        Regime::Conjectured => C_CONJECTURED_LABEL,
    }
}

/// The computational assumption of C's zero knowledge (spec §14.5).
pub const BULK_RNG_ASSUMPTION: &str = "the bulk generators are secure PRGs: an attempt forks \
     2n + 2 (the reduction's masks, every stage's mask tuple and seeds, every code-switch pad, \
     the base-case mask row, the Merkle salts), each counter-mode Poseidon2 or ChaCha12 seeded \
     from the hedged root (spec §14.5); computational, one term per generator, not part of the \
     statistical total";

/// The stages [`tune`] searches over.
pub const TUNE_STAGES: RangeInclusive<usize> = 2..=5;
/// The folding parameters [`tune`] searches over.
pub const TUNE_FOLDINGS: RangeInclusive<usize> = 1..=6;
/// The Merkle cap heights [`tune`] searches over (the cap enters no
/// soundness term, only the size).
pub const TUNE_CAPS: RangeInclusive<usize> = 0..=4;
/// The most grinding bits [`tune`] takes at any site.
pub const TUNE_MAX_GRINDING: usize = 16;
/// The query proof of work [`tune`] takes (bits), capped by the field's
/// limit: the query term is the one the proof pays for.
pub const TUNE_QUERY_POW: usize = 16;
/// The Johnson multiplicities the proven-JB search scans, a geometric
/// ladder of `[3, LDR_M_CAP]`: C's terms carry `Λ` and `C(Λ, 2)` factors
/// and a count of `(m′ + ½)^7` that grow with `m′` while the radius improves
/// by at most `1 + 1/(2m′)`, so the optimum sits at the low end.
pub const JB_MULTIPLICITIES: [usize; 12] = [3, 4, 5, 6, 8, 12, 16, 24, 32, 64, 256, LDR_M_CAP];

/// What of a prover-C instance does not depend on the configuration, read
/// from the rank-1 constraint system ([`CShape::from_r1cs`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CShape {
    /// `log2 ℓ`, half the length of `z` ([`R1cs::log_witness`]).
    pub log_witness: usize,
    /// The rows before the zero ones.
    pub num_constraints: usize,
    /// The public values, without the leading `1`.
    pub num_public: usize,
}

impl CShape {
    /// The shape of a statement's R1CS (`Circuit::r1cs`).
    pub fn from_r1cs<F: PrimeField64>(r1cs: &R1cs<F>) -> Self {
        Self {
            log_witness: r1cs.log_witness(),
            num_constraints: r1cs.num_constraints(),
            num_public: r1cs.num_public(),
        }
    }

    /// `nvar = log_witness + 1`, the reduction's sumcheck variables.
    pub fn nvar(&self) -> usize {
        self.log_witness + 1
    }
}

/// Proof-of-work bits at C's five grinding sites (spec §14.6, *Protocol
/// order*).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CPow {
    /// Before the zerocheck randomness `ε`, `β`.
    pub zero: usize,
    /// Before each out-of-domain point `z_i`, `β_i`.
    pub ood: usize,
    /// Before each batching challenge `ρ`, `ρ_i`, `γ_⋆`.
    pub batch: usize,
    /// Before each set of query indices.
    pub query: usize,
    /// Before each fold challenge `γ_{i,j}`, of every stage.
    pub fold: usize,
}

impl CPow {
    /// The sites with their bits, in the order of §14.2's configuration
    /// list.
    pub fn sites(self) -> [(&'static str, usize); 5] {
        [
            ("pow_zero", self.zero),
            ("pow_ood", self.ood),
            ("pow_batch", self.batch),
            ("pow_query", self.query),
            ("pow_fold", self.fold),
        ]
    }

    /// The largest difficulty of any site.
    pub fn max(self) -> usize {
        self.sites().into_iter().map(|(_, g)| g).max().unwrap_or(0)
    }
}

/// A configuration of prover C (spec §14.2's list, but `a_1` and the domains,
/// which the lengths derive).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CParams {
    /// `log2` of the blowup: `m_i = 2^{⌈log2 deg_i⌉ + log_blowup}`.
    pub log_blowup: usize,
    /// `k_1, …, k_n`, the folding parameter of every stage.
    pub foldings: Vec<usize>,
    /// `t_1, …, t_n`, the query count of every stage, which is also its seed
    /// length.
    pub queries: Vec<usize>,
    /// The proof-of-work bits per site.
    pub pow: CPow,
    /// The Merkle cap height `c`.
    pub cap_height: usize,
    /// `SALT_ELEMS` (3 on Goldilocks, 5 on KoalaBear).
    pub salt: usize,
}

impl CParams {
    /// `n`, the stages.
    pub fn stages(&self) -> usize {
        self.foldings.len()
    }
}

/// One stage's lengths (spec §14.6, *The stage layout*).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CStage {
    /// `k_i`.
    pub log_fold: usize,
    /// `ℓ_i`, the main block of a row.
    pub main: usize,
    /// `a_i`, its auxiliary block.
    pub aux: usize,
    /// `p_i`, its mask slots (`2k` at stage 1, `2` later).
    pub mask: usize,
    /// `r_i = t_i`, its seed.
    pub seed: usize,
    /// `r_ood,i`, the code switch's pad (0 at the last stage).
    pub pad: usize,
    /// `log2 m_i`.
    pub log_domain: usize,
    /// `deg_i = ℓ_i + a_i + p_i + t_i`, the row's degree bound.
    pub degree: usize,
    /// `ρ_i = deg_i/m_i`, the real rate.
    pub rate: f64,
    /// `min(c, log2 m_i)`, the cap this tree commits.
    pub cap_height: usize,
    /// The base elements of one leaf's column: `2^{k_1}` at stage 1, `k·2^{k_i}`
    /// later (the base-case mask row's `k` coordinates are recomputed by the
    /// verifier, never transmitted: §14.3).
    pub leaf_elems: usize,
    /// `t_i`, the queries that open this tree.
    pub queries: usize,
}

impl CStage {
    /// `δ(C_i) = 1 − (deg_i − 1)/m_i`, the code's minimum relative distance
    /// (CFW Lemma 3.28, an MDS code).
    pub fn code_distance(&self) -> f64 {
        1.0 - (self.degree - 1) as f64 / (self.log_domain as f64).exp2()
    }
}

/// What a configuration derives for a [`CShape`] ([`dims_for`]).
#[derive(Clone, Debug, PartialEq)]
pub struct CDims {
    /// `log2 ℓ`.
    pub log_witness: usize,
    /// `nvar = log_witness + 1`.
    pub nvar: usize,
    /// The challenge field.
    pub ext: Extension,
    /// The proof hash's digest, in base elements.
    pub digest: usize,
    /// `SALT_ELEMS`.
    pub salt_elems: usize,
    /// The proof-of-work bits per site.
    pub pow: CPow,
    /// The stages, in order.
    pub stages: Vec<CStage>,
    /// `L = m_1 + … + m_n`, every leaf of every tree of one proof.
    pub private_leaves: u64,
    /// `s = ⌊SALT_ELEMS·log2 p⌋`.
    pub salt_bits: f64,
}

impl CDims {
    /// `n`.
    pub fn stages(&self) -> usize {
        self.stages.len()
    }

    /// `3n + 1 + k_1 + … + k_n`, the proof-of-work witnesses of a proof
    /// (§14.6, *Protocol order*): one before every fold challenge besides
    /// the `3n + 1` of the other sites.
    pub fn pow_witnesses(&self) -> usize {
        3 * self.stages() + 1 + self.stages.iter().map(|s| s.log_fold).sum::<usize>()
    }
}

/// Why prover C refuses a configuration (spec §14.6, *Refusals*, in its
/// order). `d_r1cs ≠ 6` and `d_s ≠ 3` cannot arise ([`D_R1CS`], [`D_S`] are
/// constants), and a composed level below 128.00 bits is not a refusal of
/// [`dims_for`] but of [`evaluate`]'s report ([`Report::passes_128`]) and of
/// [`tune`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Refusal {
    /// A value of §14.2's configuration list is not below `p`.
    ConfigValue {
        /// The value.
        value: usize,
    },
    /// An extension other than GL³, GL⁵, KB⁵, KB⁶ and KB⁸.
    Extension {
        /// The extension asked for.
        ext: Extension,
    },
    /// `n < 1`, or a query count per stage missing.
    Stages {
        /// The folding parameters given.
        foldings: usize,
        /// The query counts given.
        queries: usize,
    },
    /// `k_i < 1`.
    Folding {
        /// The stage, from 1.
        stage: usize,
    },
    /// `k_1 + … + k_n > log_witness`, which would leave `ℓ_n < 1`.
    FoldingSum {
        /// `Σ k_i`.
        sum: usize,
        /// `log_witness`.
        log_witness: usize,
    },
    /// `t_i < 1`.
    Queries {
        /// The stage, from 1.
        stage: usize,
    },
    /// A salt length other than the suite's `SALT_ELEMS`.
    Salt {
        /// The length given.
        salt: usize,
        /// The suite's.
        expected: usize,
    },
    /// A grinding site above the field's proof-of-work cap.
    Grinding {
        /// The site.
        site: &'static str,
        /// Its bits.
        bits: usize,
        /// The cap.
        cap: usize,
    },
    /// `2^{k_1}·a_1 < k·(5·log_witness + 13)`: the reduction's masks do not
    /// fit the auxiliary block.
    AuxBlock {
        /// `2^{k_1}·a_1`.
        block: usize,
        /// `k·(5·log_witness + 13)`.
        needed: usize,
    },
    /// `r_ood,i < 1` for some `i < n`.
    OodPad {
        /// The stage, from 1.
        stage: usize,
    },
    /// `m_i < deg_i`, or `log2 m_i` beyond the field's two-adicity (24 on
    /// KoalaBear, which is also §1.5's query-index limit).
    Domain {
        /// The stage, from 1.
        stage: usize,
        /// `log2 m_i`.
        log_domain: usize,
        /// The limit.
        limit: usize,
    },
    /// `⌊SALT_ELEMS·log2 p⌋ < 128 + log2(m_1 + … + m_n)` (D4).
    SaltRule {
        /// `s`.
        salt_bits: f64,
        /// `log2 L`.
        log2_leaves: f64,
    },
    /// A shape no R1CS has: no constraint, or more public values than `ℓ − 1`.
    Shape {
        /// Why.
        why: &'static str,
    },
}

impl core::fmt::Display for Refusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ConfigValue { value } => {
                write!(f, "the configuration value {value} is not below p")
            }
            Self::Extension { ext } => write!(
                f,
                "prover C takes GL³, GL⁵, KB⁵, KB⁶ and KB⁸, not {:?} of degree {}",
                ext.field, ext.degree
            ),
            Self::Stages { foldings, queries } => write!(
                f,
                "at least one stage, with a query count each: {foldings} foldings, {queries} query counts"
            ),
            Self::Folding { stage } => {
                write!(f, "stage {stage}: the folding parameter is at least 1")
            }
            Self::FoldingSum { sum, log_witness } => write!(
                f,
                "the foldings sum to {sum}, above log_witness = {log_witness}, which leaves ℓ_n < 1"
            ),
            Self::Queries { stage } => write!(f, "stage {stage}: at least one query"),
            Self::Salt { salt, expected } => {
                write!(f, "{salt} salt elements, not the suite's {expected}")
            }
            Self::Grinding { site, bits, cap } => {
                write!(f, "{site} grinding of {bits} bits exceeds the cap of {cap}")
            }
            Self::AuxBlock { block, needed } => write!(
                f,
                "the auxiliary block of {block} coordinates does not hold the reduction's {needed} mask coordinates"
            ),
            Self::OodPad { stage } => write!(f, "stage {stage}: the out-of-domain pad is empty"),
            Self::Domain {
                stage,
                log_domain,
                limit,
            } => write!(
                f,
                "stage {stage}: the domain 2^{log_domain} exceeds 2^{limit}"
            ),
            Self::SaltRule {
                salt_bits,
                log2_leaves,
            } => write!(
                f,
                "the salt rule: {salt_bits} salt bits for 2^{log2_leaves:.2} leaves"
            ),
            Self::Shape { why } => write!(f, "the shape: {why}"),
        }
    }
}

impl std::error::Error for Refusal {}

impl From<Refusal> for Error {
    fn from(r: Refusal) -> Self {
        Self::InvalidShape(r.to_string())
    }
}

/// `SALT_ELEMS` of a field (spec §1.5, D4): 3 on Goldilocks, 5 on KoalaBear
/// (`pq_prover_b::zk::salt_elems`).
pub const fn salt_elems(field: BaseField) -> usize {
    match field {
        BaseField::Goldilocks => 3,
        BaseField::KoalaBear => 5,
    }
}

/// `⌈log2 x⌉` for `x ≥ 1`.
fn ceil_log2(x: usize) -> usize {
    x.checked_next_power_of_two()
        .map_or(usize::BITS as usize, |p| p.trailing_zeros() as usize)
}

/// The lengths, domains and rates `params` derives for `shape` over `ext`
/// with the proof hash `hash`, with §14.6's refusals in §14.6's order
/// (module documentation, *Shape and lengths*).
///
/// # Errors
///
/// The first refusal of §14.6's list the configuration meets.
pub fn dims_for(
    shape: &CShape,
    params: &CParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<CDims, Refusal> {
    let n = params.foldings.len();
    let order = ext.field.order();
    // A value of the configuration list not below p (§14.2's list; the
    // derived a_1 and log_m_i are checked where they arise).
    let listed = [
        ext.degree,
        D_R1CS,
        D_S,
        n,
        params.salt,
        params.cap_height,
        params.pow.zero,
        params.pow.ood,
        params.pow.batch,
        params.pow.query,
        params.pow.fold,
    ];
    for value in listed
        .into_iter()
        .chain(params.foldings.iter().copied())
        .chain(params.queries.iter().copied())
    {
        if value as u64 >= order {
            return Err(Refusal::ConfigValue { value });
        }
    }
    if !matches!(
        (ext.field, ext.degree),
        (BaseField::Goldilocks, 3 | 5) | (BaseField::KoalaBear, 5 | 6 | 8)
    ) {
        return Err(Refusal::Extension { ext });
    }
    if n == 0 || params.queries.len() != n {
        return Err(Refusal::Stages {
            foldings: n,
            queries: params.queries.len(),
        });
    }
    if let Some(i) = params.foldings.iter().position(|&k| k < 1) {
        return Err(Refusal::Folding { stage: i + 1 });
    }
    let sum: usize = params.foldings.iter().sum();
    if sum > shape.log_witness {
        return Err(Refusal::FoldingSum {
            sum,
            log_witness: shape.log_witness,
        });
    }
    if let Some(i) = params.queries.iter().position(|&t| t < 1) {
        return Err(Refusal::Queries { stage: i + 1 });
    }
    let expected = salt_elems(ext.field);
    if params.salt != expected {
        return Err(Refusal::Salt {
            salt: params.salt,
            expected,
        });
    }
    let cap = ext.field.max_pow_bits();
    for (site, bits) in params.pow.sites() {
        if bits > cap {
            return Err(Refusal::Grinding { site, bits, cap });
        }
    }
    if shape.num_constraints == 0 {
        return Err(Refusal::Shape {
            why: "an R1CS without a constraint",
        });
    }
    if shape.num_public + 1 > (1usize << shape.log_witness) {
        return Err(Refusal::Shape {
            why: "more public values than the input half of z holds",
        });
    }

    let k = ext.degree;
    let needed = k * (5 * shape.log_witness + 13);
    let limit = ext.field.two_adicity();
    let mut main = 1usize << shape.log_witness;
    let mut aux = 0usize;
    let mut stages: Vec<CStage> = Vec::with_capacity(n);
    for i in 0..n {
        let log_fold = params.foldings[i];
        main >>= log_fold;
        let mask = if i == 0 { 2 * k } else { 2 };
        if i == 0 {
            // The least a_1 that holds the reduction's masks; a larger one
            // only lengthens the rows (module documentation).
            aux = needed.div_ceil(1 << log_fold);
            let block = aux << log_fold;
            if block < needed {
                return Err(Refusal::AuxBlock { block, needed });
            }
            if aux as u64 >= order {
                return Err(Refusal::ConfigValue { value: aux });
            }
        }
        let seed = params.queries[i];
        let degree = main + aux + mask + seed;
        let log_domain = ceil_log2(degree) + params.log_blowup;
        // `log2 m_i` within the two-adicity (on KoalaBear 24, which is also
        // §1.5's query-index limit), and `m_i ≥ deg_i`.
        if log_domain > limit || (1u64 << log_domain) < degree as u64 {
            return Err(Refusal::Domain {
                stage: i + 1,
                log_domain,
                limit,
            });
        }
        let m = (log_domain as f64).exp2();
        let (pad, next) = if i + 1 < n {
            let next = (aux + mask + seed + 1).div_ceil(1 << params.foldings[i + 1]);
            let block = next << params.foldings[i + 1];
            let pad = block - (aux + mask + seed);
            if pad < 1 {
                return Err(Refusal::OodPad { stage: i + 1 });
            }
            (pad, next)
        } else {
            (0, 0)
        };
        stages.push(CStage {
            log_fold,
            main,
            aux,
            mask,
            seed,
            pad,
            log_domain,
            degree,
            rate: degree as f64 / m,
            cap_height: params.cap_height.min(log_domain),
            leaf_elems: if i == 0 { 1 << log_fold } else { k << log_fold },
            queries: seed,
        });
        aux = next;
    }

    let private_leaves: u64 = stages
        .iter()
        .map(|s| 1u64 << s.log_domain)
        .fold(0, u64::saturating_add);
    let salt = salt_check(ext.field, params.salt, (private_leaves as f64).log2());
    if !salt.ok {
        return Err(Refusal::SaltRule {
            salt_bits: salt.salt_bits,
            log2_leaves: (private_leaves as f64).log2(),
        });
    }

    Ok(CDims {
        log_witness: shape.log_witness,
        nvar: shape.nvar(),
        ext,
        digest: hash.digest,
        salt_elems: params.salt,
        pow: params.pow,
        stages,
        private_leaves,
        salt_bits: salt.salt_bits,
    })
}

/// The mutual-correlated-agreement bound of proven-JB, as for prover B's
/// WHIR folds ([`crate::prover_b_whir`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FoldBound {
    /// BCGM26 (ePrint 2025/2051, Thm 9.2): the reported figure.
    Bcgm26,
    /// BCHKS25 (ePrint 2025/2055, Thm 4.6): reported alongside.
    Bchks25,
}

/// `log2(Σ 2^{x_j})`.
fn log2_sum(xs: &[f64]) -> f64 {
    let hi = xs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    if hi.is_infinite() {
        return hi;
    }
    hi + xs.iter().map(|x| (x - hi).exp2()).sum::<f64>().log2()
}

/// One stage's proximity data in one regime.
#[derive(Clone, Copy, Debug)]
struct Radii {
    /// `1 − δ_i`.
    alpha: f64,
    /// `log2 Λ(C_i^{≡K}, δ_i)`, the same for every `K` (the Johnson bound
    /// reads only the distance, which interleaving keeps).
    list_log2: f64,
    /// `log2 ϵ_mca(C_i, δ_i)` (the probability, `|EF|` included), which is
    /// also `C_i^{≡K}`'s by Jo26 (module documentation).
    mca_log2: f64,
    /// `⌊Λ(C_i^{≡K}, δ_i)⌋`, exactly: the codewords whose pairs CFW Lemma
    /// 9.1 counts.
    list_floor: u128,
    /// `0 < δ_i < δ(C_i)`, and in proven-JB `(1 − δ_i)² > 1 − δ(C_i)`.
    in_range: bool,
}

impl Radii {
    /// Stage `s`'s radii in `regime` at the multiplicity `mult` (proven-JB)
    /// over a challenge field of `bits` bits, on `bound`.
    fn of(regime: Regime, bound: FoldBound, s: &CStage, mult: usize, bits: usize) -> Self {
        let rho = s.rate;
        let m = (s.log_domain as f64).exp2();
        let b = bits as f64;
        let alpha = match regime {
            Regime::ProvenUdr => (1.0 + rho + 1.0 / m) / 2.0,
            Regime::ProvenJb => (1.0 + 0.5 / mult as f64) * rho.sqrt(),
            Regime::Conjectured => random_words_alpha_at(-rho.log2(), bits),
        };
        let delta = 1.0 - alpha;
        let distance = s.code_distance();
        let mut in_range = alpha.is_finite() && alpha < 1.0 && delta > 0.0 && delta < distance;
        let (list_log2, list_floor, mca_log2) = match regime {
            Regime::ProvenJb => {
                // The alphabet-independent Johnson bound (Guruswami, LNCS
                // 3282, Chapter 3), of every interleaving of `C_i`: valid only
                // where its denominator is positive. With `ρ_i = deg_i/m_i`
                // and `1 − δ_i = (1 + 1/(2m′))·√ρ_i` it is the rational
                // `4m′²(m_i − deg_i + 1)/(deg_i·(4m′ + 1) + 4m′²)`, whose
                // floor is taken in integers: often an integer, which a
                // floating-point quotient can land just below.
                in_range &= alpha * alpha - (1.0 - distance) > 0.0;
                let (mult2, deg) = (4 * mult as u128 * mult as u128, s.degree as u128);
                let numerator = mult2 * ((1u128 << s.log_domain) + 1).saturating_sub(deg);
                let denominator = deg * (4 * mult as u128 + 1) + mult2;
                let list = (numerator as f64).log2() - (denominator as f64).log2();
                let mca = match bound {
                    FoldBound::Bcgm26 => {
                        bciks20::count_log2_at(s.log_domain as f64, -rho.log2(), mult)
                    }
                    FoldBound::Bchks25 => bchks25_log2_at(m, s.degree as f64, delta),
                };
                (list, numerator / denominator, mca - b)
            }
            // Unique decoding: the interleaved code has `C_i`'s minimum
            // distance and `δ_i < δ(C_i)/2`, so its list is a single
            // codeword; the conjectured regime keeps the unique-decoding
            // counts.
            _ => (0.0, 1, s.log_domain as f64 - b),
        };
        Self {
            alpha,
            list_log2,
            mca_log2,
            list_floor,
            in_range,
        }
    }
}

/// One configuration's soundness context.
struct Config<'a> {
    dims: &'a CDims,
    /// `⌊log2 |EF|⌋`.
    bits: usize,
    /// The exact credit of each site.
    credit: CCredit,
}

/// The exact credit of each site's grinding, in bits.
#[derive(Clone, Copy, Debug, Default)]
struct CCredit {
    zero: f64,
    ood: f64,
    batch: f64,
    query: f64,
    fold: f64,
}

impl<'a> Config<'a> {
    fn new(dims: &'a CDims) -> Self {
        let field = dims.ext.field;
        let c = |g| credit_bits(field, g);
        Self {
            dims,
            bits: dims.ext.modulus_bits(),
            credit: CCredit {
                zero: c(dims.pow.zero),
                ood: c(dims.pow.ood),
                batch: c(dims.pow.batch),
                query: c(dims.pow.query),
                fold: c(dims.pow.fold),
            },
        }
    }

    /// The radii of every stage.
    fn radii(&self, regime: Regime, bound: FoldBound, mult: usize) -> Vec<Radii> {
        self.dims
            .stages
            .iter()
            .map(|s| Radii::of(regime, bound, s, mult, self.bits))
            .collect()
    }

    /// Every term of `regime` at the multiplicity `mult` on `bound`, in
    /// protocol order; one 0-bit [`OUT_OF_RANGE_LABEL`] term when a
    /// proximity parameter of some stage is outside `(0, δ(C_i))`.
    fn terms(&self, regime: Regime, bound: FoldBound, mult: usize) -> Vec<Term> {
        let radii = self.radii(regime, bound, mult);
        if radii.iter().any(|r| !r.in_range) {
            return vec![Term {
                label: OUT_OF_RANGE_LABEL,
                bits: 0.0,
                grinding: 0,
                round: None,
            }];
        }
        let b = self.bits as f64;
        let field_size = b.exp2();
        let pow = self.dims.pow;
        let c = self.credit;
        let bits_of = |eps_log2: f64, credit: f64| (-eps_log2 + credit).max(0.0);
        let at = |label, eps_log2, credit, grinding, round| Term {
            label,
            bits: bits_of(eps_log2, credit),
            grinding,
            round,
        };
        // The reduction (CFW Thm 12.2), every coordinate carrying
        // `Λ(C_in,1, δ_1)`.
        let l1 = radii[0].list_log2;
        let pil = |vars: usize, degree: usize, size: f64| {
            (vars as f64 * (degree - 1) as f64).log2() - size.log2()
        };
        let mut terms = vec![
            at(
                ZEROCHECK_LABEL,
                l1 + pil(self.dims.log_witness + 2, 2, field_size),
                c.zero,
                pow.zero,
                None,
            ),
            at(
                SUMCHECK_LABEL,
                l1 + pil(1, D_R1CS, field_size),
                0.0,
                0,
                None,
            ),
            at(
                SUMCHECK_LAST_LABEL,
                l1 + pil(1, D_R1CS, field_size - 2.0),
                0.0,
                0,
                None,
            ),
            at(
                ZERO_EVADER_LABEL,
                l1 + 3f64.log2() - b,
                c.batch,
                pow.batch,
                None,
            ),
        ];
        // The stages (CFW Thm 9.12; the last one Thm 8.1).
        let n = radii.len();
        for (i, s) in self.dims.stages.iter().enumerate() {
            let round = Some(i + 1);
            let r = radii[i];
            terms.push(at(
                STAGE_MASK_LABEL,
                r.list_log2 + pil(1, 2, field_size),
                0.0,
                0,
                round,
            ));
            // The fold entry of every `j ∈ [k_i]`: `ϵ_mca(C_i^{≡2^{k_i−j}},
            // δ_i) = mca_i` by Jo26, so one bound for the stage, each round
            // preceded by a `pow_fold` witness.
            let fold = log2_sum(&[r.mca_log2, r.list_log2 + pil(1, D_S, field_size)]);
            terms.push(at(STAGE_FOLD_LABEL, fold, c.fold, pow.fold, round));
            let query = at(
                STAGE_QUERY_LABEL,
                s.queries as f64 * r.alpha.log2(),
                c.query,
                pow.query,
                round,
            );
            if i + 1 < n {
                let next = radii[i + 1].list_log2;
                // CFW Lemma 9.4: the generator row of degree `deg_i − 1`,
                // or a uniform nonzero pad.
                let e_ood = (((s.degree - 1) as f64).log2() - b).max(-(field_size - 1.0).log2());
                // CFW Lemma 9.1's pairs of distinct codewords, `C(⌊Λ⌋, 2)`,
                // counted in integers: none of a list of one.
                let count = radii[i + 1].list_floor;
                let pairs = ((count * count.saturating_sub(1) / 2) as f64).log2();
                terms.push(at(STAGE_OOD_LABEL, pairs + e_ood, c.ood, pow.ood, round));
                terms.push(query);
                terms.push(at(
                    STAGE_BATCH_LABEL,
                    next + ((s.queries + 1) as f64).log2() - b,
                    c.batch,
                    pow.batch,
                    round,
                ));
            } else {
                terms.push(at(
                    BASE_LABEL,
                    log2_sum(&[r.mca_log2, r.list_log2 - b]),
                    c.batch,
                    pow.batch,
                    round,
                ));
                terms.push(query);
            }
        }
        terms
    }
}

fn min_bits(terms: &[Term]) -> f64 {
    terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min)
}

/// The zero-knowledge terms of a configuration (spec §14.6, *Zero
/// knowledge* and *Accounting*): the encodings' error is 0 (CFW Lemma 3.29
/// over Reed–Solomon codes, and the zero-evaders are perfectly private by
/// Lemma 9.4), so the statistical total holds the salt term of D4 and the
/// abort term of *Restarts* alone. C has no leakage budget, no `ζ`, no
/// subfield event and no LogUp, and its `2n + 2` bulk generators are the
/// computational terms of §1.5.
pub fn zk_terms(dims: &CDims) -> ZkTerms {
    let ext = dims.ext;
    let log2_leaves = (dims.private_leaves as f64).log2();
    let salt = salt_check(ext.field, dims.salt_elems, log2_leaves);
    let exact = ext.exact_bits();
    // A restart: the last reduction challenge in `{0, 1}` eight times
    // (`(2/|EF|)^8`), or a zero `β_i` eight times (`|EF|^{−8·r_ood,i}`).
    let alpha_runs = MAX_RESAMPLES as f64 * (exact - 1.0);
    let pad = dims
        .stages
        .iter()
        .take(dims.stages().saturating_sub(1))
        .map(|s| s.pad)
        .min();
    let beta_runs = pad.map_or(f64::INFINITY, |r| MAX_RESAMPLES as f64 * r as f64 * exact);
    let abort = MAX_ATTEMPTS as f64 * sum_bits(&[alpha_runs, beta_runs]);
    let total = sum_bits(&[f64::INFINITY, salt.margin_bits, abort]);
    ZkTerms {
        hvzk: f64::INFINITY,
        salts: salt.margin_bits,
        salt_bits: salt.salt_bits,
        log2_leaves,
        salts_ok: salt.ok,
        alpha_subfield: f64::INFINITY,
        zeta_domain: f64::INFINITY,
        retry_mitigated: true,
        logup_zero_denominator: f64::INFINITY,
        abort,
        budget_ok: true,
        total,
        passes_128: salt.ok && total >= TARGET_BITS,
        chacha12: BULK_RNG_ASSUMPTION,
        chacha12_keys: 2 * dims.stages() + 2,
    }
}

/// C's grinding in the shared [`Grinding`], which has no zerocheck site:
/// the out-of-domain, batch, query and fold bits, the last as the site of
/// the folding challenges (module documentation, *Grinding*).
fn grinding(pow: CPow) -> Grinding {
    Grinding {
        lookup: 0,
        ood: pow.ood,
        batch: pow.batch,
        commit_per_round: pow.fold,
        query: pow.query,
    }
}

/// The report of one regime at the multiplicity `mult` (proven-JB).
fn report(c: &Config<'_>, regime: Regime, mult: usize, hash: &HashTerm, zk: &ZkTerms) -> Report {
    let ext = c.dims.ext;
    let jb = regime == Regime::ProvenJb;
    let terms = c.terms(regime, FoldBound::Bcgm26, mult);
    let bchks25_bits =
        jb.then(|| composed_bits(min_bits(&c.terms(regime, FoldBound::Bchks25, mult)), hash));
    let at = Evaluation {
        regime,
        field: ext.field,
        m: jb.then_some(mult),
        bciks20_bits: None,
        round_m: if jb {
            vec![mult; c.dims.stages()]
        } else {
            Vec::new()
        },
        bchks25_bits,
    };
    // C's own label, and no `JbBound`: the STARK-level bounds of provers A
    // and B, which `Report::new` names, are none of C's.
    Report {
        label: label(regime),
        jb_bound: None,
        ..Report::new(at, terms, grinding(c.dims.pow), hash, zk)
    }
}

/// Assesses one configuration of prover C: a [`Report`] per regime, in
/// [`Regime::ALL`]'s order, each with the zero-knowledge terms; proven-JB at
/// the multiplicity of [`JB_MULTIPLICITIES`] with the best algebraic level
/// (the largest among equals), one for every stage.
///
/// # Errors
///
/// [`Error::NoHashTerm`] for a hash configuration without a hash term or
/// over another field, [`Error::InvalidShape`] for a configuration §14
/// refuses ([`dims_for`]).
pub fn evaluate(
    shape: &CShape,
    params: &CParams,
    ext: Extension,
    hash: &HashConfig,
) -> Result<Vec<Report>, Error> {
    let hash_term = crate::prover_b::hash_term(hash, ext)?;
    let dims = dims_for(shape, params, ext, hash)?;
    let zk = zk_terms(&dims);
    let c = Config::new(&dims);
    Ok(Regime::ALL
        .into_iter()
        .map(|regime| {
            let mult = if regime == Regime::ProvenJb {
                best_multiplicity(&c, regime)
            } else {
                0
            };
            report(&c, regime, mult, &hash_term, &zk)
        })
        .collect())
}

/// The multiplicity of [`JB_MULTIPLICITIES`] with the best algebraic level
/// (the largest among equals).
fn best_multiplicity(c: &Config<'_>, regime: Regime) -> usize {
    JB_MULTIPLICITIES
        .into_iter()
        .map(|m| (min_bits(&c.terms(regime, FoldBound::Bcgm26, m)), m))
        .reduce(|a, b| if b.0 >= a.0 { b } else { a })
        .map_or(3, |(_, m)| m)
}

/// The report of one regime at a given multiplicity, rather than at the one
/// [`evaluate`] chooses.
///
/// # Errors
///
/// As [`evaluate`].
pub fn evaluate_at(
    shape: &CShape,
    params: &CParams,
    ext: Extension,
    hash: &HashConfig,
    regime: Regime,
    mult: usize,
) -> Result<Report, Error> {
    let hash_term = crate::prover_b::hash_term(hash, ext)?;
    let dims = dims_for(shape, params, ext, hash)?;
    let zk = zk_terms(&dims);
    let c = Config::new(&dims);
    Ok(report(&c, regime, mult, &hash_term, &zk))
}

/// The folding vectors of `n` stages with entries in `foldings` summing to
/// at most `log_witness`.
fn folding_vectors(
    n: usize,
    foldings: &RangeInclusive<usize>,
    log_witness: usize,
) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut stack = vec![Vec::new()];
    while let Some(v) = stack.pop() {
        let sum: usize = v.iter().sum();
        if v.len() == n {
            out.push(v);
            continue;
        }
        for k in foldings.clone() {
            if sum + k + (n - v.len() - 1) * *foldings.start() <= log_witness {
                let mut next = v.clone();
                next.push(k);
                stack.push(next);
            }
        }
    }
    out
}

/// One parameter search: a shape, a hash configuration, an extension, a
/// regime, a blowup and the algebraic level that composes to 128 bits.
struct Search<'a> {
    shape: &'a CShape,
    hash: &'a HashConfig,
    ext: Extension,
    regime: Regime,
    log_blowup: usize,
    required: f64,
}

impl Search<'_> {
    /// The least query counts reaching `required` bits at the query site,
    /// and the least grinding of the other sites, for the foldings `ks` at
    /// the multiplicity `mult`; `None` when no configuration of this shape
    /// reaches the target within [`TUNE_MAX_GRINDING`].
    fn solve(&self, ks: &[usize], mult: usize) -> Option<CParams> {
        let (shape, hash, ext, regime, log_blowup, required) = (
            self.shape,
            self.hash,
            self.ext,
            self.regime,
            self.log_blowup,
            self.required,
        );
        let field = ext.field;
        let query_pow = TUNE_QUERY_POW.min(field.max_pow_bits());
        let credit = credit_bits(field, query_pow);
        let mut params = CParams {
            log_blowup,
            foldings: ks.to_vec(),
            queries: vec![1; ks.len()],
            pow: CPow {
                query: query_pow,
                ..CPow::default()
            },
            cap_height: *TUNE_CAPS.start(),
            salt: salt_elems(field),
        };
        // The query counts, which change the seeds and so the rates: a fixpoint
        // of at most eight rounds, confirmed by `evaluate` below.
        for _ in 0..8 {
            let dims = dims_for(shape, &params, ext, hash).ok()?;
            let c = Config::new(&dims);
            let radii = c.radii(regime, FoldBound::Bcgm26, mult);
            if radii.iter().any(|r| !r.in_range) {
                return None;
            }
            let next: Vec<usize> = radii
                .iter()
                .map(|r| {
                    let per = -r.alpha.log2();
                    let mut t = (((required - credit) / per).ceil() as usize).max(1);
                    // Never short of the target by a rounding error of the
                    // division, as prover B's search guards it.
                    while (t as f64) * per + credit < required {
                        t += 1;
                    }
                    t
                })
                .collect();
            if next == params.queries {
                break;
            }
            params.queries = next;
        }
        // The grinding of the sites that have one, read from the terms without
        // it: the most any term of the site needs.
        let raw_dims = CDims {
            pow: CPow {
                query: query_pow,
                ..CPow::default()
            },
            ..dims_for(shape, &params, ext, hash).ok()?
        };
        let raw = Config::new(&raw_dims);
        let mut pow = CPow {
            query: query_pow,
            ..CPow::default()
        };
        for t in raw.terms(regime, FoldBound::Bcgm26, mult) {
            let need = |site: &mut usize| -> Option<()> {
                let g = grinding_need(field, t.bits, required, TUNE_MAX_GRINDING, t.label).ok()?;
                *site = (*site).max(g);
                Some(())
            };
            match t.label {
                ZEROCHECK_LABEL => need(&mut pow.zero)?,
                STAGE_OOD_LABEL => need(&mut pow.ood)?,
                STAGE_FOLD_LABEL => need(&mut pow.fold)?,
                ZERO_EVADER_LABEL | STAGE_BATCH_LABEL | BASE_LABEL => need(&mut pow.batch)?,
                STAGE_QUERY_LABEL => {}
                // A term with no grinding site must reach the target alone.
                _ if t.bits < required => return None,
                _ => {}
            }
        }
        params.pow = pow;
        Some(params)
    }
}

/// The smallest expected bytes of a prover-C configuration of `shape` at
/// `log_blowup` that composes to 128 bits in `regime` with zero knowledge,
/// over [`TUNE_STAGES`] stages, [`TUNE_FOLDINGS`] folding parameters,
/// [`TUNE_CAPS`] cap heights and, in proven-JB, [`JB_MULTIPLICITIES`]: the
/// query counts are the fewest reaching the target at [`TUNE_QUERY_POW`]
/// bits of query proof of work, every other site is ground to its least
/// within [`TUNE_MAX_GRINDING`], and the configuration is confirmed by
/// [`evaluate`]. `None` when no configuration of the grid reaches the
/// target.
pub fn tune(
    shape: &CShape,
    hash: &HashConfig,
    ext: Extension,
    regime: Regime,
    log_blowup: usize,
) -> Option<CParams> {
    tune_within(
        shape,
        hash,
        ext,
        regime,
        log_blowup,
        TUNE_STAGES,
        TUNE_FOLDINGS,
    )
}

/// [`tune`] over a given range of stages and folding parameters (the
/// reduced grids of the tests).
pub fn tune_within(
    shape: &CShape,
    hash: &HashConfig,
    ext: Extension,
    regime: Regime,
    log_blowup: usize,
    stages: RangeInclusive<usize>,
    foldings: RangeInclusive<usize>,
) -> Option<CParams> {
    let hash_term = hash.hash_term().ok()?;
    let required = required_algebraic_bits(&hash_term);
    if !required.is_finite() {
        return None;
    }
    let mults: &[usize] = if regime == Regime::ProvenJb {
        &JB_MULTIPLICITIES
    } else {
        &[0]
    };
    let search = Search {
        shape,
        hash,
        ext,
        regime,
        log_blowup,
        required,
    };
    let mut best: Option<(f64, CParams)> = None;
    for n in stages {
        for ks in folding_vectors(n, &foldings, shape.log_witness) {
            for &mult in mults {
                let Some(params) = search.solve(&ks, mult) else {
                    continue;
                };
                // The configuration found is confirmed at the multiplicity
                // it was solved at, never claimed.
                let Ok(r) = evaluate_at(shape, &params, ext, hash, regime, mult) else {
                    continue;
                };
                if !r.passes_128 || !r.zk.passes_128 {
                    continue;
                }
                // The cap enters no term, only the size.
                for cap_height in TUNE_CAPS {
                    let params = CParams {
                        cap_height,
                        ..params.clone()
                    };
                    let Ok(dims) = dims_for(shape, &params, ext, hash) else {
                        continue;
                    };
                    let bytes = crate::prover_c_size::expected_bytes(&dims);
                    if best.as_ref().is_none_or(|(b, _)| bytes < *b) {
                        best = Some((bytes, params));
                    }
                }
            }
        }
    }
    best.map(|(_, p)| p)
}

#[cfg(test)]
mod tests {
    use pq_primitives::GlP2;

    use super::*;

    /// A stage outside the range of its bounds fails closed: the report
    /// carries one 0-bit [`OUT_OF_RANGE_LABEL`] term and does not pass. No
    /// configuration [`dims_for`] derives is out of range in any regime
    /// (module documentation), so the stage is altered by hand: (1) `δ_1 ≥
    /// δ(C_1)` in proven-UDR, and (2) `δ_1 < δ(C_1)` in proven-JB but
    /// `(1 − δ_1)² ≤ 1 − δ(C_1)`, outside the Johnson bound's range.
    #[test]
    fn out_of_range_fails_closed() {
        let shape = CShape {
            log_witness: 14,
            num_constraints: 1 << 14,
            num_public: 4,
        };
        let hash = HashConfig::of_suite::<GlP2>();
        let ext = Extension::GL3;
        let params = CParams {
            log_blowup: 2,
            foldings: vec![2, 2],
            queries: vec![30, 30],
            pow: CPow::default(),
            cap_height: 1,
            salt: 3,
        };
        let dims = dims_for(&shape, &params, ext, &hash).expect("legal");
        let hash_term = crate::prover_b::hash_term(&hash, ext).expect("hash term");
        let m = (dims.stages[0].log_domain as f64).exp2();
        // (1) δ(C_1) = 1/m, and a rate of 0.001 puts δ_1 near 1/2.
        let mut udr = dims.clone();
        udr.stages[0].degree = m as usize;
        udr.stages[0].rate = 0.001;
        // (2) 1 − δ(C_1) = 1/4 and 1 − δ_1 = 0.4 at `m′ = 3`: δ_1 = 0.6 <
        // δ(C_1) = 0.75, and (1 − δ_1)² = 0.16 ≤ 0.25.
        let mut jb = dims.clone();
        jb.stages[0].degree = m as usize / 4 + 1;
        jb.stages[0].rate = (0.4f64 / (1.0 + 0.5 / 3.0)).powi(2);
        let r = Radii::of(Regime::ProvenJb, FoldBound::Bcgm26, &jb.stages[0], 3, 191);
        let distance = jb.stages[0].code_distance();
        assert!((r.alpha - 0.4).abs() < 1e-12 && 1.0 - r.alpha < distance);
        for (dims, regime, mult) in [(udr, Regime::ProvenUdr, 0), (jb, Regime::ProvenJb, 3)] {
            let c = Config::new(&dims);
            let report = report(&c, regime, mult, &hash_term, &zk_terms(&dims));
            let algebraic: Vec<&Term> = report
                .terms
                .iter()
                .filter(|t| t.label != crate::COLLISION_LABEL)
                .collect();
            assert_eq!(algebraic.len(), 1, "{regime:?}: {algebraic:?}");
            assert_eq!(
                (algebraic[0].label, algebraic[0].bits),
                (OUT_OF_RANGE_LABEL, 0.0),
                "{regime:?}"
            );
            assert!(!report.passes_128, "{regime:?}");
        }
    }

    /// The out-of-domain term counts the pairs of `⌊Λ⌋` codewords exactly.
    /// At these proven-JB stages the Johnson list `4m′²(m − deg + 1)/(deg·(4m′
    /// + 1) + 4m′²)` is an integer, 6, 9 and 18, which a floating-point
    /// quotient lands just below; the stage of `m = 2^16`, `deg = 20694`,
    /// `m′ = 3`, put after stage 1 by hand, charges `C(6, 2) = 15` pairs.
    #[test]
    fn out_of_domain_pairs_floor_exactly() {
        let shape = CShape {
            log_witness: 14,
            num_constraints: 1 << 14,
            num_public: 4,
        };
        let hash = HashConfig::of_suite::<GlP2>();
        let ext = Extension::GL3;
        let params = CParams {
            log_blowup: 1,
            foldings: vec![2, 2],
            queries: vec![30, 30],
            pow: CPow::default(),
            cap_height: 1,
            salt: 3,
        };
        let mut dims = dims_for(&shape, &params, ext, &hash).expect("legal");
        let at = |log_domain: usize, degree: usize| CStage {
            log_domain,
            degree,
            rate: degree as f64 / (log_domain as f64).exp2(),
            ..dims.stages[1]
        };
        let bits = ext.modulus_bits();
        for (log_domain, degree, list) in [(16, 20694, 6), (11, 480, 9), (13, 1090, 18)] {
            let r = Radii::of(
                Regime::ProvenJb,
                FoldBound::Bcgm26,
                &at(log_domain, degree),
                3,
                bits,
            );
            assert!(r.in_range);
            assert_eq!(r.list_floor, list, "2^{log_domain}, {degree}");
            assert!((r.list_log2 - (list as f64).log2()).abs() < 1e-12);
        }
        dims.stages[1] = at(16, 20694);
        let terms = Config::new(&dims).terms(Regime::ProvenJb, FoldBound::Bcgm26, 3);
        let ood = terms
            .iter()
            .find(|t| t.label == STAGE_OOD_LABEL)
            .expect("an out-of-domain term");
        let b = bits as f64;
        let e_ood = (((dims.stages[0].degree - 1) as f64).log2() - b).max(-(b.exp2() - 1.0).log2());
        assert_eq!(ood.round, Some(1));
        assert!(
            (ood.bits - (-(15f64.log2() + e_ood))).abs() < 1e-9,
            "{}",
            ood.bits
        );
    }
}
