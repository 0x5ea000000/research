//! Prover D's calculator: round-by-round soundness per regime ([`assess`]),
//! the zero-knowledge terms ([`Zk`]), the composition with the hash term and
//! the parameter search ([`tune`]); [`crate::size`] gives the proof size.
//!
//! The term structure is prover C's (`pq-security`'s `prover_c`, spec §14.6;
//! CFW = ePrint 2026/391, theorem numbers as prover C cites them), on prover
//! D's protocol:
//!
//! | Term | Error | Source |
//! |---|---|---|
//! | `d-zerocheck` | `Λ_1·(nvar + 1)/\|EF\|` | CFW Thm 12.2 coordinate 1: `ε`, `β` after `µ̃` |
//! | `d-outer-round` | `Λ_1·5/\|EF\|` | Thm 12.2 coordinate 2, rounds of degree 5 |
//! | `d-outer-last` | `Λ_1·5/(\|EF\| − 2)` | Thm 12.2 coordinate 3, `α_nvar ∉ {0, 1}` |
//! | `d-values-batch` | `Λ_1·2/\|EF\|` | `ρ` on `v_A, v_B, v_C` (`1, ρ, ρ²`); prover D's own |
//! | `d-inner-mask-sum` | `Λ_1/\|EF\|` | `ε_in` after `µ̃_in`, as a stage's mask sum; prover D's own |
//! | `d-inner-round` | `Λ_1·2/\|EF\|` | Spartan's inner sumcheck, degree 2; prover D's own |
//! | `d-ring-switch-batch` | `Λ_1·191/\|EF\|` | DP24 Construction 3.1, 192 row claims by the powers of `ρ_rs` |
//! | `d-claim-batch` | `Λ_1·2/\|EF\|` | `λ` on `⟨A, w'⟩`, `C_out`, `C_in` |
//! | `d-stage-mask-sum` | `Λ_i/\|EF\|` | Thm 9.12 / 8.1 coordinate 1 |
//! | `d-stage-fold` | `max_j (2^{k_i−j}·mca_i + Λ_i·2/\|EF\|)` | Thm 9.12 / 8.1 coordinate 2; Lemma 3.20 |
//! | `d-stage-out-of-domain` | `Λ_{i+1}²/2·max((used_i − 1)/\|EF\|, 1/(\|EF\| − 1))` | Thm 9.12 coordinate 3; Lemma 9.4 |
//! | `d-stage-query` | `(1 − δ_i)^{t_i}`, `pow_i` bits credited | Thm 9.12 / 8.1 last coordinate |
//! | `d-stage-batch` | `Λ_{i+1}·(t_i + 1)/\|EF\|` | Thm 9.12 last coordinate |
//! | `d-base-case` | `mca_n + Λ_n/\|EF\|` | Thm 8.1 coordinate 3 |
//!
//! `|EF| = 2^192` exactly; `z_i` is drawn from `EF \ K`, which changes the
//! out-of-domain denominator by a factor `1 − 2^-128` that no figure shows.
//! A stage proves proximity to `RS[used_i]` on `m_i = 2^{log_row + log_inv_rate}`
//! points, so its rate is `ρ_i = used_i/m_i` and its distance `1 − (used_i −
//! 1)/m_i`, never the padded row's.
//!
//! **Regimes** (prover C's, at the real rate):
//! - proven-UDR: `1 − δ = (1 + ρ + 1/m)/2`, `Λ = 1`, `mca = m/|EF|` (BCIKS20);
//! - proven-JB at multiplicity `m′`: `1 − δ = (1 + 1/(2m′))·√ρ`; the
//!   interleaved list size is the Johnson bound `(α − ρ′)/(α² − ρ′)`, `α = 1
//!   − δ`, `ρ′ = 1 − δ(C)`, which depends on the distance only and so holds
//!   for interleaved codes (prover C takes CFW Lemma 3.18's bound); `mca = (m′ + ½)^7·m²/(3ρ^{3/2})/|EF|` (BCGM26 Thm
//!   9.2, BCIKS20's count);
//! - conjectured: `1 − δ = ρ + ρ·log2(e/ρ)/192` (DG25's random-words
//!   heuristic), `Λ = 1`, `mca = m/|EF|`.
//!
//! **Grinding.** One site per stage, before its query indices ([`crate::
//! transcript::Transcript::grind`]): `g` leading zero bits of a uniform
//! 256-bit BLAKE3 output, credited exactly `g` bits. The 192-bit challenge
//! field leaves every other term far above 129 bits in every named set, so
//! prover C's `pow_zero`, `pow_ood` and `pow_batch` sites do not exist:
//! [`tune`] refuses a configuration where a term without a site falls short.
//!
//! **Composition.** The level is the least term (`algebraic_bits`, with its
//! label), composed with BLAKE3's hash term as prover C composes
//! (`T·2^−alg + T²·2^−257 = 1`, the 256-bit birthday class at 128.5 bits,
//! capped at BLAKE3's 128-bit design level), so a configuration needs 129.0
//! algebraic bits; it passes only at 128.00 composed bits, never rounded.

use crate::config::{DParams, MAX_ATTEMPTS, MAX_DRAWS, Refusal, Shape, Stage, StageParams, stages};

/// `log2 |EF|`.
pub const EF_BITS: f64 = 192.0;
/// The target.
pub const TARGET_BITS: f64 = 128.0;
/// BLAKE3's exponent-2 class: a collision among `T` 256-bit outputs (Merkle
/// leaves and nodes, transcript states) has probability below `T²/2^257`.
pub const HASH_BIRTHDAY_BITS: f64 = 128.5;
/// The algebraic level that composes to 128 bits: `2^{128−alg} + 2^{256−257}
/// ≤ 1`.
pub const REQUIRED_BITS: f64 = 129.0;
/// The most grinding [`tune`] takes at a site.
pub const TUNE_MAX_POW: usize = 16;
/// Proven-JB multiplicities scanned (prover C's ladder, `LDR_M_CAP = 1000`).
pub const JB_MULTIPLICITIES: [usize; 12] = [3, 4, 5, 6, 8, 12, 16, 24, 32, 64, 256, 1000];
/// Attempts and draws per resampled challenge (prover D's restarts).
const ATTEMPTS: f64 = MAX_ATTEMPTS as f64;
const DRAWS: f64 = MAX_DRAWS as f64;

/// A soundness regime.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Regime {
    /// Up to the unique-decoding radius.
    ProvenUdr,
    /// Up to the Johnson bound.
    ProvenJb,
    /// Up to capacity, by a heuristic.
    Conjectured,
}

impl Regime {
    /// Every regime.
    pub const ALL: [Regime; 3] = [Regime::ProvenUdr, Regime::ProvenJb, Regime::Conjectured];

    /// Its name.
    pub fn label(self) -> &'static str {
        match self {
            Regime::ProvenUdr => "proven-UDR",
            Regime::ProvenJb => "proven-JB",
            Regime::Conjectured => "conjectured",
        }
    }
}

/// One round-by-round term.
#[derive(Clone, Debug, PartialEq)]
pub struct Term {
    /// The term's name.
    pub label: &'static str,
    /// Where its error comes from.
    pub source: &'static str,
    /// The stage, from 1; `None` for the reduction.
    pub stage: Option<usize>,
    /// `−log2 ε` plus the grinding credit.
    pub bits: f64,
    /// The grinding bits of its site.
    pub pow: usize,
}

/// The zero-knowledge terms. The encodings' error is 0 (CFW Lemma 3.29,
/// Lemma 9.4, the masks' rank), subject to the open proof obligations that
/// `spec/prover-d.md` lists; what remains is statistical
/// (salts, aborts) and computational (the generators).
#[derive(Clone, Debug, PartialEq)]
pub struct Zk {
    /// `64·salt_elems`.
    pub salt_bits: f64,
    /// `log2 L`, `L = Σ m_i`.
    pub log2_leaves: f64,
    /// `64·salt_elems − log2 L`: `Q_P·q·L/2^{64·salt_elems}` is below 1 for
    /// `Q_P·q` below `2^margin`.
    pub salt_margin: f64,
    /// The salt rule `64·salt_elems ≥ 128 + ⌈log2 L⌉`.
    pub salt_ok: bool,
    /// `−log2` of all [`MAX_ATTEMPTS`] attempts restarting,
    /// the span event at its heuristic `2^-64` per attempt.
    pub abort_bits: f64,
    /// The same without the span event: `α_nvar`, `z_i`, `β_i` only (proven).
    pub abort_proven_bits: f64,
    /// `−log2(2^−margin + 2^−abort)`.
    pub total_bits: f64,
    /// The salt rule holds and `total_bits ≥ 128`.
    pub passes_128: bool,
    /// ChaCha12 generators per attempt, `2n + 2`, under BLAKE3's hedge.
    pub generators: usize,
}

/// The computational assumptions of [`Zk`].
pub const ZK_COMPUTATIONAL: &str = "BLAKE3 derive_key as a PRF (random oracle) over binding, attempt, \
     public values, witness and 32 bytes of OS entropy; each of the 2n + 2 forks a secure ChaCha12 PRG";

/// One regime's assessment of a configuration.
#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    /// The regime.
    pub regime: Regime,
    /// The proven-JB multiplicity.
    pub mult: Option<usize>,
    /// Every term, in protocol order.
    pub terms: Vec<Term>,
    /// The least term.
    pub algebraic_bits: f64,
    /// Its label.
    pub algebraic_label: &'static str,
    /// Its stage.
    pub algebraic_stage: Option<usize>,
    /// Composed with the hash term, capped at 128.
    pub composed_bits: f64,
    /// `algebraic_bits ≥ 129.0` and the zero-knowledge terms pass.
    pub passes_128: bool,
    /// The zero-knowledge terms.
    pub zk: Zk,
}

/// `log2(Σ 2^x)`.
fn log2_sum(xs: &[f64]) -> f64 {
    let hi = xs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    if hi.is_infinite() {
        return hi;
    }
    hi + xs.iter().map(|x| (x - hi).exp2()).sum::<f64>().log2()
}

/// `−log2(Σ 2^−b)`, in the log domain (the abort terms are far below
/// `f64`'s range).
fn sum_bits(bits: &[f64]) -> f64 {
    -log2_sum(&bits.iter().map(|b| -b).collect::<Vec<_>>())
}

/// A stage's proximity data in a regime.
#[derive(Clone, Copy, Debug)]
struct Radii {
    /// `1 − δ_i`.
    alpha: f64,
    /// `log2 Λ_i` of the interleaved code.
    list: f64,
    /// `log2 mca_i`, `|EF|` included.
    mca: f64,
    in_range: bool,
}

fn radii(regime: Regime, st: &Stage, mult: usize) -> Radii {
    let m = (st.log_domain as f64).exp2();
    let rho = st.used as f64 / m;
    let rho_min = (st.used - 1) as f64 / m;
    let alpha = match regime {
        Regime::ProvenUdr => (1.0 + rho + 1.0 / m) / 2.0,
        Regime::ProvenJb => (1.0 + 0.5 / mult as f64) * rho.sqrt(),
        Regime::Conjectured => rho + rho * (std::f64::consts::E / rho).log2() / EF_BITS,
    };
    let distance = 1.0 - rho_min;
    let delta = 1.0 - alpha;
    let mut in_range = alpha < 1.0 && delta > 0.0 && delta < distance;
    let (list, mca) = match regime {
        Regime::ProvenJb => {
            in_range &= alpha * alpha > rho_min;
            let list = ((alpha - rho_min) / (alpha * alpha - rho_min))
                .log2()
                .max(0.0);
            let count =
                7.0 * (mult as f64 + 0.5).log2() + 2.0 * m.log2() - 3f64.log2() - 1.5 * rho.log2();
            (list, count - EF_BITS)
        }
        _ => (0.0, m.log2() - EF_BITS),
    };
    Radii {
        alpha,
        list,
        mca,
        in_range,
    }
}

/// Every term in protocol order; one 0-bit term when a stage's radius is
/// outside `(0, δ(C_i))`.
fn terms(nvar: usize, dims: &[Stage], regime: Regime, mult: usize) -> Vec<Term> {
    let r: Vec<Radii> = dims.iter().map(|s| radii(regime, s, mult)).collect();
    if r.iter().any(|x| !x.in_range) {
        return vec![Term {
            label: "d-proximity-out-of-range",
            source: "δ_i outside (0, δ(C_i))",
            stage: None,
            bits: 0.0,
            pow: 0,
        }];
    }
    let b = EF_BITS;
    let l1 = r[0].list;
    let red = |label, source, num: f64| Term {
        label,
        source,
        stage: None,
        bits: b - l1 - num.log2(),
        pow: 0,
    };
    let mut out = vec![
        red(
            "d-zerocheck",
            "CFW Thm 12.2 coord. 1: eps, beta after mu~ ((nvar + 1)/|EF|)",
            (nvar + 1) as f64,
        ),
        red(
            "d-outer-round",
            "CFW Thm 12.2 coord. 2: outer round of degree 5",
            5.0,
        ),
        // `|EF| − 2` differs from `|EF|` by 2^-191 relatively.
        red(
            "d-outer-last",
            "CFW Thm 12.2 coord. 3: alpha_nvar in EF \\ {0, 1}",
            5.0,
        ),
        red(
            "d-values-batch",
            "rho on v_A, v_B, v_C (1, rho, rho^2); prover D's own",
            2.0,
        ),
        red(
            "d-inner-mask-sum",
            "eps_in after mu~_in; prover D's own (inner sumcheck)",
            1.0,
        ),
        red(
            "d-inner-round",
            "Spartan inner round of degree 2; prover D's own",
            2.0,
        ),
        red(
            "d-ring-switch-batch",
            "DP24 Constr. 3.1: 192 row claims by powers of rho_rs",
            191.0,
        ),
        red(
            "d-claim-batch",
            "lambda on <A, w'>, C_out, C_in (1, lambda, lambda^2)",
            2.0,
        ),
    ];
    let n = dims.len();
    for (i, st) in dims.iter().enumerate() {
        let stage = Some(i + 1);
        let ri = r[i];
        let t = |label, source, eps_log2: f64, pow: usize| Term {
            label,
            source,
            stage,
            bits: -eps_log2 + pow as f64,
            pow,
        };
        out.push(t(
            "d-stage-mask-sum",
            "CFW Thm 9.12 / 8.1 coord. 1",
            ri.list - b,
            0,
        ));
        let fold = (1..=st.log_fold)
            .map(|j| log2_sum(&[(st.log_fold - j) as f64 + ri.mca, ri.list + 2f64.log2() - b]))
            .fold(f64::NEG_INFINITY, f64::max);
        out.push(t(
            "d-stage-fold",
            "CFW Thm 9.12 / 8.1 coord. 2, Lemma 3.20",
            fold,
            0,
        ));
        let query = t(
            "d-stage-query",
            "CFW Thm 9.12 / 8.1 last coord.: (1 - delta)^t",
            st.queries as f64 * ri.alpha.log2(),
            st.pow,
        );
        if i + 1 < n {
            let next = r[i + 1].list;
            let e_ood = (((st.used - 1) as f64).log2() - b).max(-b);
            out.push(t(
                "d-stage-out-of-domain",
                "CFW Thm 9.12 coord. 3, Lemma 9.4 (z in EF \\ K)",
                2.0 * next - 1.0 + e_ood,
                0,
            ));
            out.push(query);
            out.push(t(
                "d-stage-batch",
                "CFW Thm 9.12 last coord.: powers of rho_i up to t + 1",
                next + ((st.queries + 1) as f64).log2() - b,
                0,
            ));
        } else {
            out.push(t(
                "d-base-case",
                "CFW Thm 8.1 coord. 3: gamma_*",
                log2_sum(&[ri.mca, ri.list - b]),
                0,
            ));
            out.push(query);
        }
    }
    out
}

/// The zero-knowledge terms of `dims` with `salt_elems` salt elements.
pub fn zk(dims: &[Stage], salt_elems: usize) -> Zk {
    let leaves: f64 = dims.iter().map(|s| (s.log_domain as f64).exp2()).sum();
    let log2_leaves = leaves.log2();
    let salt_bits = 64.0 * salt_elems as f64;
    let salt_margin = salt_bits - log2_leaves;
    let salt_ok = salt_bits >= TARGET_BITS + log2_leaves.ceil();
    // A restart: `α_nvar ∈ {0, 1}` at every draw (`(2/|EF|)^8`); per code
    // switch `z_i ∈ K` (`(2^-128)^8`) or `β_i = 0` (`|EF|^{-8·r_ood}`).
    let mut events = vec![DRAWS * (EF_BITS - 1.0)];
    for s in &dims[..dims.len() - 1] {
        events.push(DRAWS * (EF_BITS - 64.0));
        events.push(DRAWS * EF_BITS * s.pad as f64);
    }
    let abort_proven_bits = ATTEMPTS * sum_bits(&events);
    // The span event: 256 uniform vectors miss a hyperplane of GF(2)^192
    // with probability below 2^{192−256}; the eq values are not uniform, so
    // this is a heuristic.
    events.push(64.0);
    let abort_bits = ATTEMPTS * sum_bits(&events);
    let total_bits = sum_bits(&[salt_margin, abort_bits]);
    Zk {
        salt_bits,
        log2_leaves,
        salt_margin,
        salt_ok,
        abort_bits,
        abort_proven_bits,
        total_bits,
        passes_128: salt_ok && total_bits >= TARGET_BITS,
        generators: 2 * dims.len() + 2,
    }
}

/// The composed level of `algebraic` bits: the `x` with `2^{x−alg} +
/// 2^{2x−257} = 1`, capped at 128.
pub fn composed_bits(algebraic: f64) -> f64 {
    // `u = 2^x` solves `c·u² + a·u = 1`; the stable root is `2/(a + √(a² + 4c))`.
    let a = (-algebraic).exp2();
    let c = (-2.0 * HASH_BIRTHDAY_BITS).exp2();
    (2.0 / (a + (a * a + 4.0 * c).sqrt()))
        .log2()
        .min(TARGET_BITS)
}

fn report(nvar: usize, dims: &[Stage], salt_elems: usize, regime: Regime, mult: usize) -> Report {
    let terms = terms(nvar, dims, regime, mult);
    let weakest = terms
        .iter()
        .min_by(|a, b| a.bits.total_cmp(&b.bits))
        .expect("a term");
    let (algebraic_bits, algebraic_label, algebraic_stage) =
        (weakest.bits, weakest.label, weakest.stage);
    let zk = zk(dims, salt_elems);
    Report {
        regime,
        mult: (regime == Regime::ProvenJb).then_some(mult),
        algebraic_bits,
        algebraic_label,
        algebraic_stage,
        composed_bits: composed_bits(algebraic_bits),
        passes_128: algebraic_bits >= REQUIRED_BITS && zk.passes_128,
        zk,
        terms,
    }
}

/// `params` on `shape` in `regime`, proven-JB at the multiplicity with the
/// best algebraic level (the largest among equals).
///
/// # Errors
///
/// A [`Refusal`] of the parameters.
pub fn assess(shape: &Shape, params: &DParams, regime: Regime) -> Result<Report, Refusal> {
    let dims = stages(shape.message_len(), params)?;
    let mults: &[usize] = if regime == Regime::ProvenJb {
        &JB_MULTIPLICITIES
    } else {
        &[0]
    };
    Ok(mults
        .iter()
        .map(|&m| report(shape.nvar(), &dims, params.salt_elems, regime, m))
        .reduce(|a, b| {
            if b.algebraic_bits >= a.algebraic_bits {
                b
            } else {
                a
            }
        })
        .expect("a multiplicity"))
}

/// The search grid of [`tune`]. The default's rates stop at `2^-7`, prover
/// C's largest blowup (128): beyond it the conjectured rows shrink by a few
/// KB while the first oracle's encoding grows past `2^20` points.
#[derive(Clone, Debug)]
pub struct Grid {
    /// The stage counts.
    pub stages: core::ops::RangeInclusive<usize>,
    /// The foldings `k_i`.
    pub foldings: core::ops::RangeInclusive<usize>,
    /// `log2(1/rate)`, one for every stage.
    pub log_inv_rates: core::ops::RangeInclusive<usize>,
}

impl Default for Grid {
    fn default() -> Grid {
        Grid {
            stages: 1..=4,
            foldings: 1..=8,
            log_inv_rates: 1..=7,
        }
    }
}

/// The salt elements every configuration of [`tune`] takes: 192 bits.
pub const SALT_ELEMS: usize = 3;

/// The least queries per stage reaching [`REQUIRED_BITS`] at
/// [`TUNE_MAX_POW`] bits of query grinding, then the least grinding, for the
/// foldings `ks` at `log_inv_rate` and multiplicity `mult`; `None` if some
/// term without a site falls short.
fn solve(
    shape: &Shape,
    ks: &[usize],
    log_inv_rate: usize,
    regime: Regime,
    mult: usize,
) -> Option<DParams> {
    let mut params = DParams {
        stages: ks
            .iter()
            .map(|&log_fold| StageParams {
                log_fold,
                log_inv_rate,
                queries: 1,
                pow: 0,
            })
            .collect(),
        salt_elems: SALT_ELEMS,
    };
    // The queries change the rows and so the rates: a fixpoint, confirmed below.
    for _ in 0..8 {
        let d = stages(shape.message_len(), &params).ok()?;
        let mut changed = false;
        for (s, st) in params.stages.iter_mut().zip(&d) {
            let r = radii(regime, st, mult);
            if !r.in_range {
                return None;
            }
            let per = -r.alpha.log2();
            let mut t = (((REQUIRED_BITS - TUNE_MAX_POW as f64) / per).ceil() as usize).max(1);
            while t as f64 * per + (TUNE_MAX_POW as f64) < REQUIRED_BITS {
                t += 1;
            }
            changed |= s.queries != t;
            s.queries = t;
        }
        if !changed {
            break;
        }
    }
    let d = stages(shape.message_len(), &params).ok()?;
    for (s, st) in params.stages.iter_mut().zip(&d) {
        let per = -radii(regime, st, mult).alpha.log2();
        s.pow = (0..=TUNE_MAX_POW).find(|&g| s.queries as f64 * per + g as f64 >= REQUIRED_BITS)?;
    }
    Some(params)
}

/// The foldings of `n` stages in `range`.
fn folding_vectors(n: usize, range: &core::ops::RangeInclusive<usize>) -> Vec<Vec<usize>> {
    (0..n).fold(vec![vec![]], |acc, _| {
        acc.into_iter()
            .flat_map(|v| range.clone().map(move |k| [v.clone(), vec![k]].concat()))
            .collect()
    })
}

/// A configuration [`tune`] found, with its report and expected bytes.
#[derive(Clone, Debug)]
pub struct Tuned {
    /// The parameters.
    pub params: DParams,
    /// Their assessment.
    pub report: Report,
    /// The expected proof size.
    pub bytes: f64,
}

/// The configuration of `shape` with the fewest expected bytes that reaches
/// 128 composed bits in `regime` with zero knowledge, over `grid` (one rate
/// for every stage, as prover C), proven-JB over [`JB_MULTIPLICITIES`]; each
/// candidate is confirmed by its own report, never claimed.
pub fn tune(shape: &Shape, regime: Regime, grid: &Grid) -> Option<Tuned> {
    let mults: &[usize] = if regime == Regime::ProvenJb {
        &JB_MULTIPLICITIES
    } else {
        &[0]
    };
    let mut best: Option<Tuned> = None;
    for log_inv_rate in grid.log_inv_rates.clone() {
        for n in grid.stages.clone() {
            for ks in folding_vectors(n, &grid.foldings) {
                for &mult in mults {
                    let Some(params) = solve(shape, &ks, log_inv_rate, regime, mult) else {
                        continue;
                    };
                    let Ok(d) = stages(shape.message_len(), &params) else {
                        continue;
                    };
                    let r = report(shape.nvar(), &d, params.salt_elems, regime, mult);
                    if !r.passes_128 {
                        continue;
                    }
                    let bytes = crate::size::expected(shape.nvar(), &d, params.salt_elems).total;
                    if best.as_ref().is_none_or(|b| bytes < b.bytes) {
                        best = Some(Tuned {
                            params,
                            report: r,
                            bytes,
                        });
                    }
                }
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn composition_needs_129_algebraic_bits() {
        assert_eq!(composed_bits(129.0), 128.0);
        assert!(composed_bits(128.999) < 128.0);
        assert!(composed_bits(200.0) == 128.0);
        // Without the hash term the level would be the algebraic one.
        assert!((composed_bits(100.0) - 100.0).abs() < 1e-6);
    }

    /// The Johnson list size stays below `(m′ + ½)/√ρ`, the usual
    /// loose bound.
    #[test]
    fn johnson_list_is_below_the_loose_bound() {
        let st = Stage {
            log_fold: 4,
            queries: 30,
            slots: 2,
            data: 200,
            used: 232,
            log_row: 8,
            log_domain: 13,
            pad: 0,
            pow: 0,
        };
        for m in JB_MULTIPLICITIES {
            let r = radii(Regime::ProvenJb, &st, m);
            let rho = 232.0 / 8192.0f64;
            assert!(r.list <= ((m as f64 + 0.5) / rho.sqrt()).log2(), "m′ = {m}");
        }
    }
}
