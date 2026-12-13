//! STIR's parameter search ([`tune_stir`]; the parent module's
//! documentation, *Parameter search*).

use p3_security::proximity::LDR_M_CAP;
use pq_prover_b::Batching;
use pq_prover_b::iopp::stir::{self, MAX_QUERIES, StirParams};
use pq_prover_b::stark::{BParams, PowSites};

use super::{Config, STIR_FOLD_LABEL, assess_stir, context, final_bits};
use crate::composition::required_algebraic_bits;
use crate::hash::HashConfig;
use crate::prover_b::{self, Instance, IoppChoice, ZkShape};
use crate::regimes::{Report, TuneTarget};
use crate::{Error, Extension, Grinding, JbBound, Regime};

/// What [`tune_stir`] searches over: A's [`TuneTarget`] (regime, blowup,
/// STIR's `log_folding` as `log_folding_factor` and `log_final_len` as
/// `log_final_poly_len`, cap, query proof of work, the grinding cap of the
/// other sites) with STIR's first fold and B's batching.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BStirTuneTarget {
    /// The regime and the shape but the queries, `s` and the grinding.
    pub base: TuneTarget,
    /// `log2 k_0`, STIR's first fold.
    pub log_first_folding: usize,
    /// How the constraint combination and the DEEP batch draw their
    /// coefficients.
    pub batching: Batching,
}

/// The outcome of [`tune_stir`].
#[derive(Clone, Debug, PartialEq)]
pub enum BTunedStir {
    /// The configuration found ([`crate::prover_b_stir`], *Parameter
    /// search*), which composes to
    /// 128 bits in the target regime within the leakage budget and the salt
    /// rule; `report` is [`assess_stir`]'s.
    Feasible {
        /// The shared parameters (`num_queries` is `t_0`).
        params: BParams,
        /// STIR's.
        stir: StirParams,
        /// Its report in the target regime.
        report: Box<Report>,
    },
    /// No configuration within the caps composes to 128 bits with zero
    /// knowledge, or the prover refuses the shape.
    Infeasible {
        /// Why.
        reason: String,
    },
}

/// The most out-of-domain samples [`tune_stir`] tries.
const MAX_OOD_SAMPLES: usize = 8;

/// What a tuning pass found at one `s` and commit grinding.
#[derive(Clone)]
struct Found {
    stark: Grinding,
    commit: usize,
    t: Vec<usize>,
    /// The honest prover's proof of work ([`Grinding::work`]).
    work: f64,
}

impl Found {
    fn total(&self) -> usize {
        self.t.iter().sum()
    }

    /// Fewer queries, then less work.
    fn beats(&self, other: &Self) -> bool {
        self.total() < other.total() || (self.total() == other.total() && self.work < other.work)
    }
}

/// `⌈r/(−log2 α)⌉`, at least 1: the queries the agreement `alpha` alone
/// needs for `r` bits.
fn queries_alone(alpha: f64, r: f64) -> usize {
    if r <= 0.0 {
        return 1;
    }
    ((r / -alpha.log2()).ceil() as usize).max(1)
}

/// The tuning search of one regime on a context without grinding.
struct Search<'a> {
    c: &'a Config<'a>,
    regime: Regime,
    bound: JbBound,
    required: f64,
    cap: usize,
    query_pow: usize,
    has_logup: bool,
}

impl Search<'_> {
    /// The fewest shift queries of round `i` reaching the target.
    fn shift_queries(
        &self,
        i: usize,
        alpha: f64,
        s: usize,
        m: Option<usize>,
        credit: f64,
    ) -> Option<usize> {
        if alpha.is_nan() || alpha >= 1.0 {
            return None;
        }
        let f = &self.c.folds;
        let d = 1usize.checked_shl(f.folds[i].log_degree as u32)?;
        let most = MAX_QUERIES.min(d.checked_sub(s + 1)?);
        let bits = |t| f.round_bits(self.regime, self.bound, i, alpha, t, s, m, credit);
        let mut t = queries_alone(alpha, self.required - credit);
        while t <= most {
            if bits(t) >= self.required {
                return Some(t);
            }
            // Without the queries' own term: more queries cannot help.
            if f.round_bits(self.regime, self.bound, i, 0.0, t, s, m, credit) < self.required {
                return None;
            }
            t += 1;
        }
        None
    }

    /// Rounds `1, …, M` and the final queries from the input agreement
    /// `alpha`: `t_0, …, t_M`.
    fn rounds(&self, mut alpha: f64, s: usize, commit: usize) -> Result<Vec<usize>, String> {
        let c = self.c;
        let f = &c.folds;
        let (cc, cq) = (c.ctx.credit(commit), c.ctx.credit(self.query_pow));
        let mut t = Vec::with_capacity(f.m() + 1);
        for i in 1..=f.m() {
            let next = self.required - if i < f.m() { cc } else { cq };
            let no_t = || {
                format!(
                    "round {i}: no t_{} with t_{} + s < d_{i} reaches the target (s = {s})",
                    i - 1,
                    i - 1
                )
            };
            let no_ood = || format!("round {i}: the out-of-domain term with s = {s} is short");
            let (m, tp) = if self.regime == Regime::ProvenJb {
                let limit = queries_alone(f.alpha(self.regime, i, Some(usize::MAX)), next);
                let mut best: Option<(usize, usize, usize)> = None;
                for m in 3..=LDR_M_CAP {
                    if f.ood_bits(self.regime, i, Some(m), s) < self.required {
                        break;
                    }
                    let Some(tp) = self.shift_queries(i, alpha, s, Some(m), cc) else {
                        break;
                    };
                    let tn = queries_alone(f.alpha(self.regime, i, Some(m)), next);
                    if best.is_none_or(|(_, b, _)| tp + tn < b) {
                        best = Some((m, tp + tn, tp));
                    }
                    if tn <= limit {
                        break;
                    }
                }
                let (m, _, tp) = best.ok_or_else(|| {
                    if f.ood_bits(self.regime, i, Some(3), s) < self.required {
                        no_ood()
                    } else {
                        no_t()
                    }
                })?;
                (Some(m), tp)
            } else {
                if f.ood_bits(self.regime, i, None, s) < self.required {
                    return Err(no_ood());
                }
                (
                    None,
                    self.shift_queries(i, alpha, s, None, cc).ok_or_else(no_t)?,
                )
            };
            t.push(tp);
            alpha = f.alpha(self.regime, i, m);
        }
        let mut last = queries_alone(alpha, self.required - cq);
        while final_bits(alpha, last, cq) < self.required && last <= MAX_QUERIES {
            last += 1;
        }
        if last > MAX_QUERIES || alpha.is_nan() || alpha >= 1.0 {
            return Err("the final queries reach no target".into());
        }
        t.push(last);
        Ok(t)
    }

    /// The pass at `s` and the commit grinding `commit`: over `m_0` in
    /// proven-JB, the fewest queries, then the least work.
    fn pass(&self, s: usize, commit: usize) -> Result<Found, String> {
        let ctx = &self.c.ctx;
        let cc = ctx.credit(commit);
        let work = |stark: Grinding| {
            Grinding {
                commit_per_round: commit,
                query: self.query_pow,
                ..stark
            }
            .work(self.c.folds.m() + 1, self.has_logup)
        };
        let candidates: Vec<Option<usize>> = match self.regime {
            Regime::ProvenJb => ctx.jb_candidates().map(Some).collect(),
            _ => vec![None],
        };
        let limit = queries_alone(
            (-(ctx_log_blowup(self.c) as f64) / 2.0).exp2(),
            self.required - cc,
        );
        let mut best: Option<Found> = None;
        let mut reason = String::from("no admissible Johnson multiplicity");
        for m0 in candidates {
            let stark =
                match ctx.stark_grinding(self.regime, m0, self.bound, self.cap, self.required) {
                    Ok(g) => g,
                    Err(r) => {
                        reason = r;
                        break;
                    }
                };
            let Some(alpha) = ctx.input_alpha(self.regime, m0) else {
                reason = "the low-degree test's precondition fails".into();
                continue;
            };
            if self.c.folds.fold_bits(self.regime, self.bound, m0, cc) < self.required {
                reason = format!("{STIR_FOLD_LABEL} needs more than {commit} bits of grinding");
                break;
            }
            match self.rounds(alpha, s, commit) {
                Ok(t) => {
                    let found = Found {
                        stark,
                        commit,
                        t,
                        work: work(stark),
                    };
                    if best.as_ref().is_none_or(|b| found.beats(b)) {
                        best = Some(found);
                    }
                }
                Err(r) => reason = r,
            }
            if queries_alone(alpha, self.required - cc) <= limit {
                break;
            }
        }
        best.ok_or(reason)
    }

    /// The smallest `s` with a pass, at the commit grinding with the
    /// fewest queries, then the least.
    fn run(&self) -> Result<(usize, Found), String> {
        let d_min = self.c.folds.folds[1..]
            .iter()
            .map(|f| f.log_degree)
            .min()
            .unwrap_or(0);
        let (mut first, mut last) = (None, None);
        for s in 0..=MAX_OOD_SAMPLES {
            // t_{i−1} ≥ 1 and t_{i−1} + s < d_i.
            if 1usize.checked_shl(d_min as u32).is_some_and(|d| s + 1 >= d) {
                break;
            }
            let mut best: Option<Found> = None;
            for commit in (0..=self.cap).rev() {
                match self.pass(s, commit) {
                    Ok(found) => {
                        if best.as_ref().is_some_and(|b| found.total() > b.total()) {
                            break;
                        }
                        if best.as_ref().is_none_or(|b| found.beats(b)) {
                            best = Some(found);
                        }
                    }
                    Err(r) => {
                        if best.is_none() {
                            first.get_or_insert_with(|| r.clone());
                            last = Some((s, r));
                        }
                        break;
                    }
                }
            }
            if let Some(found) = best {
                return Ok((s, found));
            }
            // List size 1: no out-of-domain term, and samples only add
            // counts.
            if self.regime != Regime::ProvenJb {
                break;
            }
        }
        Err(match (first, last) {
            (Some(first), Some((s, last))) if last != first => {
                format!("{first}; with s up to {s}: {last}")
            }
            (Some(first), _) => first,
            _ => "no round can reach the target".into(),
        })
    }
}

/// `log2(1/ρ_0)`.
fn ctx_log_blowup(c: &Config<'_>) -> usize {
    c.folds.log_inv_rate(0)
}

/// The fewest queries composing to 128 bits in `target.base.regime`
/// ([`crate::prover_b_stir`], *Parameter search*), with B's shape at the `t_0`
/// found (the chunks and the batch grow with `n_D`), the leakage budget and
/// the salt rule required; confirmed by [`assess_stir`].
///
/// # Errors
///
/// [`Error::NoHashTerm`] for a hash configuration without a hash term or
/// over another field. A configuration the prover refuses is
/// [`BTunedStir::Infeasible`], with the refusal as its reason.
pub fn tune_stir(
    instance: &Instance,
    target: &BStirTuneTarget,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<BTunedStir, Error> {
    let t = &target.base;
    let hash_term = prover_b::hash_term(hash, ext)?;
    let infeasible = |reason: String| Ok(BTunedStir::Infeasible { reason });
    let required = required_algebraic_bits(&hash_term);
    if !required.is_finite() {
        return infeasible(format!(
            "the hash term alone composes below 128 bits ({:.2} bits, {})",
            hash_term.bits, hash_term.binding
        ));
    }
    let log_degree = instance.log_degree();
    let m = stir::rounds(
        log_degree + t.log_blowup,
        log_degree,
        &StirParams {
            log_first_folding: target.log_first_folding,
            log_folding: t.log_folding_factor,
            log_final_len: t.log_final_poly_len,
            ood_samples: 0,
            round_queries: Vec::new(),
        },
    )
    .len()
    .saturating_sub(1);
    let at = |q: usize, pow: PowSites| BParams {
        log_blowup: t.log_blowup,
        num_queries: q,
        pow,
        batching: target.batching,
        cap_height: t.cap_height,
        salt_elems: zk.salt_elems,
    };
    let stir_at = |s: usize, rest: Vec<usize>| StirParams {
        log_first_folding: target.log_first_folding,
        log_folding: t.log_folding_factor,
        log_final_len: t.log_final_poly_len,
        ood_samples: s,
        round_queries: rest,
    };
    let raw_pow = PowSites {
        query: t.query_pow,
        ..PowSites::default()
    };
    let cap = t.max_grinding.min(ext.field.max_pow_bits());
    // The search at the shape of t_0 = q, until t_0 is the shape's. The
    // fixed point is sought for at most 8 searches; if it is not reached,
    // the last search's result is kept, which may not be the fewest
    // queries. That is fail-closed: the configuration kept is assessed
    // again below (`assess_stir` at its own shape) and refused unless it
    // reaches the target.
    let mut q = 1;
    let mut found = None;
    for _ in 0..8 {
        let params = at(q, PowSites::default());
        let (c, _, _) = match context(instance, &params, &stir_at(0, vec![1; m]), ext, hash) {
            Ok(x) => x,
            Err(Error::InvalidShape(why)) => return infeasible(why),
            Err(e) => return Err(e),
        };
        let search = Search {
            c: &c,
            regime: t.regime,
            bound: JbBound::for_field(ext.field),
            required,
            cap,
            query_pow: t.query_pow,
            has_logup: instance.logup.is_some(),
        };
        let (s, f) = match search.run() {
            Ok(x) => x,
            Err(reason) => return infeasible(reason),
        };
        let done = f.t[0] == q;
        q = f.t[0];
        found = Some((s, f));
        if done {
            break;
        }
    }
    let (s, f) = found.expect("at least one search");
    let params = at(
        f.t[0],
        PowSites {
            lookup: f.stark.lookup,
            ood: f.stark.ood,
            batch: f.stark.batch,
            commit: f.commit,
            ..raw_pow
        },
    );
    let stir = stir_at(s, f.t[1..].to_vec());
    let dims = match instance.dims_for(&params, &IoppChoice::Stir(stir.clone()), ext) {
        Ok(d) => d,
        Err(e) => return infeasible(e.to_string()),
    };
    if !dims.budget_ok {
        return infeasible(format!(
            "the leakage budget: t_0 = {} queries open n_D = {} input points, masks of \
             2·(k + n_D) = {} coefficients exceed |H| = {}",
            f.t[0],
            dims.revealed,
            dims.trace_mask,
            1usize << instance.log_h
        ));
    }
    if !dims.salts_ok {
        return infeasible(format!(
            "the salt rule: {} salt elements for {} leaves",
            zk.salt_elems, dims.private_leaves
        ));
    }
    let report = match assess_stir(instance, &params, &stir, ext, hash) {
        Ok(r) => r
            .into_iter()
            .find(|r| r.regime == t.regime)
            .expect("a report per regime"),
        Err(e) => return infeasible(e.to_string()),
    };
    if !report.passes_128 || !report.zk.passes_128 {
        return infeasible(format!(
            "the tuned configuration does not confirm: {:.4} composed bits ({}), zero \
             knowledge {:.2} bits",
            report.composed_bits, report.binding_term, report.zk.total
        ));
    }
    Ok(BTunedStir::Feasible {
        params,
        stir,
        report: Box::new(report),
    })
}
