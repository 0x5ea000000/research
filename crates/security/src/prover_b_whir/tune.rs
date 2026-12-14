//! WHIR's parameter search ([`tune_whir`]; the parent module's
//! documentation, *Parameter search*).

use p3_security::proximity::LDR_M_CAP;
use pq_prover_b::Batching;
use pq_prover_b::iopp::whir::{self, MAX_QUERIES, WhirParams};
use pq_prover_b::stark::{BParams, PowSites};

use super::{Config, FoldBound, WHIR_FOLD_LABEL, assess_whir, context, final_bits};
use crate::composition::required_algebraic_bits;
use crate::hash::HashConfig;
use crate::prover_b::{self, Instance, IoppChoice, ZkShape};
use crate::regimes::{Report, TuneTarget};
use crate::{Error, Extension, Grinding, JbBound, Regime};

/// What [`tune_whir`] searches over: A's [`TuneTarget`] (regime, blowup,
/// WHIR's `log_folding` as `log_folding_factor` and `log_final_len` as
/// `log_final_poly_len`, cap, query proof of work, the grinding cap of the
/// other sites) with WHIR's first fold and B's batching.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BWhirTuneTarget {
    /// The regime and the shape but the queries, `s` and the grinding.
    pub base: TuneTarget,
    /// `k_0`, WHIR's first fold.
    pub log_first_folding: usize,
    /// How the constraint combination and the DEEP batch draw their
    /// coefficients.
    pub batching: Batching,
}

/// The outcome of [`tune_whir`].
#[derive(Clone, Debug, PartialEq)]
pub enum BTunedWhir {
    /// The configuration found ([`crate::prover_b_whir`], *Parameter
    /// search*), which composes to 128 bits in the target regime within the
    /// leakage budget and the salt rule; `report` is [`assess_whir`]'s.
    Feasible {
        /// The shared parameters (`num_queries` is `t_0`).
        params: BParams,
        /// WHIR's.
        whir: WhirParams,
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

/// The most out-of-domain samples [`tune_whir`] tries.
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
    /// The fewest shift queries of round `i` reaching the target, with
    /// `t_{i−1} + s < 2^{m_i}`.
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
        let d = 1usize.checked_shl(f.rounds[i].log_degree as u32)?;
        let most = MAX_QUERIES.min(d.checked_sub(s + 1)?);
        let bits = |a, t| f.shift_bits(self.regime, i, a, t, s, m, credit);
        let mut t = queries_alone(alpha, self.required - credit);
        while t <= most {
            if bits(alpha, t) >= self.required {
                return Some(t);
            }
            // Without the queries' own term: more queries cannot help.
            if bits(0.0, t) < self.required {
                return None;
            }
            t += 1;
        }
        None
    }

    /// Rounds `1, …, M − 1` and the final queries from the input agreement
    /// `alpha`: `t_0, …, t_{M−1}`.
    fn rounds(&self, mut alpha: f64, s: usize, commit: usize) -> Result<Vec<usize>, String> {
        let c = self.c;
        let f = &c.folds;
        let (cc, cq) = (c.ctx.credit(commit), c.ctx.credit(self.query_pow));
        let fold_ok = |i: usize, m: Option<usize>| {
            f.fold_bits(
                self.regime,
                FoldBound::Bcgm26,
                i,
                m,
                f.alpha(self.regime, i, m),
                cc,
            ) >= self.required
        };
        let mut t = Vec::with_capacity(f.m());
        for i in 1..f.m() {
            let next = self.required - if i + 1 < f.m() { cc } else { cq };
            let no_t = || {
                format!(
                    "round {i}: no t_{} with t_{} + s < 2^m_{i} reaches the target (s = {s})",
                    i - 1,
                    i - 1
                )
            };
            let no_ood = || format!("round {i}: the out-of-domain term with s = {s} is short");
            let no_fold = || {
                format!("round {i}: {WHIR_FOLD_LABEL} needs more than {commit} bits of grinding")
            };
            let (m, tp) = if self.regime == Regime::ProvenJb {
                let limit = queries_alone(f.alpha(self.regime, i, Some(usize::MAX)), next);
                let mut best: Option<(usize, usize, usize)> = None;
                for m in 3..=LDR_M_CAP {
                    if f.ood_bits(self.regime, i, Some(m), s) < self.required
                        || !fold_ok(i, Some(m))
                    {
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
                    } else if !fold_ok(i, Some(3)) {
                        no_fold()
                    } else {
                        no_t()
                    }
                })?;
                (Some(m), tp)
            } else {
                if f.ood_bits(self.regime, i, None, s) < self.required {
                    return Err(no_ood());
                }
                if !fold_ok(i, None) {
                    return Err(no_fold());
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
        let f = &self.c.folds;
        let cc = ctx.credit(commit);
        let work = |stark: Grinding| {
            Grinding {
                commit_per_round: commit,
                query: self.query_pow,
                ..stark
            }
            .work(f.commit_sites(), self.has_logup)
        };
        let candidates: Vec<Option<usize>> = match self.regime {
            Regime::ProvenJb => ctx.jb_candidates().map(Some).collect(),
            _ => vec![None],
        };
        let limit = queries_alone(
            (-(f.log_inv_rate(0) as f64) / 2.0).exp2(),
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
            if f.fold_bits(self.regime, FoldBound::Bcgm26, 0, m0, alpha, cc) < self.required {
                reason = format!("{WHIR_FOLD_LABEL} needs more than {commit} bits of grinding");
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

    /// The smallest `s ≥ 1` with a pass, at the commit grinding with the
    /// fewest queries, then the least.
    fn run(&self) -> Result<(usize, Found), String> {
        let d_min = self.c.folds.rounds[1..].iter().map(|r| r.log_degree).min();
        let (mut first, mut last) = (None, None);
        for s in 1..=MAX_OOD_SAMPLES {
            // t_{i−1} ≥ 1 and t_{i−1} + s < 2^{m_i}.
            if d_min.is_some_and(|d| 1usize.checked_shl(d as u32).is_some_and(|d| s + 1 >= d)) {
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

/// The fewest queries composing to 128 bits in `target.base.regime`
/// ([`crate::prover_b_whir`], *Parameter search*), with B's shape at the
/// `t_0` found (the chunks and the batch grow with `n_D`), the leakage
/// budget and the salt rule required; confirmed by [`assess_whir`].
///
/// # Errors
///
/// [`Error::NoHashTerm`] for a hash configuration without a hash term or
/// over another field. A configuration the prover refuses is
/// [`BTunedWhir::Infeasible`], with the refusal as its reason.
pub fn tune_whir(
    instance: &Instance,
    target: &BWhirTuneTarget,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<BTunedWhir, Error> {
    let t = &target.base;
    let hash_term = prover_b::hash_term(hash, ext)?;
    let infeasible = |reason: String| Ok(BTunedWhir::Infeasible { reason });
    let required = required_algebraic_bits(&hash_term);
    if !required.is_finite() {
        return infeasible(format!(
            "the hash term alone composes below 128 bits ({:.2} bits, {})",
            hash_term.bits, hash_term.binding
        ));
    }
    let log_degree = instance.log_degree();
    let whir_at = |s: usize, round_queries: Vec<usize>| WhirParams {
        log_first_folding: target.log_first_folding,
        log_folding: t.log_folding_factor,
        log_final_len: t.log_final_poly_len,
        ood_samples: s,
        round_queries,
    };
    let m = whir::rounds(
        log_degree + t.log_blowup,
        log_degree,
        &whir_at(1, Vec::new()),
    )
    .len();
    let at = |q: usize, pow: PowSites| BParams {
        log_blowup: t.log_blowup,
        num_queries: q,
        pow,
        batching: target.batching,
        cap_height: t.cap_height,
        salt_elems: zk.salt_elems,
    };
    let raw_pow = PowSites {
        query: t.query_pow,
        ..PowSites::default()
    };
    let cap = t.max_grinding.min(ext.field.max_pow_bits());
    // The search at the shape of t_0 = q, until t_0 is the shape's, as
    // STIR's (at most 8 searches; the configuration kept is assessed again
    // below and refused unless it reaches the target).
    let mut q = 1;
    let mut found = None;
    for _ in 0..8 {
        let params = at(q, PowSites::default());
        let mut queries = vec![1; m.max(1)];
        queries[0] = q;
        let (c, _, _) = match context(instance, &params, &whir_at(1, queries), ext, hash) {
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
    let whir = whir_at(s, f.t.clone());
    let dims = match instance.dims_for(&params, &IoppChoice::Whir(whir.clone()), ext) {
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
    let report = match assess_whir(instance, &params, &whir, ext, hash) {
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
    Ok(BTunedWhir::Feasible {
        params,
        whir,
        report: Box::new(report),
    })
}
