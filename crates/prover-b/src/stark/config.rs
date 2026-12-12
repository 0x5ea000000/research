//! The configuration-time checks of spec §12.6 and the sizes they derive.

use p3_field::{PrimeField64, TwoAdicField};
use p3_koala_bear::KoalaBear;
use pq_primitives::Suite;

use super::BParams;
use crate::ConfigError;
use crate::arith::quotient;
use crate::arith::{LogUpLayout, Program};
use crate::field::{self, BExt};
use crate::iopp::Iopp;
use crate::transcript::KB_MAX_INDEX_BITS;
use crate::zk::{self, Masks};

/// The sizes a configuration derives (spec §12.6), checked by
/// [`configure`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dims {
    /// `log2 |H|`.
    pub log_n: usize,
    /// `log2 T`, `T = 2·|H|` the tested degree (`log_degree`).
    pub log_t: usize,
    /// `log2 |K|`, the LDE coset.
    pub log_lde: usize,
    /// `log2` of the prover's quotient domain (`≥ K_q + |H|`, `≥ T`).
    pub log_q: usize,
    /// `log2` of the domain the prover evaluates the traces on, the larger of
    /// the quotient domain and `K` (both are prefixes of it, stored order).
    pub log_eval: usize,
    /// The input leaf arity `a`.
    pub arity: usize,
    /// `n_D`, the IOPP's revealed functionals.
    pub revealed: usize,
    /// `h_w`, the trace mask's coefficients.
    pub trace_mask: usize,
    /// `h_q`, a quotient mask's coefficients.
    pub quotient_mask: usize,
    /// `D`, the largest constraint degree.
    pub degree: usize,
    /// `K_q`, a bound on the quotient's coefficients.
    pub quotient_coeffs: usize,
    /// `k̂ = T − h_q`, a chunk's span.
    pub chunk: usize,
    /// `d`, the number of quotient chunks.
    pub chunks: usize,
    /// Every salted leaf of one proof (D4).
    pub private_leaves: u64,
    /// `c' = min(c, log2(|K|/a))`, the caps' height.
    pub cap_height: usize,
}

impl Dims {
    /// `|H|`.
    pub fn n(&self) -> usize {
        1 << self.log_n
    }

    /// `T`.
    pub fn t(&self) -> usize {
        1 << self.log_t
    }

    /// `|K|`.
    pub fn lde(&self) -> usize {
        1 << self.log_lde
    }

    /// `log2` of the input trees' leaf count, `|K|/a`.
    pub fn log_leaves(&self) -> usize {
        self.log_lde - self.arity.trailing_zeros() as usize
    }
}

/// `⌈log2 x⌉`, `x ≥ 1`.
fn ceil_log2(x: usize) -> usize {
    x.next_power_of_two().trailing_zeros() as usize
}

/// Every configuration-time check of spec §12.6 for `program` (with its
/// LogUp `layout`) under `params` and the IOPP `I` with `iopp`, and the
/// sizes they derive. Fails closed: whatever B would not prove with zero
/// knowledge and 128-bit salts is refused here.
///
/// `pq_security::prover_b`'s `Instance::dims` mirrors this function (the budget,
/// `K_q`, the chunks, the salt count and the refusal order) so that the
/// calculator refuses what B refuses; a change here changes it there too.
///
/// # Errors
///
/// A [`ConfigError`] for the first rule that fails.
pub fn configure<S, EF, I>(
    program: &Program<S::F>,
    layout: &LogUpLayout,
    params: &BParams,
    iopp: &I::Params,
) -> Result<Dims, ConfigError>
where
    S: Suite,
    S::F: TwoAdicField,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    field::permitted::<S::F, EF>()?;
    if params.log_blowup == 0 {
        // |K| > T (spec §12.6).
        return Err(ConfigError::Parameter { what: "log_blowup" });
    }
    if params.num_queries == 0 {
        return Err(ConfigError::Parameter {
            what: "num_queries",
        });
    }
    if params.salt_elems == 0 {
        return Err(ConfigError::Parameter { what: "salt_elems" });
    }
    let max = zk::max_pow_bits::<S::F>();
    for (site, bits) in params.pow.sites() {
        if bits > max {
            return Err(ConfigError::PowCap { site, bits, max });
        }
    }
    let two_adicity = S::F::TWO_ADICITY;
    let n = program.height();
    let log_n = n.trailing_zeros() as usize;
    let log_t = log_n + 1;
    let log_lde = log_t + params.log_blowup;
    if log_lde > two_adicity {
        return Err(ConfigError::Domain {
            what: "LDE coset",
            log_size: log_lde,
            max: two_adicity,
        });
    }
    let arity = I::input_leaf_arity(iopp);
    if !arity.is_power_of_two() || arity > 1 << log_lde {
        return Err(ConfigError::Parameter {
            what: "input leaf arity",
        });
    }
    let log_leaves = log_lde - arity.trailing_zeros() as usize;
    if S::F::ORDER_U64 == KoalaBear::ORDER_U64 && log_leaves > KB_MAX_INDEX_BITS {
        return Err(ConfigError::Domain {
            what: "query indices",
            log_size: log_leaves,
            max: KB_MAX_INDEX_BITS,
        });
    }
    I::check(params, iopp, log_t, log_lde)?;

    // The leakage budget (HAK §4.1 eqs. (9), (10)).
    let revealed = I::revealed_functionals(params, iopp, log_t);
    let k = EF::DIMENSION;
    let m = Masks::new(k, revealed).ok_or(ConfigError::LeakageBudget {
        polynomial: "trace",
        needed: usize::MAX,
        available: n,
    })?;
    m.check(n)?;

    // The quotient: K_q coefficients at most, d chunks of span k̂.
    let degree = quotient::quotient_degree(program, layout);
    let quotient_coeffs = (degree * (n + m.trace - 1)).saturating_sub(n - 1).max(1);
    // The quotient domain: at least `K_q + |H|` points, so that the
    // prover's check of the coefficients beyond `K_q` is complete. If the
    // interpolant `q̃` of `N/Z_H` on the domain has fewer than `K_q`
    // coefficients, `N − q̃·Z_H` (degree `< K_q + |H|`, `deg N ≤ K_q + |H| −
    // 1`) vanishes on more points than its degree: `N = q̃·Z_H` and the trace
    // satisfies the constraints. A domain of only `K_q` points (`K_q` a
    // power of two) would check no coefficient. The quotient, and so the
    // proof, does not depend on the domain.
    let log_q = ceil_log2(quotient_coeffs + n).max(log_t);
    if log_q > two_adicity {
        return Err(ConfigError::Domain {
            what: "quotient domain",
            log_size: log_q,
            max: two_adicity,
        });
    }
    let t = 1usize << log_t;
    let chunk = t - m.quotient;
    let chunks = quotient_coeffs.div_ceil(chunk);

    // D4: every salted leaf of one proof.
    let input_trees = 2 + usize::from(layout.num_columns() > 0);
    let mut private_leaves = (input_trees as u64) << log_leaves;
    for leaves in I::tree_leaves(params, iopp, log_t) {
        private_leaves = private_leaves.saturating_add(leaves as u64);
    }
    zk::salt_rule::<S::F>(params.salt_elems, private_leaves)?;

    // LogUp's multiplicities stay below p over the whole trace.
    let weight: u64 = program
        .interactions()
        .iter()
        .map(|i| u64::from(i.count_weight))
        .sum();
    if weight
        .checked_mul(n as u64)
        .is_none_or(|w| w >= S::F::ORDER_U64)
    {
        return Err(ConfigError::LogUpWeight { height: n, weight });
    }

    Ok(Dims {
        log_n,
        log_t,
        log_lde,
        log_q,
        log_eval: log_q.max(log_lde),
        arity,
        revealed,
        trace_mask: m.trace,
        quotient_mask: m.quotient,
        degree,
        quotient_coeffs,
        chunk,
        chunks,
        private_leaves,
        cap_height: params.cap_height.min(log_leaves),
    })
}
