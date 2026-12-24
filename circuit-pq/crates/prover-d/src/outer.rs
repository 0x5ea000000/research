//! The reduction from the constraint system to a linear claim: Spartan's
//! outer and inner sumcheck over the bit matrices, masked by ePrint
//! 2026/391's Construction 12.3 as prover C's (spec §14.6, *The reduction*).
//!
//! 1. The prover sends `µ̃ = Σ_b U^ξ(b)`; `ε ← EF`, `β ← EF^{n+1}`; the
//!    sumcheck of `U^ξ + ε·eq(β, ·)·(F̂_A·F̂_B + F̂_C)`, `F̂_M = M̃z + ξ̄_M·(X_last² +
//!    X_last)`, from `µ̃`: `n + 1` rounds of degree 5 (sent `h_0, h_2, …, h_5`),
//!    challenges `α`, `α_nvar ∉ {0, 1}` by resampling.
//! 2. The prover sends `v_M = F̂_M(α)`, uniform through `ξ̄_M`.
//! 3. `ρ ← EF`; the prover sends `µ̃_in`; `ε_in ← EF`; the sumcheck of
//!    `U^{σ_in} + ε_in·τ·z̃`, `τ(y) = Σ_M ρ^M·M̃(α, y)`, from `µ̃_in + ε_in·(v_A +
//!    ρ·v_B + ρ²·v_C)`: `n + 1` rounds of degree 2 (sent `h_0, h_2`),
//!    challenges `r = (r_0, r')`.
//!
//! Step 3 is prover D's own. Prover C's claim after `v_M` is linear on `z` and
//! goes to the stages as it is; ring switching ([`crate::ring_switch`]) needs
//! an evaluation claim `w̃(r')`, so Spartan's inner sumcheck stays and is
//! masked by a tuple `σ_in` of its own.
//!
//! No round is checked: the zerocheck's last check and the inner one hold
//! unknown masks, so both become a linear claim on the first oracle's
//! auxiliary block ([`Outcome::aux_claim`]), and `w̃(r')` reaches the verifier
//! only through ring switching's masked `ŝ`. The claim is one function,
//! called by the prover and the verifier.

use rand::rngs::StdRng;

use crate::bits::{Bits, LAZY, Table};
use crate::circuit::instance::MatrixEval;
use crate::code::{SplitEq, eq_eval};
use crate::field::{
    EF, K, PAR_MIN, PrimeCharacteristicRing, add_scaled, coord_form, fold, load, par_sum, scale,
    sum_packed,
};
use crate::mask::{Mask, MaskRounds, sent};
use crate::rng;
use crate::stage::{OutOfDraws, bind, next_target, product_round};
use crate::transcript::Transcript;

/// The terms of the outer mask: the zerocheck's rounds have degree 5
/// (`d_r1cs = 6`).
pub const OUTER_TERMS: usize = 5;
/// The terms of the inner mask: rounds of degree 2.
pub const INNER_TERMS: usize = 2;

/// The reduction's masks, all in the first oracle's auxiliary block. Secret,
/// so without `Debug`.
pub(crate) struct Masks {
    /// `ξ̄_A, ξ̄_B, ξ̄_C`, which hide `v_A, v_B, v_C`.
    xi_bar: [EF; 3],
    /// `ξ`, which hides the zerocheck.
    outer: Mask,
    /// `σ_in`, which hides the inner sumcheck.
    inner: Mask,
}

impl Masks {
    /// Drawn in the order `ξ̄`, `ξ`, `σ_in`.
    pub(crate) fn draw(rng: &mut StdRng, nvar: usize) -> Self {
        Self {
            xi_bar: core::array::from_fn(|_| rng::ef(rng)),
            outer: Mask::draw(rng, nvar, OUTER_TERMS),
            inner: Mask::draw(rng, nvar, INNER_TERMS),
        }
    }

    /// The auxiliary block: every element's `K` coordinates, in draw order.
    pub(crate) fn aux_block(&self) -> Vec<K> {
        let mut out: Vec<K> = self.xi_bar.iter().flat_map(|x| x.coefficients()).collect();
        out.extend(self.outer.coords());
        out.extend(self.inner.coords());
        out
    }

    /// The auxiliary block's length for `nvar` variables.
    pub(crate) fn len(nvar: usize) -> usize {
        3 * (3 + (OUTER_TERMS + INNER_TERMS) * (nvar + 1))
    }
}

/// The reduction's messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reduction {
    /// `µ̃`, the outer mask's sum.
    pub outer_mask_sum: EF,
    /// Per outer round, `h_0, h_2, h_3, h_4, h_5`.
    pub outer: Vec<[EF; OUTER_TERMS]>,
    /// `v_A, v_B, v_C`.
    pub values: [EF; 3],
    /// `µ̃_in`, the inner mask's sum.
    pub inner_mask_sum: EF,
    /// Per inner round, `h_0, h_2`.
    pub inner: Vec<[EF; INNER_TERMS]>,
}

/// What both sides know at the end of the reduction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Outcome {
    epsilon: EF,
    beta: Vec<EF>,
    alpha: Vec<EF>,
    /// `ĥ_nvar(α_nvar)`.
    outer_target: EF,
    values: [EF; 3],
    rho: EF,
    epsilon_in: EF,
    /// `r = (r_0, r')`.
    pub(crate) r: Vec<EF>,
    /// The inner sumcheck's last target.
    inner_target: EF,
    /// `τ(r) = Σ_M ρ^M·M̃(α, r)`.
    tau_r: EF,
}

impl Outcome {
    /// `λ·C_out + λ²·C_in` on the auxiliary block, given `z̃(r)`: the form and
    /// its value.
    ///
    /// - `C_out`: `U^ξ(α) = ĥ_nvar(α_nvar) + ε·eq(β, α)·(v_A·v_B + v_C)`, the
    ///   zerocheck's last check with the mask unknown;
    /// - `C_in`: `U^{σ_in}(r) + Π_j r_j·ε_in·(α_nvar² + α_nvar)·(ξ̄_A + ρ·ξ̄_B +
    ///   ρ²·ξ̄_C) = t + ε_in·τ(r)·z̃(r)`, `t` the last target. The inner
    ///   sumcheck's true sum is `v_A + ρ·v_B + ρ²·v_C` less the `ξ̄` term, which
    ///   the verifier cannot remove; a round's check is consumed, so the last
    ///   target is affine in the start with slope `Π_j r_j`, and the offset
    ///   moves into the claim.
    pub(crate) fn aux_claim(&self, z_eval: EF, lambda: EF) -> (Vec<EF>, EF) {
        let [va, vb, vc] = self.values;
        let zerocheck = self.epsilon * eq_eval(&self.beta, &self.alpha) * (va * vb + vc);
        let outer = self.outer_target + zerocheck;
        let inner = self.inner_target + self.epsilon_in * self.tau_r * z_eval;
        let last = self.alpha[self.alpha.len() - 1];
        let product = self.r.iter().fold(EF::ONE, |a, &x| a * x);
        let slope = product * self.epsilon_in * (last * last + last);
        let square = lambda * lambda;
        let mut form: Vec<EF> = [EF::ONE, self.rho, self.rho * self.rho]
            .iter()
            .map(|&w| square * slope * w)
            .collect();
        let mut push = |x: &[EF], terms, weight: EF| {
            form.extend(Mask::form(x, terms).into_iter().map(|c| weight * c));
        };
        push(&self.alpha, OUTER_TERMS, lambda);
        push(&self.r, INNER_TERMS, square);
        (coord_form(&form), lambda * outer + square * inner)
    }
}

fn poly_mul(a: &[EF], b: &[EF]) -> Vec<EF> {
    let mut out = vec![EF::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

/// The start of the inner sumcheck: `µ̃_in + ε_in·(v_A + ρ·v_B + ρ²·v_C)`.
fn inner_start(mask_sum: EF, epsilon: EF, [va, vb, vc]: [EF; 3], rho: EF) -> EF {
    mask_sum + epsilon * (va + rho * vb + rho * rho * vc)
}

/// The challenge of outer round `j`; the last is outside `{0, 1}`.
fn sample_outer(j: usize, nvar: usize, transcript: &mut Transcript) -> Result<EF, OutOfDraws> {
    if j + 1 < nvar {
        Ok(transcript.sample())
    } else {
        transcript.sample_where(|x| x != EF::ZERO && x != EF::ONE)
    }
}

/// The prover, on a satisfying `z` (`2^{n+1}` bits, the ring-switching mask
/// in the witness half's padding, the input half zero from `inputs`) and its
/// `products` `Az, Bz, Cz`; the caller has absorbed the binding and the first
/// oracle.
///
/// # Errors
///
/// [`OutOfDraws`] when the last outer challenge stays in `{0, 1}`.
pub(crate) fn prove(
    matrices: &dyn MatrixEval,
    products: &[Vec<bool>; 3],
    z: &[bool],
    inputs: usize,
    masks: &Masks,
    transcript: &mut Transcript,
) -> Result<(Reduction, Outcome), OutOfDraws> {
    let nvar = z.len().trailing_zeros() as usize;
    let outer_mask_sum = masks.outer.sum();
    transcript.absorb_ef(&[outer_mask_sum]);
    let epsilon = transcript.sample();
    let beta = transcript.sample_vec(nvar);
    let outer = outer_sumcheck(products, &beta, masks, epsilon, outer_mask_sum, transcript)?;
    let last = outer.alpha[outer.alpha.len() - 1];
    let values: [EF; 3] =
        core::array::from_fn(|m| outer.ends[m] + masks.xi_bar[m] * (last * last + last));
    transcript.absorb_ef(&values);
    let rho = transcript.sample();
    let tau = matrices.tau(&outer.alpha, rho);
    let inner_mask_sum = masks.inner.sum();
    transcript.absorb_ef(&[inner_mask_sum]);
    let epsilon_in = transcript.sample();
    let start = inner_start(inner_mask_sum, epsilon_in, values, rho);
    let inner = inner_sumcheck(tau, z, inputs, &masks.inner, epsilon_in, start, transcript);
    let reduction = Reduction {
        outer_mask_sum,
        outer: outer.rounds,
        values,
        inner_mask_sum,
        inner: inner.rounds,
    };
    let outcome = Outcome {
        epsilon,
        beta,
        alpha: outer.alpha,
        outer_target: outer.target,
        values,
        rho,
        epsilon_in,
        r: inner.r,
        inner_target: inner.target,
        tau_r: inner.tau_r,
    };
    Ok((reduction, outcome))
}

/// What the prover's outer sumcheck gives.
struct Outer {
    rounds: Vec<[EF; OUTER_TERMS]>,
    alpha: Vec<EF>,
    target: EF,
    /// `M̃z(α)`, without `ξ̄`.
    ends: [EF; 3],
}

/// The low variables of [`SplitEq`] in the zerocheck: tables that fit the
/// first cache, and a task per value of the others.
const LOG_LO: usize = 10;

/// `Σ_i eq(i)·f(i)` with `eq` split: `f(from, lo)` sums the indices `from..`
/// weighted by the low table `lo`.
fn eq_sum<const N: usize>(eq: &SplitEq, f: impl Fn(usize, &[EF]) -> [EF; N] + Sync) -> [EF; N] {
    par_sum(eq.hi.len(), |h| {
        f(h << eq.log_lo, &eq.lo).map(|x| x * eq.hi[h])
    })
}

/// `q(0)`, `q(1)` and the leading coefficient of `q(X) = Σ_i eq(i)·(A·B +
/// C)(X, i)`, the tables linear in their first variable `X`.
fn zerocheck_round<T: Table + ?Sized>(eq: &SplitEq, [a, b, c]: [&T; 3]) -> [EF; 3] {
    let half = eq.hi.len() << eq.log_lo;
    eq_sum(eq, |from, lo| {
        sum_packed(
            lo.len(),
            |l| {
                let (e, i) = (load(lo, l), from + l);
                let [a0, b0, c0] = [a, b, c].map(|t| t.packed(i));
                let [a1, b1, c1] = [a, b, c].map(|t| t.packed(i + half));
                [
                    e * (a0 * b0 + c0),
                    e * (a1 * b1 + c1),
                    e * ((a0 + a1) * (b0 + b1)),
                ]
            },
            |l| {
                let (e, i) = (lo[l], from + l);
                let [a0, b0, c0] = [a, b, c].map(|t| t.at(i));
                let [a1, b1, c1] = [a, b, c].map(|t| t.at(i + half));
                [
                    e * (a0 * b0 + c0),
                    e * (a1 * b1 + c1),
                    e * ((a0 + a1) * (b0 + b1)),
                ]
            },
        )
    })
}

/// `x` if `bit` is 1, else 0, without a branch.
#[inline(always)]
fn pick(bit: u16, x: EF) -> EF {
    let mask = 0u64.wrapping_sub(u64::from(bit & 1));
    EF::new(x.coefficients().map(|c| K::new(c.to_bits() & mask)))
}

/// [`zerocheck_round`] while no variable is bound: the sums are of bits, and
/// those at 0 and 1 are empty for a satisfying `z`.
fn zerocheck_bits(eq: &SplitEq, [a, b, c]: [&Bits; 3]) -> [EF; 3] {
    let len = a.words.len();
    eq_sum(eq, |from, lo| {
        let mut out = [EF::ZERO; 3];
        for (l, &e) in lo.iter().enumerate() {
            let (s, p) = ((from + l) / len, (from + l) & (len - 1));
            let (a, b, c) = (a.words[p], b.words[p], c.words[p]);
            out[2] += pick(((a ^ a >> 8) & (b ^ b >> 8)) >> s, e);
            let violated = (a & b ^ c) >> s;
            if violated & 0x101 != 0 {
                out[0] += pick(violated, e);
                out[1] += pick(violated >> 8, e);
            }
        }
        out
    })
}

/// The zerocheck of `U^ξ + ε·eq(β, ·)·(F̂_A·F̂_B + F̂_C)` from `µ̃`.
///
/// Round `j < n` factors `eq(β, ·)` as `Π_{l<j} eq(β_l, α_l) · (1 + β_j +
/// X) · eq(β_{>j}, ·)`, so only the products `q(X) = Σ eq(β_{>j}, i)·(A·B +
/// C)(X, i)` are summed (at `X = 0, 1, ∞`). The first [`LAZY`] rounds read
/// `Az, Bz, Cz` as bits ([`Bits`]).
fn outer_sumcheck(
    products: &[Vec<bool>; 3],
    beta: &[EF],
    masks: &Masks,
    epsilon: EF,
    mask_sum: EF,
    transcript: &mut Transcript,
) -> Result<Outer, OutOfDraws> {
    let nvar = beta.len();
    let mut bits: Vec<Bits> = products.iter().map(|t| Bits::new(t)).collect();
    let mut tables: [Vec<EF>; 3] = Default::default();
    let mut prefix = EF::ONE;
    let mut mask = MaskRounds::new(&masks.outer);
    let mut target = mask_sum;
    let (mut rounds, mut alpha) = (Vec::with_capacity(nvar), Vec::with_capacity(nvar));
    for j in 0..nvar {
        let h: Vec<EF> = if j + 1 < nvar {
            let eq = SplitEq::new(&beta[j + 1..], LOG_LO);
            // q(0), q(1) and the leading coefficient.
            let [q0, q1, q2] = match j {
                0 => zerocheck_bits(&eq, [&bits[0], &bits[1], &bits[2]]),
                1..LAZY => zerocheck_round(&eq, [&bits[0], &bits[1], &bits[2]]),
                _ => zerocheck_round(&eq, tables.each_ref().map(|t| &t[..])),
            };
            let q = [q0, q0 + q1 + q2, q2];
            // prefix·(1 + β_j + X)·q(X).
            let mut h = poly_mul(&[prefix * (EF::ONE + beta[j]), prefix], &q);
            h.resize(OUTER_TERMS + 1, EF::ZERO);
            h
        } else {
            // F̂_M(X) = M̃z(α_<, X) + ξ̄_M·(X² + X), degree 5 with eq.
            let f = |m: usize| {
                let (t, xi) = (&tables[m], masks.xi_bar[m]);
                [t[0], t[0] + t[1] + xi, xi]
            };
            let mut g = poly_mul(&f(0), &f(1));
            for (g, c) in g.iter_mut().zip(f(2)) {
                *g += c;
            }
            // eq(β_j, X) = (1 + β_j) + X.
            poly_mul(&[prefix * (EF::ONE + beta[j]), prefix], &g)
        };
        let masked: Vec<EF> = mask
            .round()
            .iter()
            .zip(&h)
            .map(|(&m, &h)| m + epsilon * h)
            .collect();
        let message: [EF; OUTER_TERMS] = sent(&masked).try_into().expect("a round of degree 5");
        transcript.absorb_ef(&message);
        let x = sample_outer(j, nvar, transcript)?;
        target = next_target(&message, target, x);
        match j + 1 {
            ..LAZY => bits.iter_mut().for_each(|t| t.bind(x)),
            LAZY => {
                for (t, bits) in tables.iter_mut().zip(bits.drain(..)) {
                    *t = bits.expand(x);
                }
            }
            _ => tables.iter_mut().for_each(|t| bind(t, x)),
        }
        if j + 1 < nvar {
            prefix *= eq_eval(&beta[j..=j], &[x]);
        }
        mask.fold(x);
        rounds.push(message);
        alpha.push(x);
    }
    Ok(Outer {
        rounds,
        alpha,
        target,
        ends: core::array::from_fn(|m| tables[m][0]),
    })
}

/// What the prover's inner sumcheck gives.
struct Inner {
    rounds: Vec<[EF; INNER_TERMS]>,
    r: Vec<EF>,
    target: EF,
    tau_r: EF,
}

/// The inner sumcheck of `U^{σ_in} + ε_in·τ·z̃` from `start`. The input halves
/// of `z` and `τ` are zero from `inputs`, so round 0 reads only the start of
/// theirs; the first [`LAZY`] rounds read `z` as bits.
fn inner_sumcheck(
    mut tau: Vec<EF>,
    z: &[bool],
    inputs: usize,
    mask: &Mask,
    epsilon: EF,
    start: EF,
    transcript: &mut Transcript,
) -> Inner {
    let nvar = tau.len().trailing_zeros() as usize;
    let mut target = start;
    let mut mask = MaskRounds::new(mask);
    let mut bits = Some(Bits::new(z));
    let mut z_bound: Vec<EF> = Vec::new();
    let half = tau.len() / 2;
    let (tau_in, tau_wit) = tau.split_at_mut(half);
    // The table being bound: the witness half, in place.
    let mut tau = tau_wit;
    let (mut rounds, mut r) = (Vec::with_capacity(nvar), Vec::with_capacity(nvar));
    for j in 0..nvar {
        let [constant, quadratic] = match (&bits, j) {
            (_, 0) => {
                let (z_in, z_wit) = z.split_at(half);
                let mut out = par_sum(half.div_ceil(PAR_MIN), |chunk| {
                    let from = chunk * PAR_MIN;
                    let pairs = z_wit[from..].iter().zip(&tau[from..]).take(PAR_MIN);
                    [
                        EF::ZERO,
                        pairs.map(|(&z, &t)| pick(z.into(), t)).sum::<EF>(),
                    ]
                });
                // (z_in + z)(τ_in + τ) less z·τ, where the input half is not
                // zero.
                for i in 0..inputs {
                    let sum = tau_in[i] + tau[i];
                    out[0] += pick(z_in[i].into(), tau_in[i]);
                    out[1] +=
                        pick((z_in[i] ^ z_wit[i]).into(), sum) + pick(z_wit[i].into(), tau[i]);
                }
                out
            }
            (Some(bits), _) => product_round(tau, bits),
            (None, _) => product_round(tau, &z_bound[..]),
        };
        let u = mask.round();
        let message = [u[0] + epsilon * constant, u[2] + epsilon * quadratic];
        transcript.absorb_ef(&message);
        let x = transcript.sample();
        target = next_target(&message, target, x);
        if j == 0 {
            // τ_in + x·(τ_in + τ).
            scale(tau, x);
            add_scaled(&mut tau[..inputs], EF::ONE + x, &tau_in[..inputs]);
        } else {
            let (lo, hi) = tau.split_at_mut(tau.len() / 2);
            fold(lo, hi, x);
            tau = lo;
        }
        match j + 1 {
            ..LAZY => bits.iter_mut().for_each(|t| t.bind(x)),
            LAZY => z_bound = bits.take().expect("not expanded yet").expand(x),
            _ => bind(&mut z_bound, x),
        }
        mask.fold(x);
        rounds.push(message);
        r.push(x);
    }
    Inner {
        rounds,
        r,
        target,
        tau_r: tau[0],
    }
}

/// The verifier: every round's check is consumed, so nothing is rejected here
/// but a ninth draw of the last outer challenge; the checks move into
/// [`Outcome::aux_claim`] and the stages.
///
/// # Errors
///
/// [`OutOfDraws`].
pub(crate) fn verify(
    matrices: &dyn MatrixEval,
    proof: &Reduction,
    transcript: &mut Transcript,
) -> Result<Outcome, OutOfDraws> {
    let nvar = proof.outer.len();
    transcript.absorb_ef(&[proof.outer_mask_sum]);
    let epsilon = transcript.sample();
    let beta = transcript.sample_vec(nvar);
    let mut outer_target = proof.outer_mask_sum;
    let mut alpha = Vec::with_capacity(nvar);
    for (j, message) in proof.outer.iter().enumerate() {
        transcript.absorb_ef(message);
        let x = sample_outer(j, nvar, transcript)?;
        outer_target = next_target(message, outer_target, x);
        alpha.push(x);
    }
    let values = proof.values;
    transcript.absorb_ef(&values);
    let rho = transcript.sample();
    transcript.absorb_ef(&[proof.inner_mask_sum]);
    let epsilon_in = transcript.sample();
    let mut inner_target = inner_start(proof.inner_mask_sum, epsilon_in, values, rho);
    let mut r = Vec::with_capacity(nvar);
    for message in &proof.inner {
        transcript.absorb_ef(message);
        let x = transcript.sample();
        inner_target = next_target(message, inner_target, x);
        r.push(x);
    }
    let [a, b, c] = matrices.eval(&alpha, &r);
    Ok(Outcome {
        epsilon,
        beta,
        alpha,
        outer_target,
        values,
        rho,
        epsilon_in,
        r,
        inner_target,
        tau_r: a + rho * b + rho * rho * c,
    })
}
