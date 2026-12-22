//! The reduction from the constraint system to a linear claim on the first
//! oracle (spec §14.6, *The reduction*; ePrint 2026/391, Construction 12.3
//! with `d_r1cs = 6`): a sumcheck of `nvar = log_witness + 1` rounds for
//! `Az ∘ Bz = Cz`, hidden by the outer mask `ξ`, then the three values `v_M`,
//! hidden by the inner masks `ξ̄_M`, and their batching with the matrices'
//! columns.
//!
//! Variable `nvar` selects the half of `z` (or of the rows) and is bound
//! last, the variables before it are the position in the half, most
//! significant bit first. The sumcheck's tables are therefore kept with the
//! two halves interleaved: entry `2·i + h` is that of position `i` in half
//! `h`, and every round binds the table's leading bit.
//!
//! The claim is one function, [`claim`], called by the prover and the
//! verifier.

use p3_field::{Algebra, BasedVectorSpace, Field, PrimeField64, TwoAdicField};
use pq_circuit::R1cs;
use pq_primitives::Suite;
use pq_prover::ProofRng;
use pq_prover_b::Transcript;
use pq_prover_b::field::BExt;

use crate::code::eq_table;
use crate::config::{D_R1CS, Dims};
use crate::hooks::Hooks;
use crate::rng::draw;
use crate::stage::{Claim, LinearForm, OutOfDraws, bind, resample, sum_blocks};

/// The terms `ŝ_e·pow_e` of the outer mask polynomial, and the coefficients
/// sent of a round polynomial.
pub(crate) const TERMS: usize = D_R1CS - 1;

/// The masks of the reduction (spec §14.6, *The first oracle*). Secret, so
/// without `Debug`.
pub(crate) struct Masks<EF> {
    /// `ξ̄_A`, `ξ̄_B`, `ξ̄_C`.
    inner: [EF; 3],
    /// `ξ_{u,e}`, `u = 0, …, nvar`.
    outer: Vec<[EF; TERMS]>,
}

impl<EF: Field> Masks<EF> {
    /// Fresh masks, drawn in the order `ξ̄_A`, `ξ̄_B`, `ξ̄_C`, then `ξ_{u,e}`
    /// by `(u, e)`.
    pub(crate) fn draw<S: Suite>(rng: &mut ProofRng<S>, log_witness: usize) -> Self
    where
        EF: BasedVectorSpace<S::F>,
    {
        let inner: Vec<EF> = draw(rng, 3);
        let outer: Vec<EF> = draw(rng, TERMS * (log_witness + 2));
        Self {
            inner: [inner[0], inner[1], inner[2]],
            outer: outer
                .chunks_exact(TERMS)
                .map(|c| core::array::from_fn(|e| c[e]))
                .collect(),
        }
    }

    /// The inner masks set to zero: no mask on the values `v_M` (feature
    /// `test-config`), to show what a zero-knowledge test catches.
    #[cfg(feature = "test-config")]
    pub(crate) fn zero_inner(&mut self) {
        self.inner = [EF::ZERO; 3];
    }

    /// The outer mask set to zero: no mask on the sumcheck's messages
    /// (feature `test-config`).
    #[cfg(feature = "test-config")]
    pub(crate) fn zero_outer(&mut self) {
        self.outer.iter_mut().for_each(|x| *x = [EF::ZERO; TERMS]);
    }

    /// The first oracle's auxiliary block of `len` coordinates: the masks'
    /// coordinates in the order of [`Self::draw`], then zeros.
    ///
    /// # Panics
    ///
    /// If they do not fit ([`Dims::new`] refuses such a configuration).
    pub(crate) fn aux_block<F: Field>(&self, len: usize) -> Vec<F>
    where
        EF: BasedVectorSpace<F>,
    {
        let masks = self.inner.iter().chain(self.outer.as_flattened());
        let mut out: Vec<F> = masks
            .flat_map(|x| x.as_basis_coefficients_slice().iter().copied())
            .collect();
        assert!(out.len() <= len, "the auxiliary block holds the masks");
        out.resize(len, F::ZERO);
        out
    }
}

/// The outer mask polynomial `U^ξ = Σ_e ŝ_e·pow_e` through the sumcheck's
/// rounds. With `X_1, …, X_{j−1}` bound, the monomial `X_{u+1}···X_nvar` of
/// `ŝ_e` holds the current variable `X_j` iff `u < j`, and its sums over the
/// Boolean values of the later variables have closed forms.
struct OuterRounds<'a, EF> {
    outer: &'a [[EF; TERMS]],
    /// `j`, the variable of the next round.
    current: usize,
    /// `Σ_{u<j} ξ_{u,e}·α_{u+1}···α_{j−1}`: what multiplies `X_j···X_nvar`.
    heads: [EF; TERMS],
    /// `Σ_{i<j} α_i^e`.
    powers: [EF; TERMS],
}

impl<'a, EF: Field> OuterRounds<'a, EF> {
    fn new(masks: &'a Masks<EF>) -> Self {
        Self {
            outer: &masks.outer,
            current: 1,
            heads: masks.outer[0],
            powers: [EF::ZERO; TERMS],
        }
    }

    /// Over the monomials without a variable up to `X_from` and all Boolean
    /// values `a` of the variables after it: `Σ_{u≥from} ξ_{u,e}·Σ_a
    /// a_{u+1}···a_nvar` and the same sum with the factor `|a|`, for every
    /// `e`.
    fn tails(outer: &[[EF; TERMS]], from: usize) -> [[EF; 2]; TERMS] {
        let nvar = outer.len() - 1;
        let mut out = [[EF::ZERO; 2]; TERMS];
        for (u, xi) in outer.iter().enumerate().skip(from) {
            // The monomial leaves u − from variables free: 2^(u − from)
            // values, of weight (u − from)/2 on average besides its own
            // nvar − u ones.
            let count = EF::TWO.exp_u64((u - from) as u64);
            let weight = count * (EF::from_usize(nvar - u) + EF::from_usize(u - from).halve());
            for (o, &x) in out.iter_mut().zip(xi) {
                o[0] += x * count;
                o[1] += x * weight;
            }
        }
        out
    }

    /// `µ̃ = Σ_b U^ξ(b)`.
    fn sum(masks: &Masks<EF>) -> EF {
        let tails = Self::tails(&masks.outer, 0);
        tails[0][0] + tails[1..].iter().map(|t| t[1]).sum::<EF>()
    }

    /// The coefficients of `Σ_a U^ξ(α_{<j}, X, a)`.
    fn round(&self) -> [EF; D_R1CS] {
        let left = EF::from_usize(self.outer.len() - 1 - self.current);
        let tails = Self::tails(self.outer, self.current);
        let mut out = [EF::ZERO; D_R1CS];
        out[0] = tails[0][0];
        out[1] = self.heads[0];
        // pow_e = powers_e + X^e + |a|.
        for e in 1..TERMS {
            out[0] += tails[e][0] * self.powers[e] + tails[e][1];
            out[e] += tails[e][0];
            out[1] += self.heads[e] * (self.powers[e] + left);
            out[e + 1] += self.heads[e];
        }
        out
    }

    /// `U^ξ(α)`, once every variable is bound.
    fn value(&self) -> EF {
        let terms = self.heads[1..].iter().zip(&self.powers[1..]);
        self.heads[0] + terms.map(|(&s, &p)| s * p).sum::<EF>()
    }

    /// Binds the current variable to `alpha`.
    fn bind(&mut self, alpha: EF) {
        let mut power = EF::ONE;
        for e in 0..TERMS {
            self.heads[e] = self.heads[e] * alpha + self.outer[self.current][e];
            self.powers[e] += power;
            power *= alpha;
        }
        self.current += 1;
    }
}

/// The messages of the reduction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reduction<F, EF> {
    /// `µ̃`, the sum of the outer mask polynomial.
    pub mask_sum: EF,
    /// The proof-of-work witness before `ε` and `β`.
    pub zero_pow: F,
    /// Per round, the coefficients of degrees 0, 2, 3, 4 and 5; the verifier
    /// recovers that of degree 1 from the round's check.
    pub rounds: Vec<[EF; TERMS]>,
    /// `v_A`, `v_B`, `v_C`.
    pub values: [EF; 3],
    /// The proof-of-work witness before `ρ`.
    pub batch_pow: F,
}

/// Why the reduction's messages are rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rejected {
    /// The proof-of-work witness of the named site.
    Pow(&'static str),
    /// The last challenge needs a ninth draw.
    OutOfDraws,
}

/// The system and its public values.
pub(crate) struct Statement<'a, F> {
    pub(crate) r1cs: &'a R1cs<F>,
    pub(crate) publics: &'a [F],
}

/// The challenges before the round polynomials.
pub(crate) struct Zerocheck<EF> {
    pub(crate) epsilon: EF,
    pub(crate) beta: Vec<EF>,
}

impl<EF: Field> Zerocheck<EF> {
    pub(crate) fn sample<S: Suite>(nvar: usize, transcript: &mut Transcript<S>) -> Self
    where
        EF: BExt<S::F>,
    {
        Self {
            epsilon: transcript.sample_ext(),
            beta: (0..nvar).map(|_| transcript.sample_ext()).collect(),
        }
    }
}

/// Observes a round's coefficients and samples its challenge; the last one
/// is drawn again while it is 0 or 1, where the inner masks vanish.
fn challenge<S: Suite, EF: BExt<S::F>>(
    sent: &[EF; TERMS],
    last: bool,
    transcript: &mut Transcript<S>,
    hooks: &mut Hooks<'_, S::F>,
) -> Result<EF, OutOfDraws> {
    sent.iter().for_each(|c| transcript.observe_ext(c));
    if last {
        resample(
            || hooks.last_draw(transcript.sample_ext()),
            |x: &EF| !x.is_zero() && !x.is_one(),
        )
    } else {
        Ok(transcript.sample_ext())
    }
}

/// The value at `x` of the round polynomial of the coefficients `sent` and
/// the one of degree 1 that `h(0) + h(1) = target` gives.
fn next_target<EF: Field>(sent: &[EF; TERMS], target: EF, x: EF) -> EF {
    let [c0, higher @ ..] = *sent;
    let c1 = target - c0.double() - higher.iter().copied().sum::<EF>();
    let tail = higher.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c);
    c0 + x * (c1 + x * tail)
}

/// The two halves of a table of `2ℓ` rows, interleaved (module
/// documentation).
pub(crate) fn interleave<T: Copy>(table: &[T]) -> Vec<T> {
    let (inputs, variables) = table.split_at(table.len() / 2);
    let pairs = inputs.iter().zip(variables);
    pairs.flat_map(|(&x, &y)| [x, y]).collect()
}

/// `Σ_a w[a]·(A·B − C)(X, a)` for the tables `[A, B, C]`, linear in their
/// leading variable `X`: the coefficients of degrees 0, 1 and 2.
pub(crate) fn product_round<T, EF>(tables: [&[T]; 3], weights: &[EF]) -> [EF; 3]
where
    T: Field,
    EF: Field + Algebra<T>,
{
    let half = weights.len();
    let [(a0, a1), (b0, b1), (c0, c1)] = tables.map(|t| {
        assert_eq!(t.len(), 2 * half, "two entries per weight");
        t.split_at(half)
    });
    let [at_0, at_1, leading] = sum_blocks(half, |range| {
        let mut out = [EF::ZERO; 3];
        for i in range {
            let w = weights[i];
            out[0] += w * (a0[i] * b0[i] - c0[i]);
            out[1] += w * (a1[i] * b1[i] - c1[i]);
            out[2] += w * ((a1[i] - a0[i]) * (b1[i] - b0[i]));
        }
        out
    });
    [at_0, at_1 - at_0 - leading, leading]
}

/// The coefficients of `F̂_A·F̂_B − F̂_C` in the last variable `X`, for tables
/// of two entries and the inner masks: `F̂_M = m_0 + X·(m_1 − m_0) +
/// ξ̄_M·(X² − X)`.
fn last_product<EF: Field>(tables: [&[EF]; 3], inner: &[EF; 3]) -> [EF; 5] {
    let [a, b, c] = core::array::from_fn(|m| {
        let (t, mask) = (tables[m], inner[m]);
        [t[0], t[1] - t[0] - mask, mask]
    });
    let mut out = [EF::ZERO; 5];
    for i in 0..3 {
        for j in 0..3 {
            out[i + j] += a[i] * b[j];
        }
        out[i] -= c[i];
    }
    out
}

/// What the prover's side returns: its messages, and the claim they leave on
/// the first oracle's message.
type Proved<F, EF> = (Reduction<F, EF>, Claim<EF>);

/// The prover's side. `products` are the interleaved tables of `Az`, `Bz` and `Cz`; the
/// transcript has absorbed the first oracle's cap. `T` is the base field but
/// for the cheating prover of the tests.
///
/// # Errors
///
/// [`OutOfDraws`] when every draw of the last challenge was 0 or 1.
pub(crate) fn prove<S, T, EF>(
    dims: &Dims,
    statement: &Statement<'_, S::F>,
    products: &[Vec<T>; 3],
    masks: &Masks<EF>,
    transcript: &mut Transcript<S>,
    hooks: &mut Hooks<'_, S::F>,
) -> Result<Proved<S::F, EF>, OutOfDraws>
where
    S: Suite,
    S::F: TwoAdicField,
    T: Field,
    EF: BExt<S::F> + Algebra<T>,
{
    let nvar = dims.log_witness + 1;
    let (mask_sum, foreseen) = hooks.mask_sum(OuterRounds::sum(masks), dims, products, transcript);
    transcript.observe_ext(&mask_sum);
    let zero_pow = transcript.grind(dims.pow.zero);
    let Zerocheck { epsilon, beta } = Zerocheck::sample(nvar, transcript);
    foreseen.check(transcript, &beta);

    let mut target = mask_sum;
    let mut outer = OuterRounds::new(masks);
    let mut rounds = Vec::with_capacity(nvar);
    let mut alpha: Vec<EF> = Vec::with_capacity(nvar);
    // ε·Π_{i<j} eq(β_i, α_i), and eq(β_{>j}, ·) for the later variables.
    let mut prefix = epsilon;
    let mut weights = eq_table(&beta[1..]);
    // The tables with the earlier variables bound, once there is one.
    let mut bound: Option<[Vec<EF>; 3]> = None;
    for (j, &beta_j) in beta.iter().enumerate() {
        let last = j + 1 == nvar;
        let mut product = [EF::ZERO; 5];
        match &bound {
            None => {
                let tables = products.each_ref().map(|t| &t[..]);
                product[..3].copy_from_slice(&product_round(tables, &weights));
            }
            Some(tables) => {
                let tables = tables.each_ref().map(|t| &t[..]);
                if last {
                    product = last_product(tables, &masks.inner);
                } else {
                    product[..3].copy_from_slice(&product_round(tables, &weights));
                }
            }
        }
        // eq(β_j, X) = (1 − β_j) + (2·β_j − 1)·X.
        let line = [EF::ONE - beta_j, beta_j.double() - EF::ONE];
        let mut h = outer.round();
        for (i, &q) in product.iter().enumerate() {
            h[i] += prefix * line[0] * q;
            h[i + 1] += prefix * line[1] * q;
        }
        let sent = [h[0], h[2], h[3], h[4], h[5]];
        let a = challenge(&sent, last, transcript, hooks)?;
        target = next_target(&sent, target, a);
        prefix *= line[0] + line[1] * a;
        outer.bind(a);
        bound = Some(match &bound {
            None => products.each_ref().map(|t| bind(t, a)),
            Some(tables) => tables.each_ref().map(|t| bind(t, a)),
        });
        if !last {
            let (zero, one) = weights.split_at(weights.len() / 2);
            weights = zero.iter().zip(one).map(|(&x, &y)| x + y).collect();
        }
        rounds.push(sent);
        alpha.push(a);
    }
    let a = alpha[nvar - 1];
    let tables = bound.expect("at least one round");
    let values = core::array::from_fn(|m| tables[m][0] + masks.inner[m] * (a.square() - a));
    let values = hooks.values(values, || [target, outer.value(), prefix]);
    values.iter().for_each(|v| transcript.observe_ext(v));
    let batch_pow = transcript.grind(dims.pow.batch);
    let rho = transcript.sample_ext();
    let zerocheck = Zerocheck { epsilon, beta };
    let claim = claim(dims, statement, &zerocheck, &alpha, target, &values, rho);
    let messages = Reduction {
        mask_sum,
        zero_pow,
        rounds,
        values,
        batch_pow,
    };
    Ok((messages, claim))
}

/// The verifier's side: the claim on the first oracle's message. Each
/// round's check defines its coefficient of degree 1, so only the proofs of
/// work and a ninth draw are rejected here.
///
/// # Panics
///
/// Unless `proof` has `log_witness + 1` rounds (the decoder reads that many)
/// and `statement` its system's number of public values.
pub(crate) fn verify<S, EF>(
    dims: &Dims,
    statement: &Statement<'_, S::F>,
    proof: &Reduction<S::F, EF>,
    transcript: &mut Transcript<S>,
    hooks: &mut Hooks<'_, S::F>,
) -> Result<Claim<EF>, Rejected>
where
    S: Suite,
    S::F: TwoAdicField,
    EF: BExt<S::F>,
{
    let nvar = dims.log_witness + 1;
    assert_eq!(proof.rounds.len(), nvar, "a round per variable");
    transcript.observe_ext(&proof.mask_sum);
    if !transcript.check_pow(dims.pow.zero, proof.zero_pow) {
        return Err(Rejected::Pow("pow_zero"));
    }
    let zerocheck = Zerocheck::sample(nvar, transcript);
    let mut target = proof.mask_sum;
    let mut alpha = Vec::with_capacity(nvar);
    for (j, sent) in proof.rounds.iter().enumerate() {
        let a = challenge(sent, j + 1 == nvar, transcript, hooks)
            .map_err(|OutOfDraws| Rejected::OutOfDraws)?;
        target = next_target(sent, target, a);
        alpha.push(a);
    }
    proof.values.iter().for_each(|v| transcript.observe_ext(v));
    if !transcript.check_pow(dims.pow.batch, proof.batch_pow) {
        return Err(Rejected::Pow("pow_batch"));
    }
    let rho = transcript.sample_ext();
    Ok(claim(
        dims,
        statement,
        &zerocheck,
        &alpha,
        target,
        &proof.values,
        rho,
    ))
}

/// The claim `μ_1 = ⟨c_1, w⟩ + ⟨d_1, masks⟩` on the first oracle's message
/// (step 5): `target` is `ĥ_nvar(α_nvar)`, `values` the `v_M`. It reads the
/// whole constraint system.
fn claim<F, EF>(
    dims: &Dims,
    statement: &Statement<'_, F>,
    Zerocheck { epsilon, beta }: &Zerocheck<EF>,
    alpha: &[EF],
    target: EF,
    values: &[EF; 3],
    rho: EF,
) -> Claim<EF>
where
    F: PrimeField64,
    EF: BExt<F>,
{
    let Statement { r1cs, publics } = statement;
    assert_eq!(publics.len(), r1cs.num_public(), "the public values");
    let zerocheck_power = rho.cube();
    let batching = [EF::ONE, rho, rho.square()];

    // The rows' weights eq(α, ·), the last variable the row's leading bit,
    // and the columns Σ_M ze_M·Mᵀ·weights: those of the input half give
    // Σ_M ze_M·u_M, those of the variables c_1.
    let (&last, position) = alpha.split_last().expect("at least one variable");
    let weights = eq_table(&[&[last], position].concat());
    let mut columns = r1cs.transposed(&weights, batching);
    let main = columns.split_off(columns.len() / 2);
    let public: EF = columns[1..]
        .iter()
        .zip(*publics)
        .map(|(&c, &x)| c * x)
        .sum();
    let inputs = columns[0] + public;

    let eq: EF = beta
        .iter()
        .zip(alpha)
        .map(|(&b, &a)| b * a + (EF::ONE - b) * (EF::ONE - a))
        .product();
    let [a, b, c] = *values;
    let batched = a + rho * b + batching[2] * c;
    let value = batched - inputs + zerocheck_power * (target - *epsilon * (a * b - c) * eq);

    // d_1: one coefficient per mask, spread over its base coordinates.
    let vanishing = last.square() - last;
    let mut forms: Vec<EF> = batching.iter().map(|&x| x * vanishing).collect();
    let mut powers = [EF::ONE; TERMS];
    for (e, p) in powers.iter_mut().enumerate().skip(1) {
        *p = alpha.iter().map(|a| a.exp_u64(e as u64)).sum();
    }
    // ze_s·α_{u+1}···α_nvar, for u from nvar down to 0.
    let mut tail = zerocheck_power;
    let mut tails = vec![tail];
    for &a in alpha.iter().rev() {
        tail *= a;
        tails.push(tail);
    }
    for &tail in tails.iter().rev() {
        forms.extend(powers.map(|p| tail * p));
    }
    let basis: Vec<EF> = (0..EF::DIMENSION)
        .map(|j| EF::from_basis_coefficients_fn(|i| F::from_bool(i == j)))
        .collect();
    let mut aux: Vec<EF> = forms
        .iter()
        .flat_map(|&x| basis.iter().map(move |&theta| x * theta))
        .collect();
    let head = &dims.stages[0];
    aux.resize(head.row.aux << head.log_fold, EF::ZERO);
    Claim {
        form: LinearForm { main, aux },
        value,
    }
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use pq_air::AirSuite;
    use pq_circuit::{Circuit, CircuitBuilder};
    use pq_primitives::{GlP2, KbP2};
    use pq_prover_b::field::{Gl3, Kb5};
    use pq_prover_b::zk::salt_elems;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    use super::*;
    use crate::config::{CParams, PowSites};
    use crate::hooks::Faults;

    fn random<F: PrimeField64, EF: BasedVectorSpace<F>>(r: &mut StdRng) -> EF {
        EF::from_basis_coefficients_fn(|_| F::from_u64(r.random_range(0..F::ORDER_U64)))
    }

    fn masks<F: PrimeField64, EF: BExt<F>>(r: &mut StdRng, nvar: usize) -> Masks<EF> {
        Masks {
            inner: [(); 3].map(|()| random(r)),
            outer: (0..=nvar)
                .map(|_| [(); TERMS].map(|()| random(r)))
                .collect(),
        }
    }

    /// `U^ξ(x)`, by its definition.
    fn outer_at<EF: Field>(masks: &Masks<EF>, x: &[EF]) -> EF {
        (0..TERMS)
            .map(|e| {
                let s: EF = masks
                    .outer
                    .iter()
                    .enumerate()
                    .map(|(u, xi)| xi[e] * x[u..].iter().copied().product::<EF>())
                    .sum();
                let pow: EF = if e == 0 {
                    EF::ONE
                } else {
                    x.iter().map(|x| x.exp_u64(e as u64)).sum()
                };
                s * pow
            })
            .sum()
    }

    /// `eq(x, y)`.
    fn eq<EF: Field>(x: &[EF], y: &[EF]) -> EF {
        let pairs = x.iter().zip(y);
        pairs
            .map(|(&x, &y)| x * y + (EF::ONE - x) * (EF::ONE - y))
            .product()
    }

    /// The points of `{0,1}^n`.
    fn cube<EF: Field>(n: usize) -> Vec<Vec<EF>> {
        (0..1usize << n)
            .map(|b| (0..n).map(|u| EF::from_bool(b >> u & 1 == 1)).collect())
            .collect()
    }

    /// `idx(b)`, the half the last bit and the position's first bit its most
    /// significant.
    fn idx<EF: Field>(b: &[EF]) -> usize {
        let (half, position) = b.split_last().expect("a variable");
        let bits = [&[*half], position].concat();
        bits.iter()
            .fold(0, |acc, x| 2 * acc + usize::from(x.is_one()))
    }

    /// `c = a·b`, `d = c + 5`, `b` and `d` public, and a byte: `log_witness =
    /// 4`, `nvar = 5`.
    fn circuit<S: AirSuite>() -> Circuit<S> {
        let mut b = CircuitBuilder::<S>::new();
        let publics = b.public(2);
        let a = b.witness();
        let c = b.mul(a, publics[0]);
        let d = b.lin(&[(S::F::ONE, c)], S::F::from_u64(5));
        b.assert_eq(d, publics[1]);
        b.range_byte(a);
        b.build()
    }

    struct Run<S: AirSuite, EF> {
        dims: Dims,
        r1cs: R1cs<S::F>,
        publics: Vec<S::F>,
        z: Vec<S::F>,
        masks: Masks<EF>,
    }

    impl<S: AirSuite<F: TwoAdicField>, EF: BExt<S::F>> Run<S, EF> {
        fn new() -> Self {
            let f = S::F::from_u64;
            let r1cs = circuit::<S>().r1cs();
            let publics = vec![f(7), f(26)];
            let assignment = r1cs.assign(&publics, &[f(3)], &[]).expect("lengths");
            assert_eq!(r1cs.check(&publics, &assignment), Ok(()));
            let log_witness = r1cs.log_witness();
            assert_eq!(log_witness, 4);
            let p = CParams {
                aux: (EF::DIMENSION * (5 * log_witness + 13)).div_ceil(2),
                foldings: vec![1],
                log_domains: vec![8],
                queries: vec![2],
                pow: PowSites {
                    zero: 2,
                    batch: 1,
                    ..PowSites::default()
                },
                cap_height: 0,
                salt_elems: salt_elems::<S::F>(),
            };
            Self {
                dims: Dims::new::<S::F, EF>(log_witness, &p).expect("legal"),
                z: r1cs.z(&publics, &assignment),
                r1cs,
                publics,
                masks: masks::<S::F, EF>(&mut StdRng::seed_from_u64(5), log_witness + 1),
            }
        }

        fn prove(
            &self,
            transcript: &mut Transcript<S>,
            hooks: &mut Hooks<'_, S::F>,
        ) -> Result<Proved<S::F, EF>, OutOfDraws> {
            let products = self.r1cs.products(&self.z).map(|t| interleave(&t));
            let statement = self.statement();
            prove(
                &self.dims,
                &statement,
                &products,
                &self.masks,
                transcript,
                hooks,
            )
        }

        fn statement(&self) -> Statement<'_, S::F> {
            Statement {
                r1cs: &self.r1cs,
                publics: &self.publics,
            }
        }

        /// The first oracle's message satisfies the claim.
        fn holds(&self, claim: &Claim<EF>) -> bool {
            let main = &self.z[self.z.len() / 2..];
            let aux = self.masks.aux_block::<S::F>(claim.form.aux.len());
            let on = |c: &[EF], f: &[S::F]| -> EF { c.iter().zip(f).map(|(&c, &f)| c * f).sum() };
            assert_eq!(claim.form.main.len(), main.len());
            on(&claim.form.main, main) + on(&claim.form.aux, &aux) == claim.value
        }
    }

    /// Every round polynomial is the sum of the specification, term by term
    /// over the cube, and the values are the `F̂_M(α)`; both sides derive one
    /// claim, which the message satisfies.
    fn messages_equal_their_definitions<S, EF>()
    where
        S: AirSuite<F: TwoAdicField>,
        EF: BExt<S::F>,
    {
        let run = Run::<S, EF>::new();
        let nvar = run.dims.log_witness + 1;
        let mut transcript = Transcript::<S>::new(&[]);
        let mut same = transcript.clone();
        let mut replay = transcript.clone();
        let (proof, claim) = run
            .prove(&mut transcript, &mut Hooks::none())
            .expect("a challenge");
        assert!(run.holds(&claim));
        let verified = verify(
            &run.dims,
            &run.statement(),
            &proof,
            &mut same,
            &mut Hooks::none(),
        );
        assert_eq!(verified, Ok(claim));

        replay.observe_ext(&proof.mask_sum);
        assert!(replay.check_pow(run.dims.pow.zero, proof.zero_pow));
        let epsilon: EF = replay.sample_ext();
        let beta: Vec<EF> = (0..nvar).map(|_| replay.sample_ext()).collect();
        let products = run.r1cs.products(&run.z);
        // F̂_M: the rows' multilinear extension and the inner mask.
        let values = |x: &[EF]| -> [EF; 3] {
            let last = x[nvar - 1];
            core::array::from_fn(|m| {
                let rows: EF = cube(nvar)
                    .iter()
                    .map(|a| eq(x, a) * products[m][idx(a)])
                    .sum();
                rows + run.masks.inner[m] * (last.square() - last)
            })
        };
        let summed = |x: &[EF]| {
            let [a, b, c] = values(x);
            outer_at(&run.masks, x) + epsilon * (a * b - c) * eq(&beta, x)
        };
        let whole: EF = cube(nvar).iter().map(|b| outer_at(&run.masks, b)).sum();
        assert_eq!(proof.mask_sum, whole);
        let mut alpha: Vec<EF> = Vec::new();
        let mut target = proof.mask_sum;
        for (j, sent) in proof.rounds.iter().enumerate() {
            // Seven points for a polynomial of degree 5.
            for x in 0..7 {
                let x = EF::from_usize(x);
                let naive: EF = cube(nvar - j - 1)
                    .iter()
                    .map(|a| summed(&[&alpha[..], &[x], a].concat()))
                    .sum();
                assert_eq!(next_target(sent, target, x), naive, "round {j}");
            }
            sent.iter().for_each(|c| replay.observe_ext(c));
            let a = replay.sample_ext();
            target = next_target(sent, target, a);
            alpha.push(a);
        }
        assert_eq!(target, summed(&alpha));
        let mut outer = OuterRounds::new(&run.masks);
        alpha.iter().for_each(|&a| outer.bind(a));
        assert_eq!(outer.value(), outer_at(&run.masks, &alpha));
        assert_eq!(proof.values, values(&alpha));
    }

    #[test]
    fn messages_equal_their_definitions_goldilocks() {
        messages_equal_their_definitions::<GlP2, Gl3>();
    }

    #[test]
    fn messages_equal_their_definitions_koalabear() {
        messages_equal_their_definitions::<KbP2, Kb5>();
    }

    /// Forced to 0, then to 1, the last challenge is the third draw: the
    /// claim's coefficients of the inner masks, `ze_M·(α² − α)`, say so. None
    /// is left after eight.
    #[test]
    fn a_boolean_last_challenge_is_drawn_again() {
        type EF = Gl3;
        let run = Run::<GlP2, EF>::new();
        let with = |draws: &[bool]| {
            let faults = Faults {
                last_challenge: vec![(0, draws.to_vec())],
                ..Faults::default()
            };
            let mut transcript = Transcript::<GlP2>::new(&[]);
            let mut records = Vec::new();
            let mut hooks = Hooks::new(&faults, &mut records);
            hooks.start(0);
            run.prove(&mut transcript, &mut hooks)
        };
        let (plain, _) = with(&[]).expect("a challenge");
        for draws in [&[][..], &[false], &[true], &[false, true], &[true; 7]] {
            let (proof, claim) = with(draws).expect("a challenge");
            assert!(run.holds(&claim), "{draws:?}");
            // The rounds come before the draws.
            assert_eq!(proof.rounds, plain.rounds);
            let mut t = Transcript::<GlP2>::new(&[]);
            t.observe_ext(&proof.mask_sum);
            assert!(t.check_pow(run.dims.pow.zero, proof.zero_pow));
            let nvar = proof.rounds.len();
            let _: Vec<EF> = (0..=nvar).map(|_| t.sample_ext()).collect();
            for (j, sent) in proof.rounds.iter().enumerate() {
                sent.iter().for_each(|c| t.observe_ext(c));
                if j + 1 < nvar {
                    let _: EF = t.sample_ext();
                }
            }
            let seen: Vec<EF> = (0..=draws.len()).map(|_| t.sample_ext()).collect();
            let a = seen[draws.len()];
            assert_eq!(claim.form.aux[0], a.square() - a, "{draws:?}");
        }
        assert_eq!(with(&[false; 8]).map(|_| ()), Err(OutOfDraws));
    }
}
