//! FRI, the first candidate of prover B (spec §12.7).
//!
//! - [`FriParams`]: the fold arity, the final polynomial's length and the
//!   input coset leaves (`iopp_params` of §12.2).
//! - [`fold_schedule`]: the log-arity of each fold, full folds then a last
//!   partial one; the calculator uses it, not a copy. [`layers`]: the layers it
//!   gives on an LDE coset, and which of them FRI commits. [`check`]: FRI's
//!   configuration checks, which the calculator also calls.
//! - [`Fri`]: the [`Iopp`]. Each committed layer is a salted tree whose
//!   leaves are fold cosets (§12.3); commit grinding precedes each fold
//!   challenge and query grinding the queries; the final polynomial is sent
//!   as coefficients. With input coset leaves the first fold reads the
//!   input openings and its layer is not committed.
//!
//! Words are in the NTT's stored (bit-reversed) order: stored rows `2t` and
//! `2t + 1` of a coset `s·⟨ω_N⟩` are the points `±x`, `x = s·ω_N^{rev(t)}`
//! ([`crate::ntt`]), so a binary fold maps stored row pairs to stored rows.
//! A fold of arity `2^r` by `β` is `r` binary folds by `β, β², β⁴, …`.

use core::fmt;
use std::sync::Arc;

use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, TwoAdicField};
use pq_primitives::Suite;
use pq_prover::ProofRng;

use crate::encode::{DecodeError, Reader, Writer};
use crate::field::BExt;
use crate::iopp::{Input, Iopp};
use crate::merkle::{self, Cap, MultiOpening, Tree};
use crate::stark::{BParams, VerifyError};
use crate::zk::rng::salts;
use crate::{Candidate, ConfigError, Mat, Transcript, ntt};

/// FRI's parameters (spec §12.7; `iopp_params` of §12.2, in this order).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FriParams {
    /// `log2` of the fold arity (at least 1).
    pub log_arity: usize,
    /// `log2` of the final polynomial's coefficient count.
    pub log_final_len: usize,
    /// Whether the input trees' leaves are the first fold's cosets
    /// (§12.3): then the first fold reads the input openings, and its
    /// layer is not committed.
    pub input_coset_leaves: bool,
}

/// The FRI candidate (spec §12.7).
#[derive(Clone, Copy, Debug, Default)]
pub struct Fri;

/// The log-arity of each fold for the tested degree `2^log_degree` (spec
/// §12.7): fold by `2^log_arity` while the degree exceeds
/// `2^log_final_len`, the last fold by what remains. Empty if `log_degree
/// ≤ log_final_len` or `log_arity = 0` (configurations [`Fri`] refuses).
pub fn fold_schedule(log_degree: usize, log_arity: usize, log_final_len: usize) -> Vec<usize> {
    let mut out = Vec::new();
    if log_arity == 0 {
        return out;
    }
    let mut log = log_degree;
    while log > log_final_len {
        let r = log_arity.min(log - log_final_len);
        out.push(r);
        log -= r;
    }
    out
}

/// FRI's own configuration checks (spec §12.7) for the tested degree
/// `2^log_degree`: `log_arity ≥ 1`; `log_arity ≤ log_degree`, which keeps
/// the parameters far below `p`, so that no two configurations share a
/// binding (§12.2); `log_final_len < log_degree` (at least one fold); with
/// input coset leaves, a full first fold. [`Fri`]'s [`Iopp::check`] and the
/// calculator both call it.
///
/// # Errors
///
/// [`ConfigError::Iopp`] for the first check that fails.
pub fn check(p: &FriParams, log_degree: usize) -> Result<(), ConfigError> {
    if p.log_arity == 0 {
        return Err(ConfigError::Iopp("FRI's log_arity must be at least 1"));
    }
    if p.log_arity > log_degree {
        return Err(ConfigError::Iopp(
            "FRI's fold arity exceeds the tested degree",
        ));
    }
    if p.log_final_len >= log_degree {
        return Err(ConfigError::Iopp(
            "FRI folds at least once: log_final_len below log_degree",
        ));
    }
    if p.input_coset_leaves && log_degree - p.log_final_len < p.log_arity {
        return Err(ConfigError::Iopp(
            "FRI's input coset leaves need a full first fold",
        ));
    }
    Ok(())
}

/// One fold's layer: the word `f_i` on a coset of `2^log_height` points,
/// folded by `2^log_arity`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layer {
    /// `log2 N_i`.
    pub log_height: usize,
    /// `r_i`, the fold's log-arity (the leaves' rows).
    pub log_arity: usize,
    /// Whether FRI commits the layer (every layer but the first with input
    /// coset leaves).
    pub committed: bool,
}

impl Layer {
    /// `log2` of the layer tree's leaves: `N_i / a_i` coset leaves.
    pub const fn log_leaves(&self) -> usize {
        self.log_height - self.log_arity
    }

    /// The layer tree's cap height `c' = min(c, log2(N_i / a_i))` for the
    /// configured `cap_height` `c` (spec §12.3), the clamp `merkle::commit`
    /// applies: the decoder and the verifier's shape check read it here.
    pub fn cap_height(&self, cap_height: usize) -> usize {
        cap_height.min(self.log_leaves())
    }
}

/// The layers of `p`'s folds on an LDE coset of `2^log_lde` points, for
/// the tested degree `2^log_degree`.
pub fn layers(log_lde: usize, log_degree: usize, p: &FriParams) -> Vec<Layer> {
    let mut log_height = log_lde;
    fold_schedule(log_degree, p.log_arity, p.log_final_len)
        .into_iter()
        .enumerate()
        .map(|(i, r)| {
            let layer = Layer {
                log_height,
                log_arity: r,
                committed: i > 0 || !p.input_coset_leaves,
            };
            log_height -= r;
            layer
        })
        .collect()
}

/// One fold of a proof: its layer's cap (if committed) and the commit
/// grinding witness.
pub struct FriRound<S: Suite> {
    pub cap: Option<Cap<S>>,
    pub pow: S::F,
}

/// A FRI proof (spec §12.7, *Proof*).
pub struct FriProof<S: Suite, EF> {
    /// One per fold.
    pub rounds: Vec<FriRound<S>>,
    /// The final polynomial's coefficients, ascending.
    pub final_coeffs: Vec<EF>,
    /// The query grinding witness.
    pub query_pow: S::F,
    /// One multi-opening per committed layer, in layer order.
    pub openings: Vec<MultiOpening<S>>,
}

// Clone and Debug without bounds on the suite marker `S`.
impl<S: Suite> Clone for FriRound<S> {
    fn clone(&self) -> Self {
        Self {
            cap: self.cap.clone(),
            pow: self.pow,
        }
    }
}

impl<S: Suite> fmt::Debug for FriRound<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FriRound")
            .field("cap", &self.cap)
            .field("pow", &self.pow)
            .finish()
    }
}

impl<S: Suite, EF: Clone> Clone for FriProof<S, EF> {
    fn clone(&self) -> Self {
        Self {
            rounds: self.rounds.clone(),
            final_coeffs: self.final_coeffs.clone(),
            query_pow: self.query_pow,
            openings: self.openings.clone(),
        }
    }
}

impl<S: Suite, EF: fmt::Debug> fmt::Debug for FriProof<S, EF> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FriProof")
            .field("rounds", &self.rounds)
            .field("final_coeffs", &self.final_coeffs)
            .field("query_pow", &self.query_pow)
            .field("openings", &self.openings)
            .finish()
    }
}

/// The reversal of the low `bits` bits of `x`.
fn rev(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// `2^log` as a leaf arity, `0` if it does not fit (refused by the STARK
/// layer's configuration).
fn arity(log: usize) -> usize {
    u32::try_from(log)
        .ok()
        .and_then(|l| 1usize.checked_shl(l))
        .unwrap_or(0)
}

/// Each query's leaf in each layer (`j_{i+1} = j_i mod (N_i/a_i)`, §12.7).
fn leaf_chain(layers: &[Layer], queries: &[usize]) -> Vec<Vec<usize>> {
    let mut index = queries.to_vec();
    layers
        .iter()
        .map(|l| {
            let mask = (1usize << l.log_leaves()) - 1;
            index.iter_mut().for_each(|j| *j &= mask);
            index.clone()
        })
        .collect()
}

fn sorted(v: &[usize]) -> Vec<usize> {
    let mut s = v.to_vec();
    s.sort_unstable();
    s.dedup();
    s
}

/// One binary fold of `word` on `shift·⟨ω_N⟩` (`N = 2^log_n`, stored
/// order) by `beta`: `(g(x) + g(−x))/2 + β·(g(x) − g(−x))/(2x)` at `x²`, the
/// result stored on `shift²·⟨ω_N²⟩`.
fn fold_binary<F: TwoAdicField, EF: BExt<F>>(
    word: &[EF],
    log_n: usize,
    shift: F,
    beta: EF,
) -> Vec<EF> {
    let half = word.len() / 2;
    let log_half = log_n - 1;
    // 1/(2x) for x = shift·ω^{rev(t)}: (2·shift)^{-1}·ω^{−i}, i natural.
    let inv_two_shift = (shift.double()).inverse();
    let inv_omega = F::two_adic_generator(log_n).inverse();
    let inv_x: Vec<F> = inv_omega
        .powers()
        .take(half)
        .map(|w| w * inv_two_shift)
        .collect();
    let one_half = F::TWO.inverse();
    let at = |t: usize| -> EF {
        let (a, b) = (word[2 * t], word[2 * t + 1]);
        (a + b) * one_half + beta * (a - b) * inv_x[rev(t, log_half)]
    };
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        (0..half).into_par_iter().map(at).collect()
    }
    #[cfg(not(feature = "parallel"))]
    (0..half).map(at).collect()
}

/// A fold of arity `2^log_arity` of `word` on `shift·⟨ω_N⟩` (stored order),
/// by `beta`.
fn fold_word<F: TwoAdicField, EF: BExt<F>>(
    word: Vec<EF>,
    log_height: usize,
    log_arity: usize,
    shift: F,
    beta: EF,
) -> Vec<EF> {
    let (mut word, mut shift, mut beta) = (word, shift, beta);
    for step in 0..log_arity {
        word = fold_binary(&word, log_height - step, shift, beta);
        shift = shift.square();
        beta = beta.square();
    }
    word
}

/// The fold by `beta` of a fold coset's values in leaf-position order
/// (§12.3: position `u` at `x·ω_a^{rev(u)}`, `x` the coset's point of
/// position 0): its interpolant at `beta`.
fn fold_coset<F: TwoAdicField, EF: BExt<F>>(mut values: Vec<EF>, x: F, beta: EF) -> EF {
    let one_half = F::TWO.inverse();
    let (mut x, mut beta) = (x, beta);
    let mut len = values.len();
    while len > 1 {
        let half = len / 2;
        let log_half = half.trailing_zeros() as usize;
        let omega = F::two_adic_generator(log_half + 1);
        for v in 0..half {
            let point = x * omega.exp_u64(rev(v, log_half) as u64);
            let (a, b) = (values[2 * v], values[2 * v + 1]);
            values[v] = (a + b) * one_half + beta * (a - b) * point.double().inverse();
        }
        len = half;
        x = x.square();
        beta = beta.square();
    }
    values[0]
}

/// An extension word as a matrix of its base coordinates.
fn flatten<F: Field, EF: BasedVectorSpace<F>>(word: &[EF]) -> Mat<F> {
    Mat::new(
        word.iter()
            .flat_map(|e| e.as_basis_coefficients_slice().to_vec())
            .collect(),
        EF::DIMENSION,
    )
}

/// An opened leaf's base elements as extension values.
fn unflatten<F: Field, EF: BasedVectorSpace<F>>(row: &[F]) -> Vec<EF> {
    row.chunks_exact(EF::DIMENSION)
        .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}

/// `p(x)`, `p` given by its coefficients (Horner).
fn eval_at<F: Field, EF: BExt<F>>(coeffs: &[EF], x: F) -> EF {
    coeffs.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c)
}

impl<S: Suite, EF: BExt<S::F>> Iopp<S, EF> for Fri
where
    S::F: TwoAdicField + Ord,
{
    type Params = FriParams;
    type Proof = FriProof<S, EF>;

    fn candidate() -> Candidate {
        Candidate::Fri
    }

    fn config_elems(p: &FriParams) -> Vec<S::F> {
        [
            p.log_arity,
            p.log_final_len,
            usize::from(p.input_coset_leaves),
        ]
        .into_iter()
        .map(|x| S::F::from_u64(x as u64))
        .collect()
    }

    fn input_leaf_arity(p: &FriParams) -> usize {
        if p.input_coset_leaves {
            arity(p.log_arity)
        } else {
            1
        }
    }

    fn check(
        _: &BParams,
        p: &FriParams,
        log_degree: usize,
        _log_lde: usize,
    ) -> Result<(), ConfigError> {
        check(p, log_degree)
    }

    fn revealed_functionals(b: &BParams, p: &FriParams, _: usize) -> usize {
        b.num_queries
            .saturating_mul(<Self as Iopp<S, EF>>::input_leaf_arity(p))
    }

    fn tree_leaves(b: &BParams, p: &FriParams, log_degree: usize) -> Vec<usize> {
        layers(log_degree + b.log_blowup, log_degree, p)
            .into_iter()
            .filter(|l| l.committed)
            .map(|l| 1usize << l.log_leaves())
            .collect()
    }

    fn prove(
        b: &BParams,
        p: &FriParams,
        codeword: &[EF],
        log_degree: usize,
        transcript: &mut Transcript<S>,
        salt_rng: &mut ProofRng<S>,
    ) -> (FriProof<S, EF>, Vec<usize>) {
        let log_lde = codeword.len().trailing_zeros() as usize;
        let layers = layers(log_lde, log_degree, p);
        let mut shift = ntt::default_shift::<S::F>();
        let mut word = codeword.to_vec();
        let mut rounds = Vec::with_capacity(layers.len());
        let mut trees: Vec<Tree<S>> = Vec::new();
        for layer in &layers {
            let cap = layer.committed.then(|| {
                let leaves = 1usize << layer.log_leaves();
                let s = salts(salt_rng, leaves, b.salt_elems);
                nested_phase!(FriMerkle);
                let (cap, tree) = merkle::commit::<S>(
                    &[Arc::new(flatten::<S::F, EF>(&word))],
                    Some(s),
                    b.cap_height,
                    Some(1 << layer.log_arity),
                );
                for digest in &cap {
                    transcript.observe_digest(digest);
                }
                trees.push(tree);
                cap
            });
            let pow = transcript.grind(b.pow.commit);
            let beta: EF = transcript.sample_ext();
            word = fold_word(word, layer.log_height, layer.log_arity, shift, beta);
            shift = shift.exp_power_of_2(layer.log_arity);
            rounds.push(FriRound { cap, pow });
        }

        // The final polynomial: f_R's coefficients on K_R (all beyond
        // 2^log_final_len are zero for a word of degree < T).
        let coeffs = ntt::coeffs_from_coset_evals(flatten::<S::F, EF>(&word), shift);
        let final_coeffs: Vec<EF> = unflatten::<S::F, EF>(&coeffs.values)
            .into_iter()
            .take(1 << p.log_final_len)
            .collect();
        for c in &final_coeffs {
            transcript.observe_ext(c);
        }

        let query_pow = transcript.grind(b.pow.query);
        let a = <Self as Iopp<S, EF>>::input_leaf_arity(p);
        let log_leaves = log_lde - a.trailing_zeros() as usize;
        let queries: Vec<usize> = (0..b.num_queries)
            .map(|_| transcript.sample_index(log_leaves))
            .collect();

        let chain = leaf_chain(&layers, &queries);
        let openings = layers
            .iter()
            .zip(&chain)
            .filter(|(l, _)| l.committed)
            .zip(&trees)
            .map(|((_, leaves), tree)| tree.open(leaves))
            .collect();
        let proof = FriProof {
            rounds,
            final_coeffs,
            query_pow,
            openings,
        };
        (proof, queries)
    }

    fn verify(
        b: &BParams,
        p: &FriParams,
        proof: &FriProof<S, EF>,
        log_degree: usize,
        transcript: &mut Transcript<S>,
        input: &mut Input<'_, EF>,
    ) -> Result<(), VerifyError> {
        let k = EF::DIMENSION;
        let log_lde = log_degree + b.log_blowup;
        let layers = layers(log_lde, log_degree, p);
        let committed = layers.iter().filter(|l| l.committed).count();
        if proof.rounds.len() != layers.len()
            || proof.openings.len() != committed
            || proof.final_coeffs.len() != 1 << p.log_final_len
            || proof
                .rounds
                .iter()
                .zip(&layers)
                .any(|(r, l)| r.cap.is_some() != l.committed)
            // Each cap exactly 2^{c'} digests, c' = min(c, log2 L) (§12.3),
            // whatever produced the proof, not only as the decoder reads it.
            || proof.rounds.iter().zip(&layers).any(|(r, l)| {
                r.cap
                    .as_ref()
                    .is_some_and(|cap| cap.len() != 1 << l.cap_height(b.cap_height))
            })
        {
            return Err(VerifyError::Iopp("FRI proof shape"));
        }

        // The transcript.
        let mut betas = Vec::with_capacity(layers.len());
        for round in &proof.rounds {
            if let Some(cap) = &round.cap {
                for digest in cap {
                    transcript.observe_digest(digest);
                }
            }
            if !transcript.check_pow(b.pow.commit, round.pow) {
                return Err(VerifyError::Pow("commit"));
            }
            betas.push(transcript.sample_ext::<EF>());
        }
        for c in &proof.final_coeffs {
            transcript.observe_ext(c);
        }
        if !transcript.check_pow(b.pow.query, proof.query_pow) {
            return Err(VerifyError::Pow("query"));
        }
        let a = <Self as Iopp<S, EF>>::input_leaf_arity(p);
        let log_leaves = log_lde - a.trailing_zeros() as usize;
        let queries: Vec<usize> = (0..b.num_queries)
            .map(|_| transcript.sample_index(log_leaves))
            .collect();
        let values = input(&queries)?;
        if values.len() != queries.len() * a {
            return Err(VerifyError::Iopp("input value count"));
        }

        // The layers' openings.
        let chain = leaf_chain(&layers, &queries);
        let mut opened: Vec<Option<(Vec<usize>, &MultiOpening<S>)>> = Vec::new();
        let mut it = proof.openings.iter();
        for ((layer, leaves), round) in layers.iter().zip(&chain).zip(&proof.rounds) {
            match (&round.cap, layer.committed) {
                (Some(cap), true) => {
                    let o = it.next().ok_or(VerifyError::Iopp("FRI proof shape"))?;
                    let set = sorted(leaves);
                    merkle::verify_opening::<S>(
                        cap,
                        1 << layer.log_height,
                        Some(1 << layer.log_arity),
                        &set,
                        o,
                        &[k],
                        b.salt_elems,
                    )
                    .map_err(|e| VerifyError::Merkle("FRI layer", e))?;
                    opened.push(Some((set, o)));
                }
                _ => opened.push(None),
            }
        }

        // Each query down the folds.
        let shift0 = ntt::default_shift::<S::F>();
        for (q, &j) in queries.iter().enumerate() {
            let mut index = j;
            let mut known = if p.input_coset_leaves {
                None
            } else {
                Some(values[q])
            };
            let mut shift = shift0;
            for (i, layer) in layers.iter().enumerate() {
                let log_leaves = layer.log_leaves();
                let leaf = chain[i][q];
                let coset: Vec<EF> = match &opened[i] {
                    Some((set, o)) => {
                        let row = set
                            .binary_search(&leaf)
                            .map_err(|_| VerifyError::Iopp("FRI opening"))?;
                        let coset = unflatten::<S::F, EF>(&o.rows[row]);
                        let u = rev(index >> log_leaves, layer.log_arity);
                        if Some(coset[u]) != known {
                            return Err(VerifyError::Iopp("FRI layer value"));
                        }
                        coset
                    }
                    None => values[q * a..(q + 1) * a].to_vec(),
                };
                let x = shift * S::F::two_adic_generator(layer.log_height).exp_u64(leaf as u64);
                known = Some(fold_coset(coset, x, betas[i]));
                shift = shift.exp_power_of_2(layer.log_arity);
                index = leaf;
            }
            let log_final_height = layers.last().map_or(log_lde, Layer::log_leaves);
            let x = shift * S::F::two_adic_generator(log_final_height).exp_u64(index as u64);
            if Some(eval_at(&proof.final_coeffs, x)) != known {
                return Err(VerifyError::Iopp("FRI final polynomial"));
            }
        }
        Ok(())
    }

    fn encode(proof: &FriProof<S, EF>, w: &mut Writer<S>) {
        for round in &proof.rounds {
            if let Some(cap) = &round.cap {
                for digest in cap {
                    w.digest(digest);
                }
            }
            w.elem(round.pow);
        }
        for c in &proof.final_coeffs {
            w.ext(c);
        }
        w.elem(proof.query_pow);
        for o in &proof.openings {
            w.opening(o);
        }
    }

    fn decode(
        b: &BParams,
        p: &FriParams,
        log_degree: usize,
        r: &mut Reader<'_, S>,
    ) -> Result<FriProof<S, EF>, DecodeError> {
        let k = EF::DIMENSION;
        let layers = layers(log_degree + b.log_blowup, log_degree, p);
        let mut rounds = Vec::with_capacity(layers.len());
        for l in &layers {
            let cap = if l.committed {
                Some(
                    (0..1usize << l.cap_height(b.cap_height))
                        .map(|_| r.digest())
                        .collect::<Result<_, _>>()?,
                )
            } else {
                None
            };
            rounds.push(FriRound {
                cap,
                pow: r.elem()?,
            });
        }
        let final_coeffs = (0..1usize << p.log_final_len)
            .map(|_| r.ext::<EF>())
            .collect::<Result<_, _>>()?;
        let query_pow = r.elem()?;
        let mut openings = Vec::new();
        for l in layers.iter().filter(|l| l.committed) {
            openings.push(r.opening(
                (1 << l.log_arity) * k,
                b.salt_elems,
                b.num_queries,
                b.num_queries * (l.log_leaves() - l.cap_height(b.cap_height)),
            )?);
        }
        Ok(FriProof {
            rounds,
            final_coeffs,
            query_pow,
            openings,
        })
    }
}
