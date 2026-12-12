//! The STIR candidate of prover B (spec §12.8).
//!
//! On STIR alone, a word on the LDE coset handed to [`Stir`] as the STARK
//! layer hands it the DEEP polynomial:
//!
//! - `stir_accepts_low_degree`: a word of degree `< T` verifies, every
//!   schedule (fold arity 4, 8, 16 × final length 1, 8, 32 × 0, 1, 2
//!   out-of-domain samples, fitted so that §12.8 accepts it, and five
//!   schedules whose first fold differs from the later ones, first folds
//!   of 2, 4 and 8);
//! - `stir_rejects_degree_plus_one`: a word of degree exactly `T` is
//!   rejected, every schedule;
//! - `stir_rejects_far_word`: a low-degree word with 10 % of its points
//!   replaced is rejected, every schedule of §12.8's examples table;
//! - `stir_rejects_wrong_ood_answer`, `stir_rejects_stale_fold`,
//!   `stir_rejects_wrong_final_polynomial`: a cheating prover
//!   (`Stir::prove_cheating`) whose out-of-domain reply is off by one,
//!   whose `g_i` is the fold at `r + 1`, or whose final polynomial's
//!   constant term is off by one, at round 1 and at the last round, each
//!   continuing the transcript consistently, is rejected at the final
//!   check, on three schedules and one with a first fold of 2; the same
//!   prover without a cheat makes the honest proof;
//! - `stir_duplicate_shift_indices_verify`: a configuration whose round-1
//!   shift indices repeat proves and verifies (`G_1` counts a repeated
//!   index once);
//! - `stir_trees_are_the_rounds`: the round trees have the leaf counts
//!   `tree_leaves` reports (their openings verify at those heights, their
//!   indices are drawn below them), each salted;
//! - `stir_input_points_are_the_revealed_functionals`: the distinct input
//!   points the verifier asks for are `t_0·k_0` minus the repeats, never
//!   more than `revealed_functionals`;
//! - `stir_encode_roundtrip`, `stir_decode_rejects_trailing_bytes`,
//!   `stir_decode_rejects_noncanonical_element` (a reply set to `p`),
//!   `stir_decode_rejects_truncation_in_every_part`.
//!
//! Through the STARK layer (spec §12.6):
//!
//! - `stir_first_fold_two_proves_and_verifies`: PoL with a first fold of
//!   2, later folds of 16 to 64 coefficients, 0 and 1 out-of-domain
//!   samples, on gl-p2 GL³ and kb-p2 KB⁵; its input leaves hold 2 rows and
//!   `n_D = 2·t_0`;
//! - `stir_every_shape_proves`: fold arity 4, 8, 16 × final length 1, 8,
//!   64 × 0, 1, 2 out-of-domain samples × cap height 0, 2, every `t_i = 8`,
//!   on PoL (release; the hash smoke circuit with `t_i = 4` in debug) on
//!   gl-p2 GL³ and kb-p2 KB⁵; the shapes §12.8 refuses are counted (PoL:
//!   36 proven, the 18 to a constant refused, `d_M = 4 ≤ t_{M−1} + s`);
//! - `stir_statements_prove_and_verify`: ZKTransfer, PoL and PoQ in its
//!   three roles, the four suites, both extensions of each field (PoL on
//!   the first extension in debug builds);
//! - `stir_poq_roles_hide_role`: the three PoQ roles' proofs have equal
//!   fixed-length parts, and their multi-openings are the function of the
//!   query indices that §12.3 and §12.4 define;
//! - `stir_same_entropy_same_bytes`, `stir_bytes_identical_across_thread_counts`;
//! - `stir_prover_and_verifier_logs_equal`: equal transcript operations,
//!   both batchings;
//! - `stir_proof_bytes_pinned`: FNV-1a-64 of a fixed-entropy proof of the
//!   hash smoke circuit per suite: a change of STIR's proof bytes fails
//!   here;
//! - `stir_malformed_proofs_rejected`: truncation, a trailing byte, a
//!   flipped bit anywhere: `Err`, never a panic.

mod common;

use std::collections::HashSet;

use common::{
    Instance, entropy, fnv1a64, hash, instances, log_degree_of, params, stir_fit, stir_fit_first,
};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::{BulkRng, ProofRng};
use pq_prover_b::encode::{DecodeError, Reader, Writer, elem_bytes};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb8};
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::stir::{self, Stir, StirCheat, StirParams, StirProof};
use pq_prover_b::merkle::{self, MultiOpening};
use pq_prover_b::stark::{BParams, Prepared, VerifyError};
use pq_prover_b::statements::{BPol, BPoq, BTransfer};
use pq_prover_b::transcript::Op;
use pq_prover_b::{Batching, ConfigError, Mat, ProofShape, Transcript, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

const BATCHINGS: [Batching; 2] = [Batching::Powers, Batching::Independent];

/// The tested degree of the STIR-alone tests: `T = 2^10`, `|K| = 2^11`.
const LOG_DEGREE: usize = 10;

// ---------------------------------------------------------------------------
// STIR alone.

/// The reversal of the low `bits` bits of `x`.
fn rev(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

fn random_ext<F: PrimeField64, EF: BasedVectorSpace<F>>(rng: &mut StdRng) -> EF {
    EF::from_basis_coefficients_fn(|_| F::from_u64(rng.random_range(0..F::ORDER_U64)))
}

/// The word on the LDE coset of `2^log_lde` points (stored, bit-reversed
/// order) of the polynomial with the coefficients `coeffs`.
fn codeword<S: Suite, EF: BExt<S::F>>(coeffs: &[EF], log_lde: usize) -> Vec<EF>
where
    S::F: TwoAdicField + Ord,
{
    let k = EF::DIMENSION;
    let mut flat: Vec<S::F> = coeffs
        .iter()
        .flat_map(|c| c.as_basis_coefficients_slice().to_vec())
        .collect();
    flat.resize(k << log_lde, S::F::ZERO);
    let evals = ntt::evals_on_coset(Mat::new(flat, k), 0, ntt::default_shift::<S::F>());
    evals
        .values
        .chunks_exact(k)
        .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}

/// A random word of degree `< 2^log_degree` on the LDE coset of
/// `2^log_lde` points.
fn low_degree_word<S: Suite, EF: BExt<S::F>>(
    rng: &mut StdRng,
    log_degree: usize,
    log_lde: usize,
) -> Vec<EF>
where
    S::F: TwoAdicField + Ord,
{
    let coeffs: Vec<EF> = (0..1 << log_degree)
        .map(|_| random_ext::<S::F, EF>(rng))
        .collect();
    codeword::<S, EF>(&coeffs, log_lde)
}

/// The STIR-alone shared parameters: blowup 2, small proof of work.
fn stir_bparams<S: Suite>() -> BParams {
    let mut b = params::<S>(Batching::Powers, 16);
    b.pow.commit = 1;
    b
}

/// Every schedule of the STIR-alone tests at `T = 2^10`: `(B's parameters,
/// STIR's)`, fitted (`stir_fit`, 16 queries per round) and accepted by
/// §12.8's checks; then five whose first fold differs from the later ones.
fn shapes<S: Suite>() -> Vec<(BParams, StirParams)> {
    let mut out = Vec::new();
    for log_folding in [2, 3, 4] {
        for log_final_len in [0, 3, 5] {
            for s in [0, 1, 2] {
                let mut b = stir_bparams::<S>();
                let p = stir_fit(&mut b, LOG_DEGREE, log_folding, log_final_len, s, 16);
                stir::check(&b, &p, LOG_DEGREE, LOG_DEGREE + b.log_blowup)
                    .unwrap_or_else(|e| panic!("{p:?}: {e}"));
                // `stir_fit` lowers s where d_M is small: keep one of each.
                if !out.contains(&(b.clone(), p.clone())) {
                    out.push((b, p));
                }
            }
        }
    }
    // Nine schedules, each with s = 0, 1, 2 except folds of 8 to a
    // constant (d_3 = 2 allows s = 0 only).
    assert_eq!(out.len(), 25, "the schedules");
    // (log_first_folding, log_folding, log_final_len), one sample.
    for (first, log_folding, log_final_len) in
        [(1, 4, 3), (1, 2, 0), (2, 4, 5), (3, 4, 0), (1, 3, 5)]
    {
        let mut b = stir_bparams::<S>();
        let p = stir_fit_first(&mut b, LOG_DEGREE, first, log_folding, log_final_len, 1, 16);
        stir::check(&b, &p, LOG_DEGREE, LOG_DEGREE + b.log_blowup)
            .unwrap_or_else(|e| panic!("{p:?}: {e}"));
        assert_eq!(
            stir::rounds(LOG_DEGREE + b.log_blowup, LOG_DEGREE, &p)[0].log_fold,
            first
        );
        out.push((b, p));
    }
    out
}

/// `f` on the input positions `pos` (`a` values per position, in leaf
/// order), as the STARK layer's input openings give them.
fn input_values<EF: Copy>(word: &[EF], a: usize, pos: &[usize]) -> Vec<EF> {
    let log_lde = word.len().trailing_zeros() as usize;
    let log_a = a.trailing_zeros() as usize;
    let stride = word.len() / a;
    pos.iter()
        .flat_map(|&j| (0..a).map(move |u| word[rev(j + rev(u, log_a) * stride, log_lde)]))
        .collect()
}

/// STIR's proof of `word` (degree bound `2^log_degree`), honest or
/// cheating, with fixed salts and binding.
fn prove<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &StirParams,
    word: &[EF],
    log_degree: usize,
    cheat: Option<&StirCheat>,
) -> (StirProof<S, EF>, Vec<usize>)
where
    S::F: TwoAdicField + Ord,
{
    let binding = [S::F::from_u64(17), S::F::from_u64(4)];
    let mut salts = ProofRng::<S>::bulk_from_seed([9; 32], BulkRng::default_for::<S>());
    let mut tp = Transcript::<S>::new(&binding);
    match cheat {
        None => <Stir as Iopp<S, EF>>::prove(b, p, word, log_degree, &mut tp, &mut salts),
        Some(c) => Stir::prove_cheating::<S, EF>(b, p, word, log_degree, &mut tp, &mut salts, c),
    }
}

/// Verifies `proof` against the input values read from `word`; returns the
/// verdict and the positions the verifier asked for.
fn verify<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &StirParams,
    proof: &StirProof<S, EF>,
    word: &[EF],
    log_degree: usize,
) -> (Result<(), VerifyError>, Vec<usize>)
where
    S::F: TwoAdicField + Ord,
{
    let binding = [S::F::from_u64(17), S::F::from_u64(4)];
    let a = <Stir as Iopp<S, EF>>::input_leaf_arity(p);
    let mut asked = Vec::new();
    let mut calls = 0;
    let mut tv = Transcript::<S>::new(&binding);
    let mut input = |pos: &[usize]| -> Result<Vec<EF>, VerifyError> {
        calls += 1;
        asked = pos.to_vec();
        Ok(input_values(word, a, pos))
    };
    let r = <Stir as Iopp<S, EF>>::verify(b, p, proof, log_degree, &mut tv, &mut input);
    if r.is_ok() {
        assert_eq!(calls, 1, "the input is asked for exactly once");
    }
    (r, asked)
}

/// Proves `word`, checks the positions against the contract (§12.6),
/// round-trips the encoding and verifies the decoded proof.
fn prove_and_verify<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &StirParams,
    word: &[EF],
    log_degree: usize,
) -> Result<(), VerifyError>
where
    S::F: TwoAdicField + Ord,
{
    let a = <Stir as Iopp<S, EF>>::input_leaf_arity(p);
    let (proof, positions) = prove::<S, EF>(b, p, word, log_degree, None);
    assert_eq!(positions.len(), b.num_queries);
    assert!(positions.iter().all(|&j| j < word.len() / a));
    let bytes = encode::<S, EF>(&proof);
    let mut r = Reader::<S>::new(&bytes);
    let decoded = <Stir as Iopp<S, EF>>::decode(b, p, log_degree, &mut r).expect("decode");
    r.finish().expect("no trailing bytes");
    assert!(decoded == proof, "the encoding round-trips");
    let (result, asked) = verify::<S, EF>(b, p, &decoded, word, log_degree);
    if result.is_ok() {
        assert_eq!(
            asked, positions,
            "the verifier asks for the prover's positions"
        );
    }
    result
}

fn encode<S: Suite, EF: BExt<S::F>>(proof: &StirProof<S, EF>) -> Vec<u8>
where
    S::F: TwoAdicField + Ord,
{
    let mut w = Writer::<S>::new();
    <Stir as Iopp<S, EF>>::encode(proof, &mut w);
    w.finish()
}

fn accepts_low_degree<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(1);
    for (b, p) in shapes::<S>() {
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
        prove_and_verify::<S, EF>(&b, &p, &word, LOG_DEGREE)
            .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
    }
}

fn rejects_degree_plus_one<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(2);
    for (b, p) in shapes::<S>() {
        let mut coeffs: Vec<EF> = (0..=1 << LOG_DEGREE)
            .map(|_| random_ext::<S::F, EF>(&mut rng))
            .collect();
        coeffs[1 << LOG_DEGREE] = EF::ONE;
        let word = codeword::<S, EF>(&coeffs, LOG_DEGREE + b.log_blowup);
        assert!(
            prove_and_verify::<S, EF>(&b, &p, &word, LOG_DEGREE).is_err(),
            "{} {p:?}: degree T accepted",
            S::NAME
        );
    }
}

/// §12.8's examples table: `(log_degree, log_folding, log_final_len)`, the
/// rows `check` accepts.
const TABLE: [(usize, usize, usize); 5] =
    [(14, 4, 6), (17, 4, 6), (17, 4, 0), (17, 3, 6), (12, 2, 4)];

fn rejects_far_word<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(3);
    for (log_degree, log_folding, log_final_len) in TABLE {
        let mut b = stir_bparams::<S>();
        let p = stir_fit(&mut b, log_degree, log_folding, log_final_len, 1, 16);
        let log_lde = log_degree + b.log_blowup;
        stir::check(&b, &p, log_degree, log_lde).expect("a row §12.8 accepts");
        let mut word = low_degree_word::<S, EF>(&mut rng, log_degree, log_lde);
        // 10 % of the points, distinct, replaced by random values.
        let n = word.len();
        let mut order: Vec<usize> = (0..n).collect();
        for i in 0..n / 10 {
            let j = rng.random_range(i..n);
            order.swap(i, j);
            word[order[i]] = random_ext::<S::F, EF>(&mut rng);
        }
        assert!(
            prove_and_verify::<S, EF>(&b, &p, &word, log_degree).is_err(),
            "{} {p:?}: a word 10 % away accepted",
            S::NAME
        );
    }
}

/// The cheating schedules: at least two rounds, one out-of-domain sample;
/// the last has a first fold of 2 (`r = 1, 4, 3`).
fn cheat_shapes<S: Suite>() -> Vec<(BParams, StirParams)> {
    [(2, 2, 2), (3, 3, 1), (4, 4, 0), (1, 4, 2)]
        .into_iter()
        .map(|(first, log_folding, log_final_len)| {
            let mut b = stir_bparams::<S>();
            let p = stir_fit_first(&mut b, LOG_DEGREE, first, log_folding, log_final_len, 1, 16);
            assert!(p.round_queries.len() >= 2 && p.ood_samples == 1, "{p:?}");
            stir::check(&b, &p, LOG_DEGREE, LOG_DEGREE + b.log_blowup).expect("accepted");
            (b, p)
        })
        .collect()
}

/// Each cheat of `cheats(M)` is rejected at the final check; the cheating
/// prover without a cheat makes the honest proof, which verifies.
fn rejects_cheat<S: Suite, EF: BExt<S::F>>(cheats: impl Fn(usize) -> Vec<StirCheat>)
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(6);
    for (b, p) in cheat_shapes::<S>() {
        let m = p.round_queries.len();
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
        let honest = prove::<S, EF>(&b, &p, &word, LOG_DEGREE, None);
        let none = prove::<S, EF>(&b, &p, &word, LOG_DEGREE, Some(&StirCheat::default()));
        assert!(
            honest.0 == none.0 && honest.1 == none.1,
            "no cheat is honest"
        );
        verify::<S, EF>(&b, &p, &honest.0, &word, LOG_DEGREE)
            .0
            .unwrap_or_else(|e| panic!("{} {p:?}: the honest run: {e}", S::NAME));
        for cheat in cheats(m) {
            let (proof, _) = prove::<S, EF>(&b, &p, &word, LOG_DEGREE, Some(&cheat));
            assert!(proof != honest.0, "{cheat:?} changes the proof");
            let (r, _) = verify::<S, EF>(&b, &p, &proof, &word, LOG_DEGREE);
            assert_eq!(
                r,
                Err(VerifyError::Iopp("STIR final polynomial")),
                "{} {p:?}: {cheat:?}",
                S::NAME
            );
        }
    }
}

fn rejects_wrong_ood_answer<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    rejects_cheat::<S, EF>(|m| {
        [1, m]
            .into_iter()
            .map(|i| StirCheat {
                ood_offset: Some((i, 0)),
                ..StirCheat::default()
            })
            .collect()
    });
}

fn rejects_stale_fold<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    rejects_cheat::<S, EF>(|m| {
        [1, m]
            .into_iter()
            .map(|i| StirCheat {
                stale_fold: Some(i),
                ..StirCheat::default()
            })
            .collect()
    });
}

fn rejects_wrong_final_polynomial<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    rejects_cheat::<S, EF>(|_| {
        vec![StirCheat {
            final_offset: true,
            ..StirCheat::default()
        }]
    });
}

/// `log_blowup = 1`, `|L_0|/k_0 = 2^11/16 = 128` input leaves (`d_1 =
/// 64`), `t_0 = 60`, `s = 1`: 60 indices among 128 repeat but with
/// probability about `e^{−14}`; the fixed entropy gives repeats.
fn duplicate_shift_indices<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut b = stir_bparams::<S>();
    b.num_queries = 60;
    let p = common::stir(4, 2, 1, vec![8]);
    let log_lde = LOG_DEGREE + b.log_blowup;
    assert_eq!(b.log_blowup, 1);
    assert_eq!(log_lde - p.log_folding, 7, "128 input leaves");
    stir::check(&b, &p, LOG_DEGREE, log_lde).expect("accepted");
    let mut rng = StdRng::seed_from_u64(8);
    let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
    let (proof, positions) = prove::<S, EF>(&b, &p, &word, LOG_DEGREE, None);
    let distinct: HashSet<usize> = positions.iter().copied().collect();
    assert!(
        distinct.len() < positions.len(),
        "{}: no repeated shift index",
        S::NAME
    );
    let (r, asked) = verify::<S, EF>(&b, &p, &proof, &word, LOG_DEGREE);
    r.unwrap_or_else(|e| panic!("{}: {e}", S::NAME));
    assert_eq!(asked, positions);
}

macro_rules! alone {
    ($m:ident, $s:ty, $ef:ty) => {
        mod $m {
            use super::*;

            #[test]
            fn stir_accepts_low_degree() {
                accepts_low_degree::<$s, $ef>();
            }

            #[test]
            fn stir_rejects_degree_plus_one() {
                rejects_degree_plus_one::<$s, $ef>();
            }

            #[test]
            fn stir_rejects_far_word() {
                rejects_far_word::<$s, $ef>();
            }

            #[test]
            fn stir_rejects_wrong_ood_answer() {
                rejects_wrong_ood_answer::<$s, $ef>();
            }

            #[test]
            fn stir_rejects_stale_fold() {
                rejects_stale_fold::<$s, $ef>();
            }

            #[test]
            fn stir_rejects_wrong_final_polynomial() {
                rejects_wrong_final_polynomial::<$s, $ef>();
            }

            #[test]
            fn stir_duplicate_shift_indices_verify() {
                duplicate_shift_indices::<$s, $ef>();
            }
        }
    };
}

alone!(alone_gl_p2, GlP2, Gl3);
alone!(alone_gl_rpo, GlRpo, Gl5);
alone!(alone_kb_p2, KbP2, Kb5);
alone!(alone_kb_rpo, KbRpo, Kb8);

/// The index draws of a transcript log: `(log_n, index)` in order.
fn index_draws(log: &[Op]) -> Vec<(usize, usize)> {
    log.iter()
        .filter_map(|op| match op {
            Op::SampleIndex { log_n, index } => Some((*log_n, *index)),
            _ => None,
        })
        .collect()
}

fn sorted(mut v: Vec<usize>) -> Vec<usize> {
    v.sort_unstable();
    v.dedup();
    v
}

/// The query indices of a STIR transcript, split by round: round 1's shift
/// indices (`t_0`), …, round `M`'s (`t_{M−1}`), the final ones (`t_M`).
fn split_draws(b: &BParams, p: &StirParams, draws: &[(usize, usize)]) -> Vec<Vec<(usize, usize)>> {
    let counts: Vec<usize> = core::iter::once(b.num_queries)
        .chain(p.round_queries.iter().copied())
        .collect();
    assert_eq!(draws.len(), counts.iter().sum::<usize>());
    let mut out = Vec::new();
    let mut rest = draws;
    for c in counts {
        let (head, tail) = rest.split_at(c);
        out.push(head.to_vec());
        rest = tail;
    }
    out
}

#[test]
fn stir_trees_are_the_rounds() {
    type S = GlP2;
    type EF = Gl3;
    let mut rng = StdRng::seed_from_u64(4);
    for (b, p) in shapes::<S>() {
        let log_lde = LOG_DEGREE + b.log_blowup;
        let rounds = stir::rounds(log_lde, LOG_DEGREE, &p);
        let m = rounds.len() - 1;
        let trees = <Stir as Iopp<S, EF>>::tree_leaves(&b, &p, LOG_DEGREE);
        assert_eq!(trees.len(), m, "{p:?}: one tree per round");
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
        let binding = [<S as Suite>::F::from_u64(3)];
        let mut salts = ProofRng::<S>::bulk_from_seed([1; 32], BulkRng::default_for::<S>());
        let mut t = Transcript::<S>::new(&binding);
        let (proof, _) =
            <Stir as Iopp<S, EF>>::prove(&b, &p, &word, LOG_DEGREE, &mut t, &mut salts);
        assert_eq!(proof.rounds.len(), m, "{p:?}");
        assert_eq!(proof.openings.len(), m, "{p:?}");
        assert_eq!(proof.final_poly.len(), 1 << p.log_final_len, "{p:?}");
        let draws = split_draws(&b, &p, &index_draws(t.log()));
        for i in 1..=m {
            let leaves = trees[i - 1];
            let k_i = 1usize << rounds[i].log_fold;
            // Round i's tree is opened at round i + 1's shift indices (the
            // final indices for i = M), drawn below its leaf count.
            let opened = &draws[i];
            assert!(
                opened.iter().all(|&(log_n, _)| 1usize << log_n == leaves),
                "{p:?}: round {i}'s indices"
            );
            let set = sorted(opened.iter().map(|&(_, j)| j).collect());
            let o = &proof.openings[i - 1];
            assert_eq!(o.salts.len(), o.rows.len(), "every round tree is salted");
            merkle::verify_opening::<S>(
                &proof.rounds[i - 1].cap,
                leaves * k_i,
                Some(k_i),
                &set,
                o,
                &[<EF as BasedVectorSpace<<S as Suite>::F>>::DIMENSION],
                b.salt_elems,
            )
            .unwrap_or_else(|e| panic!("{p:?}: round {i}'s tree of {leaves} leaves: {e}"));
        }
        // Round 1's shift indices address the input trees.
        let a = <Stir as Iopp<S, EF>>::input_leaf_arity(&p);
        assert!(
            draws[0]
                .iter()
                .all(|&(log_n, _)| 1usize << log_n == word.len() / a)
        );
    }
}

#[test]
fn stir_input_points_are_the_revealed_functionals() {
    type S = KbP2;
    type EF = Kb5;
    let mut rng = StdRng::seed_from_u64(5);
    let mut repeats_seen = false;
    for (b, p) in shapes::<S>() {
        let log_lde = LOG_DEGREE + b.log_blowup;
        let a = <Stir as Iopp<S, EF>>::input_leaf_arity(&p);
        assert_eq!(a, 1 << p.log_first_folding, "a = k_0");
        let n_d = <Stir as Iopp<S, EF>>::revealed_functionals(&b, &p, LOG_DEGREE);
        assert_eq!(n_d, b.num_queries * a, "t_0·k_0");
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
        let (proof, positions) = prove::<S, EF>(&b, &p, &word, LOG_DEGREE, None);
        let (r, asked) = verify::<S, EF>(&b, &p, &proof, &word, LOG_DEGREE);
        r.unwrap_or_else(|e| panic!("{p:?}: {e}"));
        assert_eq!(asked.len(), b.num_queries);
        let distinct = sorted(asked.clone()).len();
        let repeats = asked.len() - distinct;
        repeats_seen |= repeats > 0;
        // The distinct points of K the input openings reveal.
        let stride = word.len() / a;
        let points: HashSet<usize> = asked
            .iter()
            .flat_map(|&j| (0..a).map(move |u| j + u * stride))
            .collect();
        assert_eq!(points.len(), (b.num_queries - repeats) * a, "{p:?}");
        assert!(points.len() <= n_d);
        assert_eq!(asked, positions);
    }
    assert!(repeats_seen, "a schedule with repeated input positions");
}

/// A fixed proof of the decoding tests: three rounds, one out-of-domain
/// sample.
fn decoding_case<S: Suite, EF: BExt<S::F>>() -> (BParams, StirParams, StirProof<S, EF>, Vec<u8>)
where
    S::F: TwoAdicField + Ord,
{
    let (b, p) = cheat_shapes::<S>().remove(0);
    let mut rng = StdRng::seed_from_u64(9);
    let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
    let (proof, _) = prove::<S, EF>(&b, &p, &word, LOG_DEGREE, None);
    let bytes = encode::<S, EF>(&proof);
    (b, p, proof, bytes)
}

fn decode<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &StirParams,
    bytes: &[u8],
) -> Result<StirProof<S, EF>, DecodeError>
where
    S::F: TwoAdicField + Ord,
{
    let mut r = Reader::<S>::new(bytes);
    let proof = <Stir as Iopp<S, EF>>::decode(b, p, LOG_DEGREE, &mut r)?;
    r.finish()?;
    Ok(proof)
}

/// The byte range of each part of the encoding (§12.8, *Openings and
/// proof*), in order.
fn part_ranges<S: Suite, EF: BExt<S::F>>(proof: &StirProof<S, EF>) -> Vec<(String, usize, usize)>
where
    S::F: TwoAdicField + Ord,
{
    let mut w = Writer::<S>::new();
    let mut out = Vec::new();
    let mark = |w: &Writer<S>, name: String, out: &mut Vec<(String, usize, usize)>| {
        let end = w.clone().finish().len();
        let start = out.last().map_or(0, |(_, _, e)| *e);
        out.push((name, start, end));
    };
    w.elem(proof.fold0_pow);
    mark(&w, "first commit witness".into(), &mut out);
    for (i, r) in proof.rounds.iter().enumerate() {
        r.cap.iter().for_each(|d| w.digest(d));
        mark(&w, format!("round {} cap", i + 1), &mut out);
        r.ood_answers.iter().for_each(|x| w.ext(x));
        mark(&w, format!("round {} replies", i + 1), &mut out);
        w.elem(r.pow);
        mark(&w, format!("round {} commit witness", i + 1), &mut out);
    }
    proof.final_poly.iter().for_each(|c| w.ext(c));
    mark(&w, "final polynomial".into(), &mut out);
    w.elem(proof.query_pow);
    mark(&w, "query witness".into(), &mut out);
    for (i, o) in proof.openings.iter().enumerate() {
        w.opening(o);
        mark(&w, format!("round {} opening", i + 1), &mut out);
    }
    assert_eq!(
        w.finish(),
        encode::<S, EF>(proof),
        "the parts are the encoding"
    );
    out
}

fn encode_roundtrip<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (b, p, proof, bytes) = decoding_case::<S, EF>();
    let decoded = decode::<S, EF>(&b, &p, &bytes).expect("decode");
    assert!(decoded == proof);
    assert_eq!(encode::<S, EF>(&decoded), bytes);
    // The layout of §12.8: every part present, none empty.
    let parts = part_ranges::<S, EF>(&proof);
    assert_eq!(parts.len(), 3 + 4 * proof.rounds.len());
    assert!(parts.iter().all(|(_, s, e)| e > s));
}

fn decode_rejects_trailing_bytes<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (b, p, _, mut bytes) = decoding_case::<S, EF>();
    bytes.push(0);
    assert_eq!(
        decode::<S, EF>(&b, &p, &bytes).err(),
        Some(DecodeError::TrailingBytes)
    );
}

fn decode_rejects_noncanonical_element<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (b, p, proof, bytes) = decoding_case::<S, EF>();
    let parts = part_ranges::<S, EF>(&proof);
    let (_, start, _) = parts
        .iter()
        .find(|(n, _, _)| n == "round 1 replies")
        .expect("replies");
    let width = elem_bytes::<S::F>();
    let mut bad = bytes.clone();
    // The reply's first coordinate set to p.
    bad[*start..start + width].copy_from_slice(&S::F::ORDER_U64.to_le_bytes()[..width]);
    assert_eq!(
        decode::<S, EF>(&b, &p, &bad).err(),
        Some(DecodeError::NonCanonical)
    );
    // p − 1 is canonical.
    bad[*start..start + width].copy_from_slice(&(S::F::ORDER_U64 - 1).to_le_bytes()[..width]);
    assert!(decode::<S, EF>(&b, &p, &bad).is_ok());
}

fn decode_rejects_truncation<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (b, p, proof, bytes) = decoding_case::<S, EF>();
    for (name, start, end) in part_ranges::<S, EF>(&proof) {
        for cut in [start, (start + end) / 2, end - 1] {
            assert!(
                decode::<S, EF>(&b, &p, &bytes[..cut]).is_err(),
                "{}: truncated at {cut} in the {name}",
                S::NAME
            );
        }
    }
    assert!(decode::<S, EF>(&b, &p, &bytes).is_ok());
}

macro_rules! decoding {
    ($m:ident, $s:ty, $ef:ty) => {
        mod $m {
            use super::*;

            #[test]
            fn stir_encode_roundtrip() {
                encode_roundtrip::<$s, $ef>();
            }

            #[test]
            fn stir_decode_rejects_trailing_bytes() {
                decode_rejects_trailing_bytes::<$s, $ef>();
            }

            #[test]
            fn stir_decode_rejects_noncanonical_element() {
                decode_rejects_noncanonical_element::<$s, $ef>();
            }

            #[test]
            fn stir_decode_rejects_truncation_in_every_part() {
                decode_rejects_truncation::<$s, $ef>();
            }
        }
    };
}

decoding!(decoding_gl, GlP2, Gl3);
decoding!(decoding_kb, KbRpo, Kb8);

// ---------------------------------------------------------------------------
// Through the STARK layer.

/// STIR's parameters for `inst`: blowup 2, `batching`, folds of
/// `2^log_folding` to `2^log_final_len` coefficients, `s` out-of-domain
/// samples, `t` queries per round (`stir_fit`).
fn stir_config<S: AirSuite>(
    inst: &Instance<S>,
    batching: Batching,
    log_folding: usize,
    log_final_len: usize,
    s: usize,
    t: usize,
) -> (BParams, StirParams)
where
    S::F: TwoAdicField,
{
    let mut b = params::<S>(batching, t);
    b.pow.commit = 1;
    let log_degree = log_degree_of(&(inst.circuit)());
    let p = stir_fit(&mut b, log_degree, log_folding, log_final_len, s, t);
    (b, p)
}

fn prepare<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    b: BParams,
    p: StirParams,
) -> Prepared<S, EF, Stir>
where
    S::F: TwoAdicField + Ord,
{
    Prepared::new(inst.id, (inst.circuit)(), b, p)
        .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name))
}

/// The smoke configuration: binary-squared folds to 8 coefficients, one
/// out-of-domain sample, 8 queries per round (the hash circuit's masks
/// allow `t_0·k_0 ≤ 125`).
fn smoke<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    batching: Batching,
) -> Prepared<S, EF, Stir>
where
    S::F: TwoAdicField + Ord,
{
    let (b, p) = stir_config(inst, batching, 2, 3, 1, 8);
    prepare::<S, EF>(inst, b, p)
}

fn every_shape<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    // PoL in release, every t_i = 8; the hash smoke circuit in debug with
    // t_i = 4, so that 16-point input leaves fit its masks.
    let (inst, t) = if cfg!(debug_assertions) {
        (hash::<S>(), 4)
    } else {
        let pol = common::statements::<S>().into_iter().nth(1).expect("PoL");
        assert_eq!(pol.name, "pol");
        (pol, 8)
    };
    let log_degree = log_degree_of(&(inst.circuit)());
    let bytes = inst.byte_inputs();
    let (mut proven, mut refused) = (0, 0);
    for log_folding in [2, 3, 4] {
        for log_final_len in [0, 3, 6] {
            for s in [0, 1, 2] {
                for cap in [0, 2] {
                    let m = pq_prover_b::iopp::fri::fold_schedule(
                        log_degree,
                        log_folding,
                        log_final_len,
                    )
                    .len()
                    .saturating_sub(1);
                    let mut b = params::<S>(Batching::Independent, t);
                    b.cap_height = cap;
                    b.pow.commit = 1;
                    let p = common::stir(log_folding, log_final_len, s, vec![t; m]);
                    let prepared =
                        match Prepared::<S, EF, Stir>::new(inst.id, (inst.circuit)(), b, p.clone())
                        {
                            Ok(prepared) => prepared,
                            Err(ConfigError::Iopp(why)) => {
                                println!(
                                    "{} {} {p:?} cap {cap}: refused: {why}",
                                    S::NAME,
                                    inst.name
                                );
                                // The refused shapes are §12.8's: no round,
                                // or t_{i−1} + s ≥ d_i.
                                assert!(
                                    why.contains("t_{i-1} + s") || why.contains("one round"),
                                    "{p:?}: {why}"
                                );
                                if !cfg!(debug_assertions) {
                                    // PoL (T = 2^14): only the shapes to a
                                    // constant end with a d_M of 4.
                                    assert_eq!(log_final_len, 0, "{p:?}: {why}");
                                }
                                refused += 1;
                                continue;
                            }
                            Err(e) => panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name),
                        };
                    let shape = ProofShape::of(&prepared);
                    assert_eq!(shape.input_leaf_arity, 1 << log_folding);
                    assert_eq!(shape.revealed_functionals, t << log_folding);
                    let proof = prepared
                        .prove(&inst.publics, &inst.witness, &bytes)
                        .unwrap_or_else(|e| {
                            panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name)
                        });
                    prepared
                        .verify(&inst.publics, &bytes, &proof)
                        .unwrap_or_else(|e| {
                            panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name)
                        });
                    println!(
                        "{} {} k {} final {} s {s} cap {cap}: {} bytes",
                        S::NAME,
                        inst.name,
                        1 << log_folding,
                        1 << log_final_len,
                        proof.len()
                    );
                    proven += 1;
                }
            }
        }
    }
    println!(
        "{} {} (log T = {log_degree}): {proven} shapes proven, {refused} refused",
        S::NAME,
        inst.name
    );
    assert_eq!(proven + refused, 54);
    if !cfg!(debug_assertions) {
        // PoL has T = 2^14: every shape to a constant (log_final_len = 0)
        // ends with d_M = 4 ≤ t + s and is refused; the 36 others prove.
        assert_eq!(log_degree, 14);
        assert_eq!((proven, refused), (36, 18));
    }
}

/// PoL with a first fold of 2 and later folds of 16 to 64 coefficients
/// (`r = 1, 4, 3`), `s = 0, 1`, 16 queries per round: it proves and
/// verifies, `a = k_0 = 2`, `n_D = 2·t_0`, and every input tree's opened
/// leaf holds 2 rows of the tree's width.
fn first_fold_two<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let pol = common::statements::<S>().into_iter().nth(1).expect("PoL");
    assert_eq!(pol.name, "pol");
    let log_degree = log_degree_of(&(pol.circuit)());
    let bytes = pol.byte_inputs();
    for s in [0, 1] {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        let p = stir_fit_first(&mut b, log_degree, 1, 4, 6, s, 16);
        assert_eq!(
            (p.log_first_folding, p.log_folding, p.ood_samples),
            (1, 4, s)
        );
        let rounds = stir::rounds(log_degree + b.log_blowup, log_degree, &p);
        assert_eq!(
            rounds.iter().map(|r| r.log_fold).collect::<Vec<_>>(),
            vec![1, 4, 3]
        );
        let prepared = prepare::<S, EF>(&pol, b.clone(), p.clone());
        let shape = ProofShape::of(&prepared);
        assert_eq!(shape.input_leaf_arity, 2, "a = k_0");
        assert_eq!(shape.revealed_functionals, 2 * b.num_queries, "t_0·k_0");
        let proof = prepared
            .prove(&pol.publics, &pol.witness, &bytes)
            .unwrap_or_else(|e| panic!("{} s {s}: {e}", S::NAME));
        prepared
            .verify(&pol.publics, &bytes, &proof)
            .unwrap_or_else(|e| panic!("{} s {s}: {e}", S::NAME));
        let parts = prepared.parts(&proof).expect("parts");
        let k = EF::DIMENSION;
        let trees: [(Option<&MultiOpening<S>>, usize); 4] = [
            (parts.prep.as_ref(), shape.prep_width),
            (Some(&parts.round1), shape.widths[0]),
            (parts.aux.as_ref(), shape.aux_ext_cols * k),
            (
                Some(&parts.quotient),
                *shape.widths.last().expect("quotient"),
            ),
        ];
        for (o, width) in trees.into_iter().filter_map(|(o, w)| o.map(|o| (o, w))) {
            assert!(!o.rows.is_empty());
            assert!(
                o.rows.iter().all(|r| r.len() == 2 * width),
                "{} s {s}: an input leaf of another height than 2",
                S::NAME
            );
        }
        let mut tampered = proof.clone();
        let last = tampered.len() - 1;
        tampered[last / 2] ^= 0x10;
        assert!(prepared.verify(&pol.publics, &bytes, &tampered).is_err());
        println!(
            "{} {} k_0 2, k 16, final 64, s {s}: {} bytes",
            S::NAME,
            pol.name,
            proof.len()
        );
    }
}

#[test]
fn stir_first_fold_two_proves_and_verifies() {
    first_fold_two::<GlP2, Gl3>();
    first_fold_two::<KbP2, Kb5>();
}

#[test]
fn stir_every_shape_proves_gl_p2() {
    every_shape::<GlP2, Gl3>();
}

#[test]
fn stir_every_shape_proves_kb_p2() {
    every_shape::<KbP2, Kb5>();
}

/// The statements' configuration: main-shape folds of 16 to 8
/// coefficients, one out-of-domain sample, 16 queries per round.
fn statement_config<S: AirSuite>(circuit: &pq_circuit::Circuit<S>) -> (BParams, StirParams)
where
    S::F: TwoAdicField,
{
    let mut b = params::<S>(Batching::Independent, 16);
    b.pow.commit = 1;
    let p = stir_fit(&mut b, log_degree_of(circuit), 4, 3, 1, 16);
    (b, p)
}

fn prove_all<S: AirSuite, EF: BExt<S::F>>(all: bool)
where
    S::F: TwoAdicField + Ord,
{
    use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
    if all {
        let (b, p) = statement_config(&transfer_circuit::<S>());
        let t = BTransfer::<S, EF, Stir>::new(b, p).expect("ZKTransfer configuration");
        let (public, witness) = mutations::transfer::instance::<S>(1, 2, 3);
        let (proof, outputs) = t.prove(&public, &witness).expect("ZKTransfer proof");
        t.verify(&public, &outputs, &proof)
            .expect("ZKTransfer verifies");
        println!(
            "{} k={} stir transfer: {} bytes",
            S::NAME,
            EF::DIMENSION,
            proof.len()
        );
        let mut changed = public.clone();
        changed.msg[0] ^= 1;
        assert!(t.verify(&changed, &outputs, &proof).is_err());
        let mut wrong = outputs.clone();
        wrong.excess_value += 1;
        assert!(t.verify(&public, &wrong, &proof).is_err());
    }

    let (b, p) = statement_config(&pol_circuit::<S>());
    let pol = BPol::<S, EF, Stir>::new(b, p).expect("PoL configuration");
    let (_, public, witness) = mutations::pol::instance::<S>(1);
    let (proof, outputs) = pol.prove(&public, &witness).expect("PoL proof");
    pol.verify(&public, &outputs, &proof).expect("PoL verifies");
    println!(
        "{} k={} stir pol: {} bytes",
        S::NAME,
        EF::DIMENSION,
        proof.len()
    );
    let mut changed = public.clone();
    changed.msg[31] ^= 1;
    assert!(pol.verify(&changed, &outputs, &proof).is_err());

    if all {
        let (b, p) = statement_config(&poq_circuit::<S>());
        let poq = BPoq::<S, EF, Stir>::new(b, p).expect("PoQ configuration");
        for (name, role) in ["core", "leader", "pow"]
            .into_iter()
            .zip(mutations::poq::ROLES)
        {
            let (public, witness) = mutations::poq::instance::<S>(1, role);
            let (proof, nullifier) = poq.prove(&public, &witness).expect("PoQ proof");
            poq.verify(&public, &nullifier, &proof)
                .expect("PoQ verifies");
            println!(
                "{} k={} stir poq-{name}: {} bytes",
                S::NAME,
                EF::DIMENSION,
                proof.len()
            );
            let mut changed = public.clone();
            changed.k_part_two[0] ^= 1;
            assert!(poq.verify(&changed, &nullifier, &proof).is_err());
        }
    }
}

/// Both extensions of the field, every statement (release); PoL on the
/// first extension (debug).
fn statements<S: AirSuite, EF1: BExt<S::F>, EF2: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let release = !cfg!(debug_assertions);
    prove_all::<S, EF1>(release);
    if release {
        prove_all::<S, EF2>(true);
    }
}

/// The bytes of a LEB128 length.
fn leb_len(mut n: usize) -> usize {
    let mut bytes = 1;
    while n >= 0x80 {
        n >>= 7;
        bytes += 1;
    }
    bytes
}

/// The encoded length of a multi-opening (§12.4).
fn encoded_len<S: Suite>(o: &MultiOpening<S>) -> usize {
    let eb = elem_bytes::<S::F>();
    let contents: usize = o
        .rows
        .iter()
        .zip(o.salts.iter().map(Vec::len).chain(core::iter::repeat(0)))
        .map(|(r, s)| r.len() + s)
        .sum();
    leb_len(o.rows.len())
        + contents * eb
        + leb_len(o.siblings.len())
        + o.siblings.len() * S::DIGEST_LEN * eb
}

/// The §12.3 sibling count of the sorted, deduplicated leaf set `leaves` in
/// a tree of `2^log_leaves` leaves below a cap of height `cap`.
fn siblings(leaves: &[usize], log_leaves: usize, cap: usize) -> usize {
    let mut path = leaves.to_vec();
    let mut count = 0;
    for _ in 0..log_leaves - cap.min(log_leaves) {
        let mut next = Vec::new();
        let mut k = 0;
        while k < path.len() {
            let i = path[k];
            if i.is_multiple_of(2) && path.get(k + 1) == Some(&(i + 1)) {
                k += 2;
            } else {
                count += 1;
                k += 1;
            }
            next.push(i >> 1);
        }
        next.dedup();
        path = next;
    }
    count
}

/// The encoded length of an opening of `leaves` (sorted, deduplicated) in a
/// tree of `2^log_leaves` leaves of `leaf_len` elements plus `salt` salt
/// elements, below a cap of height `cap`.
fn model_len<S: Suite>(
    leaves: &[usize],
    log_leaves: usize,
    leaf_len: usize,
    salt: usize,
    cap: usize,
) -> usize {
    let eb = elem_bytes::<S::F>();
    let sib = siblings(leaves, log_leaves, cap);
    leb_len(leaves.len())
        + leaves.len() * (leaf_len + salt) * eb
        + leb_len(sib)
        + sib * S::DIGEST_LEN * eb
}

fn roles_hide_role<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (mut b, p) = statement_config(&pq_circuit::statements::poq::poq_circuit::<S>());
    // Fewer input queries, so that some repeat in neither or all roles.
    b.num_queries = 8;
    let poq = BPoq::<S, EF, Stir>::new(b.clone(), p.clone()).expect("PoQ configuration");
    let prepared = poq.prepared();
    let shape = ProofShape::of(prepared);
    let k = EF::DIMENSION;
    let log_lde = shape.log_committed;
    let a = shape.input_leaf_arity;
    let log_leaves = log_lde - a.trailing_zeros() as usize;
    let rounds = stir::rounds(log_lde, shape.log_degree, &p);
    let mut fixed = Vec::new();
    for role in mutations::poq::ROLES {
        let (public, witness) = mutations::poq::instance::<S>(1, role);
        let (proof, nullifier) = poq.prove(&public, &witness).expect("PoQ proof");
        let publics = pq_circuit::statements::encoding::poq_public_values::<S>(&public, &nullifier)
            .expect("encodable");
        let bytes = [&public.k_part_one[..], &public.k_part_two[..]];
        let (result, log) = prepared.verify_logged(&publics, &bytes, &proof);
        result.expect("verifies");
        let draws = split_draws(&b, &p, &index_draws(&log));
        let parts = prepared.parts(&proof).expect("parts");

        // The input trees: opened at round 1's shift indices.
        let input = sorted(draws[0].iter().map(|&(_, j)| j).collect());
        let mut model = 0;
        let mut actual = 0;
        let trees: [(Option<&MultiOpening<S>>, usize, usize); 4] = [
            (parts.prep.as_ref(), shape.prep_width, 0),
            (Some(&parts.round1), shape.widths[0], b.salt_elems),
            (parts.aux.as_ref(), shape.aux_ext_cols * k, b.salt_elems),
            (
                Some(&parts.quotient),
                *shape.widths.last().expect("quotient"),
                b.salt_elems,
            ),
        ];
        for (o, width, salt) in trees {
            if let Some(o) = o {
                assert_eq!(o.rows.len(), input.len());
                actual += encoded_len::<S>(o);
                model += model_len::<S>(&input, log_leaves, a * width, salt, b.cap_height);
            }
        }
        // Round i's tree: opened at round i + 1's indices (the final ones
        // for i = M).
        assert_eq!(parts.iopp.openings.len(), rounds.len() - 1);
        for (i, o) in parts.iopp.openings.iter().enumerate() {
            let r = rounds[i + 1];
            let set = sorted(draws[i + 1].iter().map(|&(_, j)| j).collect());
            assert_eq!(o.rows.len(), set.len());
            actual += encoded_len::<S>(o);
            model += model_len::<S>(
                &set,
                r.log_leaves(),
                (1 << r.log_fold) * k,
                b.salt_elems,
                b.cap_height,
            );
        }
        assert_eq!(
            actual,
            model,
            "{} {role:?}: the openings' length is not the function of the queries",
            S::NAME
        );
        fixed.push(proof.len() - actual);
    }
    assert!(
        fixed.windows(2).all(|w| w[0] == w[1]),
        "{}: fixed-length parts differ across roles: {fixed:?}",
        S::NAME
    );
}

fn same_entropy<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = smoke::<S, EF>(&inst, Batching::Powers);
    let prove = |i| {
        prepared
            .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(i))
            .expect("prove")
    };
    let (a, b, c) = (prove(1), prove(1), prove(2));
    assert_eq!(a, b);
    assert_ne!(a, c);
    prepared.verify(&inst.publics, &[], &a).expect("verify");
}

fn thread_counts<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let insts = if cfg!(debug_assertions) {
        vec![hash::<S>()]
    } else {
        let mut v = common::statements::<S>();
        v.truncate(2);
        v
    };
    for inst in insts {
        let (b, p) = stir_config(&inst, Batching::Independent, 3, 2, 1, 8);
        let prepared = prepare::<S, EF>(&inst, b, p);
        let bytes = inst.byte_inputs();
        let run = |threads| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .expect("pool")
                .install(|| {
                    prepared
                        .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(7))
                        .expect("prove")
                })
        };
        assert_eq!(run(1), run(16), "{} {}", S::NAME, inst.name);
    }
}

fn logs_equal<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        for batching in BATCHINGS {
            let (mut b, p) = stir_config(&inst, batching, 2, 1, 1, 6);
            b.pow.commit = 2;
            let prepared = prepare::<S, EF>(&inst, b, p.clone());
            let bytes = inst.byte_inputs();
            let (proof, record) = prepared
                .prove_with_hooks(
                    &inst.publics,
                    &inst.witness,
                    &bytes,
                    entropy(3),
                    &Default::default(),
                )
                .expect("prove");
            let (result, log) = prepared.verify_logged(&inst.publics, &bytes, &proof);
            result.unwrap_or_else(|e| panic!("{} {} {p:?}: {e}", S::NAME, inst.name));
            assert!(!log.is_empty());
            assert_eq!(
                record.log,
                log,
                "{} {} {batching:?} {p:?}: prover and verifier transcripts differ",
                S::NAME,
                inst.name
            );
        }
    }
}

fn pinned<S: AirSuite, EF: BExt<S::F>>(expected: u64)
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = smoke::<S, EF>(&inst, Batching::Powers);
    let proof = prepared
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(42))
        .expect("prove");
    prepared.verify(&inst.publics, &[], &proof).expect("verify");
    let got = fnv1a64(&proof);
    assert_eq!(
        got,
        expected,
        "{}: proof bytes changed: {got:#018x} ({} bytes)",
        S::NAME,
        proof.len()
    );
}

fn malformed<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = smoke::<S, EF>(&inst, Batching::Powers);
    let proof = prepared
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(5))
        .expect("prove");
    let verify = |p: &[u8]| prepared.verify(&inst.publics, &[], p);
    verify(&proof).expect("honest");
    assert!(matches!(verify(&[]), Err(VerifyError::Decode(_))));
    assert!(matches!(
        verify(&proof[..proof.len() - 1]),
        Err(VerifyError::Decode(_))
    ));
    let mut longer = proof.clone();
    longer.push(0);
    assert!(matches!(verify(&longer), Err(VerifyError::Decode(_))));
    let step = (proof.len() / 211).max(1);
    for i in (0..proof.len()).step_by(step) {
        let mut p = proof.clone();
        p[i] ^= 0x04;
        assert!(verify(&p).is_err(), "{}: flip at {i} accepted", S::NAME);
    }
}

macro_rules! suite {
    ($m:ident, $s:ty, $ef:ty, $ef2:ty, $pin:expr) => {
        mod $m {
            use super::*;

            #[test]
            fn stir_statements_prove_and_verify() {
                statements::<$s, $ef, $ef2>();
            }

            #[test]
            fn stir_poq_roles_hide_role() {
                roles_hide_role::<$s, $ef>();
            }

            #[test]
            fn stir_same_entropy_same_bytes() {
                same_entropy::<$s, $ef>();
            }

            #[test]
            fn stir_bytes_identical_across_thread_counts() {
                thread_counts::<$s, $ef>();
            }

            #[test]
            fn stir_prover_and_verifier_logs_equal() {
                logs_equal::<$s, $ef>();
            }

            #[test]
            fn stir_proof_bytes_pinned() {
                pinned::<$s, $ef>($pin);
            }

            #[test]
            fn stir_malformed_proofs_rejected() {
                malformed::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, Gl5, 0x771e_50db_c835_f045);
suite!(gl_rpo, GlRpo, Gl3, Gl5, 0x2a4d_5ebe_1574_20c9);
suite!(kb_p2, KbP2, Kb5, Kb8, 0x4c36_5087_4ef1_5ac0);
suite!(kb_rpo, KbRpo, Kb5, Kb8, 0x2691_0875_bcef_d403);
