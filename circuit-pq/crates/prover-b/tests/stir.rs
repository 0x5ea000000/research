//! The STIR candidate of prover B (spec §12.8), alone; through the STARK
//! layer it is tested in `tests/stir_stark.rs`.
//!
//! A word on the LDE coset handed to [`Stir`] as the STARK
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
//! - `stir_later_repeated_indices_verify`: among the schedules, some have
//!   a later round's shift indices repeated and some the final indices
//!   repeated (read from the transcript log), and those proofs verify;
//! - `stir_trees_are_the_rounds`: the round trees have the leaf counts
//!   `tree_leaves` reports (their openings verify at those heights, their
//!   indices are drawn below them), each salted;
//! - `stir_input_points_are_the_revealed_functionals`: the distinct input
//!   points the verifier asks for are `t_0·k_0` minus the repeats, never
//!   more than `revealed_functionals`;
//! - `stir_encode_roundtrip`, `stir_decode_rejects_trailing_bytes`,
//!   `stir_decode_rejects_noncanonical_element` (a reply set to `p`),
//!   `stir_decode_rejects_truncation_in_every_part`.

mod common;

use std::collections::HashSet;

use common::{index_draws, params, sorted, split_draws, stir_fit, stir_fit_first};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::{BulkRng, ProofRng};
use pq_prover_b::encode::{DecodeError, Reader, Writer, elem_bytes};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::stir::{self, Stir, StirCheat, StirParams, StirProof};
use pq_prover_b::merkle;
use pq_prover_b::stark::{BParams, VerifyError};
use pq_prover_b::{Batching, Mat, Transcript, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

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
        assert_eq!(
            prove_and_verify::<S, EF>(&b, &p, &word, LOG_DEGREE),
            Err(VerifyError::Iopp("STIR final polynomial")),
            "{} {p:?}: degree T",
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
        assert_eq!(
            prove_and_verify::<S, EF>(&b, &p, &word, log_degree),
            Err(VerifyError::Iopp("STIR final polynomial")),
            "{} {p:?}: a word 10 % away",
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

/// The repeats among `draws`' indices.
fn repeats(draws: &[(usize, usize)]) -> usize {
    draws.len() - sorted(draws.iter().map(|&(_, j)| j).collect()).len()
}

/// Beyond round 1: in some schedule a later round's shift indices repeat
/// (drawn among `|L_{i−1}|/k_{i−1}` leaves of `g_{i−1}`'s tree), and in some
/// the final indices repeat; those proofs verify (`G_i` counts a repeated
/// shift point once, a repeated leaf of `g_{i−1}` or `g_M` is opened once).
fn later_repeated_indices<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(10);
    let (mut shift_rounds, mut final_draws) = (0, 0);
    for (b, p) in shapes::<S>() {
        let m = p.round_queries.len();
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
        // `prove`'s binding and salts, with the transcript kept for its log.
        let binding = [S::F::from_u64(17), S::F::from_u64(4)];
        let mut salts = ProofRng::<S>::bulk_from_seed([9; 32], BulkRng::default_for::<S>());
        let mut tp = Transcript::<S>::new(&binding);
        let (proof, _) =
            <Stir as Iopp<S, EF>>::prove(&b, &p, &word, LOG_DEGREE, &mut tp, &mut salts);
        // draws[i − 1]: round i's shift indices (i ≤ M); draws[M]: the final
        // ones.
        let draws = split_draws(&b, &p, &index_draws(tp.log()));
        let later = draws[1..m].iter().filter(|d| repeats(d) > 0).count();
        let finals = usize::from(repeats(&draws[m]) > 0);
        let (r, _) = verify::<S, EF>(&b, &p, &proof, &word, LOG_DEGREE);
        r.unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
        shift_rounds += later;
        final_draws += finals;
    }
    assert!(
        shift_rounds > 0,
        "{}: no repeated shift index beyond round 1",
        S::NAME
    );
    assert!(final_draws > 0, "{}: no repeated final index", S::NAME);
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

            #[test]
            fn stir_later_repeated_indices_verify() {
                later_repeated_indices::<$s, $ef>();
            }
        }
    };
}

alone!(alone_gl_p2, GlP2, Gl3);
alone!(alone_gl_rpo, GlRpo, Gl5);
alone!(alone_kb_p2, KbP2, Kb5);
alone!(alone_kb_p2_kb6, KbP2, Kb6);
alone!(alone_kb_rpo, KbRpo, Kb8);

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
decoding!(decoding_kb6, KbRpo, Kb6);
