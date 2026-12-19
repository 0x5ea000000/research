//! The WHIR candidate of prover B (spec §12.9), alone; through the STARK
//! layer it is tested in `tests/whir_stark.rs`.
//!
//! A word on the LDE coset handed to [`Whir`] as the STARK layer hands it
//! the DEEP polynomial:
//!
//! - `whir_honest_accepts`: a word of degree `< T` verifies, every schedule
//!   (first fold 2, 4, 8 × later folds 2, 4, 16 × final length 2, 8, 32 ×
//!   1, 2 out-of-domain samples, fitted so that §12.9 accepts it; among them
//!   last folds smaller than the later folds), and one fold straight to the
//!   final polynomial (`M = 1`);
//! - `whir_rejects_high_degree`: a word of degree exactly `T` is rejected,
//!   every schedule;
//! - `whir_rejects_far_word`: a low-degree word with 10 % of its points
//!   replaced is rejected, every schedule of §12.9's examples table that
//!   fits the test's sizes;
//! - `whir_rejects_each_cheat`: a cheating prover (`Whir::prove_cheating`)
//!   with a wrong out-of-domain reply, a wrong sumcheck value, a wrong
//!   final coefficient or a wrong committed word (every opened value off
//!   by one), at iteration 1 and at the last iteration, each continuing the
//!   transcript consistently, is rejected; the same prover without a cheat
//!   makes the honest proof;
//! - `whir_accepts_more_constraints_than_coefficients`: schedules whose
//!   rounds carry `t_{i−1} + s ≥ 2^{m_i}` constraints (more than `f̂_i` has
//!   coefficients, which §12.9 does not refuse: WHIR has no quotient), in
//!   the first round, the last or every late one, on GL³ and KB⁵: the
//!   honest proof verifies; a wrong out-of-domain reply, a wrong sumcheck
//!   value or a wrong committed word at such a round, a wrong final
//!   coefficient, a word of degree `T` and a word 10 % away are rejected;
//! - `whir_repeated_indices_verify`: shift and final indices that repeat
//!   (read from the transcript log) verify, each repeat with its own power
//!   of `γ_i`;
//! - `whir_trees_are_the_rounds`: the round trees have the leaf counts
//!   `tree_leaves` reports (their openings verify at those heights, their
//!   indices are drawn below them), each salted;
//! - `whir_input_points_are_the_revealed_functionals`: the distinct input
//!   points the verifier asks for are `t_0·2^{k_0}` minus the repeats, never
//!   more than `revealed_functionals`;
//! - `whir_encode_roundtrip`, `whir_decode_rejects_trailing_bytes`,
//!   `whir_decode_rejects_noncanonical_element` (a reply set to `p`),
//!   `whir_decode_rejects_truncation_in_every_part`.

mod common;

use std::collections::HashSet;

use common::{index_draws, params, sorted, whir_fit, whir_split_draws};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::{BulkRng, ProofRng};
use pq_prover_b::encode::{DecodeError, Reader, Writer, elem_bytes};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::whir::{self, Whir, WhirCheat, WhirParams, WhirProof};
use pq_prover_b::merkle;
use pq_prover_b::stark::{BParams, VerifyError};
use pq_prover_b::{Batching, Mat, Transcript, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

/// The tested degree of the WHIR-alone tests: `T = 2^10`, `|K| = 2^11`.
const LOG_DEGREE: usize = 10;

/// The two rejections of a word far from the code: a final point's fold
/// (check 3a) or the weight's sum (check 3c).
const FAR: [VerifyError; 2] = [
    VerifyError::Iopp("WHIR final polynomial"),
    VerifyError::Iopp("WHIR sumcheck"),
];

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

/// The WHIR-alone shared parameters: blowup 2, small proof of work.
fn whir_bparams<S: Suite>() -> BParams {
    let mut b = params::<S>(Batching::Powers, 16);
    b.pow.commit = 1;
    b
}

/// Every schedule of the WHIR-alone tests at `T = 2^10`, fitted
/// (`whir_fit`, 16 queries per round) and accepted by §12.9's checks, then
/// one fold straight to the final polynomial.
fn shapes<S: Suite>() -> Vec<(BParams, WhirParams)>
where
    S::F: TwoAdicField,
{
    let mut out = Vec::new();
    for first in [1, 2, 3] {
        for log_folding in [1, 2, 4] {
            for log_final_len in [1, 3, 5] {
                for s in [1, 2] {
                    let mut b = whir_bparams::<S>();
                    let p = whir_fit(&mut b, LOG_DEGREE, first, log_folding, log_final_len, s, 16);
                    whir::check_for::<S::F>(&b, &p, LOG_DEGREE, LOG_DEGREE + b.log_blowup)
                        .unwrap_or_else(|e| panic!("{p:?}: {e}"));
                    out.push((b, p));
                }
            }
        }
    }
    let mut b = whir_bparams::<S>();
    let p = whir_fit(&mut b, LOG_DEGREE, 4, 4, 6, 1, 16);
    assert_eq!(p.round_queries.len(), 1, "M = 1");
    whir::check_for::<S::F>(&b, &p, LOG_DEGREE, LOG_DEGREE + b.log_blowup).expect("M = 1");
    out.push((b, p));
    // Among the schedules, last folds smaller than the later folds.
    assert!(out.iter().any(|(b, p)| {
        let r = whir::rounds(LOG_DEGREE + b.log_blowup, LOG_DEGREE, p);
        r.len() > 2 && r.last().is_some_and(|l| l.log_fold < p.log_folding)
    }));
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

const BINDING: [u64; 2] = [17, 5];

/// WHIR's proof of `word`, honest or cheating, with fixed salts and binding;
/// returns the proof, the positions and the prover's transcript.
fn prove<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &WhirParams,
    word: &[EF],
    cheat: Option<&WhirCheat>,
) -> (WhirProof<S, EF>, Vec<usize>, Transcript<S>)
where
    S::F: TwoAdicField + Ord,
{
    let binding = BINDING.map(S::F::from_u64);
    let mut salts = ProofRng::<S>::bulk_from_seed([9; 32], BulkRng::default_for::<S>());
    let mut tp = Transcript::<S>::new(&binding);
    let (proof, pos) = match cheat {
        None => <Whir as Iopp<S, EF>>::prove(b, p, word, LOG_DEGREE, &mut tp, &mut salts),
        Some(c) => Whir::prove_cheating::<S, EF>(b, p, word, LOG_DEGREE, &mut tp, &mut salts, c),
    };
    (proof, pos, tp)
}

/// Verifies `proof` against the input values read from `word`; returns the
/// verdict, the positions the verifier asked for and its transcript.
fn verify<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &WhirParams,
    proof: &WhirProof<S, EF>,
    word: &[EF],
) -> (Result<(), VerifyError>, Vec<usize>, Transcript<S>)
where
    S::F: TwoAdicField + Ord,
{
    let binding = BINDING.map(S::F::from_u64);
    let a = <Whir as Iopp<S, EF>>::input_leaf_arity(p);
    let mut asked = Vec::new();
    let mut calls = 0;
    let mut tv = Transcript::<S>::new(&binding);
    let mut input = |pos: &[usize]| -> Result<Vec<EF>, VerifyError> {
        calls += 1;
        asked = pos.to_vec();
        Ok(input_values(word, a, pos))
    };
    let r = <Whir as Iopp<S, EF>>::verify(b, p, proof, LOG_DEGREE, &mut tv, &mut input);
    if r.is_ok() {
        assert_eq!(calls, 1, "the input is asked for exactly once");
    }
    (r, asked, tv)
}

fn encode<S: Suite, EF: BExt<S::F>>(proof: &WhirProof<S, EF>) -> Vec<u8>
where
    S::F: TwoAdicField + Ord,
{
    let mut w = Writer::<S>::new();
    <Whir as Iopp<S, EF>>::encode(proof, &mut w);
    w.finish()
}

/// Proves `word`, checks the positions against the contract (§12.6),
/// round-trips the encoding, verifies the decoded proof, and checks that
/// the prover's and the verifier's transcripts are equal.
fn prove_and_verify<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &WhirParams,
    word: &[EF],
) -> Result<(), VerifyError>
where
    S::F: TwoAdicField + Ord,
{
    let a = <Whir as Iopp<S, EF>>::input_leaf_arity(p);
    let (proof, positions, tp) = prove::<S, EF>(b, p, word, None);
    assert_eq!(positions.len(), b.num_queries);
    assert!(positions.iter().all(|&j| j < word.len() / a));
    let bytes = encode::<S, EF>(&proof);
    let mut r = Reader::<S>::new(&bytes);
    let decoded = <Whir as Iopp<S, EF>>::decode(b, p, LOG_DEGREE, &mut r).expect("decode");
    r.finish().expect("no trailing bytes");
    assert!(decoded == proof, "the encoding round-trips");
    let (result, asked, tv) = verify::<S, EF>(b, p, &decoded, word);
    if result.is_ok() {
        assert_eq!(
            asked, positions,
            "the verifier asks for the prover's positions"
        );
        assert_eq!(tp.log(), tv.log(), "prover and verifier transcripts");
    }
    result
}

fn honest_accepts<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(1);
    for (b, p) in shapes::<S>() {
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
        prove_and_verify::<S, EF>(&b, &p, &word)
            .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
    }
}

fn rejects_high_degree<S: Suite, EF: BExt<S::F>>()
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
        let r = prove_and_verify::<S, EF>(&b, &p, &word);
        assert!(
            r.as_ref().is_err_and(|e| FAR.contains(e)),
            "{} {p:?}: degree T: {r:?}",
            S::NAME
        );
    }
}

fn rejects_far_word<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(3);
    // §12.9's examples table, the rows the sizes here allow.
    for (log_degree_row, first, log_folding, log_final_len) in
        [(13, 1, 4, 6), (14, 1, 4, 6), (12, 4, 1, 5)]
    {
        assert!(log_degree_row >= LOG_DEGREE);
        let mut b = whir_bparams::<S>();
        let p = whir_fit(&mut b, LOG_DEGREE, first, log_folding, log_final_len, 1, 16);
        let log_lde = LOG_DEGREE + b.log_blowup;
        whir::check_for::<S::F>(&b, &p, LOG_DEGREE, log_lde).expect("accepted");
        let mut word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
        let n = word.len();
        let mut order: Vec<usize> = (0..n).collect();
        for i in 0..n / 10 {
            let j = rng.random_range(i..n);
            order.swap(i, j);
            word[order[i]] = random_ext::<S::F, EF>(&mut rng);
        }
        let r = prove_and_verify::<S, EF>(&b, &p, &word);
        assert!(
            r.as_ref().is_err_and(|e| FAR.contains(e)),
            "{} {p:?}: a word 10 % away: {r:?}",
            S::NAME
        );
    }
}

/// The cheating schedules: at least three folds (two iterations).
fn cheat_shapes<S: Suite>() -> Vec<(BParams, WhirParams)>
where
    S::F: TwoAdicField,
{
    [(1, 4, 2), (2, 2, 3), (3, 3, 1)]
        .into_iter()
        .map(|(first, log_folding, log_final_len)| {
            let mut b = whir_bparams::<S>();
            let p = whir_fit(&mut b, LOG_DEGREE, first, log_folding, log_final_len, 1, 16);
            assert!(p.round_queries.len() >= 3, "{p:?}");
            whir::check_for::<S::F>(&b, &p, LOG_DEGREE, LOG_DEGREE + b.log_blowup)
                .expect("accepted");
            (b, p)
        })
        .collect()
}

fn rejects_each_cheat<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(6);
    for (b, p) in cheat_shapes::<S>() {
        let last = p.round_queries.len() - 1;
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
        let honest = prove::<S, EF>(&b, &p, &word, None);
        let none = prove::<S, EF>(&b, &p, &word, Some(&WhirCheat::default()));
        assert!(
            honest.0 == none.0 && honest.1 == none.1,
            "no cheat is honest"
        );
        verify::<S, EF>(&b, &p, &honest.0, &word)
            .0
            .unwrap_or_else(|e| panic!("{} {p:?}: the honest run: {e}", S::NAME));
        let mut cheats = vec![WhirCheat {
            final_offset: true,
            ..WhirCheat::default()
        }];
        for i in [1, last] {
            cheats.push(WhirCheat {
                ood_offset: Some((i, 0)),
                ..WhirCheat::default()
            });
            cheats.push(WhirCheat {
                sumcheck_offset: Some((i, 0)),
                ..WhirCheat::default()
            });
            cheats.push(WhirCheat {
                word_offset: Some(i),
                ..WhirCheat::default()
            });
        }
        for cheat in cheats {
            let (proof, _, _) = prove::<S, EF>(&b, &p, &word, Some(&cheat));
            assert!(proof != honest.0, "{cheat:?} changes the proof");
            let (r, _, _) = verify::<S, EF>(&b, &p, &proof, &word);
            assert!(
                r.as_ref().is_err_and(|e| FAR.contains(e)),
                "{} {p:?}: {cheat:?}: {r:?}",
                S::NAME
            );
        }
    }
}

/// The repeats among `draws`' indices.
fn repeats(draws: &[(usize, usize)]) -> usize {
    draws.len() - sorted(draws.iter().map(|&(_, j)| j).collect()).len()
}

/// Shift indices and final indices that repeat: a configuration with 60
/// input queries among 128 input leaves repeats at iteration 1, and among
/// the schedules some repeat later; those proofs verify.
fn repeated_indices<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(8);
    let mut b = whir_bparams::<S>();
    let p = whir_fit(&mut b, LOG_DEGREE, 4, 4, 2, 1, 60);
    let log_lde = LOG_DEGREE + b.log_blowup;
    assert_eq!(log_lde - p.log_first_folding, 7, "128 input leaves");
    let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
    let (proof, positions, _) = prove::<S, EF>(&b, &p, &word, None);
    let distinct: HashSet<usize> = positions.iter().copied().collect();
    assert!(distinct.len() < positions.len(), "{}: no repeat", S::NAME);
    let (r, asked, _) = verify::<S, EF>(&b, &p, &proof, &word);
    r.unwrap_or_else(|e| panic!("{}: {e}", S::NAME));
    assert_eq!(asked, positions);

    let (mut later, mut finals) = (0, 0);
    for (b, p) in shapes::<S>() {
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
        let (proof, _, tp) = prove::<S, EF>(&b, &p, &word, None);
        let draws = whir_split_draws(&p, &index_draws(tp.log()));
        let m = draws.len();
        if m > 2 {
            later += draws[1..m - 1].iter().filter(|d| repeats(d) > 0).count();
        }
        finals += usize::from(repeats(&draws[m - 1]) > 0);
        verify::<S, EF>(&b, &p, &proof, &word)
            .0
            .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
    }
    assert!(
        later > 0,
        "{}: no repeated shift index after iteration 1",
        S::NAME
    );
    assert!(finals > 0, "{}: no repeated final index", S::NAME);
}

/// Schedules at `T = 2^10` with `t_{i−1} + s ≥ 2^{m_i}` in some round `i`
/// (`k_0`, `k`, `log_final_len`, `s`, `t_0, …, t_{M−1}`): folds 1, 4, 4
/// with 41 constraints on round 2's 32 coefficients; folds 2, 4, 4 with 27
/// on 16; folds 4, 3, 3 with 82 on round 1's 64 and 14 on round 2's 8 (80
/// input queries among 128 leaves, so repeats); ten folds of one variable
/// with 9 constraints on 8, 4 and 2 coefficients in the last three rounds.
fn over_shapes() -> Vec<(usize, usize, usize, usize, Vec<usize>)> {
    vec![
        (1, 4, 1, 1, vec![16, 40, 16]),
        (2, 4, 0, 3, vec![16, 24, 16]),
        (4, 3, 0, 2, vec![80, 12, 16]),
        (1, 1, 0, 1, vec![8; 10]),
    ]
}

fn accepts_more_constraints_than_coefficients<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let mut rng = StdRng::seed_from_u64(10);
    for (first, log_folding, log_final_len, s, t) in over_shapes() {
        let mut b = whir_bparams::<S>();
        b.num_queries = t[0];
        let p = WhirParams {
            log_first_folding: first,
            log_folding,
            log_final_len,
            ood_samples: s,
            round_queries: t,
        };
        let log_lde = LOG_DEGREE + b.log_blowup;
        let rounds = whir::rounds(log_lde, LOG_DEGREE, &p);
        assert_eq!(rounds.len(), p.round_queries.len(), "{p:?}");
        // The rounds with more constraints than coefficients.
        let over: Vec<usize> = (1..rounds.len())
            .filter(|&i| p.round_queries[i - 1] + s >= 1 << rounds[i].log_degree)
            .collect();
        assert!(!over.is_empty(), "{p:?}");
        whir::check_for::<S::F>(&b, &p, LOG_DEGREE, log_lde)
            .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));

        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
        prove_and_verify::<S, EF>(&b, &p, &word)
            .unwrap_or_else(|e| panic!("{} {p:?}: the honest proof: {e}", S::NAME));
        let honest = prove::<S, EF>(&b, &p, &word, None).0;

        let mut cheats = vec![WhirCheat {
            final_offset: true,
            ..WhirCheat::default()
        }];
        for &i in &over {
            cheats.push(WhirCheat {
                ood_offset: Some((i, 0)),
                ..WhirCheat::default()
            });
            cheats.push(WhirCheat {
                ood_offset: Some((i, s - 1)),
                ..WhirCheat::default()
            });
            for l in [0, rounds[i].log_fold - 1] {
                cheats.push(WhirCheat {
                    sumcheck_offset: Some((i, l)),
                    ..WhirCheat::default()
                });
            }
            cheats.push(WhirCheat {
                word_offset: Some(i),
                ..WhirCheat::default()
            });
        }
        for cheat in cheats {
            let (proof, _, _) = prove::<S, EF>(&b, &p, &word, Some(&cheat));
            assert!(proof != honest, "{cheat:?} changes the proof");
            let (r, _, _) = verify::<S, EF>(&b, &p, &proof, &word);
            assert!(
                r.as_ref().is_err_and(|e| FAR.contains(e)),
                "{} {p:?}: {cheat:?}: {r:?}",
                S::NAME
            );
        }

        // A word of degree T, and a low-degree word with 10 % of its points
        // replaced.
        let mut coeffs: Vec<EF> = (0..=1 << LOG_DEGREE)
            .map(|_| random_ext::<S::F, EF>(&mut rng))
            .collect();
        coeffs[1 << LOG_DEGREE] = EF::ONE;
        let high = codeword::<S, EF>(&coeffs, log_lde);
        let mut far = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
        let n = far.len();
        let mut order: Vec<usize> = (0..n).collect();
        for i in 0..n / 10 {
            let j = rng.random_range(i..n);
            order.swap(i, j);
            far[order[i]] = random_ext::<S::F, EF>(&mut rng);
        }
        for (what, w) in [("degree T", &high), ("10 % away", &far)] {
            let r = prove_and_verify::<S, EF>(&b, &p, w);
            assert!(
                r.as_ref().is_err_and(|e| FAR.contains(e)),
                "{} {p:?}: a word of {what}: {r:?}",
                S::NAME
            );
        }
    }
}

#[test]
fn whir_accepts_more_constraints_than_coefficients() {
    accepts_more_constraints_than_coefficients::<GlP2, Gl3>();
    accepts_more_constraints_than_coefficients::<KbP2, Kb5>();
}

macro_rules! alone {
    ($m:ident, $s:ty, $ef:ty) => {
        mod $m {
            use super::*;

            #[test]
            fn whir_honest_accepts() {
                honest_accepts::<$s, $ef>();
            }

            #[test]
            fn whir_rejects_high_degree() {
                rejects_high_degree::<$s, $ef>();
            }

            #[test]
            fn whir_rejects_far_word() {
                rejects_far_word::<$s, $ef>();
            }

            #[test]
            fn whir_rejects_each_cheat() {
                rejects_each_cheat::<$s, $ef>();
            }

            #[test]
            fn whir_repeated_indices_verify() {
                repeated_indices::<$s, $ef>();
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
fn whir_trees_are_the_rounds() {
    type S = GlP2;
    type EF = Gl3;
    let mut rng = StdRng::seed_from_u64(4);
    for (b, p) in shapes::<S>() {
        let log_lde = LOG_DEGREE + b.log_blowup;
        let rounds = whir::rounds(log_lde, LOG_DEGREE, &p);
        let m = rounds.len();
        let trees = <Whir as Iopp<S, EF>>::tree_leaves(&b, &p, LOG_DEGREE);
        assert_eq!(trees.len(), m - 1, "{p:?}: one tree per iteration");
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
        let (proof, _, tp) = prove::<S, EF>(&b, &p, &word, None);
        assert_eq!(proof.rounds.len(), m - 1, "{p:?}");
        assert_eq!(proof.openings.len(), m - 1, "{p:?}");
        assert_eq!(proof.fold0_pows.len(), p.log_first_folding, "{p:?}");
        assert_eq!(proof.final_poly.len(), 1 << p.log_final_len, "{p:?}");
        let draws = whir_split_draws(&p, &index_draws(tp.log()));
        for i in 1..m {
            let leaves = trees[i - 1];
            let k_i = 1usize << rounds[i].log_fold;
            assert_eq!(proof.rounds[i - 1].sumcheck.len(), rounds[i].log_fold);
            // f_i's tree is opened at iteration i + 1's shift indices (the
            // final indices for i = M − 1), drawn below its leaf count.
            let opened = &draws[i];
            assert!(
                opened.iter().all(|&(log_n, _)| 1usize << log_n == leaves),
                "{p:?}: iteration {i}'s indices"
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
            .unwrap_or_else(|e| panic!("{p:?}: f_{i}'s tree of {leaves} leaves: {e}"));
        }
        // Iteration 1's shift indices (the final ones at M = 1) address the
        // input trees.
        let a = <Whir as Iopp<S, EF>>::input_leaf_arity(&p);
        assert!(
            draws[0]
                .iter()
                .all(|&(log_n, _)| 1usize << log_n == word.len() / a)
        );
    }
}

#[test]
fn whir_input_points_are_the_revealed_functionals() {
    type S = KbP2;
    type EF = Kb5;
    let mut rng = StdRng::seed_from_u64(5);
    let mut repeats_seen = false;
    for (b, p) in shapes::<S>() {
        let log_lde = LOG_DEGREE + b.log_blowup;
        let a = <Whir as Iopp<S, EF>>::input_leaf_arity(&p);
        assert_eq!(a, 1 << p.log_first_folding, "a = 2^{{k_0}}");
        let n_d = <Whir as Iopp<S, EF>>::revealed_functionals(&b, &p, LOG_DEGREE);
        assert_eq!(n_d, p.round_queries[0] * a, "t_0·2^{{k_0}}");
        let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, log_lde);
        let (proof, positions, _) = prove::<S, EF>(&b, &p, &word, None);
        let (r, asked, _) = verify::<S, EF>(&b, &p, &proof, &word);
        r.unwrap_or_else(|e| panic!("{p:?}: {e}"));
        assert_eq!(asked.len(), p.round_queries[0]);
        let distinct = sorted(asked.clone()).len();
        let repeats = asked.len() - distinct;
        repeats_seen |= repeats > 0;
        let stride = word.len() / a;
        let points: HashSet<usize> = asked
            .iter()
            .flat_map(|&j| (0..a).map(move |u| j + u * stride))
            .collect();
        assert_eq!(points.len(), (p.round_queries[0] - repeats) * a, "{p:?}");
        assert!(points.len() <= n_d);
        assert_eq!(asked, positions);
    }
    assert!(repeats_seen, "a schedule with repeated input positions");
}

/// A fixed proof of the decoding tests: three folds, one out-of-domain
/// sample.
fn decoding_case<S: Suite, EF: BExt<S::F>>() -> (BParams, WhirParams, WhirProof<S, EF>, Vec<u8>)
where
    S::F: TwoAdicField + Ord,
{
    let (b, p) = cheat_shapes::<S>().remove(0);
    let mut rng = StdRng::seed_from_u64(9);
    let word = low_degree_word::<S, EF>(&mut rng, LOG_DEGREE, LOG_DEGREE + b.log_blowup);
    let (proof, _, _) = prove::<S, EF>(&b, &p, &word, None);
    let bytes = encode::<S, EF>(&proof);
    (b, p, proof, bytes)
}

fn decode<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &WhirParams,
    bytes: &[u8],
) -> Result<WhirProof<S, EF>, DecodeError>
where
    S::F: TwoAdicField + Ord,
{
    let mut r = Reader::<S>::new(bytes);
    let proof = <Whir as Iopp<S, EF>>::decode(b, p, LOG_DEGREE, &mut r)?;
    r.finish()?;
    Ok(proof)
}

/// The byte range of each part of the encoding (§12.9, *Openings and
/// proof*), in order.
fn part_ranges<S: Suite, EF: BExt<S::F>>(proof: &WhirProof<S, EF>) -> Vec<(String, usize, usize)>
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
    for (l, &pow) in proof.fold0_pows.iter().enumerate() {
        w.elem(pow);
        mark(&w, format!("round 0 commit witness {l}"), &mut out);
    }
    for (i, r) in proof.rounds.iter().enumerate() {
        r.cap.iter().for_each(|d| w.digest(d));
        mark(&w, format!("iteration {} cap", i + 1), &mut out);
        r.ood_answers.iter().for_each(|x| w.ext(x));
        mark(&w, format!("iteration {} replies", i + 1), &mut out);
        w.elem(r.pow);
        mark(&w, format!("iteration {} shift witness", i + 1), &mut out);
        for (l, ([h0, h2], &pow)) in r.sumcheck.iter().zip(&r.fold_pows).enumerate() {
            w.ext(h0);
            w.ext(h2);
            mark(&w, format!("iteration {} sumcheck {l}", i + 1), &mut out);
            w.elem(pow);
            mark(
                &w,
                format!("iteration {} fold witness {l}", i + 1),
                &mut out,
            );
        }
    }
    proof.final_poly.iter().for_each(|c| w.ext(c));
    mark(&w, "final polynomial".into(), &mut out);
    w.elem(proof.query_pow);
    mark(&w, "query witness".into(), &mut out);
    for (i, o) in proof.openings.iter().enumerate() {
        w.opening(o);
        mark(&w, format!("f_{} opening", i + 1), &mut out);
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
    let parts = part_ranges::<S, EF>(&proof);
    assert!(parts.iter().all(|(_, s, e)| e > s), "no empty part");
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
    let width = elem_bytes::<S::F>();
    for part in ["iteration 1 replies", "iteration 1 sumcheck 0"] {
        let (_, start, _) = parts.iter().find(|(n, _, _)| n == part).expect("part");
        let mut bad = bytes.clone();
        bad[*start..start + width].copy_from_slice(&S::F::ORDER_U64.to_le_bytes()[..width]);
        assert_eq!(
            decode::<S, EF>(&b, &p, &bad).err(),
            Some(DecodeError::NonCanonical),
            "{part}"
        );
        bad[*start..start + width].copy_from_slice(&(S::F::ORDER_U64 - 1).to_le_bytes()[..width]);
        assert!(decode::<S, EF>(&b, &p, &bad).is_ok(), "{part}: p − 1");
    }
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
            fn whir_encode_roundtrip() {
                encode_roundtrip::<$s, $ef>();
            }

            #[test]
            fn whir_decode_rejects_trailing_bytes() {
                decode_rejects_trailing_bytes::<$s, $ef>();
            }

            #[test]
            fn whir_decode_rejects_noncanonical_element() {
                decode_rejects_noncanonical_element::<$s, $ef>();
            }

            #[test]
            fn whir_decode_rejects_truncation_in_every_part() {
                decode_rejects_truncation::<$s, $ef>();
            }
        }
    };
}

decoding!(decoding_gl, GlP2, Gl3);
decoding!(decoding_kb, KbRpo, Kb8);
decoding!(decoding_kb6, KbRpo, Kb6);
