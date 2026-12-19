//! Tests of the native proof-system hashing (spec §1.5) on the six suites:
//! each output is recomputed from the spec's permutation inputs, written out
//! independently of the implementation (capacity, data lanes, reserved lanes),
//! with the suite's proof permutation. The two mixed suites hash their
//! proofs with Poseidon2 (`mixed_suites_hash_proofs_with_poseidon2`).

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, ProofTranscript, Suite, dst_tag,
    proof_compress, proof_leaf_hash, proof_rate,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn random_elems<S: Suite>(rng: &mut SmallRng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
        .collect()
}

fn permuted<S: Suite>(mut x: Vec<S::F>) -> Vec<S::F> {
    S::proof_permute(&mut x);
    x
}

/// `R − 1`: 7 on Goldilocks, 14 on KoalaBear.
fn rate_is_r_minus_one<S: Suite>(expected: usize) {
    assert_eq!(proof_rate::<S>(), expected);
    assert_eq!(proof_rate::<S>(), S::WIDTH - S::DIGEST_LEN - 1);
}

/// The leaf sponge, block by block from the spec text.
fn leaf_from_spec<S: Suite>(input: &[S::F]) -> Vec<S::F> {
    leaf_with::<S>(input, S::proof_permute)
}

/// The leaf sponge of `S` (its tags, its sizes) with the permutation
/// `permute`.
fn leaf_with<S: Suite>(input: &[S::F], permute: fn(&mut [S::F])) -> Vec<S::F> {
    let permuted = |mut x: Vec<S::F>| {
        permute(&mut x);
        x
    };
    let (w, d, r) = (S::WIDTH, S::DIGEST_LEN, proof_rate::<S>());
    let mut state = vec![S::F::ZERO; w];
    state[0] = S::F::from_usize(input.len());
    state[1..d].copy_from_slice(&dst_tag::<S>(Dst::ProofLeafV1));
    let blocks = input.len().div_ceil(r).max(1);
    for b in 0..blocks {
        for lane in 0..r {
            state[d + lane] = input.get(b * r + lane).copied().unwrap_or(S::F::ZERO);
        }
        state[w - 1] = S::F::ONE;
        state = permuted(state);
    }
    state[d..2 * d].to_vec()
}

fn leaf_matches_spec<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(1);
    let r = proof_rate::<S>();
    for n in [0, 1, r - 1, r, r + 1, 2 * r, 3 * r + 2] {
        let x = random_elems::<S>(&mut rng, n);
        assert_eq!(
            proof_leaf_hash::<S>(&x).0,
            leaf_from_spec::<S>(&x),
            "len {n}"
        );
    }
}

/// A trailing zero changes the digest (the length is in the capacity).
fn leaf_binds_length<S: Suite>() {
    let x = vec![S::F::ONE; 3];
    let mut y = x.clone();
    y.push(S::F::ZERO);
    assert_ne!(proof_leaf_hash::<S>(&x), proof_leaf_hash::<S>(&y));
    assert_ne!(
        proof_leaf_hash::<S>(&[]),
        proof_leaf_hash::<S>(&[S::F::ZERO])
    );
}

/// The leaf sponge differs from the statement sponge on the same input.
fn leaf_differs_from_statement_hash<S: Suite>() {
    let x = vec![S::F::TWO; 5];
    for dst in Dst::ALL {
        assert_ne!(proof_leaf_hash::<S>(&x), S::hash(dst, &x), "{dst:?}");
    }
}

fn node_matches_spec<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(2);
    let d = S::DIGEST_LEN;
    for _ in 0..4 {
        let l = random_elems::<S>(&mut rng, d);
        let r = random_elems::<S>(&mut rng, d);
        let mut x = vec![S::F::ZERO; S::WIDTH];
        x[..d].copy_from_slice(&l);
        x[d..2 * d].copy_from_slice(&r);
        x[2 * d] = S::F::ONE;
        let y = permuted::<S>(x.clone());
        let expected: Vec<_> = (0..d).map(|i| x[i] + y[i] + x[d + i] + y[d + i]).collect();
        let got = proof_compress::<S>(&Digest(l.clone()), &Digest(r.clone()));
        assert_eq!(got.0, expected);
        // Not the statement compression (lane 2D differs).
        assert_ne!(got, S::compress(&Digest(l), &Digest(r)));
    }
}

/// The transcript's permutation inputs written out: binding of `R + 2`
/// elements (one full block, then a partial one), a base sample, an
/// observation, then a run of samples across a squeeze.
fn transcript_matches_spec<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(3);
    let (w, d, r) = (S::WIDTH, S::DIGEST_LEN, proof_rate::<S>());
    let binding = random_elems::<S>(&mut rng, r + 2);
    let x = random_elems::<S>(&mut rng, 1)[0];
    let mut t = ProofTranscript::<S>::new(&binding);

    let mut state = vec![S::F::ZERO; w];
    state[1..d].copy_from_slice(&dst_tag::<S>(Dst::ProofTranscriptV1));
    // Block 1: the first R − 1 binding elements, a full block.
    state[d..w - 1].copy_from_slice(&binding[..r]);
    state[w - 1] = S::F::ONE;
    state = permuted::<S>(state);
    // Sample: the 2 queued elements over the rate, the rest zeroed.
    state[d..w - 1].fill(S::F::ZERO);
    state[d..d + 2].copy_from_slice(&binding[r..]);
    state[w - 1] = S::F::ONE;
    state = permuted::<S>(state);
    assert_eq!(t.sample(), state[d]);
    assert_eq!(t.sample(), state[d + 1]);
    // Observe x: the output queue is dropped; the next sample duplexes it.
    t.observe(x);
    state[d..w - 1].fill(S::F::ZERO);
    state[d] = x;
    state[w - 1] = S::F::ONE;
    state = permuted::<S>(state);
    let outs: Vec<_> = (0..r).map(|_| t.sample()).collect();
    assert_eq!(outs, state[d..w - 1].to_vec());
    // The queue is used up: a squeeze keeps the rate and sets lane W − 1.
    state[w - 1] = S::F::ONE;
    state = permuted::<S>(state);
    assert_eq!(t.sample(), state[d]);
}

/// Proof of work: `grind` returns the smallest passing witness; at `g = 0`
/// it is `0` and the state is untouched, and only `0` passes the check.
fn transcript_pow<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(4);
    let binding = random_elems::<S>(&mut rng, 3);
    let t = ProofTranscript::<S>::new(&binding);

    let mut zero = t.clone();
    assert_eq!(zero.grind(0), S::F::ZERO);
    assert_eq!(zero.clone().sample(), t.clone().sample());
    assert!(t.clone().check_witness(0, S::F::ZERO));
    assert!(!t.clone().check_witness(0, S::F::ONE));

    for bits in [1, 4, 8] {
        let mut prover = t.clone();
        let w = prover.grind(bits);
        let mut verifier = t.clone();
        assert!(verifier.check_witness(bits, w));
        assert_eq!(prover.sample(), verifier.sample());
        for smaller in 0..w.as_canonical_u64() {
            assert!(!t.clone().check_witness(bits, S::F::from_u64(smaller)));
        }
    }
}

/// `pow_state`: permuting its state with a witness in its lane gives the
/// sample the proof-of-work check reads, for every length of queued input
/// (0 to the rate minus one, the rate reached by the witness itself).
fn transcript_pow_state<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(5);
    let d = S::DIGEST_LEN;
    for queued in 0..proof_rate::<S>() {
        let mut t = ProofTranscript::<S>::new(&random_elems::<S>(&mut rng, 5));
        let _ = t.sample();
        for x in random_elems::<S>(&mut rng, queued) {
            t.observe(x);
        }
        let (state, lane) = t.pow_state();
        assert_eq!(lane, d + queued);
        for w in random_elems::<S>(&mut rng, 8) {
            let mut x = state.clone();
            x[lane] = w;
            S::proof_permute(&mut x);
            let mut check = t.clone();
            check.observe(w);
            assert_eq!(check.sample(), x[d], "{} queued {queued}", S::NAME);
            for bits in [1, 3] {
                let low = x[d].as_canonical_u64() & ((1 << bits) - 1);
                assert_eq!(t.clone().check_witness(bits, w), low == 0);
            }
        }
    }
}

/// `sample_bits` is the low bits of one base sample.
fn transcript_sample_bits<S: Suite>() {
    let t = ProofTranscript::<S>::new(&[S::F::ONE]);
    for bits in [0, 1, 5, 20] {
        let s = t.clone().sample().as_canonical_u64();
        assert_eq!(t.clone().sample_bits(bits) as u64, s & ((1 << bits) - 1));
    }
}

/// A bit sample (a query index, a proof of work) has at most 24 bits on
/// KoalaBear (spec §1.5); on Goldilocks any `b` with `2^b < p` is allowed.
#[test]
fn koalabear_bit_samples_are_capped() {
    fn refusal<S: Suite>(bits: usize) -> Option<String> {
        std::panic::catch_unwind(|| ProofTranscript::<S>::new(&[]).sample_bits(bits))
            .err()
            .map(|e| *e.downcast::<String>().expect("a message"))
    }
    for refused in [refusal::<KbP2>, refusal::<KbRpo>, refusal::<KbRpoP2>] {
        assert_eq!(refused(24), None);
        for bits in [25, 30] {
            let message = refused(bits).expect("more than 24 bits");
            assert!(message.contains("on KoalaBear: at most 24"), "{message}");
        }
    }
    assert_eq!(refusal::<GlP2>(57), None);
}

/// The proof hash of a mixed suite `M` is Poseidon2, the permutation of
/// `P2` (`gl-p2`, `kb-p2`), with `M`'s own tags, which are its RPO parent
/// `R`'s (derived with the statement permutation, spec §1.3, §1.5): its
/// proof permutation is `P2`'s permutation, scalar and packed; a node is
/// `P2`'s (no tag); a leaf and a transcript step are the §1.5 constructions
/// on `P2`'s permutation with `M`'s tags. None of them is `R`'s.
fn proofs_hash_with<M: Suite, P2: Suite<F = M::F>, R: Suite<F = M::F>>() {
    use p3_field::{Field, PackedValue};
    assert_eq!((M::WIDTH, M::DIGEST_LEN), (P2::WIDTH, P2::DIGEST_LEN));
    let mut rng = SmallRng::seed_from_u64(6);
    let d = M::DIGEST_LEN;

    // The permutation.
    for _ in 0..4 {
        let x = random_elems::<M>(&mut rng, M::WIDTH);
        let (mut a, mut b, mut c) = (x.clone(), x.clone(), x.clone());
        M::proof_permute(&mut a);
        P2::permute(&mut b);
        R::permute(&mut c);
        assert_eq!(a, b, "{} proof_permute", M::NAME);
        assert_ne!(a, c, "{} proof_permute is not RPO", M::NAME);

        type Pk<F> = <F as Field>::Packing;
        let packed: Vec<Pk<M::F>> = (0..M::WIDTH)
            .map(|_| Pk::<M::F>::from_fn(|_| random_elems::<M>(&mut rng, 1)[0]))
            .collect();
        let (mut a, mut b) = (packed.clone(), packed);
        M::proof_permute_packed(&mut a);
        P2::permute_packed(&mut b);
        for l in 0..Pk::<M::F>::WIDTH {
            let lane = |s: &[Pk<M::F>]| s.iter().map(|p| p.as_slice()[l]).collect::<Vec<_>>();
            assert_eq!(
                lane(&a),
                lane(&b),
                "{} proof_permute_packed lane {l}",
                M::NAME
            );
        }
    }

    // The proof tags are the statement suite's.
    for dst in [
        Dst::ProofLeafV1,
        Dst::ProofTranscriptV1,
        Dst::ProofRngV1,
        Dst::ProofRngCtrV1,
    ] {
        assert_eq!(dst_tag::<M>(dst), dst_tag::<R>(dst), "{} {dst:?}", M::NAME);
    }

    // A node: P2's compression.
    let l = Digest(random_elems::<M>(&mut rng, d));
    let r = Digest(random_elems::<M>(&mut rng, d));
    assert_eq!(proof_compress::<M>(&l, &r), proof_compress::<P2>(&l, &r));
    assert_ne!(proof_compress::<M>(&l, &r), proof_compress::<R>(&l, &r));

    // A leaf of two blocks.
    let x = random_elems::<M>(&mut rng, proof_rate::<M>() + 3);
    let leaf = proof_leaf_hash::<M>(&x);
    assert_eq!(leaf.0, leaf_with::<M>(&x, P2::permute));
    assert_ne!(leaf, proof_leaf_hash::<R>(&x));

    // A transcript step: a binding of three elements, then a sample.
    let binding = random_elems::<M>(&mut rng, 3);
    let mut state = vec![M::F::ZERO; M::WIDTH];
    state[1..d].copy_from_slice(&dst_tag::<M>(Dst::ProofTranscriptV1));
    state[d..d + 3].copy_from_slice(&binding);
    state[M::WIDTH - 1] = M::F::ONE;
    P2::permute(&mut state);
    let sample = ProofTranscript::<M>::new(&binding).sample();
    assert_eq!(sample, state[d], "{} transcript", M::NAME);
    assert_ne!(sample, ProofTranscript::<R>::new(&binding).sample());
}

#[test]
fn mixed_suites_hash_proofs_with_poseidon2() {
    proofs_hash_with::<GlRpoP2, GlP2, GlRpo>();
    proofs_hash_with::<KbRpoP2, KbP2, KbRpo>();
}

macro_rules! suite_tests {
    ($($m:ident: $suite:ty, $rate:literal;)*) => {$(
        mod $m {
            use super::*;
            #[test]
            fn rate_is_r_minus_one() {
                super::rate_is_r_minus_one::<$suite>($rate);
            }
            #[test]
            fn leaf_matches_spec() {
                super::leaf_matches_spec::<$suite>();
            }
            #[test]
            fn leaf_binds_length() {
                super::leaf_binds_length::<$suite>();
            }
            #[test]
            fn leaf_differs_from_statement_hash() {
                super::leaf_differs_from_statement_hash::<$suite>();
            }
            #[test]
            fn node_matches_spec() {
                super::node_matches_spec::<$suite>();
            }
            #[test]
            fn transcript_matches_spec() {
                super::transcript_matches_spec::<$suite>();
            }
            #[test]
            fn transcript_pow() {
                super::transcript_pow::<$suite>();
            }
            #[test]
            fn transcript_pow_state() {
                super::transcript_pow_state::<$suite>();
            }
            #[test]
            fn transcript_sample_bits() {
                super::transcript_sample_bits::<$suite>();
            }
        }
    )*};
}

suite_tests! {
    gl_p2: GlP2, 7;
    gl_rpo: GlRpo, 7;
    kb_p2: KbP2, 14;
    kb_rpo: KbRpo, 14;
    gl_rpo_p2: GlRpoP2, 7;
    kb_rpo_p2: KbRpoP2, 14;
}
