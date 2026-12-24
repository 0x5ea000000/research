//! The prover and the verifier end to end, on the tracer at test parameters,
//! through the public entry points.

use std::sync::OnceLock;
use std::time::Instant;

use pq_prover_d::circuit::tracer::Tracer;
use pq_prover_d::config::{DParams, Refusal, StageParams};
use pq_prover_d::encode::DecodeError;
use pq_prover_d::{ProveError, VerifyError};
use rand::rngs::StdRng;
use rand::{Rng, RngExt, SeedableRng};

fn tracer() -> &'static Tracer {
    static T: OnceLock<Tracer> = OnceLock::new();
    T.get_or_init(|| Tracer::new_unchecked(DParams::test()).expect("test parameters"))
}

/// A block, its hash and an honest proof.
const MSG: [u8; 32] = [6; 32];

fn honest() -> &'static ([u8; 64], [u8; 32], Vec<u8>) {
    static P: OnceLock<([u8; 64], [u8; 32], Vec<u8>)> = OnceLock::new();
    P.get_or_init(|| {
        let mut block = [0u8; 64];
        StdRng::seed_from_u64(7).fill_bytes(&mut block);
        let hash = *blake3::hash(&block).as_bytes();
        let t = Instant::now();
        let proof = tracer().prove(&hash, &block, &MSG).expect("honest witness");
        eprintln!("prove: {:?}, {} bytes", t.elapsed(), proof.len());
        (block, hash, proof)
    })
}

#[test]
fn honest_proof_verifies() {
    let (_, hash, proof) = honest();
    let t = Instant::now();
    assert_eq!(tracer().verify(hash, &MSG, proof), Ok(()));
    eprintln!("verify: {:?}", t.elapsed());
    let i = &tracer().config.instance();
    eprintln!(
        "instance: {} constraints, {} witness bits, {} public bits, half 2^{}, nnz {}",
        i.rows.len(),
        i.num_witness,
        i.num_public,
        i.log_half,
        i.rows.iter().flatten().map(Vec::len).sum::<usize>()
    );
    // Another block's hash, and another statement's verifier, refuse it.
    let mut other = *hash;
    other[0] ^= 1;
    assert!(tracer().verify(&other, &MSG, proof).is_err());
    let three = Tracer::new_unchecked(DParams {
        stages: vec![
            StageParams {
                log_fold: 2,
                log_inv_rate: 2,
                queries: 8,
                pow: 0
            };
            3
        ],
        salt_elems: 3,
    })
    .unwrap();
    assert!(three.verify(hash, &MSG, proof).is_err());
    // Two proofs of one statement differ (fresh entropy), and both verify.
    let again = tracer().prove(hash, &honest().0, &MSG).unwrap();
    assert_ne!(&again, proof);
    assert_eq!(tracer().verify(hash, &MSG, &again), Ok(()));
}

#[test]
fn other_configurations_prove_and_verify() {
    let (block, hash, _) = honest();
    for stages in [
        vec![StageParams {
            log_fold: 8,
            log_inv_rate: 1,
            queries: 3,
            pow: 0,
        }],
        vec![
            StageParams {
                log_fold: 1,
                log_inv_rate: 3,
                queries: 20,
                pow: 0
            };
            5
        ],
        vec![
            StageParams {
                log_fold: 3,
                log_inv_rate: 1,
                queries: 1,
                pow: 0,
            },
            StageParams {
                log_fold: 5,
                log_inv_rate: 4,
                queries: 40,
                pow: 0,
            },
        ],
    ] {
        let t = Tracer::new_unchecked(DParams {
            stages,
            salt_elems: 3,
        })
        .unwrap();
        let proof = t.prove(hash, block, &MSG).unwrap();
        assert_eq!(t.verify(hash, &MSG, &proof), Ok(()));
    }
}

#[test]
fn wrong_witness_is_refused() {
    let (block, hash, _) = honest();
    let mut bad = *block;
    bad[17] ^= 0x10;
    let refused = |hash, block| {
        let proof = tracer().prove(hash, block, &MSG);
        assert!(matches!(proof, Err(ProveError::Unsatisfied { .. })));
    };
    refused(hash, &bad);
    let mut bad_hash = *hash;
    bad_hash[31] ^= 0x80;
    refused(&bad_hash, block);
}

#[test]
fn refusals() {
    let s = |log_fold, queries| StageParams {
        log_fold,
        log_inv_rate: 2,
        queries,
        pow: 0,
    };
    let p = |stages| DParams {
        stages,
        salt_elems: 3,
    };
    assert_eq!(Tracer::new(p(vec![])).err(), Some(Refusal::NoStage));
    assert_eq!(Tracer::new(p(vec![s(0, 8)])).err(), Some(Refusal::Fold));
    assert_eq!(
        Tracer::new(p(vec![StageParams {
            log_fold: 4,
            log_inv_rate: 0,
            queries: 8,
            pow: 0
        }]))
        .err(),
        Some(Refusal::Rate)
    );
    assert_eq!(Tracer::new(p(vec![s(4, 0)])).err(), Some(Refusal::Queries));
    assert_eq!(
        Tracer::new(p(vec![StageParams {
            log_fold: 1,
            log_inv_rate: 25,
            queries: 8,
            pow: 0
        }]))
        .err(),
        Some(Refusal::Domain)
    );
    // Two salt elements are 128 bits, below 128 + log2 L.
    assert_eq!(
        Tracer::new(DParams {
            stages: vec![s(4, 8)],
            salt_elems: 2
        })
        .err(),
        Some(Refusal::Salt)
    );
}

#[test]
fn encoding_is_canonical() {
    let (_, hash, proof) = honest();
    let v = tracer();
    let mut long = proof.clone();
    long.push(0);
    assert_eq!(
        v.verify(hash, &MSG, &long),
        Err(VerifyError::Decode(DecodeError::Trailing))
    );
    for cut in [0, 1, 31, 32, proof.len() / 2, proof.len() - 1] {
        assert_eq!(
            v.verify(hash, &MSG, &proof[..cut]),
            Err(VerifyError::Decode(DecodeError::Truncated)),
            "cut at {cut}"
        );
    }
}

/// Every random single-byte change and every truncation is rejected, and
/// nothing panics (a panic fails the test).
#[test]
fn flipped_and_truncated_proofs_are_rejected() {
    let (_, hash, proof) = honest();
    let v = tracer();
    let mut rng = StdRng::seed_from_u64(11);
    let t = Instant::now();
    for _ in 0..3000 {
        let mut bad = proof.clone();
        let at = rng.random_range(0..bad.len());
        bad[at] ^= rng.random_range(1..=255u8);
        assert!(
            v.verify(hash, &MSG, &bad).is_err(),
            "flip at byte {at} accepted"
        );
    }
    for cut in (0..proof.len()).step_by(7) {
        assert!(v.verify(hash, &MSG, &proof[..cut]).is_err());
    }
    eprintln!(
        "3000 flips and {} truncations: {:?}",
        proof.len().div_ceil(7),
        t.elapsed()
    );
}
