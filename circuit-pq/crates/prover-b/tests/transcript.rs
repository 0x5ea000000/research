//! Tests of B's transcript, binding and grinding (spec §1.5, §2.6 O6,
//! §12.2):
//!
//! - [`Transcript`] is the §1.5 duplex: random operation sequences give the
//!   outputs of the reference `ProofTranscript` in all six suites;
//! - grinding returns the smallest witness, the same on one thread and
//!   sixteen, also when it is the last candidate of the search's first
//!   run or the first of the second; at `g = 0` the witness is
//!   `0` and only `0` passes;
//! - query indices are capped at 24 bits on KoalaBear;
//! - the binding is §12.2's layout, rejects byte inputs of another length,
//!   and parts from prover A's at the element after item 2 (`13` in A, `|b|`
//!   in B), so neither binding is a prefix of the other; the suite name
//!   alone moves it (two suites of one field part inside item 2).

use p3_field::{ExtensionField, PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{
    Digest, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, PROVER_B_PROTOCOLS, ProofTranscript, Suite,
    bytes_to_elems,
};
use pq_prover::{Binding, ByteInputsError, ConfigParams, StatementId, ZkParams};
use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::{BConfig, Batching, Candidate, Transcript, binding};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

fn elem<F: PrimeField64>(rng: &mut StdRng) -> F {
    F::from_u64(rng.random_range(0..F::ORDER_U64))
}

fn elems<F: PrimeField64>(rng: &mut StdRng, n: usize) -> Vec<F> {
    (0..n).map(|_| elem(rng)).collect()
}

/// One random operation sequence on B's transcript and on the reference,
/// every output compared.
fn duplex_matches<S: Suite, EF: ExtensionField<S::F>>(seed: u64) {
    let mut rng = StdRng::seed_from_u64(seed);
    let start = rng.random_range(0..40);
    let binding = elems::<S::F>(&mut rng, start);
    let mut b = Transcript::<S>::new(&binding);
    let mut r = ProofTranscript::<S>::new(&binding);
    for _ in 0..300 {
        match rng.random_range(0..9) {
            0 => {
                let x = elem(&mut rng);
                b.observe(x);
                r.observe(x);
            }
            1 => {
                let n = rng.random_range(0..20);
                let xs = elems::<S::F>(&mut rng, n);
                b.observe_slice(&xs);
                xs.iter().for_each(|&x| r.observe(x));
            }
            2 => {
                let x = EF::from_basis_coefficients_fn(|_| elem(&mut rng));
                b.observe_ext(&x);
                r.observe_ext(&x);
            }
            3 => {
                let d = Digest(elems::<S::F>(&mut rng, S::DIGEST_LEN));
                b.observe_digest(&d);
                d.0.iter().for_each(|&x| r.observe(x));
            }
            4 => assert_eq!(b.sample(), r.sample()),
            5 => assert_eq!(b.sample_ext::<EF>(), r.sample_ext::<EF>()),
            6 => {
                let log_n = rng.random_range(0..=20);
                assert_eq!(b.sample_index(log_n), r.sample_bits(log_n));
            }
            7 => {
                let bits = rng.random_range(0..=6);
                assert_eq!(b.grind(bits), r.grind(bits));
            }
            _ => {
                let bits = rng.random_range(0..=4);
                let w = if rng.random_range(0..2) == 0 {
                    S::F::ZERO
                } else {
                    elem(&mut rng)
                };
                assert_eq!(b.check_pow(bits, w), r.check_witness(bits, w));
            }
        }
    }
    assert_eq!(b.sample(), r.sample());
}

#[test]
fn matches_reference_duplex() {
    for seed in 0..4 {
        duplex_matches::<GlP2, Gl3>(seed);
        duplex_matches::<GlP2, Gl5>(seed);
        duplex_matches::<GlRpo, Gl3>(seed);
        duplex_matches::<GlRpo, Gl5>(seed);
        duplex_matches::<KbP2, Kb5>(seed);
        duplex_matches::<KbP2, Kb8>(seed);
        duplex_matches::<KbRpo, Kb5>(seed);
        duplex_matches::<KbRpo, Kb8>(seed);
        duplex_matches::<GlRpoP2, Gl3>(seed);
        duplex_matches::<KbRpoP2, Kb5>(seed);
        duplex_matches::<KbP2, Kb6>(seed);
        duplex_matches::<KbRpo, Kb6>(seed);
        duplex_matches::<KbRpoP2, Kb6>(seed);
    }
}

fn in_pool<T: Send>(threads: usize, f: impl FnOnce() -> T + Send) -> T {
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .expect("thread pool")
        .install(f)
}

/// The witness at `g = 12` and the transcript after it, on one thread and
/// on sixteen; both equal the reference's sequential smallest witness.
fn grind_threads<S: Suite>() {
    let binding: Vec<S::F> = (0..23).map(S::F::from_u64).collect();
    let run = |threads| {
        in_pool(threads, || {
            let mut t = Transcript::<S>::new(&binding);
            let w = t.grind(12);
            (w, t.sample())
        })
    };
    let one = run(1);
    let sixteen = run(16);
    assert_eq!(one, sixteen);
    let mut r = ProofTranscript::<S>::new(&binding);
    assert_eq!(r.grind(12), one.0);
    assert_eq!(r.sample(), one.1);
    let mut v = Transcript::<S>::new(&binding);
    assert!(v.check_pow(12, one.0));
}

#[test]
fn grind_is_deterministic_across_threads() {
    grind_threads::<GlP2>();
    grind_threads::<GlRpo>();
    grind_threads::<KbP2>();
    grind_threads::<KbRpo>();
    grind_threads::<GlRpoP2>();
    grind_threads::<KbRpoP2>();
}

/// The proof-of-work bits of the run-boundary test; the search's runs are
/// `2^10` candidates (one run per thread per round).
const BOUNDARY_BITS: usize = 10;

/// The smallest witness of [`BOUNDARY_BITS`] bits for the transcript that
/// observed `binding`, if it is at most `limit`: the reference duplex,
/// witness by witness.
fn smallest_witness<S: Suite>(binding: &[S::F], limit: u64) -> Option<u64> {
    let start = ProofTranscript::<S>::new(binding);
    (0..=limit).find(|&w| {
        start
            .clone()
            .check_witness(BOUNDARY_BITS, S::F::from_u64(w))
    })
}

/// Transcripts (bindings `[seed]`, `seed = 0, 1, …`) whose smallest
/// witness at `g = 10` is the last candidate of the search's first run
/// (`1023`), then the first of the second (`1024`; the second round on one
/// thread, the second run of the first round on sixteen): `grind` returns
/// it, on one thread and on sixteen. About one seed in 2 800 for each.
fn grind_boundary<S: Suite>() {
    let run = 1u64 << BOUNDARY_BITS;
    for target in [run - 1, run] {
        let seed = (0..200_000u64)
            .find(|&seed| smallest_witness::<S>(&[S::F::from_u64(seed)], run) == Some(target))
            .unwrap_or_else(|| panic!("{}: no transcript with smallest witness {target}", S::NAME));
        let binding = [S::F::from_u64(seed)];
        for threads in [1, 16] {
            let w = in_pool(threads, || {
                Transcript::<S>::new(&binding).grind(BOUNDARY_BITS)
            });
            assert_eq!(
                w.as_canonical_u64(),
                target,
                "{} seed {seed}, {threads} threads",
                S::NAME
            );
        }
    }
}

/// The run boundary of the parallel search, on both fields' packings
/// (release builds: the search over transcripts takes seconds there).
#[test]
#[cfg_attr(debug_assertions, ignore = "release builds: a search over transcripts")]
fn grind_finds_a_witness_at_the_run_boundary() {
    grind_boundary::<GlP2>();
    grind_boundary::<KbP2>();
}

/// At `g = 0` the witness is `0` and nothing is observed or sampled.
fn grind_zero<S: Suite>() {
    let binding: Vec<S::F> = (0..5).map(S::F::from_u64).collect();
    let mut t = Transcript::<S>::new(&binding);
    assert_eq!(t.grind(0), S::F::ZERO);
    assert_eq!(t.sample(), Transcript::<S>::new(&binding).sample());
}

#[test]
fn grind_zero_is_zero() {
    grind_zero::<GlP2>();
    grind_zero::<GlRpo>();
    grind_zero::<KbP2>();
    grind_zero::<KbRpo>();
}

fn check_pow_zero<S: Suite>() {
    let mut t = Transcript::<S>::new(&[]);
    for w in [1, 2, S::F::ORDER_U64 - 1] {
        assert!(!t.check_pow(0, S::F::from_u64(w)));
    }
    assert!(t.check_pow(0, S::F::ZERO));
    // Nothing observed or sampled.
    assert_eq!(t.sample(), Transcript::<S>::new(&[]).sample());
}

#[test]
fn check_pow_rejects_nonzero_at_zero_bits() {
    check_pow_zero::<GlP2>();
    check_pow_zero::<GlRpo>();
    check_pow_zero::<KbP2>();
    check_pow_zero::<KbRpo>();
}

#[test]
fn kb_index_bits_allowed_to_24() {
    let mut kb = Transcript::<KbP2>::new(&[]);
    assert!(kb.sample_index(24) < 1 << 24);
    let mut kb = Transcript::<KbRpo>::new(&[]);
    assert!(kb.sample_index(24) < 1 << 24);
    // Goldilocks is not capped at 24.
    let mut gl = Transcript::<GlP2>::new(&[]);
    assert!(gl.sample_index(32) < 1 << 32);
}

#[test]
#[should_panic(expected = "24")]
fn kb_index_bits_capped() {
    Transcript::<KbP2>::new(&[]).sample_index(25);
}

#[test]
#[should_panic(expected = "24")]
fn kb_rpo_index_bits_capped() {
    Transcript::<KbRpo>::new(&[]).sample_index(25);
}

/// A FRI configuration with pairwise distinct values where it matters.
fn fri_config(k: usize, salt_elems: usize) -> BConfig {
    BConfig {
        candidate: Candidate::Fri,
        k,
        log_blowup: 2,
        num_queries: 40,
        pow_lookup: 5,
        pow_ood: 6,
        pow_batch: 7,
        pow_commit: 8,
        pow_query: 9,
        batching: Batching::Independent,
        salt_elems,
        cap_height: 4,
        iopp_params: vec![2, 5, 1],
    }
}

fn digest<S: Suite>(start: u64) -> Vec<S::F> {
    (start..start + S::DIGEST_LEN as u64)
        .map(S::F::from_u64)
        .collect()
}

/// Spec §12.2 on ZKTransfer, gl-p2, FRI, rebuilt element by element.
#[test]
fn binding_layout() {
    type F = <GlP2 as Suite>::F;
    let f = |x: u64| F::from_u64(x);
    let msg: [u8; 32] = core::array::from_fn(|i| i as u8 * 7 + 1);
    let cfg = fri_config(3, 3);
    let d = digest::<GlP2>(100);
    let got = binding::<GlP2>(StatementId::ZK_TRANSFER, &cfg, &d, &[&msg]).expect("binding");

    let mut expected = vec![f(22)];
    expected.extend(bytes_to_elems::<F>(b"logos-pq/ZKTransfer/v2"));
    expected.push(f(5));
    expected.extend(bytes_to_elems::<F>(b"gl-p2"));
    expected.push(f(24));
    expected.extend(bytes_to_elems::<F>(b"logos-pq/prover-b/fri/v1"));
    // [protocol, k, log_blowup, num_queries, pow_lookup, pow_ood,
    // pow_batch, pow_commit, pow_query, batching, salt_elems, cap_height,
    // n_iopp, log_arity, log_final_len, input_coset_leaves], prefixed by
    // 13 + n_iopp = 16.
    expected.push(f(16));
    expected.extend(
        [1, 3, 2, 40, 5, 6, 7, 8, 9, 1, 3, 4, 3, 2, 5, 1]
            .iter()
            .map(|&x| f(x)),
    );
    expected.push(f(4));
    expected.extend_from_slice(&d);
    expected.push(f(32));
    expected.extend(bytes_to_elems::<F>(&msg));
    // 32 bytes on Goldilocks: 5 elements (spec §2.5).
    assert_eq!(bytes_to_elems::<F>(&msg).len(), 5);
    assert_eq!(got, expected);

    // `batching = 0` for powers of one challenge.
    let powers = BConfig {
        batching: Batching::Powers,
        ..cfg.clone()
    };
    let list = powers.to_elems::<F>();
    assert_eq!(list.len(), BConfig::FIXED_LEN + 3);
    assert_eq!(list[9], F::ZERO);
    assert_eq!(cfg.to_elems::<F>()[9], F::ONE);
}

/// Every configuration value changes the binding.
#[test]
fn every_config_value_binds() {
    let base = fri_config(3, 3);
    let d = digest::<GlP2>(100);
    let msg = [0u8; 32];
    let of = |c: &BConfig| binding::<GlP2>(StatementId::POL, c, &d, &[&msg]).expect("binding");
    let honest = of(&base);
    let bump: [fn(&mut BConfig); 16] = [
        |c| c.candidate = Candidate::Stir,
        |c| c.k += 1,
        |c| c.log_blowup += 1,
        |c| c.num_queries += 1,
        |c| c.pow_lookup += 1,
        |c| c.pow_ood += 1,
        |c| c.pow_batch += 1,
        |c| c.pow_commit += 1,
        |c| c.pow_query += 1,
        |c| c.batching = Batching::Powers,
        |c| c.salt_elems += 1,
        |c| c.cap_height += 1,
        |c| c.iopp_params[0] += 1,
        |c| c.iopp_params[1] += 1,
        |c| c.iopp_params[2] = 0,
        |c| c.iopp_params.push(0),
    ];
    for b in bump {
        let mut c = base.clone();
        b(&mut c);
        assert_ne!(of(&c), honest);
    }
}

#[test]
fn binding_rejects_byte_length() {
    let cfg = fri_config(3, 3);
    let d = digest::<GlP2>(100);
    let buf = [0u8; 40];
    for n in [31, 33] {
        for id in [StatementId::ZK_TRANSFER, StatementId::POL] {
            assert_eq!(
                binding::<GlP2>(id, &cfg, &d, &[&buf[..n]]),
                Err(ByteInputsError {
                    expected: vec![32],
                    got: vec![n],
                })
            );
        }
    }
    // Another count.
    assert!(binding::<GlP2>(StatementId::POL, &cfg, &d, &[]).is_err());
    assert!(binding::<GlP2>(StatementId::POL, &cfg, &d, &[&buf[..32], &buf[..32]]).is_err());
    for (one, two) in [(15, 16), (16, 17), (16, 15)] {
        assert!(binding::<GlP2>(StatementId::POQ, &cfg, &d, &[&buf[..one], &buf[..two]]).is_err());
    }
    // The length is checked before anything else: a wrong-length byte
    // input with a malformed digest is an `Err`, not a panic.
    assert!(binding::<GlP2>(StatementId::POL, &cfg, &[], &[&buf[..31]]).is_err());
}

/// The candidates are the protocol strings of `PROVER_B_PROTOCOLS`, in
/// order, with the protocol elements 1, 2, 3 (§12.2): the binding derives
/// both from one value, so they cannot disagree.
#[test]
fn candidates_name_the_protocol_strings() {
    assert_eq!(Candidate::ALL.len(), PROVER_B_PROTOCOLS.len());
    for (i, c) in Candidate::ALL.into_iter().enumerate() {
        assert_eq!(c.value(), i + 1);
        assert_eq!(c.protocol(), PROVER_B_PROTOCOLS[i]);
    }
    assert_eq!(Candidate::Fri.protocol(), "logos-pq/prover-b/fri/v1");
}

/// For every statement and protocol string: B's real binding and A's real
/// `Binding` share items 1–2, then part at the next element (`13` in A,
/// `|b| ≠ 13` in B), so neither is a prefix of the other and the
/// transcripts differ.
fn b_and_a_differ<S: Suite>(k: usize, salt_elems: usize) {
    let f = |x: usize| S::F::from_u64(x as u64);
    let d = digest::<S>(7);
    let a_cfg = ConfigParams {
        extension_degree: k,
        params: ZkParams::baseline(k),
        salt_elems,
    };
    let (msg, kp) = ([3u8; 32], [4u8; 16]);
    for (id, inputs) in [
        (StatementId::ZK_TRANSFER, vec![&msg[..]]),
        (StatementId::POL, vec![&msg[..]]),
        (StatementId::POQ, vec![&kp[..], &kp[..]]),
    ] {
        let a = Binding::new::<S>(&id, &a_cfg, &Digest(d.clone()), &inputs).expect("A binding");
        let a = a.elems();
        let prefix = Binding::<S::F>::statement_prefix::<S>(&id);
        assert_eq!(&a[..prefix.len()], &prefix[..]);
        assert_eq!(a[prefix.len()], f(ConfigParams::LEN));
        assert_eq!(ConfigParams::LEN, 13);
        for candidate in Candidate::ALL {
            let protocol = candidate.protocol();
            let cfg = BConfig {
                candidate,
                ..fri_config(k, salt_elems)
            };
            let b = binding::<S>(id, &cfg, &d, &inputs).expect("B binding");
            assert_eq!(&b[..prefix.len()], &prefix[..], "items 1–2 shared");
            assert_ne!(protocol.len(), 13);
            assert_eq!(b[prefix.len()], f(protocol.len()));
            assert_ne!(b[prefix.len()], a[prefix.len()]);
            assert!(!a.starts_with(&b), "{}: B a prefix of A", id.name());
            assert!(!b.starts_with(a), "{}: A a prefix of B", id.name());
            assert_ne!(
                Transcript::<S>::new(&b).sample(),
                ProofTranscript::<S>::new(a).sample()
            );
        }
    }
}

#[test]
fn b_and_a_bindings_differ() {
    for k in [3, 5] {
        b_and_a_differ::<GlP2>(k, 3);
        b_and_a_differ::<GlRpo>(k, 3);
    }
    for k in [5, 6, 8] {
        b_and_a_differ::<KbP2>(k, 5);
        b_and_a_differ::<KbRpo>(k, 5);
    }
}

/// The suite name alone moves the binding: two suites of one field, with
/// the same statement, configuration, circuit digest and byte inputs, give
/// bindings that first differ inside item 2 (the suite name) and agree
/// after it.
fn suite_binds<S: Suite, S2: Suite<F = S::F>>(k: usize, salt_elems: usize) {
    assert_eq!(S::DIGEST_LEN, S2::DIGEST_LEN);
    let d = digest::<S>(11);
    let cfg = fri_config(k, salt_elems);
    let msg = [5u8; 32];
    let id = StatementId::ZK_TRANSFER;
    let one = binding::<S>(id, &cfg, &d, &[&msg]).expect("binding");
    let two = binding::<S2>(id, &cfg, &d, &[&msg]).expect("binding");
    let (p1, p2) = (
        Binding::<S::F>::statement_prefix::<S>(&id).len(),
        Binding::<S::F>::statement_prefix::<S2>(&id).len(),
    );
    let item1 = 1 + bytes_to_elems::<S::F>(id.name().as_bytes()).len();
    let first = one
        .iter()
        .zip(&two)
        .position(|(x, y)| x != y)
        .expect("the bindings differ");
    assert!(item1 <= first && first < p1.min(p2), "{first}");
    assert_eq!(&one[..item1], &two[..item1]);
    assert_eq!(&one[p1..], &two[p2..]);
}

#[test]
fn suite_name_binds() {
    suite_binds::<GlP2, GlRpo>(3, 3);
    suite_binds::<KbP2, KbRpo>(5, 5);
    suite_binds::<GlRpo, GlRpoP2>(3, 3);
    suite_binds::<KbRpo, KbRpoP2>(5, 5);
}

/// With the operation log: a prover that grinds and a verifier that checks
/// record the same operations.
#[cfg(feature = "log")]
#[test]
fn log_is_the_same_for_prover_and_verifier() {
    use p3_field::BasedVectorSpace;
    use pq_prover_b::transcript::Op;
    type F = <KbP2 as Suite>::F;
    let binding = [F::from_u64(9)];
    let mut p = Transcript::<KbP2>::new(&binding);
    let mut v = Transcript::<KbP2>::new(&binding);
    p.observe(F::from_u64(1));
    v.observe(F::from_u64(1));
    let w = p.grind(6);
    assert!(v.check_pow(6, w));
    let z = p.sample_ext::<Kb5>();
    assert_eq!(v.sample_ext::<Kb5>(), z);
    assert_eq!(p.sample_index(10), v.sample_index(10));
    assert_eq!(p.log(), v.log());
    let coeffs: Vec<u64> = BasedVectorSpace::<F>::as_basis_coefficients_slice(&z)
        .iter()
        .map(|c: &F| c.as_canonical_u64())
        .collect();
    assert_eq!(p.log()[0], Op::Observe(9));
    assert_eq!(p.log()[1], Op::Observe(1));
    assert_eq!(
        p.log()[2],
        Op::Pow {
            bits: 6,
            witness: w.as_canonical_u64(),
            valid: true
        }
    );
    for (i, &c) in coeffs.iter().enumerate() {
        assert_eq!(p.log()[3 + i], Op::Sample(c));
    }
    assert!(matches!(p.log()[8], Op::SampleIndex { log_n: 10, .. }));
    assert_eq!(p.log().len(), 9);
}
