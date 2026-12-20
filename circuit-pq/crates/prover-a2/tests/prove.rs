//! Prover A2 (spec §13): every statement, suite and extension proves, the
//! verifier accepts the proof, and its decoding encodes back to the same
//! bytes; a proof released after restarts verifies; fixed entropy gives
//! fixed bytes (pinned per suite); two proofs share no salt; forced bad
//! challenges restart the attempt without a panic; the masks, the
//! randomizer and the salts come from their own generators; a configuration
//! is refused exactly when the calculator refuses it.
//!
//! In debug builds the gate and hash circuits are proven; release builds
//! add ZKTransfer, PoL and PoQ in its three roles.

mod common;

use common::{
    Gl3, Gl5, Instance, Kb5, Kb8, entropy, fnv1a64, gate, hash, hash_circuit, instances, params,
};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::RowMajorMatrix;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover::{Binding, ProofRng};
use pq_prover_a2::decode;
use pq_prover_a2::encode::{self, A2Proof};
use pq_prover_a2::prove::{ProveError, Restart};
use pq_prover_a2::testing::{BadZeta, Faults};
use pq_prover_a2::transcript;
use pq_prover_a2::{A2Config, A2Params, GlA2Config, KbA2Config, Refusal};
use pq_prover_b::field::Kb6;
use pq_prover_b::zk::{masks, randomizer};
use pq_security::prover_a2::{self, A2Shape};
use pq_security::{BaseField, Extension};
use rand::SeedableRng;

// ---------------------------------------------------------------------------
// The tests, per suite.

/// A suite module's helpers at one extension `EF` (the configuration type
/// `$cfg<S, EF>`, digests of `$d` elements).
macro_rules! ext_helpers {
    ($cfg:ident, $d:literal, $ef:ty) => {
        pub type EF = $ef;
        pub type Proof = A2Proof<F, EF, $d>;

        pub fn config(inst: &Instance<S>, params: A2Params) -> Result<$cfg<S, EF>, Refusal> {
            A2Config::new(inst.id, (inst.circuit)(), params)
        }

        /// Proves `inst` with the entropy `seed`; checks that the verifier
        /// accepts the proof, with a key from its own setup, and that the
        /// decoding encodes back to the bytes. (The prover itself refuses openings
        /// whose batched terms are not the calculator's `N`.)
        pub fn prove(inst: &Instance<S>, seed: u64) -> (Vec<u8>, Proof) {
            let cfg = config(inst, params::<S, EF>()).expect("accepted");
            let key = cfg.setup();
            let proven = cfg
                .prove_with_entropy(
                    &key,
                    &inst.publics,
                    &inst.witness,
                    &inst.byte_inputs(),
                    entropy(seed),
                )
                .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name));
            let verifier = config(inst, params::<S, EF>()).expect("accepted");
            verifier
                .verify(
                    &verifier.setup().verifier_key(),
                    &inst.publics,
                    &inst.byte_inputs(),
                    &proven.bytes,
                )
                .unwrap_or_else(|e| panic!("{} {}: rejected: {e}", S::NAME, inst.name));
            let proof: Proof = decode::decode::<S, EF, $d>(&proven.bytes, &cfg.proof_shape())
                .unwrap_or_else(|e| panic!("{} {}: decode: {e}", S::NAME, inst.name));
            assert_eq!(
                encode::encode::<S, EF, $d>(&proof),
                proven.bytes,
                "{} {}: the decoding encodes back",
                S::NAME,
                inst.name
            );
            (proven.bytes, proof)
        }

        #[allow(dead_code)]
        pub fn decode(cfg: &$cfg<S, EF>, bytes: &[u8]) -> Proof {
            decode::decode::<S, EF, $d>(bytes, &cfg.proof_shape()).expect("decode")
        }
    };
}

macro_rules! suite_tests {
    ($m:ident, $suite:ty, $cfg:ident, $d:literal, $ef_a:ty, $ef_b:ty, $pin:expr) => {
        mod $m {
            use super::*;

            type S = $suite;
            type F = <S as Suite>::F;

            mod ea {
                use super::*;
                ext_helpers!($cfg, $d, $ef_a);
            }

            mod eb {
                use super::*;
                ext_helpers!($cfg, $d, $ef_b);
            }

            #[test]
            fn every_statement_suite_extension_proves_and_verifies() {
                for inst in instances::<S>() {
                    ea::prove(&inst, 1);
                    eb::prove(&inst, 1);
                }
            }

            #[test]
            fn a2_same_entropy_same_bytes() {
                let inst = hash::<S>();
                let (a, _) = ea::prove(&inst, 7);
                let (b, _) = ea::prove(&inst, 7);
                let (c, _) = ea::prove(&inst, 8);
                assert_eq!(a, b);
                assert_ne!(a, c);
            }

            #[test]
            fn a2_proof_bytes_pinned() {
                let (bytes, _) = ea::prove(&gate::<S>(3), 42);
                let got = fnv1a64(&bytes);
                assert_eq!(
                    got,
                    $pin,
                    "{}: proof bytes changed: {got:#018x} ({} bytes)",
                    S::NAME,
                    bytes.len()
                );
            }

            /// The salts of a proof's private trees: the main, LogUp and
            /// quotient trees' and every FRI layer's.
            fn private_salts(proof: &ea::Proof) -> Vec<Vec<F>> {
                let prep = usize::from(proof.input_openings.len() == 4);
                proof.input_openings[prep..]
                    .iter()
                    .flat_map(|o| o.salts.iter().cloned())
                    .chain(
                        proof
                            .layer_openings
                            .iter()
                            .flat_map(|o| o.salts.iter().cloned()),
                    )
                    .collect()
            }

            #[test]
            fn two_proofs_share_no_salt() {
                let inst = hash::<S>();
                let (_, a) = ea::prove(&inst, 1);
                let (_, b) = ea::prove(&inst, 2);
                let a = private_salts(&a);
                let b = private_salts(&b);
                assert!(!a.is_empty());
                for s in &a {
                    assert!(!b.contains(s), "a salt in both proofs");
                }
            }

            #[test]
            fn zeta_in_coset_restarts() {
                let inst = gate::<S>(3);
                let cfg = ea::config(&inst, params::<S, ea::EF>()).expect("accepted");
                let key = cfg.setup();
                let faults = Faults {
                    zeta: vec![
                        (0, BadZeta::LdeCoset),
                        (1, BadZeta::Zero),
                        (2, BadZeta::TraceDomain),
                    ],
                    ..Faults::default()
                };
                let (proven, draws) = cfg
                    .prove_traced(&key, &inst.publics, &inst.witness, &[], entropy(3), &faults)
                    .expect("released at the fourth attempt");
                assert_eq!(proven.attempts, 4);
                assert_eq!(proven.restarts, vec![Restart::Zeta; 3]);
                cfg.verify(&key.verifier_key(), &inst.publics, &[], &proven.bytes)
                    .expect("a proof released after restarts verifies");
                assert_eq!(draws.len(), 4);
                assert_eq!(draws[3].restart, None);
                // The released proof is that of the fourth attempt.
                let (fourth, _) = cfg
                    .prove_traced(
                        &key,
                        &inst.publics,
                        &inst.witness,
                        &[],
                        entropy(3),
                        &Faults {
                            zeta: vec![(0, BadZeta::Zero), (1, BadZeta::Zero), (2, BadZeta::Zero)],
                            ..Faults::default()
                        },
                    )
                    .expect("released at the fourth attempt");
                assert_eq!(fourth.bytes, proven.bytes);
                // Every attempt forced: no proof, no panic.
                let all = Faults {
                    zeta: (0..pq_prover_a2::MAX_ATTEMPTS)
                        .map(|a| (a, BadZeta::LdeCoset))
                        .collect(),
                    ..Faults::default()
                };
                assert!(matches!(
                    cfg.prove_traced(&key, &inst.publics, &inst.witness, &[], entropy(3), &all),
                    Err(ProveError::TooManyRetries { attempts: 8 })
                ));
            }

            #[test]
            fn zero_fingerprint_restarts() {
                let inst = gate::<S>(3);
                let cfg = ea::config(&inst, params::<S, ea::EF>()).expect("accepted");
                let key = cfg.setup();
                let faults = Faults {
                    zero_fingerprint: vec![0, 1],
                    ..Faults::default()
                };
                let (proven, draws) = cfg
                    .prove_traced(&key, &inst.publics, &inst.witness, &[], entropy(4), &faults)
                    .expect("released at the third attempt");
                assert_eq!(proven.attempts, 3);
                assert_eq!(proven.restarts, vec![Restart::LogUpZero; 2]);
                cfg.verify(&key.verifier_key(), &inst.publics, &[], &proven.bytes)
                    .expect("a proof released after restarts verifies");
                // The restart comes before the LogUp masks are drawn.
                assert!(draws[0].main.is_some() && draws[0].logup.is_none());
                assert!(draws[2].logup.is_some() && draws[2].restart.is_none());
                let all = Faults {
                    zero_fingerprint: (0..pq_prover_a2::MAX_ATTEMPTS).collect(),
                    ..Faults::default()
                };
                assert!(matches!(
                    cfg.prove_traced(&key, &inst.publics, &inst.witness, &[], entropy(4), &all),
                    Err(ProveError::TooManyRetries { attempts: 8 })
                ));
            }

            /// The batching challenge recovered in the base field (a proper
            /// subfield of every extension): the attempt restarts.
            #[test]
            fn alpha_in_subfield_restarts() {
                let inst = gate::<S>(3);
                let cfg = ea::config(&inst, params::<S, ea::EF>()).expect("accepted");
                let key = cfg.setup();
                let faults = Faults {
                    alpha: vec![0, 1],
                    ..Faults::default()
                };
                let (proven, draws) = cfg
                    .prove_traced(&key, &inst.publics, &inst.witness, &[], entropy(5), &faults)
                    .expect("released at the third attempt");
                assert_eq!(proven.attempts, 3);
                assert_eq!(proven.restarts, vec![Restart::Alpha; 2]);
                cfg.verify(&key.verifier_key(), &inst.publics, &[], &proven.bytes)
                    .expect("a proof released after restarts verifies");
                // The whole attempt ran, and the next one drew afresh.
                assert!(draws[0].randomizer.is_some());
                assert_ne!(draws[0].randomizer, draws[2].randomizer);
                let all = Faults {
                    alpha: (0..pq_prover_a2::MAX_ATTEMPTS).collect(),
                    ..Faults::default()
                };
                assert!(matches!(
                    cfg.prove_traced(&key, &inst.publics, &inst.witness, &[], entropy(5), &all),
                    Err(ProveError::TooManyRetries { attempts: 8 })
                ));
            }

            #[test]
            fn masks_come_from_their_forks() {
                type EF = ea::EF;
                let k = <EF as BasedVectorSpace<F>>::DIMENSION;
                let inst = hash::<S>();
                let cfg = ea::config(&inst, params::<S, EF>()).expect("accepted");
                let key = cfg.setup();
                let dims = cfg.dims().clone();
                let (proven, draws) = cfg
                    .prove_traced(
                        &key,
                        &inst.publics,
                        &inst.witness,
                        &[],
                        entropy(9),
                        &Faults::default(),
                    )
                    .expect("prove");
                assert_eq!(proven.attempts, 1);
                let binding = cfg.binding(&key, &[]).expect("binding");
                let e = entropy(9)().expect("entropy");
                let mut root =
                    ProofRng::<S>::attempt_root(&binding, 0, &inst.publics, &inst.witness, &e);
                let bulk = cfg.bulk_rng();
                let mut forks: Vec<ProofRng<S>> = (0..6)
                    .map(|_| ProofRng::bulk_from_rng(&mut root, bulk))
                    .collect();
                let d = &draws[0];
                assert_eq!(
                    d.main.as_ref().expect("main masks"),
                    &masks::draw_trace(&mut forks[0], dims.trace_mask, dims.main_width)
                );
                assert_eq!(
                    d.logup.as_ref().expect("LogUp masks"),
                    &masks::draw_trace(&mut forks[1], dims.trace_mask, dims.logup_width)
                );
                assert_eq!(
                    d.quotient.as_ref().expect("quotient masks"),
                    &masks::draw_quotient(&mut forks[2], dims.chunks, dims.quotient_mask, k)
                );
                assert_eq!(
                    d.randomizer.as_ref().expect("randomizer"),
                    &randomizer::draw(&mut forks[3], 1 << dims.log_degree, k)
                );

                // The salts: the input trees' from fork 5 (main, LogUp,
                // quotient, |K| rows each, in commitment order), FRI's layers'
                // from fork 6, the preprocessed tree's from the public root.
                let salt = pq_prover::salt_elems::<S>();
                let lde = 1usize << dims.log_lde;
                let rows = |rng: &mut ProofRng<S>, n: usize| -> Vec<Vec<F>> {
                    let m = RowMajorMatrix::<F>::rand(rng, n, salt);
                    m.values.chunks(salt).map(<[F]>::to_vec).collect()
                };
                let proof = ea::decode(&cfg, &proven.bytes);
                let mut public = ProofRng::<S>::from_rng(&mut ProofRng::<S>::hedge(
                    &Binding::statement_prefix::<S>(&inst.id),
                ));
                let mut expected = vec![rows(&mut public, lde)];
                for _ in 0..3 {
                    expected.push(rows(&mut forks[4], lde));
                }
                assert_eq!(proof.input_openings.len(), 4);
                for (opening, tree) in proof.input_openings.iter().zip(&expected) {
                    for s in &opening.salts {
                        assert!(tree.contains(s), "an input salt from its generator");
                    }
                }
                for (opening, log_leaves) in
                    proof.layer_openings.iter().zip(dims.layer_log_leaves())
                {
                    let tree = rows(&mut forks[5], 1 << log_leaves);
                    for s in &opening.salts {
                        assert!(tree.contains(s), "a layer salt from its generator");
                    }
                }
            }

            /// A witness the circuit does not accept: the quotient has a
            /// coefficient of index `≥ K_q`, and no proof is made.
            #[test]
            fn unsatisfied_witness_refused() {
                let mut inst = gate::<S>(3);
                inst.publics[1] += F::ONE;
                let cfg = ea::config(&inst, params::<S, ea::EF>()).expect("accepted");
                let key = cfg.setup();
                assert!(matches!(
                    cfg.prove_with_entropy(&key, &inst.publics, &inst.witness, &[], entropy(1)),
                    Err(ProveError::Unsatisfied)
                ));
            }

            #[test]
            fn config_refusal_matches_calculator() {
                type EF = ea::EF;
                let inst = gate::<S>(3);
                let shape = A2Shape::from_circuit(&(inst.circuit)());
                let base = params::<S, EF>();
                let p = <F as PrimeField64>::ORDER_U64 as usize;
                let gl = base.ext.field == BaseField::Goldilocks;
                // `log2 |H| = 8`, `log2 T = 9` on the gate circuit.
                assert_eq!(shape.log_h, 8);
                let case = |f: &dyn Fn(&mut A2Params), expected: fn(&Refusal) -> bool| {
                    let mut c = base;
                    f(&mut c);
                    let prover = ea::config(&inst, c).err();
                    assert_eq!(prover, prover_a2::dims_for(&shape, &c).err(), "{c:?}");
                    let refusal = prover.unwrap_or_else(|| panic!("accepted: {c:?}"));
                    assert!(expected(&refusal), "{c:?}: {refusal:?}");
                };
                let accepted = |f: &dyn Fn(&mut A2Params)| {
                    let mut c = base;
                    f(&mut c);
                    assert!(ea::config(&inst, c).is_ok(), "{c:?}");
                    assert!(prover_a2::dims_for(&shape, &c).is_ok(), "{c:?}");
                };
                accepted(&|_| ());
                case(&|c| c.cap_height = p, |r| {
                    matches!(r, Refusal::ConfigValue { index: 10, .. })
                });
                case(
                    &|c| {
                        c.ext.field = if gl {
                            BaseField::KoalaBear
                        } else {
                            BaseField::Goldilocks
                        }
                    },
                    |r| matches!(r, Refusal::Extension { .. }),
                );
                // KB⁶ is prover B's alone, on a KoalaBear suite too.
                case(&|c| c.ext = Extension::KB6, |r| {
                    matches!(r, Refusal::Extension { .. })
                });
                case(&|c| c.log_blowup = 0, |r| *r == Refusal::Blowup);
                case(&|c| c.num_queries = 0, |r| *r == Refusal::NoQueries);
                case(&|c| c.grinding.query = 58, |r| {
                    matches!(r, Refusal::Grinding { site: "query", .. })
                });
                // 25 bits: above KoalaBear's cap, below Goldilocks'.
                if gl {
                    accepted(&|c| c.grinding.lookup = 25);
                } else {
                    case(&|c| c.grinding.lookup = 25, |r| {
                        matches!(
                            r,
                            Refusal::Grinding {
                                site: "lookup",
                                cap: 24,
                                ..
                            }
                        )
                    });
                }
                case(&|c| c.log_arity = 0, |r| {
                    matches!(r, Refusal::Arity { log_arity: 0, .. })
                });
                case(&|c| c.log_arity = 20, |r| {
                    matches!(r, Refusal::Arity { log_arity: 20, .. })
                });
                case(&|c| c.log_final_len = 9, |r| {
                    matches!(r, Refusal::FinalLength { .. })
                });
                // |K| = 2^39, beyond both fields' two-adicity.
                case(&|c| c.log_blowup = 30, |r| {
                    matches!(r, Refusal::Domain { log_size: 39, .. })
                });
                // |K| = 2^25: beyond KoalaBear's only (before its 24-bit
                // query indices, which the two-adicity therefore implies).
                if gl {
                    accepted(&|c| c.log_blowup = 16);
                } else {
                    case(&|c| c.log_blowup = 16, |r| {
                        matches!(r, Refusal::Domain { log_size: 25, .. })
                    });
                }
                // 2·(k + n_D) ≤ |H| at its boundary.
                let k = base.ext.degree;
                accepted(&|c| c.num_queries = 128 - k);
                case(&|c| c.num_queries = 129 - k, |r| {
                    matches!(r, Refusal::LeakageBudget { .. })
                });
                // Fewer salt elements than the suite's break the salt rule;
                // more satisfy it and are refused as another suite's.
                let salt = base.salt_elems;
                case(&|c| c.salt_elems = salt - 1, |r| {
                    matches!(r, Refusal::SaltRule { .. })
                });
                case(&|c| c.salt_elems = salt + 1, |r| {
                    matches!(r, Refusal::SaltElems { .. })
                });
            }
        }
    };
}

suite_tests!(gl_p2, GlP2, GlA2Config, 4, Gl3, Gl5, 0x9c96_4951_75be_189a);
suite_tests!(
    gl_rpo,
    GlRpo,
    GlA2Config,
    4,
    Gl3,
    Gl5,
    0x4982_1fa5_4738_4a91
);
suite_tests!(kb_p2, KbP2, KbA2Config, 9, Kb5, Kb8, 0xdd74_3b7e_3894_9f55);
suite_tests!(
    kb_rpo,
    KbRpo,
    KbA2Config,
    9,
    Kb5,
    Kb8,
    0x313e_e27a_0bb7_e813
);
suite_tests!(
    gl_rpo_p2,
    GlRpoP2,
    GlA2Config,
    4,
    Gl3,
    Gl5,
    0x07f6_370d_1de1_215a
);
suite_tests!(
    kb_rpo_p2,
    KbRpoP2,
    KbA2Config,
    9,
    Kb5,
    Kb8,
    0x4dce_8170_9e02_5999
);

/// A2 refuses KB⁶ as its challenge field: the type satisfies prover B's
/// `BExt`, which bounds `A2Config`, so the refusal is the calculator's
/// (`prover_a2::dims_for`), with the message naming A2's four extensions.
#[test]
fn kb6_refused_as_a2s_challenge_field() {
    type S = KbRpo;
    let inst = gate::<S>(3);
    let mut p = params::<S, Kb5>();
    p.ext = Extension::KB6;
    let refusal = A2Config::<S, Kb6, 24, 9, 5>::new(inst.id, (inst.circuit)(), p)
        .err()
        .expect("KB⁶ is refused");
    assert!(matches!(refusal, Refusal::Extension { .. }), "{refusal:?}");
    assert_eq!(
        refusal.to_string(),
        "A2 takes GL³, GL⁵, KB⁵ and KB⁸ over the suite's field (KoalaBear), not KoalaBear of \
         degree 6"
    );
}

// ---------------------------------------------------------------------------
// The restart predicates.

/// `ζ` is refused at `0`, on `H′` and on `K`, and accepted off them; `α`
/// in the base field (a proper subfield) is detected, a generic `α` not.
#[test]
fn restart_predicates() {
    type F = Goldilocks;
    let (log_t, log_lde) = (4, 6);
    let off = Gl3::from_basis_coefficients_fn(|i| F::from_u64(3 + i as u64));
    assert!(transcript::zeta_ok::<F, Gl3>(off, log_t, log_lde));
    assert!(!transcript::zeta_ok::<F, Gl3>(Gl3::ZERO, log_t, log_lde));
    let h = Gl3::from(<F as p3_field::TwoAdicField>::two_adic_generator(log_t));
    assert!(!transcript::zeta_ok::<F, Gl3>(h, log_t, log_lde));
    let k = Gl3::from(
        <F as p3_field::Field>::GENERATOR
            * <F as p3_field::TwoAdicField>::two_adic_generator(log_lde),
    );
    assert!(!transcript::zeta_ok::<F, Gl3>(k, log_t, log_lde));
    assert!(transcript::alpha_in_proper_subfield::<F, Gl3>(Gl3::from(
        F::from_u64(5)
    )));
    assert!(!transcript::alpha_in_proper_subfield::<F, Gl3>(off));
    // KB⁸ has the proper subfield KB⁴: its elements are fixed by x ↦ x^{p^4}.
    type K = KoalaBear;
    let generic = Kb8::from_basis_coefficients_fn(|i| K::from_u64(2 + i as u64));
    assert!(!transcript::alpha_in_proper_subfield::<K, Kb8>(generic));
    // x + x^{p^4} is fixed by x ↦ x^{p^4} (whose square is the identity).
    let p = <K as PrimeField64>::ORDER_U64;
    let frob4 = |x: Kb8| (0..4).fold(x, |y, _| y.exp_u64(p));
    let sub = generic + frob4(generic);
    assert_eq!(frob4(sub), sub);
    assert!(transcript::alpha_in_proper_subfield::<K, Kb8>(sub));
    assert!(transcript::alpha_in_proper_subfield::<K, Kb8>(Kb8::from(
        K::from_u64(9)
    )));
}

// ---------------------------------------------------------------------------
// The binding and the circuit digest.

/// Spec §13.2: items 1–2, the protocol string (`|b| = 21`, the element after
/// item 2), the 12-value configuration list, A2's circuit digest, the byte
/// inputs.
#[test]
fn binding_is_a2s() {
    type S = GlRpo;
    type F = <S as Suite>::F;
    let f = |x: usize| F::from_u64(x as u64);
    let inst = gate::<S>(3);
    let cfg: GlA2Config<S, Gl3> =
        A2Config::new(inst.id, (inst.circuit)(), params::<S, Gl3>()).expect("accepted");
    let key = cfg.setup();
    let binding = cfg.binding(&key, &[]).expect("binding");
    let mut expected = Binding::statement_prefix::<S>(&inst.id);
    let after_items_1_2 = expected.len();
    let protocol = pq_primitives::PROVER_A2_PROTOCOL;
    assert_eq!(protocol.len(), 21);
    expected.push(f(21));
    expected.extend(pq_primitives::bytes_to_elems::<F>(protocol.as_bytes()));
    expected.push(f(12));
    expected.extend(cfg.params().config_list().iter().map(|&v| F::from_u64(v)));
    expected.push(f(S::DIGEST_LEN));
    expected.extend_from_slice(&key.digest.0);
    assert_eq!(binding, expected);
    // A (13) and B (24, 25) part here.
    assert_eq!(binding[after_items_1_2], f(21));
    for b in pq_primitives::PROVER_B_PROTOCOLS {
        assert_ne!(b.len(), 21);
        assert_ne!(b, protocol);
    }
    // Byte inputs at another length: refused before anything is built.
    assert!(cfg.binding(&key, &[&[0u8; 3]]).is_err());
    // A2's circuit digest: O6's serialization, then the fingerprint.
    let circuit = (inst.circuit)();
    let mut input = circuit.digest_input();
    input.extend_from_slice(&key.fingerprint);
    assert_eq!(key.digest, pq_primitives::proof_leaf_hash::<S>(&input));
    assert_eq!(key.fingerprint.len(), 3);
    assert_ne!(key.digest, pq_prover::circuit_digest(&circuit));
}

/// The constraint fingerprint is a function of the constraint list: the
/// same circuit with the LogUp constraints dropped, or packed otherwise,
/// fingerprints differently (its O6 serialization is the same).
macro_rules! fingerprint_binds {
    ($s:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {{
        type S = $s;
        let circuit = hash_circuit::<S>();
        let fp = |lookups: &[p3_lookup::Lookup<<S as Suite>::F>]| {
            transcript::constraint_fingerprint::<pq_prover_a2::A2Stark<S, $ef, $w, $d, $salt>, S>(
                &circuit, lookups,
            )
        };
        let zk = circuit.packed_lookups(true);
        let plain = circuit.packed_lookups(false);
        let honest = fp(&zk);
        assert_eq!(honest, fp(&zk), "deterministic");
        assert_ne!(honest, fp(&[]), "the LogUp constraints dropped");
        if plain.len() != zk.len() {
            assert_ne!(honest, fp(&plain), "another packing");
        }
        assert_ne!(honest, fp(&zk[..zk.len() - 1]), "a lookup dropped");
    }};
}

#[test]
fn fingerprint_binds_the_constraint_list() {
    fingerprint_binds!(GlRpo, Gl3, 12, 4, 3);
    fingerprint_binds!(KbP2, Kb5, 24, 9, 5);
}
