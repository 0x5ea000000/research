//! Tests of prover A's zero-knowledge configuration (`ZkConfig`), its
//! random generators (`ProofRng`, spec §1.5 *RNG hedge*) and its
//! replay-and-retry loop, on the six suites and the extensions of their
//! field (GL³, GL⁵; KB⁵, KB⁸).
//!
//! - Generators (every build): the hedge stream equals the native
//!   reference `proof_rng_stream`; an attempt's root hashes
//!   `binding ‖ [a] ‖ publics ‖ witness ‖ bytes_to_elems(e)`; every field
//!   element Plonky3 samples from a generator is the next stream element
//!   (Goldilocks `[u]`, KoalaBear `2·[u·2^32 mod p]` read as Montgomery);
//!   `fill_bytes` writes words in little-endian order; `from_seed(s)` is the
//!   hedge stream of `bytes_to_elems(s)` and `from_rng` seeds with 32 bytes.
//! - The challenge predicates of the retry loop (every build): `α` in a
//!   proper subfield (KB⁸ through its subfield `F_{p^4}`), `ζ = 0`, `ζ` in
//!   the trace domain `H′` or in the LDE coset.
//! - Proofs (release builds only):
//!   - `fresh_key_verifies_in_zk`: a verifier that rebuilds
//!     the key from the circuit and the configuration accepts an honest ZK
//!     proof of the gate circuit, of the hash smoke circuit and of
//!     ZKTransfer, PoL and PoQ (the three roles), and rejects a changed
//!     public value;
//!   - `key_is_public` (public salts): the key is the same on every setup and depends
//!     on the statement ID;
//!   - `two_proofs_share_no_salt_and_differ` (fresh randomness per proof): two proofs of one
//!     witness have no salt block in common (the preprocessed commitment's
//!     public salts aside), no commitment and no random-codeword opening;
//!   - `same_entropy_same_proof`: identical inputs (statement, witness,
//!     attempt and entropy) give the same proof bytes, and another attempt
//!     counter another proof;
//!   - `retry_on_forced_bad_alpha` / `retry_on_forced_bad_zeta`: a predicate
//!     that rejects the first `n` challenges makes the prover retry `n` times
//!     with fresh randomness; the proof verifies and its challenges are none
//!     of the rejected ones; `n ≥ 8` gives `TooManyRetries` after 8 attempts,
//!     without a panic;
//!   - `prover_panics`: Plonky3's panics on `ζ` in the LDE coset and at
//!     `ζ = 0` are rejected attempts, retried; any other panic is returned at
//!     once as `ZkProveError::Panic`, not retried;
//!   - `zk_verify_with_non_zk_key_rejected`: a proof of the other mode's
//!     degree (a ZK proof against a non-ZK verifier, or the reverse) is the
//!     distinct `VerifyError::ZkMismatch`, never a panic.
//! - `minimum_configuration_proves`: a statement wrapper with the named
//!   minimum configuration.
//! - `zero_point_panics_with_the_pinned_message`: Plonky3's panic at `ζ = 0`.
//! - `logup_budget_at_zk_height`: every statement's
//!   `Σ weight × height < p` at the ZK-randomized height `2h`; the margins
//!   are printed.

use std::collections::HashSet;
use std::path::PathBuf;

use p3_batch_stark::StarkGenericConfig;
use p3_field::extension::{
    BinomialExtensionField, CubicTrinomialExtensionField, QuinticTrinomialExtensionField,
};
use p3_field::{
    BasedVectorSpace, ExtensionField, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_air::AirSuite;
use pq_circuit::statements::encoding::{
    pol_public_values, pol_witness, poq_public_values, poq_witness, transfer_public_values,
    transfer_witness,
};
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::{transfer_circuit, transfer_circuit_for};
use pq_circuit::{Circuit, CircuitBuilder, VerifyError, Wire, suite_config};
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, MerklePath, Suite, bytes_to_elems,
    path_root, proof_rng_stream,
};
use pq_prover::retry::{
    Challenges, LDE_COSET_PANIC, MAX_ATTEMPTS, ZERO_POINT_PANIC, prove_until_good,
    prove_until_good_with_hook, replay,
};
use pq_prover::statements::ZkPol;
use pq_prover::{
    Binding, BulkRng, GlZkConfig, KbZkConfig, ProofRng, StatementId, ZkConfig, ZkParams, ZkProof,
    ZkProveError, circuit_digest, os_entropy, salt_elems,
};
use pq_statements::transfer::{TransferShape, build_transfer_shaped, check_transfer};
use pq_statements::vectors::read_vectors;
use rand::rngs::{SmallRng, StdRng};
use rand::{Rng, RngExt, SeedableRng};

type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
type Gl5 = BinomialExtensionField<Goldilocks, 5>;
type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;
type Kb8 = BinomialExtensionField<KoalaBear, 8>;

// ---------------------------------------------------------------------------
// Circuits

/// The gate circuit: `c = a·b`, `d = c + 5`, `a` witness, `b` and `d`
/// public. Returns the circuit, publics and witness (`a = 3`, `b = 7`).
fn gate_circuit<S: AirSuite>() -> (Circuit<S>, Vec<S::F>, Vec<S::F>) {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let (pb, pd) = (publics[0], publics[1]);
    let a = b.witness();
    let c = b.mul(a, pb);
    let d2 = b.lin(&[(S::F::ONE, c)], S::F::from_u64(5));
    b.assert_eq(d2, pd);
    let f = S::F::from_u64;
    (b.build(), vec![f(7), f(26)], vec![f(3)])
}

/// The hash smoke circuit: `leaf = hash(KDF, sk)`, a 2-level Merkle path
/// from it, its root the public values (preprocessed columns, the wire bus,
/// periodic columns, ports, `Link`). Returns the circuit, publics, witness.
fn hash_circuit<S: AirSuite>() -> (Circuit<S>, Vec<S::F>, Vec<S::F>) {
    const DEPTH: usize = 2;
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let root_pub = b.public(d);
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let siblings: Vec<Vec<Wire>> = (0..DEPTH)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..DEPTH).map(|_| b.witness()).collect();
    b.assert_bool(bits[0]);
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    for (&p, &r) in root_pub.iter().zip(&root.digest) {
        b.assert_eq(p, r);
    }
    let circuit = b.build();

    let elems = |from: u64, n: u64| (from..from + n).map(S::F::from_u64).collect::<Vec<_>>();
    let sk_values = elems(11, S::SECRET_LEN as u64);
    let path = MerklePath {
        nodes: (0..DEPTH as u64)
            .map(|i| Digest(elems(100 * (i + 1), d as u64)))
            .collect(),
        selectors: vec![true, false],
    };
    let publics = path_root::<S>(&S::hash(Dst::Kdf, &sk_values), &path).0;
    let mut witness = sk_values;
    for node in &path.nodes {
        witness.extend_from_slice(&node.0);
    }
    witness.extend(path.selectors.iter().map(|&bit| S::F::from_bool(bit)));
    (circuit, publics, witness)
}

/// The committed vectors of `S`: its statement suite's.
fn vectors_dir<S: Suite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

/// A statement instance: its ID, circuit, public values, witness and byte
/// inputs.
type Instance<S> = (
    StatementId,
    Circuit<S>,
    Vec<<S as Suite>::F>,
    Vec<<S as Suite>::F>,
    Vec<Vec<u8>>,
);

/// The gate and hash smoke circuits' statements: no byte inputs.
const GATE: StatementId = StatementId::new("logos-pq/test/gate/v1", &[]);
const HASH: StatementId = StatementId::new("logos-pq/test/hash/v1", &[]);

/// ZKTransfer, PoL and PoQ (the three roles) of the test vectors, encoded
/// as the circuits take them.
fn statements<S: AirSuite>() -> Vec<Instance<S>> {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let mut out: Vec<Instance<S>> = vec![
        (
            StatementId::ZK_TRANSFER,
            transfer_circuit::<S>(),
            transfer_public_values::<S>(&v.transfer.public, &v.transfer.outputs).expect("publics"),
            transfer_witness::<S>(&v.transfer.witness),
            vec![v.transfer.public.msg.to_vec()],
        ),
        (
            StatementId::POL,
            pol_circuit::<S>(),
            pol_public_values::<S>(&v.pol.public, &v.pol.outputs).expect("publics"),
            pol_witness::<S>(&v.pol.witness),
            vec![v.pol.public.msg.to_vec()],
        ),
    ];
    for case in &v.poq {
        out.push((
            StatementId::POQ,
            poq_circuit::<S>(),
            poq_public_values::<S>(&case.public, &case.outputs).expect("publics"),
            poq_witness::<S>(&case.witness),
            vec![
                case.public.k_part_one.to_vec(),
                case.public.k_part_two.to_vec(),
            ],
        ));
    }
    out
}

// ---------------------------------------------------------------------------
// Generators

/// The hedge stream equals the native reference, across several squeezes
/// and input lengths (empty, one block, several blocks).
fn rng_stream_matches_native<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(1);
    for len in [0, 1, 7, 14, 15, 40] {
        let input: Vec<S::F> = (0..len)
            .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
            .collect();
        let n = 3 * S::WIDTH;
        let mut ours = ProofRng::<S>::hedge(&input);
        let got: Vec<S::F> = (0..n).map(|_| ours.next_element()).collect();
        assert_eq!(got, proof_rng_stream::<S>(&input, n), "len {len}");
    }
}

/// An attempt's root is the hedge stream of
/// `binding ‖ [a] ‖ publics ‖ witness ‖ bytes_to_elems(e)`.
fn attempt_root_input_order<S: Suite>() {
    let f = |xs: &[u64]| xs.iter().map(|&x| S::F::from_u64(x)).collect::<Vec<_>>();
    let (binding, publics, witness) = (f(&[1, 2, 3]), f(&[4, 5]), f(&[6, 7, 8, 9]));
    let entropy = [0xa5u8; 32];
    for attempt in [0u64, 1, 7] {
        let mut input = binding.clone();
        input.push(S::F::from_u64(attempt));
        input.extend(&publics);
        input.extend(&witness);
        input.extend(bytes_to_elems::<S::F>(&entropy));
        let mut root = ProofRng::<S>::attempt_root(&binding, attempt, &publics, &witness, &entropy);
        let got: Vec<S::F> = (0..20).map(|_| root.next_element()).collect();
        assert_eq!(got, proof_rng_stream::<S>(&input, 20), "attempt {attempt}");
    }
}

/// Every field element Plonky3 samples (`StandardUniform`, as the hiding
/// MMCS and PCS do) is the next stream element, extension elements one
/// stream element per coefficient; `next_u32` / `next_u64` follow spec
/// §1.5 for the field.
fn rng_samples_are_stream_elements<S: Suite, EF>()
where
    EF: BasedVectorSpace<S::F> + PartialEq + core::fmt::Debug,
    rand::distr::StandardUniform: rand::distr::Distribution<S::F> + rand::distr::Distribution<EF>,
{
    let input = [S::F::from_u64(42)];
    let n = 4 * S::WIDTH;
    let stream = proof_rng_stream::<S>(&input, n);
    let mut rng = ProofRng::<S>::hedge(&input);
    let base: Vec<S::F> = (0..n / 2).map(|_| rng.random()).collect();
    assert_eq!(base, stream[..n / 2]);
    let k = EF::DIMENSION;
    let ext: EF = rng.random();
    assert_eq!(
        ext,
        EF::from_basis_coefficients_slice(&stream[n / 2..n / 2 + k]).expect("k coefficients")
    );

    let p = S::F::ORDER_U64;
    let mut rng = ProofRng::<S>::hedge(&input);
    let u = |i: usize| stream[i].as_canonical_u64();
    if p > u64::from(u32::MAX) {
        assert_eq!(rng.next_u64(), u(0));
        assert_eq!(rng.next_u32(), u(1) as u32);
    } else {
        let word = |x: u64| (2 * ((x << 32) % p)) as u32;
        assert_eq!(rng.next_u32(), word(u(0)));
        assert_eq!(
            rng.next_u64(),
            u64::from(word(u(1))) | (u64::from(word(u(2))) << 32)
        );
    }
}

/// `fill_bytes` writes words (`next_u64` on Goldilocks, `next_u32` on
/// KoalaBear) in little-endian order, truncating the last; `from_seed(s)`
/// is the hedge stream of `bytes_to_elems(s)`; `from_rng(g)` is
/// `from_seed` of 32 bytes of `g`.
fn rng_bytes_seed_and_fork<S: Suite>() {
    let input = [S::F::from_u64(5), S::F::from_u64(6)];
    let mut a = ProofRng::<S>::hedge(&input);
    let mut b = ProofRng::<S>::hedge(&input);
    let mut bytes = [0u8; 21];
    a.fill_bytes(&mut bytes);
    let mut expected = Vec::new();
    while expected.len() < bytes.len() {
        if S::F::ORDER_U64 > u64::from(u32::MAX) {
            expected.extend(b.next_u64().to_le_bytes());
        } else {
            expected.extend(b.next_u32().to_le_bytes());
        }
    }
    assert_eq!(bytes[..], expected[..bytes.len()]);

    let seed: [u8; 32] = core::array::from_fn(|i| (3 * i + 1) as u8);
    let mut seeded = ProofRng::<S>::from_seed(seed);
    let mut hedged = ProofRng::<S>::hedge(&bytes_to_elems::<S::F>(&seed));
    for _ in 0..2 * S::WIDTH {
        assert_eq!(seeded.next_element(), hedged.next_element());
    }

    let mut parent = ProofRng::<S>::hedge(&input);
    let mut parent_copy = ProofRng::<S>::hedge(&input);
    let mut child = ProofRng::<S>::from_rng(&mut parent);
    let mut child_seed = [0u8; 32];
    parent_copy.fill_bytes(&mut child_seed);
    let mut expected = ProofRng::<S>::from_seed(child_seed);
    for _ in 0..S::WIDTH {
        assert_eq!(child.next_element(), expected.next_element());
    }
    // The parent moved on past the seed in both.
    assert_eq!(parent.next_element(), parent_copy.next_element());
}

// ---------------------------------------------------------------------------
// Challenge predicates

/// `α ∈ F` (and, for KB⁸, `α ∈ F_{p^4}`) is in a proper subfield; a random
/// `α` is not. `ζ = 0` and `ζ` in `H′` or in the LDE coset are caught; a
/// random `ζ` is not.
fn challenge_predicates<F, EF>()
where
    F: TwoAdicField + PrimeField64,
    EF: ExtensionField<F> + TwoAdicField,
    rand::distr::StandardUniform: rand::distr::Distribution<EF>,
{
    let mut rng = SmallRng::seed_from_u64(9);
    let (log_trace, log_lde) = (9, 12);
    let at = |alpha: EF, zeta: EF| Challenges {
        alpha,
        zeta,
        log_trace_domain: log_trace,
        log_lde_domain: log_lde,
        lde_shift: F::GENERATOR,
    };
    for _ in 0..8 {
        let (alpha, zeta): (EF, EF) = (rng.random(), rng.random());
        let c = at(alpha, zeta);
        assert!(!c.alpha_in_proper_subfield() && !c.zeta_in_trace_domain());
        assert!(!c.zeta_in_lde_coset() && c.is_good());
    }
    let base = EF::from(F::from_u64(12345));
    assert!(at(base, rng.random()).alpha_in_proper_subfield());
    assert!(!at(base, rng.random()).is_good());
    if EF::DIMENSION == 8 {
        // γ + γ^{p^4} is fixed by the Frobenius of order 4: in F_{p^4}.
        let gamma: EF = rng.random();
        let mut frob4 = gamma;
        for _ in 0..4 {
            frob4 = frob4.exp_u64(F::ORDER_U64);
        }
        let alpha = gamma + frob4;
        let c = at(alpha, rng.random());
        assert!(
            alpha.as_basis_coefficients_slice()[1..]
                .iter()
                .any(|x| *x != F::ZERO)
        );
        assert!(c.alpha_in_proper_subfield() && !c.is_good());
    }
    let omega = F::two_adic_generator(log_trace);
    let zeta = EF::from(omega.exp_u64(5));
    assert!(at(rng.random(), zeta).zeta_in_trace_domain());
    assert!(!at(rng.random(), zeta).is_good());
    let lde = F::GENERATOR * F::two_adic_generator(log_lde).exp_u64(77);
    let c = at(rng.random(), EF::from(lde));
    assert!(c.zeta_in_lde_coset() && !c.zeta_in_trace_domain() && !c.is_good());
    let c = at(rng.random(), EF::ZERO);
    assert!(!c.zeta_in_lde_coset() && !c.zeta_in_trace_domain());
    assert!(!c.alpha_in_proper_subfield() && !c.is_good());
}

/// Plonky3's opening panics at the point `0` with [`ZERO_POINT_PANIC`], the
/// message the retry loop recognizes.
#[test]
fn zero_point_panics_with_the_pinned_message() {
    let panic = std::panic::catch_unwind(|| {
        p3_matrix::interpolation::compute_adjusted_weights(Kb5::ZERO, &[Kb5::ONE])
    })
    .expect_err("no weights at 0");
    assert_eq!(panic.downcast_ref::<&str>(), Some(&ZERO_POINT_PANIC));
}

// ---------------------------------------------------------------------------
// Proofs

/// A constant entropy source.
fn constant_entropy(byte: u8) -> impl FnMut() -> Result<[u8; 32], String> {
    move || Ok([byte; 32])
}

/// Every salt block of `proof`, per input round, then per FRI round.
macro_rules! salt_blocks {
    ($proof:expr) => {{
        let fri = &$proof.opening_proof.1;
        let rounds: Vec<Vec<Vec<_>>> = fri
            .input_openings
            .iter()
            .map(|round| round.opening_proof.0.iter().flatten().cloned().collect())
            .collect();
        let layers: Vec<Vec<_>> = fri
            .commit_phase_openings
            .iter()
            .flat_map(|step| step.opening_proof.0.iter().flatten().cloned())
            .collect();
        (rounds, layers)
    }};
}

/// The tests of one suite and extension.
macro_rules! zk_tests {
    ($m:ident, $suite:ty, $other:ty, $ef:ty, $cfg:ident, $w:literal, $d:literal, $salt:literal) => {
        mod $m {
            use super::*;

            type S = $suite;
            /// The other suite of the field.
            type Other = $other;
            type F = <S as Suite>::F;
            type EF = $ef;
            type Config = $cfg<S, EF>;
            type Proof = ZkProof<S, EF, $w, $d, $salt>;

            fn config(statement: StatementId) -> Config {
                ZkConfig::new(
                    statement,
                    ZkParams::baseline(<EF as BasedVectorSpace<F>>::DIMENSION),
                )
            }

            /// Proves with the configuration's own key and the bulk
            /// generator `bulk`, and verifies with a key rebuilt from the
            /// circuit; a changed public value is rejected.
            fn fresh_key(
                statement: StatementId,
                circuit: &Circuit<S>,
                publics: &[F],
                witness: &[F],
                bytes: &[Vec<u8>],
                bulk: BulkRng,
            ) {
                let zk = config(statement).with_bulk_rng(bulk);
                let bytes: Vec<&[u8]> = bytes.iter().map(Vec::as_slice).collect();
                let key = zk.setup_key(circuit).expect("setup");
                let proof = zk
                    .prove_with(circuit, &key, publics, witness, &bytes)
                    .expect("ZK prover");
                assert_eq!(
                    proof.degree_bits,
                    [circuit.height().trailing_zeros() as usize + 1]
                );
                // Rebuilt by `ZkConfig::verify` from the circuit and the
                // configuration.
                zk.verify(circuit, publics, &bytes, &proof)
                    .expect("fresh key");
                let mut tampered = publics.to_vec();
                tampered[0] += F::ONE;
                assert!(matches!(
                    zk.verify(circuit, &tampered, &bytes, &proof),
                    Err(VerifyError::Rejected(_))
                ));
            }

            /// A ZKTransfer of non-default slot counts, the largest of its
            /// field at the spec shape's height (Goldilocks `(5, 9)`,
            /// KoalaBear `(4, 17)`; a spec proposal, the spec fixes
            /// `(4, 8)`), every slot active: proven in zero knowledge and
            /// verified with a fresh key, one suite and extension per field.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn capacity_shape_proves_in_zk() {
                if !["gl_rpo_gl3", "kb_rpo_kb5"].contains(&stringify!($m)) {
                    return;
                }
                let shape = if S::WIDTH == 12 {
                    TransferShape {
                        inputs: 5,
                        outputs: 9,
                    }
                } else {
                    TransferShape {
                        inputs: 4,
                        outputs: 17,
                    }
                };
                let mut rng = SmallRng::seed_from_u64(0xca9);
                let (_, public, witness) =
                    build_transfer_shaped::<S>(&mut rng, shape, shape.inputs, shape.outputs);
                let outputs = check_transfer::<S>(&public, &witness).expect("honest");
                let circuit = transfer_circuit_for::<S>(shape);
                assert_eq!(circuit.height(), transfer_circuit::<S>().height());
                let publics = transfer_public_values::<S>(&public, &outputs).expect("publics");
                fresh_key(
                    StatementId::ZK_TRANSFER,
                    &circuit,
                    &publics,
                    &transfer_witness::<S>(&witness),
                    &[public.msg.to_vec()],
                    BulkRng::default_for::<S>(),
                );
            }

            #[test]
            fn salt_elems_per_field() {
                assert_eq!(salt_elems::<S>(), $salt);
            }

            #[test]
            fn predicates() {
                challenge_predicates::<F, EF>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn fresh_key_verifies_in_zk() {
                for bulk in BulkRng::ALL {
                    let (c, p, w) = gate_circuit::<S>();
                    fresh_key(GATE, &c, &p, &w, &[], bulk);
                    let (c, p, w) = hash_circuit::<S>();
                    fresh_key(HASH, &c, &p, &w, &[], bulk);
                    for (id, c, p, w, bytes) in statements::<S>() {
                        fresh_key(id, &c, &p, &w, &bytes, bulk);
                    }
                }
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn key_is_public() {
                let (circuit, _, _) = hash_circuit::<S>();
                let commitment = |zk: &Config| {
                    zk.setup_key(&circuit)
                        .expect("setup")
                        .common
                        .preprocessed
                        .expect("preprocessed columns")
                        .commitment
                };
                let zk = config(HASH);
                assert_eq!(commitment(&zk), commitment(&zk));
                assert_eq!(commitment(&zk), commitment(&config(HASH)));
                assert_ne!(
                    commitment(&zk),
                    commitment(&config(StatementId::new("logos-pq/test/other/v1", &[])))
                );
            }

            /// Two proofs of one witness, with either bulk generator: no
            /// salt in common, but in the preprocessed round (public
            /// salts); every commitment and the random codewords' openings
            /// differ.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn two_proofs_share_no_salt_and_differ() {
                for bulk in BulkRng::ALL {
                    two_proofs_differ(bulk);
                }
            }

            fn two_proofs_differ(bulk: BulkRng) {
                let (circuit, publics, witness) = hash_circuit::<S>();
                let zk = config(HASH).with_bulk_rng(bulk);
                let key = zk.setup_key(&circuit).expect("setup");
                let prove = || -> Proof {
                    zk.prove_with(&circuit, &key, &publics, &witness, &[])
                        .expect("ZK prover")
                };
                let (a, b) = (prove(), prove());
                // ZK layout: random, main, quotient, preprocessed,
                // permutation.
                const PREPROCESSED: usize = 3;
                let ((rounds_a, layers_a), (rounds_b, layers_b)) =
                    (salt_blocks!(a), salt_blocks!(b));
                assert_eq!(rounds_a.len(), 5);
                let mut blocks_a = HashSet::new();
                for (r, round) in rounds_a.iter().enumerate() {
                    if r == PREPROCESSED {
                        // Public salts (`key_is_public`): two proofs open
                        // the same leaf wherever their queries meet.
                        continue;
                    }
                    for block in round {
                        assert_eq!(block.len(), $salt);
                        blocks_a.insert(block.clone());
                    }
                }
                blocks_a.extend(layers_a.iter().cloned());
                assert!(!layers_a.is_empty());
                let mut checked = 0;
                for (r, round) in rounds_b.iter().enumerate() {
                    if r != PREPROCESSED {
                        for block in round {
                            assert!(!blocks_a.contains(block), "round {r}: shared salt");
                            checked += 1;
                        }
                    }
                }
                for block in &layers_b {
                    assert!(!blocks_a.contains(block), "FRI layer: shared salt");
                    checked += 1;
                }
                assert!(checked > 0);

                let (ca, cb) = (&a.commitments, &b.commitments);
                assert_ne!(ca.main, cb.main);
                assert_ne!(ca.quotient_chunks, cb.quotient_chunks);
                assert_ne!(ca.random, cb.random);
                assert_ne!(ca.permutation, cb.permutation);
                assert_ne!(a.opening_proof.0, b.opening_proof.0);
                assert_ne!(
                    postcard::to_allocvec(&a).expect("bytes"),
                    postcard::to_allocvec(&b).expect("bytes")
                );
            }

            /// With a fixed entropy, the same attempt gives the same proof
            /// bytes, with either bulk generator; the attempt counter alone
            /// gives another, and so does the other generator. Both proofs
            /// verify under a configuration of the default generator, its
            /// key rebuilt from the circuit.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn same_entropy_same_proof() {
                let (circuit, publics, witness) = gate_circuit::<S>();
                let mut by_generator = Vec::new();
                for bulk in BulkRng::ALL {
                    let zk = config(GATE).with_bulk_rng(bulk);
                    assert_eq!(zk.bulk_rng(), bulk);
                    let key = zk.setup_key(&circuit).expect("setup");
                    let proof = same_entropy(&zk, &key, &circuit, &publics, &witness);
                    // The verifier knows nothing of the generator.
                    config(GATE)
                        .verify(&circuit, &publics, &[], &proof)
                        .expect("verifier");
                    by_generator.push(postcard::to_allocvec(&proof).expect("bytes"));
                }
                assert_ne!(by_generator[0], by_generator[1]);
            }

            /// The first proof of a constant entropy, checked deterministic
            /// and apart from the second attempt's.
            fn same_entropy(
                zk: &Config,
                key: &pq_prover::ZkKey<S, EF, $w, $d, $salt>,
                circuit: &Circuit<S>,
                publics: &[F],
                witness: &[F],
            ) -> Proof {
                let prove = |reject: usize| {
                    let mut calls = 0;
                    let (proof, attempts) = prove_until_good(
                        zk,
                        circuit,
                        key,
                        publics,
                        witness,
                        &[],
                        constant_entropy(7),
                        |_: &Challenges<F, EF>| {
                            calls += 1;
                            calls > reject
                        },
                    )
                    .expect("ZK prover");
                    assert_eq!(attempts, reject + 1);
                    proof
                };
                let bytes = |p: &Proof| postcard::to_allocvec(p).expect("bytes");
                let first = prove(0);
                assert_eq!(bytes(&first), bytes(&prove(0)));
                assert_ne!(bytes(&first), bytes(&prove(1)));
                first
            }

            /// The trace check before proving is an option: with it, an
            /// unsatisfied witness is `ProveError::Unsatisfied`; without it
            /// (release builds by default), any proof the prover returns
            /// for the unsatisfied trace is rejected by the verifier.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn unsatisfied_witness_has_no_valid_proof() {
                let (circuit, publics, _) = gate_circuit::<S>();
                let bad = vec![F::from_u64(4)];
                let zk = config(GATE);
                assert!(!zk.checks_trace(), "release builds skip the check");
                let key = zk.setup_key(&circuit).expect("setup");
                let checked = config(GATE).with_trace_check(true).prove_with(
                    &circuit,
                    &key,
                    &publics,
                    &bad,
                    &[],
                );
                assert!(
                    matches!(
                        checked,
                        Err(ZkProveError::Prove(pq_circuit::ProveError::Unsatisfied(_)))
                    ),
                    "{:?}",
                    checked.err()
                );
                for bulk in BulkRng::ALL {
                    let zk = config(GATE).with_bulk_rng(bulk);
                    if let Ok(proof) = zk.prove_with(&circuit, &key, &publics, &bad, &[]) {
                        assert!(
                            matches!(
                                zk.verify(&circuit, &publics, &[], &proof),
                                Err(VerifyError::Rejected(_))
                            ),
                            "{bulk:?}: a proof of an unsatisfied trace verified"
                        );
                    }
                }
            }

            /// The retry loop under a predicate rejecting the first `n`
            /// challenges, `pick` naming the challenge it looks at.
            fn forced_retries(n: usize, pick: fn(&Challenges<F, EF>) -> EF) {
                let (circuit, publics, witness) = gate_circuit::<S>();
                let zk = config(GATE);
                let key = zk.setup_key(&circuit).expect("setup");
                let mut rejected = Vec::new();
                let mut os = StdRng::seed_from_u64(n as u64);
                let result = prove_until_good(
                    &zk,
                    &circuit,
                    &key,
                    &publics,
                    &witness,
                    &[],
                    || {
                        let mut e = [0u8; 32];
                        os.fill_bytes(&mut e);
                        Ok(e)
                    },
                    |c: &Challenges<F, EF>| {
                        assert!(c.is_good(), "an honest attempt's challenges");
                        if rejected.len() < n {
                            rejected.push(pick(c));
                            false
                        } else {
                            true
                        }
                    },
                );
                if n >= MAX_ATTEMPTS {
                    assert!(matches!(
                        result,
                        Err(ZkProveError::TooManyRetries {
                            attempts: MAX_ATTEMPTS
                        })
                    ));
                    assert_eq!(rejected.len(), MAX_ATTEMPTS);
                    return;
                }
                let (proof, attempts) = result.expect("ZK prover");
                assert_eq!(attempts, n + 1);
                assert_eq!(rejected.len(), n);
                let distinct: HashSet<Vec<F>> = rejected
                    .iter()
                    .map(|x| x.as_basis_coefficients_slice().to_vec())
                    .collect();
                assert_eq!(distinct.len(), n, "fresh randomness on every attempt");
                zk.verify(&circuit, &publics, &[], &proof)
                    .expect("verifier");
                let c = replay(&zk, &circuit, &key.common, &publics, &[], &proof).expect("replay");
                assert!(
                    !rejected.contains(&pick(&c)),
                    "a rejected challenge in the proof"
                );
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn retry_on_forced_bad_alpha() {
                for n in [1, 7, 8, 9] {
                    forced_retries(n, |c| c.alpha);
                }
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn retry_on_forced_bad_zeta() {
                for n in [2, 9] {
                    forced_retries(n, |c| c.zeta);
                }
            }

            /// A panic of Plonky3's prover: the LDE-coset one ("Tried to
            /// invert zero", as `&str` or `String`) and the one at `ζ = 0`
            /// are rejected attempts, retried with fresh randomness
            /// (`ZkProveError::Panic` once every attempt hits it: a
            /// deterministic inversion of zero); any other returns at once as
            /// `ZkProveError::Panic` with its message, never retried.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prover_panics() {
                let (circuit, publics, witness) = gate_circuit::<S>();
                let zk = config(GATE);
                let key = zk.setup_key(&circuit).expect("setup");
                let run = |hook: &mut dyn FnMut(usize)| {
                    prove_until_good_with_hook(
                        &zk,
                        &circuit,
                        &key,
                        &publics,
                        &witness,
                        &[],
                        os_entropy,
                        Challenges::is_good,
                        hook,
                    )
                };

                let (proof, attempts) = run(&mut |a| {
                    if a == 0 {
                        std::panic::panic_any(LDE_COSET_PANIC);
                    }
                    if a == 1 {
                        panic!("{LDE_COSET_PANIC}");
                    }
                    if a == 2 {
                        std::panic::panic_any(ZERO_POINT_PANIC);
                    }
                })
                .expect("retried past the panics on ζ");
                assert_eq!(attempts, 4);
                zk.verify(&circuit, &publics, &[], &proof)
                    .expect("verifier");

                // On every attempt: a deterministic inversion of zero, not
                // a run of bad luck (`ζ` in the coset is negligible).
                let mut calls = 0;
                let result = run(&mut |_| {
                    calls += 1;
                    panic!("{LDE_COSET_PANIC}")
                });
                assert_eq!(calls, MAX_ATTEMPTS);
                match result {
                    Err(ZkProveError::Panic(msg)) => {
                        assert!(msg.contains(LDE_COSET_PANIC), "{msg}")
                    }
                    other => panic!("expected ZkProveError::Panic, got {:?}", other.err()),
                }
                let result = run(&mut |a| match a {
                    0 => std::panic::panic_any(LDE_COSET_PANIC),
                    _ => std::panic::panic_any(ZERO_POINT_PANIC),
                });
                match result {
                    Err(ZkProveError::Panic(msg)) => assert_eq!(msg, ZERO_POINT_PANIC),
                    other => panic!("expected ZkProveError::Panic, got {:?}", other.err()),
                }

                let mut calls = 0;
                let result = run(&mut |_| {
                    calls += 1;
                    panic!("an unexpected prover bug");
                });
                assert_eq!(calls, 1, "an unknown panic is not retried");
                match result {
                    Err(ZkProveError::Panic(msg)) => {
                        assert!(msg.contains("an unexpected prover bug"), "{msg}")
                    }
                    other => panic!("expected ZkProveError::Panic, got {:?}", other.err()),
                }
                let result = run(&mut |_| std::panic::panic_any(7u32));
                assert!(matches!(result, Err(ZkProveError::Panic(_))));
            }

            /// O6 binding items 1–4 (statement ID, suite, configuration,
            /// circuit digest), each changed in the transcript's binding
            /// alone — the verifier key, the circuit, the parameters and the
            /// public values the honest ones — reject the honest proof: the
            /// binding itself carries each item (the N6 cases of
            /// `pq-circuit`'s `tests/transcript.rs` change keys and digests
            /// too). The honest binding, the one `ZkConfig::binding` builds,
            /// is accepted.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn binding_only_mutations_rejected() {
                let (circuit, publics, witness) = gate_circuit::<S>();
                let zk = config(GATE);
                let key = zk.setup_key(&circuit).expect("setup");
                let proof = zk
                    .prove_with(&circuit, &key, &publics, &witness, &[])
                    .expect("ZK prover");
                let verify =
                    |b: &Binding<F>| zk.verify_bound(&circuit, &key.common, &publics, b, &proof);
                let params = zk.config_params();
                let digest = circuit_digest(&circuit);
                let honest = Binding::new::<S>(&GATE, &params, &digest, &[]).expect("binding");
                assert_eq!(honest, zk.binding(&circuit, &[]).expect("binding"));
                verify(&honest).expect("the honest binding");

                let other_id = StatementId::new("logos-pq/test/gate/v2", &[]);
                let mut other_params = params;
                other_params.params.num_queries += 1;
                let mut other_digest = digest.clone();
                other_digest.0[0] += F::ONE;
                for (item, binding) in [
                    (
                        "1, statement ID",
                        Binding::new::<S>(&other_id, &params, &digest, &[]),
                    ),
                    (
                        "2, suite",
                        Binding::new::<Other>(&GATE, &params, &digest, &[]),
                    ),
                    (
                        "3, configuration",
                        Binding::new::<S>(&GATE, &other_params, &digest, &[]),
                    ),
                    (
                        "4, circuit digest",
                        Binding::new::<S>(&GATE, &params, &other_digest, &[]),
                    ),
                ] {
                    let binding = binding.expect("binding");
                    assert_ne!(binding, honest, "item {item}");
                    assert!(
                        matches!(verify(&binding), Err(VerifyError::Rejected(_))),
                        "item {item}: {:?}",
                        verify(&binding)
                    );
                }

                // `ZkPrepared` binds the digest it computed once: its proofs
                // verify under a fresh key, and its verifier takes them.
                let prepared = pq_prover::statements::ZkPrepared::<S, EF, $w, $d, $salt>::new(
                    GATE,
                    gate_circuit::<S>().0,
                    *zk.params(),
                )
                .expect("setup");
                assert_eq!(prepared.digest(), &digest);
                let proof = prepared.prove(&publics, &witness, &[]).expect("ZK prover");
                zk.verify(&circuit, &publics, &[], &proof)
                    .expect("fresh key");
                prepared
                    .verify(&publics, &[], &proof)
                    .expect("prepared key");
            }

            /// A proof of the other mode's degree bits, under either
            /// verifier: the distinct `ZkMismatch`, never a panic. A ZK
            /// proof cannot be handed to the non-ZK verifier (nor the
            /// reverse) without changing its type: the two configurations'
            /// proofs are distinct Rust types. So each proof is verified by
            /// its own mode's verifier with its degree bits forged to the
            /// other mode's (`log2 h` against `log2 h + 1`), the one field a
            /// cross-mode proof would differ in that the verifier checks
            /// first.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn zk_verify_with_non_zk_key_rejected() {
                let (circuit, publics, witness) = gate_circuit::<S>();
                let log_h = circuit.height().trailing_zeros() as usize;
                let zk = config(GATE);
                let mut proof = zk
                    .prove(&circuit, &publics, &witness, &[])
                    .expect("ZK prover");
                proof.degree_bits = vec![log_h];
                assert_eq!(
                    zk.verify(&circuit, &publics, &[], &proof),
                    Err(VerifyError::ZkMismatch { verifier_zk: true })
                );
                let plain = suite_config::<S>();
                assert_eq!(plain.is_zk(), 0);
                let mut proof = circuit.prove(&plain, &publics, &witness).expect("prover");
                proof.degree_bits = vec![log_h + 1];
                assert_eq!(
                    circuit.verify(&plain, &publics, &proof),
                    Err(VerifyError::ZkMismatch { verifier_zk: false })
                );
            }
        }
    };
}

zk_tests!(gl_p2_gl3, GlP2, GlRpo, Gl3, GlZkConfig, 12, 4, 3);
zk_tests!(gl_p2_gl5, GlP2, GlRpo, Gl5, GlZkConfig, 12, 4, 3);
zk_tests!(gl_rpo_gl3, GlRpo, GlP2, Gl3, GlZkConfig, 12, 4, 3);
zk_tests!(gl_rpo_gl5, GlRpo, GlP2, Gl5, GlZkConfig, 12, 4, 3);
zk_tests!(kb_p2_kb5, KbP2, KbRpo, Kb5, KbZkConfig, 24, 9, 5);
zk_tests!(kb_p2_kb8, KbP2, KbRpo, Kb8, KbZkConfig, 24, 9, 5);
zk_tests!(kb_rpo_kb5, KbRpo, KbP2, Kb5, KbZkConfig, 24, 9, 5);
zk_tests!(kb_rpo_kb8, KbRpo, KbP2, Kb8, KbZkConfig, 24, 9, 5);
zk_tests!(gl_rpo_p2_gl3, GlRpoP2, GlRpo, Gl3, GlZkConfig, 12, 4, 3);
zk_tests!(gl_rpo_p2_gl5, GlRpoP2, GlRpo, Gl5, GlZkConfig, 12, 4, 3);
zk_tests!(kb_rpo_p2_kb5, KbRpoP2, KbRpo, Kb5, KbZkConfig, 24, 9, 5);
zk_tests!(kb_rpo_p2_kb8, KbRpoP2, KbRpo, Kb8, KbZkConfig, 24, 9, 5);

/// The generator tests of one suite.
macro_rules! rng_tests {
    ($m:ident, $suite:ty, $ef:ty) => {
        mod $m {
            use super::*;

            #[test]
            fn stream_matches_native() {
                rng_stream_matches_native::<$suite>();
            }

            #[test]
            fn attempt_root() {
                attempt_root_input_order::<$suite>();
            }

            #[test]
            fn samples_are_stream_elements() {
                rng_samples_are_stream_elements::<$suite, $ef>();
            }

            #[test]
            fn bytes_seed_and_fork() {
                rng_bytes_seed_and_fork::<$suite>();
            }
        }
    };
}

rng_tests!(rng_gl_p2, GlP2, Gl5);
rng_tests!(rng_gl_rpo, GlRpo, Gl3);
rng_tests!(rng_kb_p2, KbP2, Kb8);
rng_tests!(rng_kb_rpo, KbRpo, Kb5);
rng_tests!(rng_gl_rpo_p2, GlRpoP2, Gl3);
rng_tests!(rng_kb_rpo_p2, KbRpoP2, Kb5);

/// The LogUp multiplicity budget at the ZK-randomized height `2h`, the
/// margin `log2(p) − log2(weight · 2h)` printed per statement and suite.
fn logup_budget<S: AirSuite>() {
    for (id, circuit, _, _, _) in statements::<S>().into_iter().take(3) {
        let weight = circuit.logup_count_weight();
        let zk_height = 2 * circuit.height() as u128;
        let used = u128::from(weight) * zk_height;
        assert!(used < u128::from(S::F::ORDER_U64), "{}", S::NAME);
        let margin = (S::F::ORDER_U64 as f64).log2() - (used as f64).log2();
        println!(
            "{} {}: weight {weight} × 2h {zk_height} = 2^{:.2}, margin {margin:.2} bits",
            S::NAME,
            id.name(),
            (used as f64).log2()
        );
    }
}

#[test]
fn logup_budget_at_zk_height() {
    logup_budget::<GlP2>();
    logup_budget::<GlRpo>();
    logup_budget::<KbP2>();
    logup_budget::<KbRpo>();
}

/// The statement wrappers with the named minimum configuration
/// (`ZkParams::minimum`, whose level `pq-security`'s tests check): a PoL
/// proof under it verifies, and not under other parameters.
#[test]
#[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
fn minimum_configuration_proves() {
    type Pol = ZkPol<KbRpo, Kb5, 24, 9, 5>;
    let case = read_vectors::<KbRpo>(&vectors_dir::<KbRpo>())
        .expect("vectors")
        .pol;
    let pol = Pol::minimum().expect("setup");
    let params = ZkParams::minimum::<KoalaBear>(5);
    assert_eq!(*pol.prepared().config().params(), params);
    assert_eq!((params.num_queries, params.log_blowup), (135, 3));
    assert_eq!(ZkParams::minimum::<Goldilocks>(3).num_queries, 137);
    let (proof, outputs) = pol.prove(&case.public, &case.witness).expect("prover");
    pol.verify(&case.public, &outputs, &proof)
        .expect("verifier");
    let baseline = Pol::new(ZkParams::baseline(5)).expect("setup");
    assert!(baseline.verify(&case.public, &outputs, &proof).is_err());
}
