//! The transcript binding of prover A (spec §2.6 O6) and its negative tests
//! (N6), on the three statements, the four suites and their extensions.
//!
//! - `circuit_digest_golden` (every build): the circuit digest of each
//!   statement and suite (O6 item 4), the mixed suites' included, is
//!   pinned; see [`GOLDEN`] for the version rule.
//! - `n6` (release builds; GL³ and KB⁵, the smallest extension of each
//!   field): an honest ZK proof of each statement (PoQ: the core role) is
//!   accepted with the honest inputs and rejected — an `Err`, never a panic
//!   — when verified with, each in turn:
//!   - another statement ID (a later version, another statement's);
//!   - another suite: the proof read as a proof of the other suite of its
//!     field and verified there;
//!   - another configuration: each of the 11 parameters of `ZkParams`
//!     changed (the verifier rebuilding its key under them), and another
//!     extension degree (the proof read as one of the other extension: at
//!     the pinned revision it does not even parse, a rejection before any
//!     verifier); `k` and `SALT_ELEMS` are fixed by the configuration's
//!     types, and the binding tests of `pq-prover` check that every one of
//!     the 13 configuration values changes the binding;
//!   - another `msg` / `k_part_*`: with the public values left honest (only
//!     the binding differs), and with them re-encoded;
//!   - a `msg` of 31 or 33 bytes, a `k_part_*` of 15 or 17 bytes (a trailing
//!     zero byte removed or appended: the public values are the honest ones,
//!     the aliasing that `msg_byte_length_aliases` /
//!     `k_part_byte_length_aliases` pin), and too few or too many byte
//!     inputs: `VerifyError::ByteInputs`, before anything is absorbed;
//!   - a statement declaring the shorter length (the same key, circuit and
//!     public values: only the binding's length prefix differs);
//!   - a preprocessed commitment supplied with the proof: a proof made with
//!     a key of other salts is rejected by the verifier's own key (and
//!     accepted by a verifier that takes that key, which a verifier must
//!     never do).
//! - `statements_accept` (release builds; all four extensions): the
//!   statement-level ZK wrappers (`ZkTransfer`, `ZkPol`, `ZkPoq`) prove and
//!   verify the vectors, and reject another `msg` / `k_part_*`.

use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;

use p3_field::PrimeField64;
use pq_air::AirSuite;
use pq_circuit::statements::encoding::{
    K_PART_BYTES, MSG_BYTES, pol_public_layout, pol_public_values, pol_witness, poq_public_layout,
    poq_public_values, poq_witness, transfer_public_layout, transfer_public_values,
    transfer_witness,
};
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{Circuit, VerifyError};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite, bytes_to_elems};
use pq_prover::{StatementId, ZkParams, circuit_digest};
use pq_statements::transfer::{TransferOutputs, TransferPublic};
use pq_statements::vectors::read_vectors;

fn vectors_dir<S: Suite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

// ---------------------------------------------------------------------------
// Circuit digests

/// The circuit digest (spec §2.6 O6 item 4) of each statement ID and suite,
/// as canonical integers.
///
/// **Version rule.** A row is the digest of the AIR named by its statement
/// ID. If a digest changes — the trace height, a width, the public count, a
/// periodic column (round constants, selectors), a row-0 bus tuple, a count
/// bound or a suite's constraint constants — the statement's relation has
/// changed: bump its version in `pq_prover::StatementId`
/// (`logos-pq/<Statement>/vN` → `vN+1`) in the same change and pin the new
/// digest under the new ID. Never edit a digest under an unchanged ID.
#[rustfmt::skip]
const GOLDEN: &[(&str, &str, &[u64])] = &[
    ("logos-pq/ZKTransfer/v2", "gl-p2", &[8984083194898465608, 12113026586718354194, 4224586991161540061, 14789834923204132604]),
    ("logos-pq/PoL/v2", "gl-p2", &[8308391962819538440, 7831351307698923929, 13184231565444920969, 9963055504798566523]),
    ("logos-pq/PoQ/v2", "gl-p2", &[18379687227372109470, 17235039520346930494, 11578052212956448986, 12341793445680878299]),
    ("logos-pq/ZKTransfer/v2", "gl-rpo", &[6670906612352367523, 3546466554516355339, 8421033814999094348, 9662544555863569468]),
    ("logos-pq/PoL/v2", "gl-rpo", &[13354293016588274268, 4717679434720731278, 13164877749060182996, 16758893838659016730]),
    ("logos-pq/PoQ/v2", "gl-rpo", &[14846596130035744870, 12008096451448897143, 1574482692558205519, 12796964981966674288]),
    ("logos-pq/ZKTransfer/v2", "kb-p2", &[236018724, 1072563762, 291709555, 1121204796, 1475344703, 2114206107, 779709756, 30311122, 1308109410]),
    ("logos-pq/PoL/v2", "kb-p2", &[1640262583, 89021347, 703932858, 314327498, 1603824208, 526875728, 482669110, 661104723, 1073911203]),
    ("logos-pq/PoQ/v2", "kb-p2", &[841423974, 13177332, 487114695, 285060961, 1314554693, 168796607, 916158838, 588083838, 343530199]),
    ("logos-pq/ZKTransfer/v2", "kb-rpo", &[869557115, 1137246532, 1190430051, 1404566298, 1421073140, 1658413478, 1503379777, 79228401, 1800582537]),
    ("logos-pq/PoL/v2", "kb-rpo", &[641750844, 532757823, 1932961899, 699958620, 1508097444, 1530314691, 1831116045, 1036806479, 1877532931]),
    ("logos-pq/PoQ/v2", "kb-rpo", &[1680595790, 1005505363, 1570687287, 1343666064, 1265833586, 1211144587, 386772062, 151871324, 1656140423]),
    ("logos-pq/ZKTransfer/v2", "gl-rpo-p2", &[6234317149821918223, 2172508728115534037, 11507148941885701396, 3169424831545350743]),
    ("logos-pq/PoL/v2", "gl-rpo-p2", &[11953480170064661986, 17500725646727929840, 8072338261459050469, 4052554663496891002]),
    ("logos-pq/PoQ/v2", "gl-rpo-p2", &[228943114315188165, 9163199881563767463, 3391633590177574140, 6595529516446137137]),
    ("logos-pq/ZKTransfer/v2", "kb-rpo-p2", &[1699745217, 1666052898, 887500285, 1837229911, 501155009, 722127283, 1947827891, 508641144, 485921530]),
    ("logos-pq/PoL/v2", "kb-rpo-p2", &[1120404432, 188658769, 1464920610, 1354616033, 997500759, 957495517, 1194223172, 1208855186, 934303963]),
    ("logos-pq/PoQ/v2", "kb-rpo-p2", &[2117566828, 873403923, 846821917, 1177137781, 458545485, 47737923, 1847792247, 209404348, 865262563]),
];

/// The circuit digests of the three statements of `S`.
fn digests<S: AirSuite>() -> Vec<(StatementId, Vec<u64>)> {
    let canonical = |c: &Circuit<S>| -> Vec<u64> {
        circuit_digest(c)
            .0
            .iter()
            .map(PrimeField64::as_canonical_u64)
            .collect()
    };
    vec![
        (
            StatementId::ZK_TRANSFER,
            canonical(&transfer_circuit::<S>()),
        ),
        (StatementId::POL, canonical(&pol_circuit::<S>())),
        (StatementId::POQ, canonical(&poq_circuit::<S>())),
    ]
}

/// The mismatches of `S`'s digests with [`GOLDEN`], as rows to pin.
fn golden_mismatches<S: AirSuite>() -> Vec<String> {
    let mut out = Vec::new();
    for (statement, got) in digests::<S>() {
        assert_eq!(got.len(), S::DIGEST_LEN);
        let pinned = GOLDEN
            .iter()
            .find(|(id, suite, _)| *id == statement.name() && *suite == S::NAME)
            .map(|row| row.2);
        if pinned != Some(&got[..]) {
            out.push(format!(
                "    ({:?}, {:?}, &{got:?}),",
                statement.name(),
                S::NAME
            ));
        }
    }
    out
}

#[test]
fn circuit_digest_golden() {
    let mut mismatches = golden_mismatches::<GlP2>();
    mismatches.extend(golden_mismatches::<GlRpo>());
    mismatches.extend(golden_mismatches::<KbP2>());
    mismatches.extend(golden_mismatches::<KbRpo>());
    mismatches.extend(golden_mismatches::<GlRpoP2>());
    mismatches.extend(golden_mismatches::<KbRpoP2>());
    assert!(
        mismatches.is_empty(),
        "circuit digests changed (version rule: GOLDEN):\n{}",
        mismatches.join("\n")
    );
}

/// The eighteen digests are pairwise distinct: a mixed suite's differ from
/// its RPO parent's (a circuit digest is a proof leaf hash, under the mixed
/// suite's proof permutation).
#[test]
fn circuit_digests_distinct() {
    let mut all = digests::<GlP2>();
    all.extend(digests::<GlRpo>());
    all.extend(digests::<KbP2>());
    all.extend(digests::<KbRpo>());
    all.extend(digests::<GlRpoP2>());
    all.extend(digests::<KbRpoP2>());
    for (i, a) in all.iter().enumerate() {
        for b in &all[i + 1..] {
            assert_ne!(a.1, b.1);
        }
    }
}

// ---------------------------------------------------------------------------
// Instances

/// A statement instance as `ZkConfig` takes it, with its byte inputs (each
/// with a trailing zero byte: the aliasing case) and the public-value range
/// of each byte input's elements.
struct Case<S: AirSuite> {
    statement: StatementId,
    circuit: Circuit<S>,
    publics: Vec<S::F>,
    witness: Vec<S::F>,
    bytes: Vec<Vec<u8>>,
    ranges: Vec<Range<usize>>,
}

impl<S: AirSuite> Case<S> {
    fn byte_inputs(&self) -> Vec<&[u8]> {
        self.bytes.iter().map(Vec::as_slice).collect()
    }
}

/// ZKTransfer, PoL and PoQ (core role) of the vectors, their byte inputs'
/// last byte set to zero (no byte input takes part in a statement).
fn cases<S: AirSuite>() -> Vec<Case<S>> {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let mut transfer = v.transfer.public.clone();
    transfer.msg[MSG_BYTES - 1] = 0;
    let mut pol = v.pol.public.clone();
    pol.msg[MSG_BYTES - 1] = 0;
    let poq_case = &v.poq[0];
    let mut poq = poq_case.public.clone();
    poq.k_part_one[K_PART_BYTES - 1] = 0;
    poq.k_part_two[K_PART_BYTES - 1] = 0;
    let poq_layout = poq_public_layout::<S>();
    vec![
        Case {
            statement: StatementId::ZK_TRANSFER,
            circuit: transfer_circuit::<S>(),
            publics: transfer_public_values::<S>(&transfer, &v.transfer.outputs).expect("publics"),
            witness: transfer_witness::<S>(&v.transfer.witness),
            bytes: vec![transfer.msg.to_vec()],
            ranges: vec![transfer_public_layout::<S>().msg],
        },
        Case {
            statement: StatementId::POL,
            circuit: pol_circuit::<S>(),
            publics: pol_public_values::<S>(&pol, &v.pol.outputs).expect("publics"),
            witness: pol_witness::<S>(&v.pol.witness),
            bytes: vec![pol.msg.to_vec()],
            ranges: vec![pol_public_layout::<S>().msg],
        },
        Case {
            statement: StatementId::POQ,
            circuit: poq_circuit::<S>(),
            publics: poq_public_values::<S>(&poq, &poq_case.outputs).expect("publics"),
            witness: poq_witness::<S>(&poq_case.witness),
            bytes: vec![poq.k_part_one.to_vec(), poq.k_part_two.to_vec()],
            ranges: vec![poq_layout.k_part_one, poq_layout.k_part_two],
        },
    ]
}

/// The circuit of statement `i` of [`cases`] in suite `S`.
fn circuit_of<S: AirSuite>(i: usize) -> Circuit<S> {
    match i {
        0 => transfer_circuit::<S>(),
        1 => pol_circuit::<S>(),
        _ => poq_circuit::<S>(),
    }
}

/// Another version of `statement`, and another statement's ID, both with
/// its byte lengths.
fn other_statements(statement: StatementId) -> [StatementId; 2] {
    let lengths = statement.byte_lengths();
    let name = statement.name();
    let other = if name == StatementId::POL.name() {
        StatementId::ZK_TRANSFER.name()
    } else {
        StatementId::POL.name()
    };
    // The next version: `…/vN` → `…/vN+1`.
    let (stem, n) = name.rsplit_once("/v").expect("a versioned statement ID");
    let n: usize = n.parse().expect("a version number");
    let version: &'static str = Box::leak(format!("{stem}/v{}", n + 1).into_boxed_str());
    [
        StatementId::new(version, lengths),
        StatementId::new(other, lengths),
    ]
}

/// `statement` declaring its first byte input one byte shorter.
fn shorter_first(statement: StatementId) -> StatementId {
    let lengths: &'static [usize] = if statement.byte_lengths() == [MSG_BYTES] {
        &[MSG_BYTES - 1]
    } else {
        &[K_PART_BYTES - 1, K_PART_BYTES]
    };
    StatementId::new(statement.name(), lengths)
}

/// A parameter's name and its change.
type ParamChange = (&'static str, fn(&mut ZkParams));

/// Each parameter of `ZkParams` changed in turn (every value still a
/// configuration the prover runs).
fn param_changes() -> [ParamChange; 11] {
    [
        ("log_blowup", |p| p.log_blowup += 1),
        ("num_queries", |p| p.num_queries += 1),
        ("lookup_pow_bits", |p| p.lookup_pow_bits += 1),
        ("ood_pow_bits", |p| p.ood_pow_bits += 1),
        ("batch_pow_bits", |p| p.batch_pow_bits += 1),
        ("commit_pow_bits", |p| p.commit_pow_bits += 1),
        ("query_pow_bits", |p| p.query_pow_bits += 1),
        ("num_random_codewords", |p| p.num_random_codewords += 1),
        ("max_log_arity", |p| p.max_log_arity += 1),
        ("log_final_poly_len", |p| p.log_final_poly_len += 1),
        ("cap_height", |p| p.cap_height += 1),
    ]
}

/// `verify` returned an `Err` without panicking; the error.
fn rejected(label: &str, verify: impl FnOnce() -> Result<(), VerifyError>) -> VerifyError {
    match catch_unwind(AssertUnwindSafe(verify)) {
        Ok(Ok(())) => panic!("{label}: accepted"),
        Ok(Err(e)) => e,
        Err(_) => panic!("{label}: the verifier panicked"),
    }
}

/// The byte inputs `bytes` with input `i` changed by `f`.
fn with_input(bytes: &[Vec<u8>], i: usize, f: impl FnOnce(&mut Vec<u8>)) -> Vec<Vec<u8>> {
    let mut out = bytes.to_vec();
    f(&mut out[i]);
    out
}

fn slices(bytes: &[Vec<u8>]) -> Vec<&[u8]> {
    bytes.iter().map(Vec::as_slice).collect()
}

/// The N6 tests of one suite and extension, with the other suite of its
/// field and the other extension.
macro_rules! n6_tests {
    (
        $m:ident, $suite:ty, $ef:ty, $cfg:ident, $w:literal, $d:literal, $salt:literal,
        sibling $sib:ty, other_ef $oef:ty
    ) => {
        mod $m {
            use super::*;
            use p3_field::BasedVectorSpace;
            use pq_prover::{ZkConfig, ZkProof, $cfg};

            type S = $suite;
            type F = <S as Suite>::F;
            type EF = $ef;
            type Config = $cfg<S, EF>;

            fn base() -> ZkParams {
                ZkParams::baseline(<EF as BasedVectorSpace<F>>::DIMENSION)
            }

            fn n6(index: usize) {
                let case = cases::<S>().swap_remove(index);
                let circuit = &case.circuit;
                let zk: Config = ZkConfig::new(case.statement, base());
                let key = zk.setup_key(circuit).expect("setup");
                let bytes = case.byte_inputs();
                let proof = zk
                    .prove_with(circuit, &key, &case.publics, &case.witness, &bytes)
                    .expect("ZK prover");
                let label = case.statement.name();

                // Honest.
                assert_eq!(zk.verify(circuit, &case.publics, &bytes, &proof), Ok(()));
                assert_eq!(
                    zk.verify_with(circuit, &key.common, &case.publics, &bytes, &proof),
                    Ok(())
                );

                // Another statement ID.
                for other in other_statements(case.statement) {
                    let zk_other: Config = ZkConfig::new(other, base());
                    rejected(other.name(), || {
                        zk_other.verify(circuit, &case.publics, &bytes, &proof)
                    });
                }

                // Another suite of the field, another extension.
                let encoded = postcard::to_allocvec(&proof).expect("bytes");
                let sib_proof = postcard::from_bytes::<ZkProof<$sib, EF, $w, $d, $salt>>(&encoded)
                    .expect("the suites of one field share the proof layout");
                let zk_sib: $cfg<$sib, EF> = ZkConfig::new(case.statement, base());
                let sib_circuit = circuit_of::<$sib>(index);
                rejected("another suite", || {
                    zk_sib.verify(&sib_circuit, &case.publics, &bytes, &sib_proof)
                });
                match postcard::from_bytes::<ZkProof<S, $oef, $w, $d, $salt>>(&encoded) {
                    Ok(oef_proof) => {
                        let zk_oef: $cfg<S, $oef> = ZkConfig::new(
                            case.statement,
                            ZkParams::baseline(<$oef as BasedVectorSpace<F>>::DIMENSION),
                        );
                        rejected("another extension", || {
                            zk_oef.verify(circuit, &case.publics, &bytes, &oef_proof)
                        });
                    }
                    // Not even a proof of that extension: rejected when
                    // parsed (what happens at the pinned revision).
                    Err(_) => {}
                }

                // Each configuration parameter.
                for (name, change) in param_changes() {
                    let mut params = base();
                    change(&mut params);
                    let zk_param: Config = ZkConfig::new(case.statement, params);
                    rejected(name, || {
                        zk_param.verify(circuit, &case.publics, &bytes, &proof)
                    });
                }

                // Another byte input: the binding alone (public values
                // honest), then with the public values re-encoded.
                for i in 0..case.bytes.len() {
                    let other = with_input(&case.bytes, i, |b| b[0] ^= 1);
                    let e = rejected("another byte input", || {
                        zk.verify_with(circuit, &key.common, &case.publics, &slices(&other), &proof)
                    });
                    assert!(matches!(e, VerifyError::Rejected(_)), "{label}: {e:?}");
                    let mut publics = case.publics.clone();
                    publics[case.ranges[i].clone()]
                        .copy_from_slice(&bytes_to_elems::<F>(&other[i]));
                    assert_ne!(publics, case.publics);
                    rejected("another byte input, re-encoded", || {
                        zk.verify(circuit, &publics, &slices(&other), &proof)
                    });
                }

                // Byte inputs of another length (a trailing zero removed or
                // appended), too few or too many: rejected before absorbing.
                for i in 0..case.bytes.len() {
                    let n = case.bytes[i].len();
                    assert_eq!(case.bytes[i][n - 1], 0);
                    for other in [
                        with_input(&case.bytes, i, |b| {
                            b.pop();
                        }),
                        with_input(&case.bytes, i, |b| b.push(0)),
                    ] {
                        let e = rejected("byte length", || {
                            zk.verify(circuit, &case.publics, &slices(&other), &proof)
                        });
                        assert_eq!(
                            e,
                            VerifyError::ByteInputs {
                                expected: case.statement.byte_lengths().to_vec(),
                                got: other.iter().map(Vec::len).collect(),
                            },
                            "{label}"
                        );
                    }
                }
                let mut more = bytes.clone();
                more.push(&[]);
                for other in [&bytes[..bytes.len() - 1], &more[..]] {
                    let e = rejected("byte input count", || {
                        zk.verify(circuit, &case.publics, other, &proof)
                    });
                    assert!(
                        matches!(e, VerifyError::ByteInputs { .. }),
                        "{label}: {e:?}"
                    );
                }

                // The length prefix is absorbed: a statement declaring the
                // shorter first input (same name: same key; same circuit and
                // public values) with the honest bytes but the trailing zero.
                let shorter: Config = ZkConfig::new(shorter_first(case.statement), base());
                let short = with_input(&case.bytes, 0, |b| {
                    b.pop();
                });
                let e = rejected("length prefix", || {
                    shorter.verify(circuit, &case.publics, &slices(&short), &proof)
                });
                assert!(matches!(e, VerifyError::Rejected(_)), "{label}: {e:?}");

                // A preprocessed commitment supplied with the proof.
                let forged: Config = ZkConfig::new(
                    StatementId::new("logos-pq/forged/v1", case.statement.byte_lengths()),
                    base(),
                );
                let forged_key = forged.setup_key(circuit).expect("setup");
                assert_ne!(
                    forged_key
                        .common
                        .preprocessed
                        .as_ref()
                        .map(|g| &g.commitment),
                    key.common.preprocessed.as_ref().map(|g| &g.commitment)
                );
                let forged_proof = zk
                    .prove_with(circuit, &forged_key, &case.publics, &case.witness, &bytes)
                    .expect("ZK prover");
                rejected("proof-supplied preprocessed commitment", || {
                    zk.verify(circuit, &case.publics, &bytes, &forged_proof)
                });
                rejected(
                    "proof-supplied preprocessed commitment, verifier key",
                    || zk.verify_with(circuit, &key.common, &case.publics, &bytes, &forged_proof),
                );
                // Valid under the forged key itself: what a verifier that
                // took the key from the prover would accept.
                assert_eq!(
                    zk.verify_with(
                        circuit,
                        &forged_key.common,
                        &case.publics,
                        &bytes,
                        &forged_proof
                    ),
                    Ok(())
                );
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn n6_transfer() {
                n6(0);
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn n6_pol() {
                n6(1);
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn n6_poq() {
                n6(2);
            }
        }
    };
}

n6_tests!(n6_gl_p2_gl3, GlP2, Gl3, GlZkConfig, 12, 4, 3, sibling GlRpo, other_ef Gl5);
n6_tests!(n6_gl_rpo_gl3, GlRpo, Gl3, GlZkConfig, 12, 4, 3, sibling GlP2, other_ef Gl5);
n6_tests!(n6_kb_p2_kb5, KbP2, Kb5, KbZkConfig, 24, 9, 5, sibling KbRpo, other_ef Kb8);
n6_tests!(n6_kb_rpo_kb5, KbRpo, Kb5, KbZkConfig, 24, 9, 5, sibling KbP2, other_ef Kb8);

use p3_field::extension::{
    BinomialExtensionField, CubicTrinomialExtensionField, QuinticTrinomialExtensionField,
};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;

type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
type Gl5 = BinomialExtensionField<Goldilocks, 5>;
type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;
type Kb8 = BinomialExtensionField<KoalaBear, 8>;

/// In zero knowledge, `verify` (`ZkTransfer::verify` of a `(4, 8)`
/// proof of `public`, `outputs`) rejects the outputs' split moved by one
/// (`N_3` presented as a commitment), the same with the flags moved (the
/// flat public values unchanged), an extra nullifier, empty slot vectors and
/// 1000 input slots, each with its slot-count error and without a panic.
fn transfer_relabelled_rejected<F: Clone + PartialEq + std::fmt::Debug>(
    verify: impl Fn(
        &TransferPublic<F>,
        &TransferOutputs<F>,
    ) -> Result<(), pq_circuit::statements::transfer::TransferVerifyError>,
    public: &TransferPublic<F>,
    outputs: &TransferOutputs<F>,
) {
    use pq_circuit::statements::encoding::PublicEncodingError;
    use pq_circuit::statements::transfer::TransferVerifyError;
    let slot = |field, expected, got| {
        Err(TransferVerifyError::Malformed(
            PublicEncodingError::SlotCount {
                field,
                expected,
                got,
            },
        ))
    };
    let mut split = outputs.clone();
    let n3 = split.nullifiers.pop().expect("four nullifiers");
    split.commitments.insert(0, n3);
    assert_eq!(verify(public, &split), slot("nullifiers", 4, 3), "split");
    let mut shifted = public.clone();
    let a3 = shifted.inputs_active.pop().expect("four flags");
    shifted.outputs_active.insert(0, a3);
    assert_eq!(
        verify(&shifted, &split),
        slot("inputs_active", 4, 3),
        "flags and split"
    );
    let mut extra = outputs.clone();
    extra.nullifiers.push(outputs.nullifiers[0].clone());
    assert_eq!(
        verify(public, &extra),
        slot("nullifiers", 4, 5),
        "extra nullifier"
    );
    let (mut p, mut o) = (public.clone(), outputs.clone());
    p.inputs_active.clear();
    p.outputs_active.clear();
    o.nullifiers.clear();
    o.commitments.clear();
    assert_eq!(verify(&p, &o), slot("inputs_active", 4, 0), "empty");
    let (mut p, mut o) = (public.clone(), outputs.clone());
    p.inputs_active = vec![true; 1000];
    o.nullifiers = vec![outputs.nullifiers[0].clone(); 1000];
    assert_eq!(
        verify(&p, &o),
        slot("inputs_active", 4, 1000),
        "1000 inputs"
    );
}

/// The statement-level wrappers of one suite and extension.
macro_rules! accept_tests {
    ($m:ident, $suite:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {
        mod $m {
            use super::*;
            use p3_field::BasedVectorSpace;
            use pq_circuit::statements::pol::PolVerifyError;
            use pq_circuit::statements::poq::PoqVerifyError;
            use pq_circuit::statements::transfer::TransferVerifyError;
            use pq_prover::statements::{ZkPol, ZkPoq, ZkTransfer};

            type S = $suite;
            type F = <S as Suite>::F;
            type EF = $ef;

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn statements_accept() {
                let params = ZkParams::baseline(<EF as BasedVectorSpace<F>>::DIMENSION);
                let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");

                let t = ZkTransfer::<S, EF, $w, $d, $salt>::new(params).expect("setup");
                let (proof, outputs) = t
                    .prove(&v.transfer.public, &v.transfer.witness)
                    .expect("prover");
                assert_eq!(outputs, v.transfer.outputs);
                assert_eq!(t.verify(&v.transfer.public, &outputs, &proof), Ok(()));
                let mut other = v.transfer.public.clone();
                other.msg[0] ^= 1;
                assert!(matches!(
                    t.verify(&other, &outputs, &proof),
                    Err(TransferVerifyError::Verify(_))
                ));
                transfer_relabelled_rejected(
                    |p, o| t.verify(p, o, &proof),
                    &v.transfer.public,
                    &outputs,
                );

                let p = ZkPol::<S, EF, $w, $d, $salt>::new(params).expect("setup");
                let (proof, outputs) = p.prove(&v.pol.public, &v.pol.witness).expect("prover");
                assert_eq!(outputs, v.pol.outputs);
                assert_eq!(p.verify(&v.pol.public, &outputs, &proof), Ok(()));
                let mut other = v.pol.public.clone();
                other.msg[MSG_BYTES - 1] ^= 1;
                assert!(matches!(
                    p.verify(&other, &outputs, &proof),
                    Err(PolVerifyError::Verify(_))
                ));

                let q = ZkPoq::<S, EF, $w, $d, $salt>::new(params).expect("setup");
                let case = &v.poq[0];
                let (proof, outputs) = q.prove(&case.public, &case.witness).expect("prover");
                assert_eq!(outputs, case.outputs);
                assert_eq!(q.verify(&case.public, &outputs, &proof), Ok(()));
                for k in 0..2 {
                    let mut other = case.public.clone();
                    if k == 0 {
                        other.k_part_one[3] ^= 1;
                    } else {
                        other.k_part_two[3] ^= 1;
                    }
                    assert!(matches!(
                        q.verify(&other, &outputs, &proof),
                        Err(PoqVerifyError::Verify(_))
                    ));
                }
            }
        }
    };
}

accept_tests!(accept_gl_p2_gl3, GlP2, Gl3, 12, 4, 3);
accept_tests!(accept_gl_p2_gl5, GlP2, Gl5, 12, 4, 3);
accept_tests!(accept_gl_rpo_gl3, GlRpo, Gl3, 12, 4, 3);
accept_tests!(accept_gl_rpo_gl5, GlRpo, Gl5, 12, 4, 3);
accept_tests!(accept_kb_p2_kb5, KbP2, Kb5, 24, 9, 5);
accept_tests!(accept_kb_p2_kb8, KbP2, Kb8, 24, 9, 5);
accept_tests!(accept_kb_rpo_kb5, KbRpo, Kb5, 24, 9, 5);
accept_tests!(accept_kb_rpo_kb8, KbRpo, Kb8, 24, 9, 5);
