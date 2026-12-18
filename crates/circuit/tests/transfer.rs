//! Tests of the ZKTransfer circuit (spec §6, §2.6 O2, O4 (e)/(g), O5, O6)
//! on the four suites.
//!
//! - Completeness: the committed vectors (`vectors/<suite>/transfer.json`)
//!   check, and the circuit's nullifier and commitment digests are
//!   `check_transfer`'s outputs; honest instances of `build_transfer` with
//!   `(n_in, n_out)` in `{(1, 1), (4, 8), (2, 5), (0, 1)}` (inactive inputs
//!   with random keys and paths; no active input at all);
//!   four inputs of `2^64 − 1` and no output (`excess_value = 4·(2^64 − 1)`,
//!   the integer extremes).
//! - N2a: an inactive input whose limbs are those of `p` (`(1, 2^32 − 1)` /
//!   `(1, 32512, 0, 0)`), and outputs carrying `p` more than the active
//!   input: the limb-wise balance holds over the integers, C1 rejects.
//! - N2b, N2c: outputs exceeding the inputs by `p` and by 1, with every
//!   carry the field solution of its column (every column equation holds in
//!   `F_p`, the last carry 0): the carry range checks reject.
//! - N4: the second element of an output nonce's right input `[j, 0, …, 0]`
//!   (a constant port) and Jive lane `2D` of an output-nonce compression,
//!   each set non-zero with the permutation recomputed and the new nonce
//!   carried into the output commitment: rejected.
//! - N5a: `tx_cm_root` differing from an active input's root in its last,
//!   and in its first, element: C3 rejects. N5c: two active inputs of one
//!   note (equal nullifiers) are rejected whatever the distinctness hints;
//!   two active nullifiers differing in one element only are accepted.
//! - O4 (g): the nullifier key reads only elements `0..SE` of
//!   `hash(NF_KDF_V1, spending_sk)`; no other element has a cell.
//! - N6 (release): the honest proof is rejected with any element of `N_0`,
//!   one limb of `excess_value`, one element of `tx_cm_root` or one `msg`
//!   element changed, and with a `msg` one element short. The 31- and
//!   33-byte `msg` (a trailing zero byte removed or appended) have the
//!   public values of the 32-byte one (`msg_byte_length_aliases`): only
//!   the API type and prover A's transcript binding reject them
//!   (`tests/transcript.rs`).
//!
//! The N2, N4 and N5 negatives are the mutation inventory's
//! (`pq_circuit::mutations::transfer`, one list with prover B's tests): they
//! build the adversarial witness by changing witness values, overriding
//! hinted wires (`trace_with_overrides`) or the permutation witness, as a
//! cheating prover would, and pin the exact `CheckError` (and row).
//! Proving tests run in release builds only.

use std::path::PathBuf;

use p3_air::BaseAir;
use p3_field::PrimeCharacteristicRing;
use pq_air::{AirSuite, PermutationAir};
use pq_circuit::mutations::assert_mutation;
use pq_circuit::mutations::transfer::{Instance, enc_layout, honest_io, instance, signed};
use pq_circuit::mutations::value;
use pq_circuit::statements::encoding::{
    MSG_BYTES, PublicEncodingError, excess_bound_bits, excess_limb_count, excess_limbs,
    msg_elem_count, msg_elems, transfer_public_layout, transfer_public_values, transfer_witness,
};
use pq_circuit::statements::transfer::{
    PreparedTransfer, TransferCircuit, TransferProveError, TransferVerifyError, prove_transfer,
    prove_transfer_for, transfer_circuit_for, transfer_circuit_wires, verify_transfer,
    verify_transfer_for,
};
use pq_circuit::{
    CheckError, Circuit, CircuitConfig, Proof, VerifyError, Wire, suite_config, test_config,
};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, bytes_to_elems};
use pq_statements::ledger::Ledger;
use pq_statements::notes::{note_commitment, nullifier_key, public_key};
use pq_statements::random::random_digest;
use pq_statements::transfer::{
    MAX_INPUTS, MAX_OUTPUTS, TransferOutputs, TransferPublic, TransferShape, TransferWitness,
    build_transfer, build_transfer_shaped, check_transfer,
};
use pq_statements::vectors::read_vectors;
use rand::SeedableRng;
use rand::rngs::SmallRng;

/// A malformed `(public, outputs)` pair and its encoding error.
type Malformed<F> = (TransferPublic<F>, TransferOutputs<F>, PublicEncodingError);

fn vectors_dir<S: AirSuite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

fn check_with<S: AirSuite>(
    circuit: &Circuit<S>,
    publics: &[S::F],
    witness: &[S::F],
    overrides: &[(Wire, S::F)],
) -> Result<(), CheckError> {
    let trace = circuit
        .trace_with_overrides(publics, witness, overrides)
        .expect("trace");
    circuit.check(&trace, publics)
}

fn check_honest<S: AirSuite>(
    t: &TransferCircuit<S>,
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
) {
    let [publics, witness] = honest_io::<S>(p, w);
    assert_eq!(check_with(&t.circuit, &publics, &witness, &[]), Ok(()));
}

// ---------------------------------------------------------------------------
// Completeness

fn vectors_check<S: AirSuite>() {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let outputs = check_transfer::<S>(&case.public, &case.witness).expect("honest vector");
    assert_eq!(
        outputs, case.outputs,
        "the vector's outputs are check_transfer's"
    );
    let t = transfer_circuit_wires::<S>();
    let publics = transfer_public_values::<S>(&case.public, &outputs).expect("encodable");
    let witness = transfer_witness::<S>(&case.witness);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(t.circuit.check(&trace, &publics), Ok(()));
    // The circuit computes the outputs: its nullifier and commitment
    // digests are check_transfer's (every slot of the vector is active).
    for (i, input) in t.wires.inputs.iter().enumerate() {
        let nf: Vec<S::F> = input
            .nf
            .digest
            .iter()
            .map(|&w| value(&t.circuit, &trace, w))
            .collect();
        assert_eq!(nf, outputs.nullifiers[i].0, "N_{i}");
    }
    for (j, output) in t.wires.outputs.iter().enumerate() {
        let cm: Vec<S::F> = output
            .cm
            .digest
            .iter()
            .map(|&w| value(&t.circuit, &trace, w))
            .collect();
        assert_eq!(cm, outputs.commitments[j].0, "C_{j}");
    }
    let excess: Vec<S::F> = t.wires.excess.iter().map(|&w| publics[w.index()]).collect();
    assert_eq!(
        excess,
        excess_limbs::<S::F>(outputs.excess_value).expect("encodable")
    );
}

fn random_instances_check<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    for (seed, (n_in, n_out)) in [(1, 1), (4, 8), (2, 5), (0, 1)].into_iter().enumerate() {
        let (p, w) = instance::<S>(seed as u64 + 10, n_in, n_out);
        check_honest(&t, &p, &w);
    }
}

/// An honest instance with inputs `0..ins.len()` active, of values `ins`,
/// under one root (with decoys), and outputs `0..outs.len()` active, of
/// values `outs`; keys, nonces and randomness from `build_transfer`.
fn custom_instance<S: AirSuite>(seed: u64, ins: &[u64], outs: &[u64]) -> Instance<S::F> {
    let mut rng = SmallRng::seed_from_u64(seed);
    let (_, p, mut w) = build_transfer::<S>(&mut rng, ins.len(), outs.len());
    let mut ledger = Ledger::<S>::new();
    let set = ledger.add_set();
    let mut indices = Vec::new();
    for (input, &v) in w.inputs.iter_mut().zip(ins) {
        input.value = v;
        let pk = public_key::<S>(&nullifier_key::<S>(&input.spending_sk));
        let cm = note_commitment::<S>(input.value, &input.nonce, &pk, &input.stake_pk);
        ledger.append_note(set, random_digest::<S>(&mut rng));
        indices.push(ledger.append_note(set, cm));
    }
    for (input, &index) in w.inputs.iter_mut().zip(&indices) {
        input.path = ledger.cm_path(set, index);
    }
    for (output, &v) in w.outputs.iter_mut().zip(outs) {
        output.value = v;
    }
    let p = TransferPublic {
        tx_cm_root: ledger.set(set).cm_root(),
        ..p
    };
    (p, w)
}

/// The C5 carries `c_0 … c_{K−2}` of an honest trace, as integers.
fn carries<S: AirSuite>(
    t: &TransferCircuit<S>,
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
) -> Vec<i128> {
    let [publics, witness] = honest_io::<S>(p, w);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(t.circuit.check(&trace, &publics), Ok(()));
    t.wires
        .c5
        .carries
        .iter()
        .map(|&c| signed::<S>(value(&t.circuit, &trace, c)))
        .collect()
}

/// The integer extremes of C5, accepted. Four inputs of
/// `2^64 − 1` and no output (`excess_value = 4·(2^64 − 1)`, carries up to
/// +3); four inputs and four outputs of `2^64 − 1` (`excess_value = 0`);
/// one input of `2^{b+3}` and eight outputs of `2^b − 1`, whose column 0
/// carry is the least the range admits, `c_0 = −8` (`c_0 + 8 = 0`).
fn extreme_values<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    let (_, bits) = enc_layout::<S>();
    let max = u64::MAX;

    let (p, w) = custom_instance::<S>(20, &[max; 4], &[]);
    let outputs = check_transfer::<S>(&p, &w).expect("honest");
    assert_eq!(outputs.excess_value, 4 * u128::from(max));
    let c = carries(&t, &p, &w);
    assert_eq!(c[0], 3, "column 0: 4·(2^b − 1) = e_0 + 3·2^b");

    let (p, w) = custom_instance::<S>(21, &[max; 4], &[max; 4]);
    assert_eq!(check_transfer::<S>(&p, &w).expect("honest").excess_value, 0);
    carries(&t, &p, &w);

    let (p, w) = custom_instance::<S>(22, &[1 << (bits + 3)], &[(1 << bits) - 1; 8]);
    assert_eq!(check_transfer::<S>(&p, &w).expect("honest").excess_value, 8);
    let c = carries(&t, &p, &w);
    assert_eq!(c[0], -8, "column 0: −8·(2^b − 1) − e_0 = −8·2^b");
    assert!(c[1..].iter().all(|&x| x == 0), "{c:?}");
}

// ---------------------------------------------------------------------------
// Malformed public values

/// Public values with no encoding are an `Err` of the
/// encoder and of `prove_transfer`, never a panic (`verify_transfer`:
/// `public_values_bound`, release).
fn malformed_public_values_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let d = S::DIGEST_LEN;
    let (p, w) = instance::<S>(90, 2, 2);
    let outputs = check_transfer::<S>(&p, &w).expect("honest");
    for (p, o, expected) in malformed::<S>(&p, &outputs) {
        assert_eq!(transfer_public_values::<S>(&p, &o), Err(expected));
    }
    // The largest excess below the bound encodes (`2^66 − 4`, four inputs
    // of `2^64 − 1`, is the largest a statement outputs).
    let mut o = outputs.clone();
    o.excess_value = (1 << 66) - 1;
    assert!(transfer_public_values::<S>(&p, &o).is_ok());
    let mut short = p.clone();
    short.tx_cm_root.0.pop();
    assert!(matches!(
        prove_transfer::<S, SC>(config, &short, &w),
        Err(TransferProveError::Malformed(PublicEncodingError::DigestLength {
            field: "tx_cm_root",
            expected,
            got,
            ..
        })) if expected == d && got == d - 1
    ));
}

/// The excess bound is the least power of two above `I·(2^64 − 1)`: `2^66`
/// at the spec's 4 inputs.
#[test]
fn excess_bound_of_shapes() {
    for (inputs, bits) in [
        (1, 64),
        (2, 65),
        (3, 66),
        (4, 66),
        (5, 67),
        (8, 67),
        (9, 68),
    ] {
        assert_eq!(excess_bound_bits(inputs), bits, "{inputs} inputs");
        let max_sum = inputs as u128 * u128::from(u64::MAX);
        assert!(max_sum < 1 << bits && max_sum >= 1 << (bits - 1));
    }
}

/// Malformed variants of `(p, o)`, each with its encoding error: a
/// `tx_cm_root` one element short, a nullifier one element long, a
/// commitment empty, `excess_value = 2^100`, and `2^{bK}` (the least with
/// no encoding), and `2^66`, `2^66 + 1`, `2^{bK} − 1` (an encoding, but
/// above any sum of 4 input values).
fn malformed<S: AirSuite>(
    p: &TransferPublic<S::F>,
    o: &TransferOutputs<S::F>,
) -> Vec<Malformed<S::F>> {
    let d = S::DIGEST_LEN;
    let (_, bits) = enc_layout::<S>();
    let k = excess_limb_count::<S::F>();
    let length = |field, index, got| PublicEncodingError::DigestLength {
        field,
        index,
        expected: d,
        got,
    };
    let mut cases = Vec::new();
    let mut q = p.clone();
    q.tx_cm_root.0.pop();
    cases.push((q, o.clone(), length("tx_cm_root", 0, d - 1)));
    let mut q = o.clone();
    q.nullifiers[2].0.push(S::F::ZERO);
    cases.push((p.clone(), q, length("nullifier", 2, d + 1)));
    let mut q = o.clone();
    q.commitments[7].0.clear();
    cases.push((p.clone(), q, length("commitment", 7, 0)));
    for excess in [1u128 << 100, 1u128 << (bits * k)] {
        let mut q = o.clone();
        q.excess_value = excess;
        cases.push((p.clone(), q, PublicEncodingError::ExcessOutOfRange(excess)));
    }
    for excess in [1u128 << 66, (1 << 66) + 1, (1 << (bits * k)) - 1] {
        let mut q = o.clone();
        q.excess_value = excess;
        let error = PublicEncodingError::ExcessAboveInputs {
            excess,
            inputs: 4,
            bits: 66,
        };
        cases.push((p.clone(), q, error));
    }
    cases
}

/// A relabelling: its name, the public inputs and outputs, the error.
type Relabelled<F> = (
    &'static str,
    TransferPublic<F>,
    TransferOutputs<F>,
    PublicEncodingError,
);

/// Public inputs and outputs relabelled around a `(4, 8)` instance `(p, o)`,
/// each with the slot-count error every verifier of the `(4, 8)` circuit
/// returns:
/// - the split moved by one (`N_3` presented as a commitment), and the same
///   with the flags moved too (`a_3` presented as an output flag): the flat
///   public values are those of `(p, o)`, so only the shape check stands
///   between them and a ledger that never spends `N_3`;
/// - one nullifier too many; every slot vector empty; 1000 input slots.
fn relabelled<S: AirSuite>(
    p: &TransferPublic<S::F>,
    o: &TransferOutputs<S::F>,
) -> Vec<Relabelled<S::F>> {
    let slot = |field, expected, got| PublicEncodingError::SlotCount {
        field,
        expected,
        got,
    };
    let mut split = o.clone();
    let n3 = split.nullifiers.pop().expect("four nullifiers");
    split.commitments.insert(0, n3);
    let mut shifted = p.clone();
    let a3 = shifted.inputs_active.pop().expect("four flags");
    shifted.outputs_active.insert(0, a3);
    assert_eq!(
        transfer_public_values::<S>(&shifted, &split),
        transfer_public_values::<S>(p, o),
        "the flag-shifted split encodes to the same public values"
    );
    let mut extra = o.clone();
    extra.nullifiers.push(o.nullifiers[0].clone());
    let mut empty_p = p.clone();
    empty_p.inputs_active.clear();
    empty_p.outputs_active.clear();
    let mut empty_o = o.clone();
    empty_o.nullifiers.clear();
    empty_o.commitments.clear();
    let mut big_p = p.clone();
    big_p.inputs_active = vec![true; 1000];
    let mut big_o = o.clone();
    big_o.nullifiers = vec![o.nullifiers[0].clone(); 1000];
    vec![
        ("split", p.clone(), split.clone(), slot("nullifiers", 4, 3)),
        (
            "flags and split",
            shifted,
            split,
            slot("inputs_active", 4, 3),
        ),
        (
            "extra nullifier",
            p.clone(),
            extra,
            slot("nullifiers", 4, 5),
        ),
        ("empty", empty_p, empty_o, slot("inputs_active", 4, 0)),
        ("1000 inputs", big_p, big_o, slot("inputs_active", 4, 1000)),
    ]
}

/// The public-value encoding alone rejects slot vectors that disagree
/// (one nullifier per input flag, one commitment per output flag) and empty
/// ones; it cannot see the flag-shifted split, which agrees with itself: the
/// verifiers' shape check does (`relabelled_outputs_rejected`).
fn slot_vectors_checked<S: AirSuite>() {
    let (p, w) = instance::<S>(91, 2, 3);
    let o = check_transfer::<S>(&p, &w).expect("honest");
    let slot = |field, expected, got| {
        Err(PublicEncodingError::SlotCount {
            field,
            expected,
            got,
        })
    };
    let cases = relabelled::<S>(&p, &o);
    assert_eq!(
        transfer_public_values::<S>(&cases[0].1, &cases[0].2),
        slot("nullifiers", 4, 3)
    );
    assert!(transfer_public_values::<S>(&cases[1].1, &cases[1].2).is_ok());
    assert_eq!(
        transfer_public_values::<S>(&cases[2].1, &cases[2].2),
        slot("nullifiers", 4, 5)
    );
    assert_eq!(
        transfer_public_values::<S>(&cases[3].1, &cases[3].2),
        slot("inputs_active", 1, 0)
    );
    let mut q = o.clone();
    q.commitments.pop();
    assert_eq!(
        transfer_public_values::<S>(&p, &q),
        slot("commitments", 8, 7)
    );
}

/// Every ZKTransfer verifier of the `(4, 8)` circuit — the
/// one-shot `verify_transfer` and `PreparedTransfer::verify` — rejects every
/// relabelling of [`relabelled`] with its slot-count error, before any
/// proof check and without a panic, and an instance of another shape
/// (`(5, 9)`): the shape is the verifier's, never the input's. That
/// instance's own proof verifies with `verify_transfer_for` its shape.
fn relabelled_outputs_rejected<S: AirSuite, SC: CircuitConfig<S> + Clone>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let (proof, outputs) =
        prove_transfer::<S, SC>(config, &case.public, &case.witness).expect("prover");
    let prepared = PreparedTransfer::<S, SC>::new(config.clone()).expect("prepared");
    assert_eq!(
        prepared.verify(&case.public, &outputs, &proof),
        Ok(()),
        "honest"
    );
    for (what, p, o, error) in relabelled::<S>(&case.public, &outputs) {
        let expected = Err(TransferVerifyError::Malformed(error));
        assert_eq!(
            verify_transfer::<S, SC>(config, &p, &o, &proof),
            expected,
            "{}: one-shot, {what}",
            S::NAME
        );
        assert_eq!(
            prepared.verify(&p, &o, &proof),
            expected,
            "{}: prepared, {what}",
            S::NAME
        );
    }
    let shape = TransferShape {
        inputs: 5,
        outputs: 9,
    };
    let mut rng = SmallRng::seed_from_u64(92);
    let (_, p, w) = build_transfer_shaped::<S>(&mut rng, shape, 3, 4);
    let (proof, o) = prove_transfer_for::<S, SC>(shape, config, &p, &w).expect("prover");
    let other = Err(TransferVerifyError::Malformed(
        PublicEncodingError::SlotCount {
            field: "inputs_active",
            expected: 4,
            got: 5,
        },
    ));
    assert_eq!(verify_transfer::<S, SC>(config, &p, &o, &proof), other);
    assert_eq!(prepared.verify(&p, &o, &proof), other);
    assert!(matches!(
        prove_transfer::<S, SC>(config, &p, &w),
        Err(TransferProveError::Malformed(
            PublicEncodingError::SlotCount { .. }
        ))
    ));
    assert_eq!(
        verify_transfer_for::<S, SC>(shape, config, &p, &o, &proof),
        Ok(())
    );
}

// ---------------------------------------------------------------------------
// O4 (g)

/// O4 (g): the nullifier key is elements `0..SE` of its digest; elements
/// `SE..D` have no cell (no port reads them).
fn nullifier_key_reads_first_se<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    for input in &t.wires.inputs {
        for (e, &w) in input.nf_key.digest.iter().enumerate() {
            let cells = t.circuit.wire_cells(w);
            if e < S::SECRET_LEN {
                assert!(!cells.is_empty(), "nf_key element {e} is read");
            } else {
                assert!(cells.is_empty(), "digest element {e} ≥ SE has no cell");
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Shape, degree

/// The circuit's hash calls and permutations (spec §5.2 counts): per input
/// the nullifier key, public key, commitment, 40 path levels and nullifier;
/// the seed; per output its nonce and commitment.
fn shape<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    let c = &t.circuit;
    let schedule = c.hash_schedule();
    let perms: usize = schedule.iter().map(|s| s.permutations::<S>()).sum();
    let (l, _) = enc_layout::<S>();
    let cm_perms = (l + 3 * S::DIGEST_LEN).div_ceil(S::WIDTH - S::DIGEST_LEN);
    assert_eq!(schedule.len(), 4 * 44 + 1 + 8 * 2);
    assert_eq!(
        perms,
        4 * (1 + 1 + cm_perms + 40 + 1) + 3 + 8 * (1 + cm_perms)
    );
    assert_eq!(c.num_public(), transfer_public_layout::<S>().len);
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(shape.used_hash_rows, perms * rpp);
    println!(
        "{}: calls {}, permutations {}, rows/perm {}, hash rows {}, gate rows {}, height {}, \
         main {}, prep {}, periodic {}, aux (ext) {}, publics {}, witness {}, degree {}",
        S::NAME,
        schedule.len(),
        perms,
        rpp,
        shape.used_hash_rows,
        shape.used_gate_rows,
        shape.rows,
        shape.main,
        shape.prep,
        c.air().periodic_columns().len(),
        shape.aux_ext_cols,
        c.num_public(),
        c.num_witness(),
        c.max_constraint_degree(),
    );
}

fn transfer_degree<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    // The AIR has degree 3 (the RPO suites 4); without zero knowledge Plonky3
    // packs the LogUp columns within the quotient bucket, up to 3 (the RPO
    // suites `2^2 + 1 = 5`).
    assert!(t.circuit.max_constraint_degree() <= 5);
    assert_eq!(t.circuit.check_next_row_reads(), Ok(()));
}

// ---------------------------------------------------------------------------
// Proving (release)

fn vectors_prove_and_verify<S: AirSuite, SC: CircuitConfig<S>>(config: &SC)
where
    Proof<SC>: serde::Serialize,
{
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let (proof, outputs) =
        prove_transfer::<S, SC>(config, &case.public, &case.witness).expect("prover");
    assert_eq!(outputs, case.outputs);
    assert_eq!(
        outputs,
        check_transfer::<S>(&case.public, &case.witness).expect("honest")
    );
    verify_transfer::<S, SC>(config, &case.public, &outputs, &proof).expect("verifier");
    let bytes = postcard::to_allocvec(&proof).expect("serialize").len();
    println!(
        "{}: transfer proof {bytes} bytes (suite configuration)",
        S::NAME
    );
}

/// N6's byte-length case (spec §2.6 N6 and O6, §2.2): a `msg` of 31 or 33
/// bytes (a trailing zero byte removed or appended) has exactly the public
/// values of the 32-byte `msg`, in every suite (`bytes_to_elems` is not
/// injective across lengths). No public-value check can reject it; the API
/// type `[u8; 32]` excludes it here, and prover A's transcript binding (O6:
/// each byte input length-prefixed at its fixed length) rejects it:
/// `ZkConfig::verify` returns `VerifyError::ByteInputs` for a 31- or 33-byte
/// `msg` before absorbing anything (`tests/transcript.rs`, `n6`). The
/// unbound non-ZK baseline (`suite_config`) still has only the API type.
/// This test pins the public-value layer's aliasing (ZKTransfer and PoL share
/// `msg_elems`); it fails if the encoding stops aliasing them.
fn msg_byte_length_aliases<S: AirSuite>() {
    let mut msg = [0u8; MSG_BYTES];
    for (i, byte) in msg.iter_mut().enumerate() {
        *byte = i as u8 + 1;
    }
    msg[MSG_BYTES - 1] = 0;
    let elems = msg_elems::<S::F>(&msg);
    assert_eq!(elems.len(), msg_elem_count::<S::F>());
    let mut long = msg.to_vec();
    long.push(0);
    assert_eq!(
        bytes_to_elems::<S::F>(&msg[..MSG_BYTES - 1]),
        elems,
        "31 bytes"
    );
    assert_eq!(bytes_to_elems::<S::F>(&long), elems, "33 bytes");
}

/// N6, public part: the honest proof fails `verify` with any one public
/// element changed.
fn public_values_bound<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let t = transfer_circuit_wires::<S>();
    let publics = transfer_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    let witness = transfer_witness::<S>(&case.witness);
    let data = t.circuit.setup(config).expect("setup");
    let proof = t
        .circuit
        .prove_with(config, &data, &publics, &witness)
        .expect("prover");
    assert_eq!(
        t.circuit
            .verify_with(config, &data.common, &publics, &proof),
        Ok(())
    );
    let layout = transfer_public_layout::<S>();
    assert_eq!(publics.len(), layout.len);
    // Each public element in turn (flags, tx_cm_root, msg, every N_i and
    // C_j element, every excess limb): the transcript and the constraints
    // bind all of them.
    for at in 0..layout.len {
        let mut tampered = publics.clone();
        tampered[at] += S::F::ONE;
        assert!(
            matches!(
                t.circuit
                    .verify_with(config, &data.common, &tampered, &proof),
                Err(VerifyError::Rejected(_))
            ),
            "public value {at}"
        );
    }
    // Malformed outputs given to verify_transfer: Err, no panic.
    for (p, o, expected) in malformed::<S>(&case.public, &case.outputs) {
        assert_eq!(
            verify_transfer::<S, SC>(config, &p, &o, &proof),
            Err(TransferVerifyError::Malformed(expected))
        );
    }
    assert_eq!(
        verify_transfer::<S, SC>(config, &case.public, &case.outputs, &proof),
        Ok(())
    );
    let mut short = publics.clone();
    short.remove(layout.msg.end - 1);
    assert_eq!(
        t.circuit.verify(config, &short, &proof),
        Err(VerifyError::PublicLength {
            expected: layout.len,
            got: layout.len - 1
        })
    );
}

// ---------------------------------------------------------------------------
// Slot counts (capacity at equal proof size)

/// The largest slot counts whose circuit keeps the spec shape's height, per
/// field (the trace holds 256 permutations at that height in every suite):
/// Goldilocks `(5, 9)` and `(4, 24)`, KoalaBear `(4, 17)`; each with one more
/// output (Goldilocks `(5, 10)`, `(4, 25)`; KoalaBear `(4, 18)`) doubles the
/// height. `(4, 8)` is the spec's `zkTransfer(4, 8, 40)`: another shape is a
/// spec proposal.
fn capacity_shapes<S: AirSuite>() -> Vec<(TransferShape, TransferShape)> {
    let shape = |inputs, outputs| TransferShape { inputs, outputs };
    if S::WIDTH == 12 {
        vec![(shape(5, 9), shape(5, 10)), (shape(4, 24), shape(4, 25))]
    } else {
        vec![(shape(4, 17), shape(4, 18))]
    }
}

/// At the largest capacity of its field, an honest instance with every slot
/// active (C5's carries in `[−O, I − 1]`, wider than the spec shape's) has a
/// trace that satisfies every constraint and both buses, at the spec
/// shape's height; one more output doubles the height. The default shape is
/// the spec's.
fn capacity_at_equal_height<S: AirSuite>() {
    assert_eq!(
        TransferShape::default(),
        TransferShape {
            inputs: MAX_INPUTS,
            outputs: MAX_OUTPUTS
        }
    );
    let height = transfer_circuit_wires::<S>().circuit.height();
    for (fits, over) in capacity_shapes::<S>() {
        let circuit = transfer_circuit_for::<S>(fits);
        assert_eq!(circuit.height(), height, "{} {fits:?}", S::NAME);
        assert_eq!(
            transfer_circuit_for::<S>(over).height(),
            2 * height,
            "{} {over:?}",
            S::NAME
        );
        let mut rng = SmallRng::seed_from_u64(0xca9 + fits.outputs as u64);
        let (_, p, w) = build_transfer_shaped::<S>(&mut rng, fits, fits.inputs, fits.outputs);
        assert_eq!(p.shape(), fits);
        let [publics, witness] = honest_io::<S>(&p, &w);
        assert_eq!(publics.len(), circuit.num_public(), "{} {fits:?}", S::NAME);
        assert_eq!(
            check_with(&circuit, &publics, &witness, &[]),
            Ok(()),
            "{} {fits:?}",
            S::NAME
        );
    }
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn vectors_check() {
                super::vectors_check::<S>();
            }

            #[test]
            fn capacity_at_equal_height() {
                super::capacity_at_equal_height::<S>();
            }

            #[test]
            fn random_instances_check() {
                super::random_instances_check::<S>();
            }

            #[test]
            fn extreme_values() {
                super::extreme_values::<S>();
            }

            #[test]
            fn inactive_input_aliasing_p_rejected() {
                assert_mutation::<S>("transfer/inactive_input_aliasing_p_rejected");
            }

            #[test]
            fn field_carries_p_rejected() {
                assert_mutation::<S>("transfer/field_carries_p_rejected");
            }

            #[test]
            fn field_carries_plus_one_rejected() {
                assert_mutation::<S>("transfer/field_carries_plus_one_rejected");
            }

            #[test]
            fn last_carry_rejected() {
                assert_mutation::<S>("transfer/last_carry_rejected");
            }

            #[test]
            fn slot_vectors_checked() {
                super::slot_vectors_checked::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn relabelled_outputs_rejected() {
                super::relabelled_outputs_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn malformed_public_values_rejected() {
                super::malformed_public_values_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn nonce_padding_lane_rejected() {
                assert_mutation::<S>("transfer/nonce_padding_lane_rejected");
            }

            #[test]
            fn nullifier_key_reads_first_se() {
                super::nullifier_key_reads_first_se::<S>();
            }

            #[test]
            fn root_last_element_rejected() {
                assert_mutation::<S>("transfer/root_last_element_rejected");
            }

            #[test]
            fn root_first_element_rejected() {
                assert_mutation::<S>("transfer/root_first_element_rejected");
            }

            #[test]
            fn duplicate_nullifiers_rejected() {
                assert_mutation::<S>("transfer/duplicate_nullifiers_rejected");
            }

            #[test]
            fn nullifiers_differing_in_one_element_accepted() {
                assert_mutation::<S>("transfer/nullifiers_differing_in_one_element_accepted");
            }

            #[test]
            fn msg_byte_length_aliases() {
                super::msg_byte_length_aliases::<S>();
            }

            #[test]
            fn shape() {
                super::shape::<S>();
            }

            #[test]
            fn transfer_degree() {
                super::transfer_degree::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn vectors_prove_and_verify() {
                super::vectors_prove_and_verify::<S, _>(&suite_config::<S>());
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn public_values_bound() {
                super::public_values_bound::<S, _>(&test_config::<S>());
            }
        }
    };
}

suite_tests!(gl_p2, GlP2);
suite_tests!(kb_p2, KbP2);
suite_tests!(gl_rpo, GlRpo);
suite_tests!(kb_rpo, KbRpo);
