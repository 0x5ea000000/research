//! Tests of the PoL circuit (spec §7, §2.6 O1, O3, O4, O5, O6) on the four
//! suites.
//!
//! - Completeness: the committed vectors (`vectors/<suite>/pol.json`)
//!   check, and the circuit's entropy contribution and reward commitment
//!   are `check_pol`'s outputs; three honest instances of `build_pol`.
//! - N1a: the low leaf `(low_nf, nf)` of a spent note, with an element of
//!   `next_nf` decomposed as `[nf_e] + p`: on KoalaBear in a full witness
//!   (every element; the instance has one below `2^24 − 1`, where the alias
//!   passes the byte checks and only the canonical gate rejects it); in
//!   every suite on P4–P5's builder function with an element below
//!   `2^32 − 1`. N1b: a lottery ticket element decomposed as `[d_i] + p`
//!   (KoalaBear full witness; on Goldilocks no alias of a hash-output
//!   element fits 64 bits). N1c: `t0` or `t1` equal to `VRF_order`. N1d:
//!   `[a_0] > [c_0]`, `[a_1] < [c_1]` at P4 (deciding index 1 claimed by the
//!   one-hot selector) and at P5 (the comparison bit claimed 1).
//! - N3a: a note that loses honestly, with the residue `(q − 1, r + V)`.
//! - N4: one tail lane of the lottery ticket and of the entropy
//!   contribution, and one carried capacity lane of the ticket's second
//!   permutation, set with the permutation recomputed (ground until the
//!   ticket still wins, as a cheating prover would) and the digest carried
//!   into its uses: rejected by the hash part.
//! - N5a: `eligible_aged` / `eligible_latest` differing from the computed
//!   root in the last, and in the first, element. N5b: `next_nf` zero but
//!   its last element, with `nf > next_nf`.
//! - `set_selectors` is one set of bits, the bit ports of both set paths
//!   (each bit wire's two cells, a source and a use): a latest
//!   witness of another set is rejected (P3), and a trace whose latest set
//!   path uses that set's bits is rejected by the wire bus alone (its
//!   control, with matching bits, passes).
//! - N6 (release): the honest proof is rejected with any one public element
//!   changed, and with a `msg` one element short or long; malformed public inputs
//!   are an `Err` of the encoder, `prove_pol` and `verify_pol`.
//!
//! The N1, N3, N4, N5 and `set_selectors` negatives are the mutation
//! inventory's (`pq_circuit::mutations::pol`, one list with prover B's
//! tests): they build the adversarial witness by changing witness values
//! or public inputs, overriding hinted wires (`trace_with_overrides`) or
//! the permutation witness, as a cheating prover would, and pin the exact
//! `CheckError` (and row). Proving tests run in release builds only.

use std::path::PathBuf;

use num_bigint::BigUint;
use p3_air::BaseAir;
use p3_field::PrimeCharacteristicRing;
use pq_air::{AirSuite, PermutationAir};
use pq_circuit::mutations::assert_mutation;
use pq_circuit::mutations::pol::{instance, io};
use pq_circuit::mutations::value;
use pq_circuit::statements::encoding::{
    PublicEncodingError, pol_public_layout, pol_public_values, pol_witness, vrf_limb_count,
};
use pq_circuit::statements::pol::{
    PolProveError, PolVerifyError, pol_circuit_wires, prove_pol, verify_pol,
};
use pq_circuit::{
    CheckError, Circuit, CircuitConfig, Proof, VerifyError, Wire, suite_config, test_config,
};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, limb_layout, vrf_order};
use pq_statements::pol::{DEPTH, PolOutputs, PolPublic, PolViolation, check_pol};
use pq_statements::vectors::read_vectors;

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

// ---------------------------------------------------------------------------
// Completeness

fn vectors_check<S: AirSuite>() {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.pol;
    let outputs = check_pol::<S>(&case.public, &case.witness).expect("honest vector");
    assert_eq!(
        outputs, case.outputs,
        "the vector's outputs are check_pol's"
    );
    let t = pol_circuit_wires::<S>();
    let publics = pol_public_values::<S>(&case.public, &outputs).expect("encodable");
    let witness = pol_witness::<S>(&case.witness);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(t.circuit.check(&trace, &publics), Ok(()));
    // The circuit computes the outputs.
    let digest =
        |ws: &[Wire]| -> Vec<S::F> { ws.iter().map(|&w| value(&t.circuit, &trace, w)).collect() };
    assert_eq!(
        digest(&t.wires.entropy.digest),
        outputs.entropy_contribution.0
    );
    assert_eq!(
        digest(&t.wires.reward_commitment_out.digest),
        outputs.reward_commitment.0
    );
}

fn random_instances_check<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    for seed in [1, 2, 3] {
        let (_, p, w) = instance::<S>(seed);
        check_pol::<S>(&p, &w).expect("honest");
        let [publics, witness] = io::<S>(&p, &w);
        assert_eq!(
            check_with(&t.circuit, &publics, &witness, &[]),
            Ok(()),
            "seed {seed}"
        );
    }
}

// ---------------------------------------------------------------------------
// Malformed public values: an `Err`, never a panic

/// A malformed `(public, outputs)` pair and its encoding error.
type Malformed<F> = (PolPublic<F>, PolOutputs<F>, PublicEncodingError);

/// Malformed variants of `(p, o)`, each with its encoding error: an
/// `epoch_nonce` one element short, an `eligible_aged` one element long, an
/// `eligible_latest` empty, an `entropy_contribution` short, a
/// `reward_commitment` long, `t0 = 2^{bK}` (the least with no encoding),
/// `t1 = 2^300`.
fn malformed<S: AirSuite>(p: &PolPublic<S::F>, o: &PolOutputs<S::F>) -> Vec<Malformed<S::F>> {
    let d = S::DIGEST_LEN;
    let (_, bits) = limb_layout::<S::F>();
    let cap = bits as usize * vrf_limb_count::<S>();
    let length = |field, got| PublicEncodingError::DigestLength {
        field,
        index: 0,
        expected: d,
        got,
    };
    let mut cases = Vec::new();
    let mut q = p.clone();
    q.epoch_nonce.0.pop();
    cases.push((q, o.clone(), length("epoch_nonce", d - 1)));
    let mut q = p.clone();
    q.eligible_aged.0.push(S::F::ZERO);
    cases.push((q, o.clone(), length("eligible_aged", d + 1)));
    let mut q = p.clone();
    q.eligible_latest.0.clear();
    cases.push((q, o.clone(), length("eligible_latest", 0)));
    let mut q = o.clone();
    q.entropy_contribution.0.pop();
    cases.push((p.clone(), q, length("entropy_contribution", d - 1)));
    let mut q = o.clone();
    q.reward_commitment.0.push(S::F::ONE);
    cases.push((p.clone(), q, length("reward_commitment", d + 1)));
    let mut q = p.clone();
    q.t0 = BigUint::from(1u8) << cap;
    let out = |field| PublicEncodingError::ConstantOutOfRange { field, bits: cap };
    cases.push((q, o.clone(), out("t0")));
    let mut q = p.clone();
    q.t1 = BigUint::from(1u8) << 300;
    cases.push((q, o.clone(), out("t1")));
    cases
}

/// Public values with no encoding are an `Err` of the
/// encoder and of `prove_pol`, never a panic (`verify_pol`:
/// `public_values_bound`, release). A constant in `[VRF_order, 2^{bK})` is
/// encodable; `prove_pol` refuses it as a statement violation (P0).
fn malformed_public_values_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let d = S::DIGEST_LEN;
    let (_, p, w) = instance::<S>(1000);
    let outputs = check_pol::<S>(&p, &w).expect("honest");
    for (p, o, expected) in malformed::<S>(&p, &outputs) {
        assert_eq!(pol_public_values::<S>(&p, &o), Err(expected));
    }
    let mut short = p.clone();
    short.eligible_aged.0.pop();
    assert!(matches!(
        prove_pol::<S, SC>(config, &short, &w),
        Err(PolProveError::Malformed(PublicEncodingError::DigestLength {
            field: "eligible_aged",
            expected,
            got,
            ..
        })) if expected == d && got == d - 1
    ));
    let mut big = p.clone();
    big.t0 = vrf_order::<S>();
    assert!(matches!(
        prove_pol::<S, SC>(config, &big, &w),
        Err(PolProveError::Statement(PolViolation::PublicOutOfRange))
    ));
    big.t0 = BigUint::from(1u8) << 300;
    assert!(matches!(
        prove_pol::<S, SC>(config, &big, &w),
        Err(PolProveError::Statement(PolViolation::PublicOutOfRange))
    ));
}

// ---------------------------------------------------------------------------
// Shape, degree

/// The circuit's hash calls and permutations (spec §5.2 counts): the two
/// public keys, the commitment, its aged path, the aged set leaf and path,
/// the ticket, the nullifier, the IMT leaf and its path, the latest set
/// leaf and path, the entropy contribution, the reward nonce and the
/// reward commitment.
fn shape<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let c = &t.circuit;
    let schedule = c.hash_schedule();
    let perms: usize = schedule.iter().map(|s| s.permutations::<S>()).sum();
    let (l, _) = limb_layout::<S::F>();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let r = S::WIDTH - d;
    let p = |n: usize| n.div_ceil(r).max(1);
    assert_eq!(schedule.len(), 11 + 4 * DEPTH);
    assert_eq!(
        perms,
        2 * p(se)
            + 2 * p(l + 3 * d)
            + 4 * DEPTH
            + 2 * p(2 * d)
            + p(2 * d + l + se)
            + p(d + se)
            + p(2 * d)
            + p(l + d + se)
            + p(l + se)
    );
    assert_eq!(c.num_public(), pol_public_layout::<S>().len);
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(shape.used_hash_rows, perms * rpp);
    println!(
        "{}: calls {}, permutations {}, rows/perm {}, hash rows {}, gate rows {} (lottery {}), \
         height {}, main {}, prep {}, periodic {}, aux (ext) {}, publics {}, witness {}, degree {}",
        S::NAME,
        schedule.len(),
        perms,
        rpp,
        shape.used_hash_rows,
        shape.used_gate_rows,
        t.wires.lottery_rows.len(),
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

fn pol_degree<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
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
    let case = &v.pol;
    let (proof, outputs) = prove_pol::<S, SC>(config, &case.public, &case.witness).expect("prover");
    assert_eq!(outputs, case.outputs);
    verify_pol::<S, SC>(config, &case.public, &outputs, &proof).expect("verifier");
    let bytes = postcard::to_allocvec(&proof).expect("serialize").len();
    println!("{}: PoL proof {bytes} bytes (suite configuration)", S::NAME);
}

/// N6, public part: the honest proof fails `verify` with any one public
/// element changed, or with a `msg` one element short or long; malformed
/// inputs are an `Err` of `verify_pol`.
fn public_values_bound<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.pol;
    let t = pol_circuit_wires::<S>();
    let publics = pol_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    let witness = pol_witness::<S>(&case.witness);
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
    let layout = pol_public_layout::<S>();
    assert_eq!(publics.len(), layout.len);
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
    for (p, o, expected) in malformed::<S>(&case.public, &case.outputs) {
        assert_eq!(
            verify_pol::<S, SC>(config, &p, &o, &proof),
            Err(PolVerifyError::Malformed(expected))
        );
    }
    assert_eq!(
        verify_pol::<S, SC>(config, &case.public, &case.outputs, &proof),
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
    let mut long = publics.clone();
    long.insert(layout.msg.end, S::F::ZERO);
    assert_eq!(
        t.circuit.verify(config, &long, &proof),
        Err(VerifyError::PublicLength {
            expected: layout.len,
            got: layout.len + 1
        })
    );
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
            fn random_instances_check() {
                super::random_instances_check::<S>();
            }

            #[test]
            fn spent_note_aliased_next_rejected() {
                assert_mutation::<S>("pol/spent_note_aliased_next_rejected");
            }

            #[test]
            fn ticket_element_plus_p_rejected() {
                assert_mutation::<S>("pol/ticket_element_plus_p_rejected");
            }

            #[test]
            fn public_at_vrf_order_rejected() {
                assert_mutation::<S>("pol/public_at_vrf_order_rejected");
            }

            #[test]
            fn low_leaf_later_index_rejected() {
                assert_mutation::<S>("pol/low_leaf_later_index_rejected");
            }

            #[test]
            fn next_leaf_later_index_rejected() {
                assert_mutation::<S>("pol/next_leaf_later_index_rejected");
            }

            #[test]
            fn forged_residue_rejected() {
                assert_mutation::<S>("pol/forged_residue_rejected");
            }

            #[test]
            fn lottery_ticket_tail_lane_rejected() {
                assert_mutation::<S>("pol/lottery_ticket_tail_lane_rejected");
            }

            #[test]
            fn entropy_tail_lane_rejected() {
                assert_mutation::<S>("pol/entropy_tail_lane_rejected");
            }

            #[test]
            fn lottery_ticket_capacity_not_carried_rejected() {
                assert_mutation::<S>("pol/lottery_ticket_capacity_not_carried_rejected");
            }

            #[test]
            fn aged_root_element_rejected() {
                assert_mutation::<S>("pol/aged_root_element_rejected");
            }

            #[test]
            fn latest_root_element_rejected() {
                assert_mutation::<S>("pol/latest_root_element_rejected");
            }

            #[test]
            fn next_nf_zero_but_last_element_rejected() {
                assert_mutation::<S>("pol/next_nf_zero_but_last_element_rejected");
            }

            #[test]
            fn set_selectors_must_match() {
                assert_mutation::<S>("pol/set_selectors_must_match");
            }

            #[test]
            fn malformed_public_values_rejected() {
                super::malformed_public_values_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn shape() {
                super::shape::<S>();
            }

            #[test]
            fn pol_degree() {
                super::pol_degree::<S>();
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
