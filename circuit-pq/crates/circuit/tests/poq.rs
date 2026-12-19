//! Tests of the PoQ circuit (spec §8, §2.6 O1, O3, O4, O5, O6) on the four
//! suites.
//!
//! - Completeness: the committed vectors (`vectors/<suite>/poq.json`, one
//!   case per role) check, and the circuit's key nullifier is `check_poq`'s;
//!   three honest instances of `build_poq` per role, whose unselected
//!   branches hold failing data (completeness): the circuit's role bits
//!   are exactly the selected role's.
//! - Boundaries: `pol_sl` equal to the first and to the
//!   last window slot, `index = quota − 1`, the quotas of the other roles
//!   unconstrained (`< p` only, Q0); N1e `index = quota`, a selected quota
//!   of `2^20`: rejected. A PoW ticket integer equal to the difficulty loses,
//!   one below it wins (N3c, Q5).
//! - Non-canonical slot limbs: the limbs `(v_0 + 2^b, v_1 − 1, …)` of `pol_sl`, with a window they
//!   pass by the borrow chains alone (shown on the chains): rejected by the
//!   limb range checks. A window slot with a limb `≥ 2^b` (the same
//!   integer): rejected (O1).
//! - Role flags: two flags set, none, or a flag 2 (the sum kept 1):
//!   rejected. The mix attack (`(1, 1, −1)` on a Core instance, one case per
//!   flag position and `(1, a, −a)`: the role check holds, the key is free)
//!   is rejected by exactly the non-bit flag's bit constraint.
//! - N1a (Q4's unspent part): a spent note's low leaf `(low_nf, nf)` with an
//!   element of `next_nf` decomposed as `[nf_e] + p` (KoalaBear full
//!   witness; every suite on the unspent builder function). N1b on the PoW
//!   ticket (KoalaBear). N1c: `pol_t0`, `pol_t1`, `pow_blend_difficulty`
//!   equal to `VRF_order`. N1d at both comparisons of Q4.
//! - N3a at Q4's lottery: a note that loses honestly, with the residue
//!   `(q − 1, r + V)`.
//! - N4: one padding element of the Leader `x` (the mux output overridden;
//!   the absorbed lane changed), one tail lane of the key nullifier (both
//!   fields) and of the PoW ticket (Goldilocks; none on KoalaBear).
//! - N5a: `core_root` (Q3) and `pol_eligible_aged` (Q4) differing from the
//!   computed root in the last, and in the first, element.
//! - N6 (release): the honest proof is rejected with any one public element
//!   changed (every position: quotas, `core_root`, `k_part_*`, …,
//!   `key_nullifier`), and with a `k_part_one` one element short or long;
//!   a 17-byte `k_part` (and a 15-byte one on Goldilocks) has the public
//!   values of the 16-byte one (`k_part_byte_length_aliases`): only the API
//!   type and prover A's transcript binding reject it
//!   (`tests/transcript.rs`);
//!   malformed public inputs are an `Err` of the encoder, `prove_poq` and
//!   `verify_poq`.
//!
//! The boundary, slot-limb, role-flag, N1, N3, N4 and N5 cases are the mutation
//! inventory's (`pq_circuit::mutations::poq`, one list with prover B's
//! tests): they build the adversarial witness by changing witness values or
//! public inputs, overriding hinted or witness wires
//! (`trace_with_overrides`) or the permutation witness, as a cheating prover
//! would, and pin the exact `CheckError` (and row). Proving tests run in
//! release builds only.

use std::panic::AssertUnwindSafe;
use std::path::PathBuf;

use num_bigint::BigUint;
use p3_air::BaseAir;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, PermutationAir};
use pq_circuit::mutations::assert_mutation;
use pq_circuit::mutations::poq::{ROLES, instance, io};
use pq_circuit::mutations::value;
use pq_circuit::statements::encoding::{
    K_PART_BYTES, PublicEncodingError, k_part_elem_count, k_part_elems, poq_public_layout,
    poq_public_values, poq_witness, vrf_limb_count,
};
use pq_circuit::statements::poq::{
    PoqProveError, PoqVerifyError, poq_circuit_wires, prove_poq, verify_poq,
};
use pq_circuit::{CircuitConfig, Proof, VerifyError, suite_config, test_config};
use pq_primitives::{Digest, GlP2, GlRpo, KbP2, KbRpo, bytes_to_elems, limb_layout, vrf_order};
use pq_statements::poq::{PoqPublic, PoqViolation, QuotaRole, check_poq};
use pq_statements::vectors::read_vectors;

fn order<S: AirSuite>() -> u64 {
    S::F::ORDER_U64
}

fn vectors_dir<S: AirSuite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

// ---------------------------------------------------------------------------
// Completeness

fn vectors_check<S: AirSuite>() {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let t = poq_circuit_wires::<S>();
    for case in &v.poq {
        let kn = check_poq::<S>(&case.public, &case.witness).expect("honest vector");
        assert_eq!(kn, case.outputs, "the vector's output is check_poq's");
        let publics = poq_public_values::<S>(&case.public, &kn).expect("encodable");
        let witness = poq_witness::<S>(&case.witness);
        let trace = t.circuit.trace(&publics, &witness).expect("trace");
        assert_eq!(
            t.circuit.check(&trace, &publics),
            Ok(()),
            "{:?}",
            case.witness.role
        );
        let digest: Vec<S::F> = t
            .wires
            .key_nullifier_out
            .digest
            .iter()
            .map(|&w| value(&t.circuit, &trace, w))
            .collect();
        assert_eq!(digest, kn.0, "the circuit computes the key nullifier");
    }
}

/// `build_poq` for each role, seeds 1–3: the circuit accepts, and its role
/// bits are exactly the selected role's (the unselected branches hold
/// failing data: completeness).
fn random_instances_check<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let bits = [t.wires.registered.bit, t.wires.leader, t.wires.pow_wins];
    for role in ROLES {
        for seed in [1, 2, 3] {
            let (p, w) = instance::<S>(seed, role);
            check_poq::<S>(&p, &w).expect("honest");
            let [publics, witness] = io::<S>(&p, &w);
            let trace = t.circuit.trace(&publics, &witness).expect("trace");
            assert_eq!(
                t.circuit.check(&trace, &publics),
                Ok(()),
                "{role:?}, seed {seed}"
            );
            let got = bits.map(|b| value(&t.circuit, &trace, b));
            let expected = ROLES.map(|r| S::F::from_bool(r == role));
            assert_eq!(got, expected, "{role:?}, seed {seed}: the role bits");
        }
    }
}

// ---------------------------------------------------------------------------
// Malformed public values: an `Err`, never a panic

type Malformed<F> = (PoqPublic<F>, Digest<F>, PublicEncodingError);

/// Malformed variants of `(p, kn)`, each with its encoding error: a
/// `core_root` one element short, a `pol_epoch_nonce` one element long, a
/// `pol_eligible_aged` empty, a `key_nullifier` short, `pol_t0 = 2^{bK}` (the
/// least with no encoding), `pol_t1`, `pow_blend_difficulty = 2^300`, and on
/// KoalaBear a quota `= p` (no encoding as one element).
fn malformed<S: AirSuite>(p: &PoqPublic<S::F>, kn: &Digest<S::F>) -> Vec<Malformed<S::F>> {
    let d = S::DIGEST_LEN;
    let (_, bits) = limb_layout::<S::F>();
    let cap = bits as usize * vrf_limb_count::<S>();
    let length = |field, got| PublicEncodingError::DigestLength {
        field,
        index: 0,
        expected: d,
        got,
    };
    let out = |field| PublicEncodingError::ConstantOutOfRange { field, bits: cap };
    let mut cases = Vec::new();
    let mut q = p.clone();
    q.core_root.0.pop();
    cases.push((q, kn.clone(), length("core_root", d - 1)));
    let mut q = p.clone();
    q.pol_epoch_nonce.0.push(S::F::ZERO);
    cases.push((q, kn.clone(), length("pol_epoch_nonce", d + 1)));
    let mut q = p.clone();
    q.pol_eligible_aged.0.clear();
    cases.push((q, kn.clone(), length("pol_eligible_aged", 0)));
    let mut short = kn.clone();
    short.0.pop();
    cases.push((p.clone(), short, length("key_nullifier", d - 1)));
    let mut q = p.clone();
    q.pol_t0 = BigUint::from(1u8) << cap;
    cases.push((q, kn.clone(), out("pol_t0")));
    let mut q = p.clone();
    q.pol_t1 = BigUint::from(1u8) << 300;
    cases.push((q, kn.clone(), out("pol_t1")));
    let mut q = p.clone();
    q.pow_blend_difficulty = BigUint::from(1u8) << 300;
    cases.push((q, kn.clone(), out("pow_blend_difficulty")));
    if let Ok(at_p) = u32::try_from(order::<S>()) {
        let mut q = p.clone();
        q.leader_quota = at_p;
        cases.push((
            q,
            kn.clone(),
            PublicEncodingError::QuotaOutOfRange {
                field: "leader_quota",
                quota: at_p,
            },
        ));
    }
    cases
}

/// Public values with no encoding are an `Err` of the
/// encoder and of `prove_poq`, never a panic.
fn malformed_public_values_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let d = S::DIGEST_LEN;
    let (p, w) = instance::<S>(1000, QuotaRole::Core);
    let kn = check_poq::<S>(&p, &w).expect("honest");
    for (p, kn, expected) in malformed::<S>(&p, &kn) {
        assert_eq!(poq_public_values::<S>(&p, &kn), Err(expected));
    }
    for (field, edit) in [
        ("core_root", 0usize),
        ("pol_epoch_nonce", 1),
        ("pol_eligible_aged", 2),
    ] {
        let mut q = p.clone();
        match edit {
            0 => q.core_root.0.pop(),
            1 => q.pol_epoch_nonce.0.pop(),
            _ => q.pol_eligible_aged.0.pop(),
        };
        assert!(
            matches!(
                prove_poq::<S, SC>(config, &q, &w),
                Err(PoqProveError::Malformed(PublicEncodingError::DigestLength {
                    field: f,
                    expected,
                    got,
                    ..
                })) if f == field && expected == d && got == d - 1
            ),
            "{field}"
        );
    }
    let mut big = p.clone();
    big.pow_blend_difficulty = vrf_order::<S>();
    assert!(matches!(
        prove_poq::<S, SC>(config, &big, &w),
        Err(PoqProveError::Statement(PoqViolation::PublicOutOfRange))
    ));
    big.pow_blend_difficulty = BigUint::from(1u8) << 300;
    assert!(matches!(
        prove_poq::<S, SC>(config, &big, &w),
        Err(PoqProveError::Statement(PoqViolation::PublicOutOfRange))
    ));
}

// ---------------------------------------------------------------------------
// Shape, degree

/// The circuit's hash calls and permutations (spec §5.2 counts): the core
/// key and its 20-level path; the aged IMT leaf and its path; the note's
/// keys, commitment and path, the aged set leaf and path; the lottery
/// ticket, the nullifier, the PoW ticket, the selection randomness and the
/// key nullifier.
fn shape<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let c = &t.circuit;
    let schedule = c.hash_schedule();
    let perms: usize = schedule.iter().map(|s| s.permutations::<S>()).sum();
    let (l, _) = limb_layout::<S::F>();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let r = S::WIDTH - d;
    let p = |n: usize| n.div_ceil(r).max(1);
    let (core, pol) = (20, 40);
    assert_eq!(schedule.len(), 11 + core + 3 * pol);
    assert_eq!(
        perms,
        p(se)
            + core
            + p(2 * d)
            + pol
            + 2 * p(se)
            + p(l + 3 * d)
            + pol
            + p(2 * d)
            + pol
            + p(2 * d + l + se)
            + p(d + se)
            + p(se + d)
            + p(se + 1 + d)
            + p(d)
    );
    assert_eq!(c.num_public(), poq_public_layout::<S>().len);
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(shape.used_hash_rows, perms * rpp);
    println!(
        "{}: calls {}, permutations {}, rows/perm {}, hash rows {}, gate rows {} (lottery {}, \
         pow {}), height {}, main {}, prep {}, periodic {}, aux (ext) {}, publics {}, witness {}, \
         degree {}",
        S::NAME,
        schedule.len(),
        perms,
        rpp,
        shape.used_hash_rows,
        shape.used_gate_rows,
        t.wires.lottery_rows.len(),
        t.wires.pow_rows.len(),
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

fn poq_degree<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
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
    for case in &v.poq {
        let (proof, kn) = prove_poq::<S, SC>(config, &case.public, &case.witness).expect("prover");
        assert_eq!(kn, case.outputs);
        verify_poq::<S, SC>(config, &case.public, &kn, &proof).expect("verifier");
        let bytes = postcard::to_allocvec(&proof).expect("serialize").len();
        println!(
            "{}: PoQ ({:?}) proof {bytes} bytes (suite configuration)",
            S::NAME,
            case.witness.role
        );
    }
}

/// N6's byte-length case for `k_part_*` (spec §2.6 N6 and O6, §2.2): a
/// 17-byte `k_part` (a zero byte appended) has exactly the public values of
/// the 16-byte one in every suite, and so has a 15-byte one (a trailing
/// zero byte removed) on Goldilocks (7-byte chunks: 3 elements each). On
/// KoalaBear (3-byte chunks) 15 bytes are 5 elements, one fewer than 16
/// bytes' 6, so that case changes the public-value length (`PublicLength`,
/// `public_values_bound`). The aliased cases cannot be rejected on public
/// values; the API type `[u8; 16]` excludes them here, and prover A's
/// transcript binding (O6: each byte input length-prefixed at its fixed
/// length) rejects a 15- or 17-byte `k_part_*`: `ZkConfig::verify` returns
/// `VerifyError::ByteInputs` before absorbing anything
/// (`tests/transcript.rs`, `n6`). The unbound non-ZK baseline
/// (`suite_config`) still has only the API type. This test pins the
/// public-value layer's aliasing.
fn k_part_byte_length_aliases<S: AirSuite>() {
    let mut k = [0u8; K_PART_BYTES];
    for (i, byte) in k.iter_mut().enumerate() {
        *byte = i as u8 + 1;
    }
    k[K_PART_BYTES - 1] = 0;
    let elems = k_part_elems::<S::F>(&k);
    assert_eq!(elems.len(), k_part_elem_count::<S::F>());
    let mut long = k.to_vec();
    long.push(0);
    assert_eq!(bytes_to_elems::<S::F>(&long), elems, "17 bytes");
    let short = bytes_to_elems::<S::F>(&k[..K_PART_BYTES - 1]);
    if S::F::ORDER_U64 > 1 << 56 {
        assert_eq!(short, elems, "15 bytes (Goldilocks)");
    } else {
        assert_eq!(short.len(), elems.len() - 1, "15 bytes (KoalaBear)");
        assert_eq!(short[..], elems[..elems.len() - 1]);
    }
}

/// `poq_witness` refuses an `index` of more than 20 bits (Q2), as another
/// shape: on KoalaBear `p + i` would reach the circuit as `i`.
fn witness_index_is_bounded<S: AirSuite>() {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let encodes = |index: u32| {
        let mut witness = v.poq[0].witness.clone();
        witness.index = index;
        std::panic::catch_unwind(AssertUnwindSafe(|| poq_witness::<S>(&witness))).is_ok()
    };
    assert!(encodes((1 << 20) - 1));
    assert!(!encodes(1 << 20));
    // KoalaBear's `p + 5`.
    assert!(!encodes(0x7F00_0001 + 5));
}

/// N6, public part: the honest proof fails `verify` with any one public
/// element changed (every position of the layout), or with a `k_part_one`
/// one element short or long; malformed inputs are an `Err` of
/// `verify_poq`.
fn public_values_bound<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.poq[1];
    let t = poq_circuit_wires::<S>();
    let publics = poq_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    let witness = poq_witness::<S>(&case.witness);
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
    let layout = poq_public_layout::<S>();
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
    for (p, kn, expected) in malformed::<S>(&case.public, &case.outputs) {
        assert_eq!(
            verify_poq::<S, SC>(config, &p, &kn, &proof),
            Err(PoqVerifyError::Malformed(expected))
        );
    }
    assert_eq!(
        verify_poq::<S, SC>(config, &case.public, &case.outputs, &proof),
        Ok(())
    );
    let mut short = publics.clone();
    short.remove(layout.k_part_one.end - 1);
    assert_eq!(
        t.circuit.verify(config, &short, &proof),
        Err(VerifyError::PublicLength {
            expected: layout.len,
            got: layout.len - 1
        })
    );
    let mut long = publics.clone();
    long.insert(layout.k_part_one.end, S::F::ZERO);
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
            fn boundaries() {
                assert_mutation::<S>("poq/boundaries");
            }

            #[test]
            fn pow_difficulty_strict() {
                assert_mutation::<S>("poq/pow_difficulty_strict");
            }

            #[test]
            fn non_canonical_slot_limbs_rejected() {
                assert_mutation::<S>("poq/non_canonical_slot_limbs_rejected");
            }

            #[test]
            fn window_slot_limbs_ranged() {
                assert_mutation::<S>("poq/window_slot_limbs_ranged");
            }

            #[test]
            fn role_flags() {
                assert_mutation::<S>("poq/role_flags");
            }

            #[test]
            fn role_flag_mix_rejected() {
                assert_mutation::<S>("poq/role_flag_mix_rejected");
            }

            #[test]
            fn public_at_vrf_order_rejected() {
                assert_mutation::<S>("poq/public_at_vrf_order_rejected");
            }

            #[test]
            fn spent_note_aliased_next_rejected() {
                assert_mutation::<S>("poq/spent_note_aliased_next_rejected");
            }

            #[test]
            fn later_index_rejected() {
                assert_mutation::<S>("poq/later_index_rejected");
            }

            #[test]
            fn pow_ticket_element_plus_p_rejected() {
                assert_mutation::<S>("poq/pow_ticket_element_plus_p_rejected");
            }

            #[test]
            fn forged_residue_rejected() {
                assert_mutation::<S>("poq/forged_residue_rejected");
            }

            #[test]
            fn leader_padding_rejected() {
                assert_mutation::<S>("poq/leader_padding_rejected");
            }

            #[test]
            fn key_nullifier_tail_lane_rejected() {
                assert_mutation::<S>("poq/key_nullifier_tail_lane_rejected");
            }

            #[test]
            fn pow_ticket_tail_lane_rejected() {
                assert_mutation::<S>("poq/pow_ticket_tail_lane_rejected");
            }

            #[test]
            fn core_root_element_rejected() {
                assert_mutation::<S>("poq/core_root_element_rejected");
            }

            #[test]
            fn aged_root_element_rejected() {
                assert_mutation::<S>("poq/aged_root_element_rejected");
            }

            #[test]
            fn malformed_public_values_rejected() {
                super::malformed_public_values_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn k_part_byte_length_aliases() {
                super::k_part_byte_length_aliases::<S>();
            }

            #[test]
            fn shape() {
                super::shape::<S>();
            }

            #[test]
            fn witness_index_is_bounded() {
                super::witness_index_is_bounded::<S>();
            }

            #[test]
            fn poq_degree() {
                super::poq_degree::<S>();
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
