//! The committed PoQ vectors (`poq.json`, `poq_rejected.json`, as
//! circuit-pq §9): regenerated from a fixed seed byte for byte, and read back
//! with the native, R1CS and (ignored) verifier verdicts equal to the
//! recorded ones. `PROVER_D_WRITE_VECTORS=1` rewrites the files.

mod common;

use std::fs;
use std::path::PathBuf;

use common::poq_vectors::{Case, decode, encode};
use common::vectors::WRONG_OUTPUTS;
use pq_prover_d::circuit::native::{PoqViolation, QuotaRole, build_poq, check_poq, key_nullifier};
use pq_prover_d::circuit::poq::{poq_r1cs, scope_of};
use rand::SeedableRng;
use rand::rngs::StdRng;

/// The honest cases are `build_poq` of `Core`, `Leader`, `Pow` in turn from
/// one generator of `SEED`; the rejected ones change them.
const SEED: u64 = 1;

const FILES: [&str; 2] = ["poq", "poq_rejected"];

fn file(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors/bin-blake3")
        .join(format!("{name}.json"))
}

fn honest_cases() -> Vec<Case> {
    let mut rng = StdRng::seed_from_u64(SEED);
    QuotaRole::ALL
        .map(|role| {
            let (public, witness) = build_poq(&mut rng, role);
            let outputs = check_poq(&public, &witness).expect("honest instance");
            Case {
                public,
                witness,
                outputs,
                violation: None,
            }
        })
        .to_vec()
}

/// Each violation with the role whose honest case it changes (circuit-pq's
/// `poq_rejected`, without `PublicOutOfRange`, which has no encoding here).
const VIOLATIONS: [(PoqViolation, QuotaRole); 5] = [
    (PoqViolation::SlotOutOfWindow, QuotaRole::Leader),
    (PoqViolation::IndexOverQuota, QuotaRole::Core),
    (PoqViolation::NotRegistered, QuotaRole::Core),
    (PoqViolation::NotLeader, QuotaRole::Leader),
    (PoqViolation::PowNotWinning, QuotaRole::Pow),
];

/// circuit-pq's `poq_rejected`, then a wrong key nullifier for each role.
fn rejected_cases() -> Vec<Case> {
    use PoqViolation::*;
    let honest = honest_cases();
    let of = |r: QuotaRole| honest.iter().find(|c| c.witness.role == r).unwrap().clone();
    let mut cases: Vec<Case> = VIOLATIONS
        .iter()
        .map(|&(v, role)| {
            let Case {
                public: mut p,
                witness: mut w,
                ..
            } = of(role);
            match v {
                SlotOutOfWindow => {
                    p.pol_window_first_slot = w.pol.pol_sl.wrapping_add(1);
                    p.pol_window_last_slot = u64::MAX;
                }
                IndexOverQuota => w.index = p.core_quota,
                NotRegistered => p.core_root[31] ^= 1,
                NotLeader => p.pol_eligible_aged[31] ^= 1,
                PowNotWinning => p.pow_blend_difficulty = [0; 32],
            }
            assert_eq!(check_poq(&p, &w).err(), Some(v));
            let outputs = key_nullifier(&p, &w);
            Case {
                public: p,
                witness: w,
                outputs,
                violation: Some(format!("{v:?}")),
            }
        })
        .collect();
    for role in QuotaRole::ALL {
        let mut c = Case {
            violation: Some(WRONG_OUTPUTS.to_owned()),
            ..of(role)
        };
        c.outputs[0] ^= 1;
        cases.push(c);
    }
    cases
}

#[test]
fn vectors_match_the_committed_files() {
    for (name, cases) in FILES.into_iter().zip([honest_cases(), rejected_cases()]) {
        let text = encode(name, SEED, &cases);
        if std::env::var("PROVER_D_WRITE_VECTORS").is_ok_and(|v| v == "1") {
            fs::write(file(name), &text).unwrap();
        } else {
            let committed = fs::read_to_string(file(name)).expect("committed vectors");
            assert!(
                committed == text,
                "{name}.json differs from the generated vectors"
            );
        }
        assert_eq!(
            decode(name, &text),
            cases,
            "{name}.json does not round-trip"
        );
    }
}

fn read(name: &str) -> Vec<Case> {
    decode(name, &fs::read_to_string(file(name)).unwrap())
}

/// Native and R1CS: an honest case checks with its key nullifier and
/// satisfies; a rejected one fails natively with its violation (or, for a
/// wrong key nullifier, holds with another) and the R1CS's first violated
/// row is in the named constraint's scope.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: builds a circuit per case")]
fn committed_vectors_get_the_recorded_verdicts() {
    let honest = read("poq");
    assert_eq!(
        honest.iter().map(|c| c.witness.role).collect::<Vec<_>>(),
        QuotaRole::ALL
    );
    for c in &honest {
        assert_eq!(c.violation, None);
        assert_eq!(check_poq(&c.public, &c.witness), Ok(c.outputs));
        let cs = poq_r1cs(&c.public, &c.outputs, &c.witness);
        assert!(
            cs.is_satisfied(),
            "{:?}: violated {:?}",
            c.witness.role,
            cs.first_violation()
        );
    }
    let rejected = read("poq_rejected");
    for c in &rejected {
        let name = c
            .violation
            .as_deref()
            .expect("a rejected case names its violation");
        let native = check_poq(&c.public, &c.witness);
        let scope = if name == WRONG_OUTPUTS {
            assert!(native.is_ok_and(|out| out != c.outputs));
            "eq-outputs"
        } else {
            let (v, _) = *VIOLATIONS
                .iter()
                .find(|(v, _)| format!("{v:?}") == name)
                .expect("known violation");
            assert_eq!(native.err(), Some(v));
            scope_of(v)
        };
        let cs = poq_r1cs(&c.public, &c.outputs, &c.witness);
        assert_eq!(
            cs.first_violation(),
            Some(scope),
            "{name} ({:?})",
            c.witness.role
        );
    }
    assert_eq!(rejected.len(), VIOLATIONS.len() + 3);
}

/// The verifier's verdict on every committed vector equals the recorded one:
/// each case proved at `poq/conjectured` (rejected ones by the cheating
/// prover) and verified.
#[test]
#[ignore = "release, run on demand: one PoQ proof per vector"]
fn committed_vectors_get_the_recorded_verdicts_from_the_verifier() {
    use pq_prover_d::circuit::poq::Poq;
    use pq_prover_d::config::named;
    let poq = Poq::new(named("poq/conjectured").unwrap().params).unwrap();
    for name in FILES {
        for c in read(name) {
            let flags = c.witness.role.flags();
            let proof = poq
                .prove_unchecked(&c.public, &c.outputs, &c.witness, flags, || Ok([3; 32]))
                .unwrap()
                .bytes;
            let accepted = poq.verify(&c.public, &c.outputs, &proof).is_ok();
            assert_eq!(accepted, c.violation.is_none(), "{name}: {:?}", c.violation);
            if accepted {
                assert_eq!(
                    poq.prove_with_entropy(&c.public, &c.outputs, &c.witness, || Ok([3; 32]))
                        .unwrap()
                        .bytes,
                    proof
                );
            }
        }
    }
}
