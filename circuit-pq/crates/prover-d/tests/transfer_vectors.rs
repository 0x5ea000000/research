//! The committed ZKTransfer vectors (`transfer.json`, `transfer_rejected.json`,
//! `transfer_inactive.json`, as circuit-pq §9): regenerated from fixed seeds
//! byte for byte, and read back with the native, R1CS and (ignored)
//! verifier verdicts equal to the recorded ones. `PROVER_D_WRITE_VECTORS=1`
//! rewrites the files.

mod common;

use std::fs;
use std::path::PathBuf;

use common::transfer_vectors::{Case, decode, encode};
use common::vectors::WRONG_OUTPUTS;
use pq_prover_d::circuit::native::{
    TransferViolation, build_transfer, check_transfer, transfer_outputs,
};
use pq_prover_d::circuit::transfer::{scope_of, transfer_r1cs};
use rand::SeedableRng;
use rand::rngs::StdRng;

/// Honest case `i` is `build_transfer(4, 8)` of seed `SEED + i`; the rejected
/// cases derive from the one of `SEED`; the inactive ones draw from one
/// generator of `SEED`.
const SEED: u64 = 1;

const FILES: [&str; 3] = ["transfer", "transfer_rejected", "transfer_inactive"];

fn file(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors/bin-blake3")
        .join(format!("{name}.json"))
}

fn honest_case(seed: u64) -> Case {
    let (_, public, witness) = build_transfer(&mut StdRng::seed_from_u64(seed), 4, 8);
    let outputs = check_transfer(&public, &witness).expect("honest instance");
    Case {
        public,
        witness,
        outputs,
        violation: None,
    }
}

const VIOLATIONS: [TransferViolation; 5] = [
    TransferViolation::InactiveInputHasValue(3),
    TransferViolation::DuplicateNullifier(0, 1),
    TransferViolation::InputNotInTree(2),
    TransferViolation::InactiveOutputHasValue(7),
    TransferViolation::Unbalanced,
];

/// circuit-pq's `transfer_rejected`, then three wrong claimed outputs.
fn rejected_cases() -> Vec<Case> {
    use TransferViolation::*;
    let honest = honest_case(SEED);
    let mut cases: Vec<Case> = VIOLATIONS
        .iter()
        .map(|&v| {
            let (mut p, mut w) = (honest.public.clone(), honest.witness.clone());
            match v {
                InactiveInputHasValue(i) => p.inputs_active[i] = false,
                DuplicateNullifier(i, j) => w.inputs[j] = w.inputs[i].clone(),
                InputNotInTree(i) => w.inputs[i].path.nodes[0][31] ^= 1,
                InactiveOutputHasValue(j) => {
                    p.outputs_active[j] = false;
                    w.outputs[j].value = 1;
                }
                // More than 4 values of 64 bits hold.
                Unbalanced => w.outputs.iter_mut().for_each(|o| o.value = u64::MAX),
            }
            assert_eq!(check_transfer(&p, &w).err(), Some(v));
            let outputs = transfer_outputs(&p, &w).0;
            Case {
                public: p,
                witness: w,
                outputs,
                violation: Some(format!("{v:?}")),
            }
        })
        .collect();
    let wrong = |edit: &dyn Fn(&mut Case)| {
        let mut c = Case {
            violation: Some(WRONG_OUTPUTS.to_owned()),
            ..honest.clone()
        };
        edit(&mut c);
        c
    };
    cases.push(wrong(&|c| c.outputs.nullifiers[0][31] ^= 0x80));
    cases.push(wrong(&|c| c.outputs.commitments[7][0] ^= 1));
    cases.push(wrong(&|c| c.outputs.excess_value += 1));
    cases
}

/// circuit-pq's `transfer_inactive`: 2 inputs and 3 outputs active, first
/// as a prefix, then scattered (`a = 0101`, `b = 01001010`).
fn inactive_cases() -> Vec<Case> {
    let mut rng = StdRng::seed_from_u64(SEED);
    [false, true]
        .map(|scattered| {
            let (_, mut public, mut witness) = build_transfer(&mut rng, 2, 3);
            if scattered {
                public.inputs_active.swap(0, 3);
                witness.inputs.swap(0, 3);
                for (from, to) in [(0, 6), (2, 4)] {
                    public.outputs_active.swap(from, to);
                    witness.outputs.swap(from, to);
                }
            }
            let outputs = check_transfer(&public, &witness).expect("honest ZKTransfer");
            Case {
                public,
                witness,
                outputs,
                violation: None,
            }
        })
        .to_vec()
}

#[test]
fn vectors_match_the_committed_files() {
    let honest: Vec<Case> = (SEED..SEED + 3).map(honest_case).collect();
    for (name, cases) in FILES
        .into_iter()
        .zip([honest, rejected_cases(), inactive_cases()])
    {
        let text = encode(name, SEED, &cases);
        if std::env::var("PROVER_D_WRITE_VECTORS").is_ok_and(|v| v == "1") {
            fs::create_dir_all(file("").parent().unwrap()).unwrap();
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
    let inactive = &decode(
        "transfer_inactive",
        &fs::read_to_string(file("transfer_inactive")).unwrap(),
    );
    assert_eq!(
        inactive.iter().map(inactive_flags).collect::<Vec<_>>(),
        [
            ("1100".into(), "11100000".into()),
            ("0101".into(), "01001010".into())
        ]
    );
}

fn inactive_flags(c: &Case) -> (String, String) {
    let s = |f: &[bool]| f.iter().map(|&b| if b { '1' } else { '0' }).collect();
    (s(&c.public.inputs_active), s(&c.public.outputs_active))
}

fn read(name: &str) -> Vec<Case> {
    decode(name, &fs::read_to_string(file(name)).unwrap())
}

/// Native and R1CS: an honest case checks with its outputs and satisfies;
/// a rejected one fails natively with its violation (or, for wrong outputs,
/// holds with other outputs) and the R1CS's first violated row is in the
/// named constraint's scope.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: builds a circuit per case")]
fn committed_vectors_get_the_recorded_verdicts() {
    let mut zeros = 0;
    for name in ["transfer", "transfer_inactive"] {
        let cases = read(name);
        assert_eq!(cases.len(), if name == "transfer" { 3 } else { 2 });
        for c in &cases {
            assert_eq!(c.violation, None);
            assert_eq!(
                check_transfer(&c.public, &c.witness).as_ref(),
                Ok(&c.outputs)
            );
            let cs = transfer_r1cs(&c.public, &c.outputs, &c.witness);
            assert!(
                cs.is_satisfied(),
                "{name}: violated {:?}",
                cs.first_violation()
            );
            zeros += c
                .outputs
                .nullifiers
                .iter()
                .chain(&c.outputs.commitments)
                .filter(|d| **d == [0; 32])
                .count();
        }
    }
    // The inactive slots' outputs are zero: 2 + 5 per inactive case.
    assert_eq!(zeros, 2 * (2 + 5));

    let rejected = read("transfer_rejected");
    for c in &rejected {
        let name = c
            .violation
            .as_deref()
            .expect("a rejected case names its violation");
        let native = check_transfer(&c.public, &c.witness);
        let scope = if name == WRONG_OUTPUTS {
            assert!(native.is_ok_and(|out| out != c.outputs));
            "eq-outputs"
        } else {
            let v = *VIOLATIONS
                .iter()
                .find(|v| format!("{v:?}") == name)
                .expect("known violation");
            assert_eq!(native.err(), Some(v));
            scope_of(v)
        };
        let cs = transfer_r1cs(&c.public, &c.outputs, &c.witness);
        assert_eq!(cs.first_violation(), Some(scope), "{name}");
    }
    assert_eq!(rejected.len(), VIOLATIONS.len() + 3);
}

/// The verifier's verdict on every committed vector equals the recorded one:
/// each case proved at `transfer/conjectured` (rejected ones by the cheating
/// prover, which proves whatever the witness computes) and verified.
#[test]
#[ignore = "release, run on demand: one ZKTransfer proof per vector (about 30 s on 4 threads)"]
fn committed_vectors_get_the_recorded_verdicts_from_the_verifier() {
    use pq_prover_d::circuit::transfer::Transfer;
    use pq_prover_d::config::named;
    let tr = Transfer::new(named("transfer/conjectured").unwrap().params).unwrap();
    for name in FILES {
        for c in read(name) {
            let proof = tr
                .prove_unchecked(&c.public, &c.outputs, &c.witness, || Ok([3; 32]))
                .unwrap()
                .bytes;
            let accepted = tr.verify(&c.public, &c.outputs, &proof).is_ok();
            assert_eq!(accepted, c.violation.is_none(), "{name}: {:?}", c.violation);
            if accepted {
                assert_eq!(
                    tr.prove_with_entropy(&c.public, &c.outputs, &c.witness, || Ok([3; 32]))
                        .unwrap()
                        .bytes,
                    proof
                );
            }
        }
    }
}
