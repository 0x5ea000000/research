//! The committed PoL vectors: regenerated from fixed seeds byte for byte, and
//! read back with the native and R1CS verdicts matching the recorded ones.
//! `PROVER_D_WRITE_VECTORS=1` rewrites the files.

mod common;

use std::fs;
use std::path::PathBuf;

use common::vectors::{Case, VIOLATIONS, WRONG_OUTPUTS, decode, encode};
use pq_prover_d::circuit::native::{
    Digest, LowLeaf, NoteSet, PolViolation, build_pol, check_pol, note_commitment, note_nullifier,
    public_key,
};
use pq_prover_d::circuit::pol::{pol_r1cs, scope_of};
use rand::SeedableRng;
use rand::rngs::StdRng;

/// Honest case `i` is `build_pol` of seed `SEED + i`; every rejected case
/// derives from the instance of `SEED`.
const SEED: u64 = 1;

fn file(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors/bin-blake3")
        .join(name)
}

fn honest_case(seed: u64) -> Case {
    let (_, _, public, witness) = build_pol(&mut StdRng::seed_from_u64(seed));
    let outputs = check_pol(&public, &witness).expect("honest instance");
    Case {
        public,
        witness,
        outputs,
        violation: None,
    }
}

fn rejected_cases() -> Vec<Case> {
    let honest = honest_case(SEED);
    let case = |v: &str, edit: &dyn Fn(&mut Case)| {
        let mut c = Case {
            violation: Some(v.to_owned()),
            ..honest.clone()
        };
        edit(&mut c);
        c
    };

    // Spending the note puts its nullifier in the latest IMT.
    let (mut ledger, set, p, w) = build_pol(&mut StdRng::seed_from_u64(SEED));
    let cm = note_commitment(
        w.value,
        &w.nonce,
        &public_key(&w.nf_key),
        &public_key(&w.staking_sk),
    );
    let nf = note_nullifier(&cm, &w.nf_key);
    assert_eq!(p, honest.public);
    ledger.sets[set].spend(nf).unwrap();
    let eligible_latest = ledger.eligible_root();
    let set_latest_path = ledger.set_path(set).nodes;
    let spent = |c: &mut Case, l: LowLeaf| {
        c.public.eligible_latest = eligible_latest;
        c.witness.set_latest_path = set_latest_path.clone();
        c.witness.low_leaf_nf = l.low_nf;
        c.witness.low_leaf_next_nf = l.next_nf;
        c.witness.low_leaf_path = l.path;
    };
    let notes = &ledger.sets[set];

    vec![
        case("NotAged", &|c| c.witness.cm_aged_path.nodes[17][0] ^= 1),
        case("LosesLottery", &|c| {
            (c.public.t0, c.public.t1) = ([0; 32], [0; 32])
        }),
        // The witness from before the spend is stale.
        case("NotLatest", &|c| c.public.eligible_latest = eligible_latest),
        // The leaf (nf, next): low_nf = nf.
        case("LowLeafNotBelow", &|c| {
            spent(c, notes.own_leaf(&nf).unwrap())
        }),
        // The leaf (low, nf): next = nf.
        case("NextLeafNotAbove", &|c| spent(c, predecessor(notes, &nf))),
        case(WRONG_OUTPUTS, &|c| {
            c.outputs.entropy_contribution[31] ^= 0x80
        }),
        case(WRONG_OUTPUTS, &|c| c.outputs.reward_commitment[0] ^= 1),
    ]
}

/// The leaf pointing to `nf`: the low leaf of `nf − 1`.
fn predecessor(s: &NoteSet, nf: &Digest) -> LowLeaf {
    let mut x = *nf;
    for b in x.iter_mut().rev() {
        let (v, borrow) = b.overflowing_sub(1);
        *b = v;
        if !borrow {
            break;
        }
    }
    let low = s.low_leaf(&x).expect("nf − 1 is not a nullifier").low_nf;
    s.own_leaf(&low).unwrap()
}

#[test]
fn vectors_match_the_committed_files() {
    let honest: Vec<Case> = (SEED..SEED + 3).map(honest_case).collect();
    for (name, cases) in [
        ("pol.json", honest),
        ("pol_rejected.json", rejected_cases()),
    ] {
        let text = encode(SEED, &cases);
        if std::env::var("PROVER_D_WRITE_VECTORS").is_ok_and(|v| v == "1") {
            fs::create_dir_all(file("")).unwrap();
            fs::write(file(name), &text).unwrap();
        } else {
            // Not `assert_eq!`: a mismatch would print both files.
            let committed = fs::read_to_string(file(name)).expect("committed vectors");
            assert!(
                committed == text,
                "{name} differs from the generated vectors"
            );
        }
        assert_eq!(decode(&text), cases, "{name} does not round-trip");
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: builds a circuit per case")]
fn committed_vectors_get_the_recorded_verdicts() {
    let read = |name| decode(&fs::read_to_string(file(name)).unwrap());
    let honest = read("pol.json");
    assert_eq!(honest.len(), 3);
    for c in &honest {
        assert_eq!(c.violation, None);
        assert_eq!(check_pol(&c.public, &c.witness).as_ref(), Ok(&c.outputs));
        let cs = pol_r1cs(&c.public, &c.outputs, &c.witness);
        assert!(cs.is_satisfied(), "violated: {:?}", cs.first_violation());
    }

    let rejected = read("pol_rejected.json");
    for c in &rejected {
        let name = c
            .violation
            .as_deref()
            .expect("a rejected case names its violation");
        let native = check_pol(&c.public, &c.witness);
        let scope = if name == WRONG_OUTPUTS {
            assert!(native.is_ok_and(|out| out != c.outputs));
            "eq-outputs"
        } else {
            let v: PolViolation = *VIOLATIONS
                .iter()
                .find(|v| format!("{v:?}") == name)
                .expect("known violation");
            assert_eq!(native.err(), Some(v));
            scope_of(v)
        };
        let cs = pol_r1cs(&c.public, &c.outputs, &c.witness);
        assert_eq!(cs.first_violation(), Some(scope), "{name}");
    }
    let names = VIOLATIONS.map(|v| format!("{v:?}"));
    for name in names.iter().map(String::as_str).chain([WRONG_OUTPUTS]) {
        assert!(
            rejected
                .iter()
                .any(|c| c.violation.as_deref() == Some(name)),
            "no case for {name}"
        );
    }
}

/// The verifier's verdict on every committed vector equals the recorded one:
/// each case proved (by the cheating prover for rejected ones, which proves
/// whatever the witness computes) at `pol/conjectured` and verified.
#[test]
#[ignore = "release, run on demand: one PoL proof per vector (about 20 s on 4 threads)"]
fn committed_vectors_get_the_recorded_verdicts_from_the_verifier() {
    use pq_prover_d::circuit::pol::Pol;
    use pq_prover_d::config::named;
    let pol = Pol::new(named("pol/conjectured").unwrap().params).unwrap();
    for name in ["pol.json", "pol_rejected.json"] {
        for c in decode(&fs::read_to_string(file(name)).unwrap()) {
            let proof = pol
                .prove_unchecked(&c.public, &c.outputs, &c.witness, || Ok([3; 32]))
                .unwrap()
                .bytes;
            let accepted = pol.verify(&c.public, &c.outputs, &proof).is_ok();
            assert_eq!(accepted, c.violation.is_none(), "{name}: {:?}", c.violation);
            if accepted {
                assert_eq!(
                    pol.prove_with_entropy(&c.public, &c.outputs, &c.witness, || Ok([3; 32]))
                        .unwrap()
                        .bytes,
                    proof
                );
            }
        }
    }
}
