//! A proof at one named set given to the verifier of another named set of the
//! same statement (tracer, PoL), or to the other statement's verifier, is
//! rejected, never with a panic.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::OnceLock;

use pq_prover_d::VerifyError;
use pq_prover_d::circuit::native::{PolOutputs, PolPublic, PolWitness, build_pol, check_pol};
use pq_prover_d::circuit::pol::Pol;
use pq_prover_d::circuit::tracer::Tracer;
use pq_prover_d::config::named;
use rand::SeedableRng;
use rand::rngs::StdRng;

const POL_SETS: [&str; 3] = ["pol/proven-udr", "pol/proven-jb", "pol/conjectured"];
const TRACER_SETS: [&str; 3] = [
    "tracer/proven-udr",
    "tracer/proven-jb",
    "tracer/conjectured",
];
const MSG: [u8; 32] = [8; 32];

fn statement() -> &'static (PolPublic, PolOutputs, PolWitness) {
    static S: OnceLock<(PolPublic, PolOutputs, PolWitness)> = OnceLock::new();
    S.get_or_init(|| {
        let (_, _, p, w) = build_pol(&mut StdRng::seed_from_u64(0));
        let out = check_pol(&p, &w).expect("honest instance");
        (p, out, w)
    })
}

/// PoL at its three named sets, built once.
fn pols() -> &'static Vec<Pol> {
    static P: OnceLock<Vec<Pol>> = OnceLock::new();
    P.get_or_init(|| {
        let blocked = Pol::blocked();
        POL_SETS
            .iter()
            .map(|s| Pol::from_blocked(blocked.clone(), named(s).unwrap().params).unwrap())
            .collect()
    })
}

/// The verdict, which must be an error and not a panic.
fn refused(what: &str, verify: impl FnOnce() -> Result<(), VerifyError>) -> VerifyError {
    match catch_unwind(AssertUnwindSafe(verify)) {
        Ok(Err(e)) => e,
        Ok(Ok(())) => panic!("{what}: accepted"),
        Err(_) => panic!("{what}: the verifier panicked"),
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves at a named set")]
fn named_sets_do_not_cross() {
    let (p, out, w) = statement();
    let pol_proofs: Vec<Vec<u8>> = pols()
        .iter()
        .map(|pol| {
            pol.prove_with_entropy(p, out, w, || Ok([7; 32]))
                .unwrap()
                .bytes
        })
        .collect();
    let block = [0x42u8; 64];
    let hash = *blake3::hash(&block).as_bytes();
    let tracers: Vec<Tracer> = TRACER_SETS
        .iter()
        .map(|s| Tracer::new(named(s).unwrap().params).unwrap())
        .collect();
    let tracer_proofs: Vec<Vec<u8>> = tracers
        .iter()
        .map(|t| t.prove(&hash, &block, &MSG).unwrap())
        .collect();

    for (i, from) in POL_SETS.iter().enumerate() {
        assert_eq!(pols()[i].verify(p, out, &pol_proofs[i]), Ok(()), "{from}");
        for (j, to) in POL_SETS.iter().enumerate().filter(|&(j, _)| j != i) {
            let e = refused(&format!("{from} to {to}"), || {
                pols()[j].verify(p, out, &pol_proofs[i])
            });
            println!("{from} proof to {to}: {e:?}");
        }
        for (t, to) in tracers.iter().zip(TRACER_SETS) {
            let e = refused(&format!("{from} to {to}"), || {
                t.verify(&hash, &MSG, &pol_proofs[i])
            });
            println!("{from} proof to {to}: {e:?}");
        }
    }
    for (i, from) in TRACER_SETS.iter().enumerate() {
        assert_eq!(
            tracers[i].verify(&hash, &MSG, &tracer_proofs[i]),
            Ok(()),
            "{from}"
        );
        for (j, to) in TRACER_SETS.iter().enumerate().filter(|&(j, _)| j != i) {
            let e = refused(&format!("{from} to {to}"), || {
                tracers[j].verify(&hash, &MSG, &tracer_proofs[i])
            });
            println!("{from} proof to {to}: {e:?}");
        }
        for (pol, to) in pols().iter().zip(POL_SETS) {
            let e = refused(&format!("{from} to {to}"), || {
                pol.verify(p, out, &tracer_proofs[i])
            });
            println!("{from} proof to {to}: {e:?}");
        }
    }
}
