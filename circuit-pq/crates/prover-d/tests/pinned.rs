//! Proofs of the committed vectors at every named set, with fixed entropy: each
//! verifies, its bytes are pinned (length and BLAKE3), and a flipped byte
//! fails. The prover's parallel sums are XORs, so the bytes do not depend on
//! the thread count. A pin changes with anything that enters a proof: the
//! circuits, the layout, the parameters, the randomness, the transcript or the
//! encoding.

mod common;

use std::path::PathBuf;

use common::{poq_vectors, transfer_vectors, vectors};
use pq_prover_d::VerifyError;
use pq_prover_d::circuit::pol::Pol;
use pq_prover_d::circuit::poq::Poq;
use pq_prover_d::circuit::tracer::Tracer;
use pq_prover_d::circuit::transfer::Transfer;
use pq_prover_d::config::{NamedSet, named_sets};

const ENTROPY: [u8; 32] = [7; 32];

fn read(name: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../vectors/bin-blake3");
    std::fs::read_to_string(dir.join(name)).expect("committed vectors")
}

/// The three named sets of `statement`.
fn sets(statement: &str) -> Vec<NamedSet> {
    let prefix = format!("{statement}/");
    let sets: Vec<_> = named_sets()
        .into_iter()
        .filter(|s| s.name.starts_with(&prefix))
        .collect();
    assert_eq!(sets.len(), 3);
    sets
}

fn check(
    name: &str,
    proof: &[u8],
    pinned: (usize, &str),
    verify: impl Fn(&[u8]) -> Result<(), VerifyError>,
) {
    let hash = blake3::hash(proof).to_hex();
    assert_eq!((proof.len(), hash.as_str()), pinned, "{name}");
    assert_eq!(verify(proof), Ok(()), "{name}");
    let mut bad = proof.to_vec();
    bad[proof.len() / 2] ^= 1;
    assert!(verify(&bad).is_err(), "{name}: a flipped byte");
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves at the named sets")]
fn tracer() {
    let block = [0x42; 64];
    let hash = *blake3::hash(&block).as_bytes();
    let (publics, witness) = Tracer::assignment(&hash, &block);
    let msg = [6; 32];
    let pinned = [
        (
            34472,
            "6b882daba231a681c6b962f644f632f36da60d1e30ff554a95dc2a1d230cc73e",
        ),
        (
            19520,
            "fd90e2b9357ddccad9a608264afcbcf82a2c1399eb62ff694b8621941c587ca5",
        ),
        (
            12648,
            "92a4f7cdd2e626a8cbbe60f9cd8f87452a5db6909b1c33401eda0491dc26578c",
        ),
    ];
    for (set, pin) in sets("tracer").into_iter().zip(pinned) {
        let tracer = Tracer::new(set.params).unwrap();
        let proven = tracer
            .config
            .prove_with_entropy(&publics, &witness, &msg, || Ok(ENTROPY));
        check(set.name, &proven.unwrap().bytes, pin, |proof| {
            tracer.verify(&hash, &msg, proof)
        });
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves at the named sets")]
fn pol() {
    let case = &vectors::decode(&read("pol.json"))[0];
    let (p, out, w) = (&case.public, &case.outputs, &case.witness);
    let blocked = Pol::blocked();
    let pinned = [
        (
            94048,
            "2c8e1e541afc765ebd65ce9c441695148c67478fb35a4ef58379673d5e3243c3",
        ),
        (
            46256,
            "d43021f75ff872c12f94dfc85bf94b10dea0f4d436d9853bedfb261ded985f80",
        ),
        (
            28264,
            "9a81130e593cd0c336bfe546469d48cf4348dccb498bd12db55e01ba1db7f10d",
        ),
    ];
    for (set, pin) in sets("pol").into_iter().zip(pinned) {
        let pol = Pol::from_blocked(blocked.clone(), set.params).unwrap();
        let proven = pol.prove_with_entropy(p, out, w, || Ok(ENTROPY)).unwrap();
        check(set.name, &proven.bytes, pin, |proof| {
            pol.verify(p, out, proof)
        });
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves at the named sets")]
fn transfer() {
    let case = &transfer_vectors::decode("transfer", &read("transfer.json"))[0];
    let (p, out, w) = (&case.public, &case.outputs, &case.witness);
    let blocked = Transfer::blocked();
    let pinned = [
        (
            97120,
            "1b2def53495fdf39e2d91411a6e0688dff2ee4e67a96547758a385bfe6c435a0",
        ),
        (
            47976,
            "80323376170b10f3b4f1ca343f659bb3d9df2ea19c4c6239c7a3664242bb108e",
        ),
        (
            28696,
            "3e55a2990679c33aeb4acb5e457d36427931e5c204489a368c0236946b8dab2a",
        ),
    ];
    for (set, pin) in sets("transfer").into_iter().zip(pinned) {
        let transfer = Transfer::from_blocked(blocked.clone(), set.params).unwrap();
        let proven = transfer
            .prove_with_entropy(p, out, w, || Ok(ENTROPY))
            .unwrap();
        check(set.name, &proven.bytes, pin, |proof| {
            transfer.verify(p, out, proof)
        });
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves at the named sets")]
fn poq() {
    // One case per role: Core, Leader, Pow.
    let cases = poq_vectors::decode("poq", &read("poq.json"));
    let blocked = Poq::blocked();
    let pinned = [
        (
            89512,
            "df0e0289e1475d6403bccf5b463450f053730c3df17cdfb076c41aee009e2768",
        ),
        (
            89296,
            "5a65a049ed64646074e6c5ec8cc2a0c91965ad74e95813d2bd100f3539d82d9e",
        ),
        (
            89520,
            "4ec95d48fedd94bf785b167e02ab1b041301a8773276ecbf88d323cae8122f2b",
        ),
        (
            46952,
            "e4eb0f7edd6e0628245580f17833a425067570ee45542cc27e6f3fc0630b665f",
        ),
        (
            46856,
            "9f20adfe515a027f1e92de94d3f716eb725b2adc8f379c9a06ea5590a5176acb",
        ),
        (
            46632,
            "3361c77c452bedd6a8a08ebcb01c115dcbe44eb0d9348089cb2931659aa7d61d",
        ),
        (
            28208,
            "7dbebb07e24cd2b79de8ba1188a2f24ee1ce4232cab50f15f0dca48f7532683e",
        ),
        (
            28016,
            "3656c61053505d77d43783a678d66499783614ae5ad71ac096ac5a9a244711e5",
        ),
        (
            28304,
            "4e91e114df713bc1e05e5af6702e6d3eb2b4e2d983df214ae27d361f1e39f9d7",
        ),
    ];
    for (set, pins) in sets("poq").into_iter().zip(pinned.chunks(3)) {
        let poq = Poq::from_blocked(blocked.clone(), set.params).unwrap();
        for (case, &pin) in cases.iter().zip(pins) {
            let (p, out, w) = (&case.public, &case.outputs, &case.witness);
            let proven = poq.prove_with_entropy(p, out, w, || Ok(ENTROPY)).unwrap();
            let name = format!("{} {:?}", set.name, w.role);
            check(&name, &proven.bytes, pin, |proof| poq.verify(p, out, proof));
        }
    }
}
