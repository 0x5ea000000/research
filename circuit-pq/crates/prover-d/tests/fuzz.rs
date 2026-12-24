//! Field-by-field fuzzing of prover D's proof encoding. The
//! fields are those of the independent decoder (`common/independent.rs`),
//! which must cover every byte. For every field, two single-bit flips (its
//! first bit and a random one); for every field kind, at its first and last
//! occurrence, structural changes: deleted, duplicated, zeroed, set to all
//! ones, the proof truncated at its start and in its middle, exchanged with
//! the next field of its kind, and for the counts the values 0, 1, ±1,
//! 2^31 and 2^32 − 1; and a byte or an element appended. Every mutant must
//! be refused by the verifier, never with a panic.

mod common;

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use common::independent::{Field, Verifier};
use pq_prover_d::DConfig;
use pq_prover_d::circuit::native::{build_pol, check_pol};
use pq_prover_d::circuit::pol::{self, Pol};
use pq_prover_d::circuit::tracer::{self, Tracer};
use pq_prover_d::config::{DParams, named};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};
use rayon::prelude::*;

/// Every mutant of `proof`, named.
fn mutants(proof: &[u8], fields: &[Field], seed: u64) -> Vec<(String, Vec<u8>)> {
    let mut r = StdRng::seed_from_u64(seed);
    let mut out = Vec::new();
    let mut push = |what: String, bytes: Vec<u8>| out.push((what, bytes));
    for f in fields {
        for bit in [0, r.random_range(0..8 * f.range.len())] {
            let mut b = proof.to_vec();
            b[f.range.start + bit / 8] ^= 1 << (bit % 8);
            push(format!("{} bit {bit}", f.name), b);
        }
    }
    let mut kinds: BTreeMap<&str, Vec<&Field>> = BTreeMap::new();
    fields
        .iter()
        .for_each(|f| kinds.entry(&f.kind).or_default().push(f));
    for same in kinds.values() {
        let picks = if same.len() > 1 {
            vec![0, same.len() - 1]
        } else {
            vec![0]
        };
        for i in picks {
            let f = same[i];
            let (s, e) = (f.range.start, f.range.end);
            let splice = |mid: &[u8]| [&proof[..s], mid, &proof[e..]].concat();
            push(format!("{} deleted", f.name), splice(&[]));
            push(
                format!("{} duplicated", f.name),
                splice(&[&proof[s..e], &proof[s..e]].concat()),
            );
            push(format!("{} zeroed", f.name), splice(&vec![0; e - s]));
            push(format!("{} all ones", f.name), splice(&vec![0xff; e - s]));
            push(format!("cut at {}", f.name), proof[..s].to_vec());
            push(
                format!("cut inside {}", f.name),
                proof[..s + (e - s) / 2].to_vec(),
            );
            if let Some(g) = same
                .get(i + 1)
                .or(i.checked_sub(1).and_then(|j| same.get(j)))
                && g.range.len() == f.range.len()
            {
                let mut b = proof.to_vec();
                b[s..e].copy_from_slice(&proof[g.range.clone()]);
                b[g.range.clone()].copy_from_slice(&proof[s..e]);
                push(format!("{} exchanged with {}", f.name, g.name), b);
            }
            if f.kind.ends_with("count") {
                let cur = u32::from_le_bytes(proof[s..e].try_into().unwrap());
                for v in [0, 1, cur.wrapping_sub(1), cur + 1, 1 << 31, u32::MAX] {
                    push(format!("{} = {v}", f.name), splice(&v.to_le_bytes()));
                }
            }
        }
    }
    push("a byte appended".into(), [proof, &[0]].concat());
    push("an element appended".into(), [proof, &[0; 24]].concat());
    out.retain(|(_, b)| b != proof);
    out
}

/// Every mutant refused without a panic; returns the mutant count and the
/// reasons.
fn fuzz(
    config: &DConfig,
    ind: &Verifier,
    publics: &[bool],
    msg: &[u8],
    proof: &[u8],
    seed: u64,
) -> (usize, BTreeMap<String, usize>) {
    assert_eq!(config.verify(publics, msg, proof), Ok(()));
    let fields = ind.layout(proof).expect("decodes");
    assert!(
        fields
            .windows(2)
            .all(|w| w[0].range.end == w[1].range.start)
            && fields.last().unwrap().range.end == proof.len()
    );
    let all = mutants(proof, &fields, seed);
    let reasons: Vec<String> = all
        .par_iter()
        .map(|(what, bytes)| {
            match catch_unwind(AssertUnwindSafe(|| config.verify(publics, msg, bytes))) {
                Ok(Err(e)) => format!("{e:?}"),
                Ok(Ok(())) => panic!("{what}: accepted"),
                Err(_) => panic!("{what}: the verifier panicked"),
            }
        })
        .collect();
    let mut out = BTreeMap::new();
    reasons
        .into_iter()
        .for_each(|r| *out.entry(r).or_default() += 1);
    (all.len(), out)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: proves and verifies every mutant"
)]
fn tracer_mutants_are_refused() {
    let block = [0x17u8; 64];
    let hash = *blake3::hash(&block).as_bytes();
    let (publics, witness) = Tracer::assignment(&hash, &block);
    let msg = [9u8; 32];
    for (name, t) in [
        ("test", Tracer::new_unchecked(DParams::test()).unwrap()),
        (
            "tracer/conjectured",
            Tracer::new(named("tracer/conjectured").unwrap().params).unwrap(),
        ),
    ] {
        let config = &t.config;
        let instance = config.instance();
        let ind = Verifier::new(
            tracer::STATEMENT,
            &instance,
            config.params(),
            config.byte_len(),
        );
        let proof = config
            .prove_with_entropy(&publics, &witness, &msg, || Ok([1; 32]))
            .unwrap()
            .bytes;
        let (n, reasons) = fuzz(config, &ind, &publics, &msg, &proof, 1);
        println!(
            "tracer {name}: {n} mutants of {} bytes, all refused: {reasons:?}",
            proof.len()
        );
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: proves and verifies every mutant"
)]
fn pol_mutants_are_refused() {
    let (_, _, p, w) = build_pol(&mut StdRng::seed_from_u64(0));
    let out = check_pol(&p, &w).expect("honest instance");
    let (publics, witness) = (Pol::publics(&p, &out), Pol::witness(&p, &out, &w));
    let blocked = Pol::blocked();
    for name in ["pol/proven-jb", "pol/conjectured"] {
        let pol = Pol::from_blocked(blocked.clone(), named(name).unwrap().params).unwrap();
        let config = &pol.config;
        let instance = config.instance();
        let ind = Verifier::new(
            pol::STATEMENT,
            &instance,
            config.params(),
            config.byte_len(),
        );
        let proof = config
            .prove_with_entropy(&publics, &witness, &p.msg, || Ok([2; 32]))
            .unwrap()
            .bytes;
        let (n, reasons) = fuzz(config, &ind, &publics, &p.msg, &proof, 2);
        println!(
            "{name}: {n} mutants of {} bytes, all refused: {reasons:?}",
            proof.len()
        );
    }
}
