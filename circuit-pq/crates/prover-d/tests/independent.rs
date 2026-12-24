//! The independent verifier (`common/independent.rs`, written
//! from the documented protocol) gives the crate verifier's verdict, reason
//! included, on honest proofs, on changed public values and byte inputs,
//! and on mutated proofs: byte flips, element runs, truncations,
//! insertions, exchanged runs, and field-level changes (a field set to
//! random bytes, zeroed, or exchanged with another of its kind).
//!
//! - `tracer_verdicts_agree`: the tracer at its three named sets and at two
//!   test configurations, 3,000 mutations in all.
//! - `pol_verdicts_agree`: PoL at its three named sets, 600 mutations in
//!   all (a mutation of the reduction moves `α` and `r`, and the
//!   independent verifier then reads all 101 M non-zeros).

mod common;

use std::collections::BTreeMap;

use common::independent::{Field, Reason, Verifier, reason};
use pq_prover_d::DConfig;
use pq_prover_d::circuit::native::{build_pol, check_pol};
use pq_prover_d::circuit::pol::{self, Pol};
use pq_prover_d::circuit::tracer::{self, Tracer};
use pq_prover_d::config::{DParams, StageParams, named};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};
use rayon::prelude::*;

/// One change of `bytes`, `fields` its layout.
fn mutate(bytes: &mut Vec<u8>, fields: &[Field], r: &mut StdRng) -> &'static str {
    let len = bytes.len();
    let at = r.random_range(0..len);
    let f = &fields[r.random_range(0..fields.len())];
    match r.random_range(0..12) {
        0..4 => {
            bytes[at] ^= 1 << r.random_range(0..8);
            "bit flip"
        }
        4 => {
            let end = (at + 24).min(len);
            r.fill(&mut bytes[at..end]);
            "random run"
        }
        5 => {
            bytes.truncate(at);
            "truncation"
        }
        6 => {
            bytes.insert(at, r.random());
            "insertion"
        }
        7 => {
            let other = r.random_range(0..len);
            for i in 0..32.min(len - at.max(other)) {
                bytes.swap(at + i, other + i);
            }
            "runs exchanged"
        }
        8 => {
            r.fill(&mut bytes[f.range.clone()]);
            "field random"
        }
        9 => {
            bytes[f.range.clone()].fill(0);
            "field zeroed"
        }
        10 => {
            let same: Vec<&Field> = fields
                .iter()
                .filter(|g| g.kind == f.kind && g.range.len() == f.range.len())
                .collect();
            let g = same[r.random_range(0..same.len())];
            let copy = bytes[g.range.clone()].to_vec();
            bytes[f.range.clone()].copy_from_slice(&copy);
            "field copied from its kind"
        }
        _ => {
            let bit = r.random_range(0..8 * f.range.len());
            bytes[f.range.start + bit / 8] ^= 1 << (bit % 8);
            "field bit flip"
        }
    }
}

/// Both verdicts on `proof`, its public values changed and `count`
/// mutations; they must agree. Returns the reasons given.
fn agree(
    config: &DConfig,
    ind: &Verifier,
    publics: &[bool],
    msg: &[u8],
    proof: &[u8],
    count: usize,
    seed: u64,
) -> BTreeMap<String, usize> {
    let both = |publics: &[bool], msg: &[u8], bytes: &[u8]| {
        let ours = config.verify(publics, msg, bytes).map_err(|e| reason(&e));
        let theirs = ind.verify(publics, msg, bytes);
        assert_eq!(ours, theirs, "verdicts differ");
        ours
    };
    assert_eq!(both(publics, msg, proof), Ok(()));
    for i in [0, publics.len() / 2, publics.len() - 1] {
        let mut p = publics.to_vec();
        p[i] ^= true;
        assert!(both(&p, msg, proof).is_err(), "public value {i}");
    }
    let mut m = msg.to_vec();
    m[0] ^= 1;
    assert!(both(publics, &m, proof).is_err());
    assert_eq!(both(publics, &msg[1..], proof), Err(Reason::Shape));
    let fields = ind.layout(proof).expect("the honest proof decodes");
    assert_eq!(
        (fields[0].range.start, fields.last().unwrap().range.end),
        (0, proof.len())
    );
    assert!(
        fields
            .windows(2)
            .all(|w| w[0].range.end == w[1].range.start),
        "the layout covers every byte"
    );
    let verdicts: Vec<(&str, Reason)> = (0..count)
        .into_par_iter()
        .map(|i| {
            let mut r = StdRng::seed_from_u64(seed * 1_000_003 + i as u64);
            let mut bad = proof.to_vec();
            let mut what = "";
            while bad == proof {
                what = mutate(&mut bad, &fields, &mut r);
            }
            (what, both(publics, msg, &bad).expect_err("a changed proof"))
        })
        .collect();
    let mut out = BTreeMap::new();
    for (what, why) in verdicts {
        *out.entry(format!("{why:?}")).or_default() += 1;
        *out.entry(format!("mutation: {what}")).or_default() += 1;
    }
    out
}

const MSG: [u8; 32] = [3; 32];

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: proves and verifies every mutant"
)]
fn tracer_verdicts_agree() {
    let block = [0x5cu8; 64];
    let hash = *blake3::hash(&block).as_bytes();
    let (publics, witness) = Tracer::assignment(&hash, &block);
    let s = |log_fold, log_inv_rate, queries, pow| StageParams {
        log_fold,
        log_inv_rate,
        queries,
        pow,
    };
    let configs: Vec<(String, Tracer, usize)> = vec![
        (
            "test".into(),
            Tracer::new_unchecked(DParams::test()).unwrap(),
            900,
        ),
        (
            "three stages, pow 2".into(),
            Tracer::new_unchecked(DParams {
                stages: vec![s(3, 1, 6, 2), s(2, 2, 5, 2), s(2, 2, 4, 2)],
                salt_elems: 3,
            })
            .unwrap(),
            900,
        ),
    ]
    .into_iter()
    .chain(
        [
            "tracer/proven-udr",
            "tracer/proven-jb",
            "tracer/conjectured",
        ]
        .map(|n| {
            (
                n.to_string(),
                Tracer::new(named(n).unwrap().params).unwrap(),
                400,
            )
        }),
    )
    .collect();
    let mut total = BTreeMap::<String, usize>::new();
    for (i, (name, t, count)) in configs.iter().enumerate() {
        let config = &t.config;
        let instance = config.instance();
        let ind = Verifier::new(
            tracer::STATEMENT,
            &instance,
            config.params(),
            config.byte_len(),
        );
        let proof = config
            .prove_with_entropy(&publics, &witness, &MSG, || Ok([i as u8; 32]))
            .unwrap()
            .bytes;
        let reasons = agree(config, &ind, &publics, &MSG, &proof, *count, i as u64);
        println!("tracer {name}: {reasons:?}");
        reasons
            .into_iter()
            .for_each(|(k, v)| *total.entry(k).or_default() += v);
    }
    println!("tracer, all: {total:?}");
    for kind in [
        "Truncated",
        "Trailing",
        "Count",
        "Pow(1)",
        "Merkle(1, Root)",
        "Merkle(2, Root)",
        "Claim",
    ] {
        assert!(total.contains_key(kind), "no mutation reaches {kind}");
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: proves and verifies every mutant"
)]
fn pol_verdicts_agree() {
    let (_, _, p, w) = build_pol(&mut StdRng::seed_from_u64(0));
    let out = check_pol(&p, &w).expect("honest instance");
    let (publics, witness) = (Pol::publics(&p, &out), Pol::witness(&p, &out, &w));
    let blocked = Pol::blocked();
    let mut total = BTreeMap::<String, usize>::new();
    for (i, name) in ["pol/proven-udr", "pol/proven-jb", "pol/conjectured"]
        .into_iter()
        .enumerate()
    {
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
            .prove_with_entropy(&publics, &witness, &p.msg, || Ok([7; 32]))
            .unwrap()
            .bytes;
        let t = std::time::Instant::now();
        let reasons = agree(config, &ind, &publics, &p.msg, &proof, 200, 100 + i as u64);
        println!("{name} ({:?}): {reasons:?}", t.elapsed());
        reasons
            .into_iter()
            .for_each(|(k, v)| *total.entry(k).or_default() += v);
    }
    println!("pol, all: {total:?}");
}
