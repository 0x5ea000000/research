//! Mutation inventory: single-bit flips of every witness field and public
//! value of one honest instance. The claim is agreement, not rejection: the
//! native verdict, the R1CS and (ignored test, slow) the verifier give the
//! same answer on each case. Some flips keep the statement true (`msg` is in no
//! constraint; a threshold bit can leave the ticket winning).

mod common;

use common::parallel;
use pq_prover_d::circuit::blocks::Layout;
use pq_prover_d::circuit::native::{PolOutputs, PolPublic, PolWitness, build_pol, check_pol};
use pq_prover_d::circuit::pol::{Pol, pol_r1cs};
use pq_prover_d::config::named;
use rand::SeedableRng;
use rand::rngs::StdRng;

#[derive(Clone, PartialEq)]
struct Statement {
    p: PolPublic,
    out: PolOutputs,
    w: PolWitness,
}

fn honest() -> Statement {
    let (_, _, p, w) = build_pol(&mut StdRng::seed_from_u64(1));
    let out = check_pol(&p, &w).expect("honest instance");
    Statement { p, out, w }
}

/// Flips bit `i` of a field, counted from the lowest bit of byte 0; for node
/// lists, `i = 256·level + bit`; for selectors, `i` is the level.
fn flip(s: &mut Statement, field: &str, i: usize) {
    let bit = |d: &mut [u8]| d[i / 8] ^= 1 << (i % 8);
    let Statement { p, out, w } = s;
    match field {
        "w.nf_key" => bit(&mut w.nf_key),
        "w.staking_sk" => bit(&mut w.staking_sk),
        "w.value" => w.value ^= 1 << i,
        "w.nonce" => bit(&mut w.nonce),
        "w.set_selectors" => w.set_selectors[i] ^= true,
        "w.cm_aged_path.nodes" => bit(w.cm_aged_path.nodes.as_flattened_mut()),
        "w.cm_aged_path.selectors" => w.cm_aged_path.selectors[i] ^= true,
        "w.nf_root_aged" => bit(&mut w.nf_root_aged),
        "w.set_aged_path" => bit(w.set_aged_path.as_flattened_mut()),
        "w.low_leaf_nf" => bit(&mut w.low_leaf_nf),
        "w.low_leaf_next_nf" => bit(&mut w.low_leaf_next_nf),
        "w.low_leaf_path.nodes" => bit(w.low_leaf_path.nodes.as_flattened_mut()),
        "w.low_leaf_path.selectors" => w.low_leaf_path.selectors[i] ^= true,
        "w.cm_root_latest" => bit(&mut w.cm_root_latest),
        "w.set_latest_path" => bit(w.set_latest_path.as_flattened_mut()),
        "w.reward_public_key" => bit(&mut w.reward_public_key),
        "w.reward_randomness" => bit(&mut w.reward_randomness),
        "p.slot" => p.slot ^= 1 << i,
        "p.epoch_nonce" => bit(&mut p.epoch_nonce),
        "p.t0" => bit(&mut p.t0),
        "p.t1" => bit(&mut p.t1),
        "p.eligible_aged" => bit(&mut p.eligible_aged),
        "p.eligible_latest" => bit(&mut p.eligible_latest),
        "p.reward_value" => p.reward_value ^= 1 << i,
        "p.msg" => bit(&mut p.msg),
        "out.entropy_contribution" => bit(&mut out.entropy_contribution),
        "out.reward_commitment" => bit(&mut out.reward_commitment),
        _ => panic!("unknown field {field}"),
    }
}

/// Every field with the bits to flip: lowest, middle, highest (levels likewise).
fn fields() -> Vec<(&'static str, Vec<usize>)> {
    let digest = || vec![0, 128, 255];
    let int = || vec![0, 32, 63];
    let levels = || vec![0, 20, 39];
    let nodes = || {
        [0, 20, 39]
            .iter()
            .flat_map(|l| [0, 128, 255].map(|b| 256 * l + b))
            .collect::<Vec<_>>()
    };
    vec![
        ("w.nf_key", digest()),
        ("w.staking_sk", digest()),
        ("w.value", int()),
        ("w.nonce", digest()),
        ("w.set_selectors", levels()),
        ("w.cm_aged_path.nodes", nodes()),
        ("w.cm_aged_path.selectors", levels()),
        ("w.nf_root_aged", digest()),
        ("w.set_aged_path", nodes()),
        ("w.low_leaf_nf", digest()),
        ("w.low_leaf_next_nf", digest()),
        ("w.low_leaf_path.nodes", nodes()),
        ("w.low_leaf_path.selectors", levels()),
        ("w.cm_root_latest", digest()),
        ("w.set_latest_path", nodes()),
        ("w.reward_public_key", digest()),
        ("w.reward_randomness", digest()),
        ("p.slot", int()),
        ("p.epoch_nonce", digest()),
        ("p.t0", digest()),
        ("p.t1", digest()),
        ("p.eligible_aged", digest()),
        ("p.eligible_latest", digest()),
        ("p.reward_value", int()),
        ("p.msg", digest()),
        ("out.entropy_contribution", digest()),
        ("out.reward_commitment", digest()),
    ]
}

/// The flips of one case. Controls go through the same harness and leave the
/// statement unchanged: no flip, or one flip done twice.
type Flips = Vec<(&'static str, usize)>;

fn controls() -> Vec<Flips> {
    vec![vec![], vec![("w.nonce", 0); 2], vec![("p.t0", 255); 2]]
}

fn apply(base: &Statement, flips: &Flips) -> Statement {
    let mut s = base.clone();
    for &(field, i) in flips {
        flip(&mut s, field, i);
    }
    s
}

/// The statement holds with the claimed outputs.
fn native(s: &Statement) -> bool {
    check_pol(&s.p, &s.w).as_ref() == Ok(&s.out)
}

/// Prints accepted/rejected counts per category (witness, public, control) and
/// the accepted mutations.
fn report(what: &str, cases: &[Flips], base: &Statement, verdicts: &[bool]) {
    for category in ["w.", "p.|out.", "control"] {
        let of: Vec<_> = cases
            .iter()
            .zip(verdicts)
            .filter(|(c, _)| match category {
                "control" => apply(base, c) == *base,
                _ => apply(base, c) != *base && category.split('|').any(|p| c[0].0.starts_with(p)),
            })
            .collect();
        let accepted = of.iter().filter(|(_, v)| **v).count();
        println!(
            "{what} {category}: {accepted} accepted, {} rejected",
            of.len() - accepted
        );
        if category != "control" {
            for (c, _) in of.iter().filter(|(_, v)| **v) {
                println!("  accepted: {c:?}");
            }
        }
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: builds a circuit per case")]
fn native_and_r1cs_agree_on_every_mutation() {
    let pol = Pol::new(named("pol/conjectured").unwrap().params).unwrap();
    let base = honest();
    let mut cases = controls();
    let n_controls = cases.len();
    cases.extend(
        fields()
            .into_iter()
            .flat_map(|(f, bits)| bits.into_iter().map(move |i| vec![(f, i)])),
    );
    let verdicts = parallel(8, &cases, |c| {
        let s = apply(&base, c);
        let cs = pol_r1cs(&s.p, &s.out, &s.w);
        assert!(
            pol.assign(&s.p, &s.out, &s.w) == Layout::of(&cs).witness(&cs),
            "{c:?}: the fast witness differs from the circuit's"
        );
        (native(&s), cs.is_satisfied())
    });
    let disagree: Vec<_> = cases
        .iter()
        .zip(&verdicts)
        .filter(|(_, (n, r))| n != r)
        .collect();
    assert!(disagree.is_empty(), "(flips, (native, r1cs)): {disagree:?}");
    assert!(
        verdicts[..n_controls].iter().all(|v| v.0),
        "a control was rejected"
    );
    let verdicts: Vec<bool> = verdicts.iter().map(|v| v.0).collect();
    report("native = r1cs", &cases, &base, &verdicts);
}

/// One mutation per field (its first listed bit) and two controls, proved by a
/// cheating prover: the verifier accepts exactly what the native check does,
/// and the honest proof does not carry over to other public values.
#[test]
#[ignore = "release, run on demand: one PoL proof per case"]
fn verifier_agrees_with_native() {
    const ENTROPY: [u8; 32] = [7; 32];
    let base = honest();
    let mut cases = controls();
    cases.truncate(2);
    cases.extend(fields().into_iter().map(|(f, bits)| vec![(f, bits[0])]));
    let pol = Pol::new(named("pol/conjectured").unwrap().params).unwrap();
    let honest_proof = pol
        .prove_with_entropy(&base.p, &base.out, &base.w, || Ok(ENTROPY))
        .unwrap()
        .bytes;
    pol.verify(&base.p, &base.out, &honest_proof).unwrap();
    let verdicts = parallel(2, &cases, |c| {
        let s = apply(&base, c);
        let proof = pol
            .prove_unchecked(&s.p, &s.out, &s.w, || Ok(ENTROPY))
            .unwrap()
            .bytes;
        let accepted = pol.verify(&s.p, &s.out, &proof).is_ok();
        assert_eq!(accepted, native(&s), "{c:?}");
        if (&s.p, &s.out) != (&base.p, &base.out) {
            assert!(
                pol.verify(&s.p, &s.out, &honest_proof).is_err(),
                "honest proof carried over: {c:?}"
            );
        }
        accepted
    });
    report("verifier = native", &cases, &base, &verdicts);
}
