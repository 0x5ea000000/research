//! ZKTransfer mutation inventory: single-bit flips of the witness, the public
//! values and the claimed outputs of one honest instance with 3 inputs and 6
//! outputs active, in an active slot (input 0, output 0) and an inactive one
//! (input 3, output 7), with honest controls. The claim is agreement: the
//! native verdict, the R1CS and (ignored) the verifier give the same
//! answer. Many flips in inactive slots keep the statement true: their keys,
//! nonce and path reach no output.

mod common;

use common::parallel;
use pq_prover_d::circuit::blocks::Layout;
use pq_prover_d::circuit::native::{
    TransferOutputs, TransferPublic, TransferWitness, build_transfer, check_transfer,
};
use pq_prover_d::circuit::transfer::{Transfer, transfer_r1cs};
use pq_prover_d::config::named;
use rand::SeedableRng;
use rand::rngs::StdRng;

#[derive(Clone, PartialEq)]
struct Statement {
    p: TransferPublic,
    out: TransferOutputs,
    w: TransferWitness,
}

fn honest() -> Statement {
    let (_, p, w) = build_transfer(&mut StdRng::seed_from_u64(1), 3, 6);
    let out = check_transfer(&p, &w).expect("honest instance");
    Statement { p, out, w }
}

/// `(field, slot, bit)`: bit `i` from the lowest bit of byte 0; for path
/// nodes `i = 256·level + bit`; for selectors and flags, the level or slot.
type Flip = (&'static str, usize, usize);

fn flip(s: &mut Statement, &(field, k, i): &Flip) {
    let bit = |d: &mut [u8]| d[i / 8] ^= 1 << (i % 8);
    let Statement { p, out, w } = s;
    match field {
        "w.spending_sk" => bit(&mut w.inputs[k].spending_sk),
        "w.stake_pk" => bit(&mut w.inputs[k].stake_pk),
        "w.nonce" => bit(&mut w.inputs[k].nonce),
        "w.value" => w.inputs[k].value ^= 1 << i,
        "w.path.nodes" => bit(w.inputs[k].path.nodes.as_flattened_mut()),
        "w.path.selectors" => w.inputs[k].path.selectors[i] ^= true,
        "w.out.pk" => bit(&mut w.outputs[k].pk),
        "w.out.stake_pk" => bit(&mut w.outputs[k].stake_pk),
        "w.out.value" => w.outputs[k].value ^= 1 << i,
        "w.nonce_randomness" => bit(&mut w.nonce_randomness),
        "p.inputs_active" => p.inputs_active[k] ^= true,
        "p.outputs_active" => p.outputs_active[k] ^= true,
        "p.tx_cm_root" => bit(&mut p.tx_cm_root),
        "p.msg" => bit(&mut p.msg),
        "out.nullifiers" => bit(&mut out.nullifiers[k]),
        "out.commitments" => bit(&mut out.commitments[k]),
        "out.excess_value" => out.excess_value ^= 1 << i,
        _ => panic!("unknown field {field}"),
    }
}

/// Every field and slot with its bits: lowest, middle, highest (levels likewise).
fn fields() -> Vec<(&'static str, usize, Vec<usize>)> {
    let digest = || vec![0, 128, 255];
    let int = || vec![0, 32, 63];
    let levels = || vec![0, 20, 39];
    let nodes = || {
        [0, 20, 39]
            .iter()
            .flat_map(|l| [0, 128, 255].map(|b| 256 * l + b))
            .collect::<Vec<_>>()
    };
    let mut f = Vec::new();
    for k in [0, 3] {
        f.extend([
            ("w.spending_sk", k, digest()),
            ("w.stake_pk", k, digest()),
            ("w.nonce", k, digest()),
            ("w.value", k, int()),
            ("w.path.nodes", k, nodes()),
            ("w.path.selectors", k, levels()),
        ]);
    }
    for k in [0, 7] {
        f.extend([
            ("w.out.pk", k, digest()),
            ("w.out.stake_pk", k, digest()),
            ("w.out.value", k, int()),
        ]);
    }
    f.push(("w.nonce_randomness", 0, digest()));
    f.extend([
        ("p.inputs_active", 0, vec![0]),
        ("p.inputs_active", 3, vec![0]),
        ("p.outputs_active", 0, vec![0]),
        ("p.outputs_active", 7, vec![0]),
    ]);
    f.extend([("p.tx_cm_root", 0, digest()), ("p.msg", 0, digest())]);
    f.extend([
        ("out.nullifiers", 0, digest()),
        ("out.nullifiers", 3, digest()),
        ("out.commitments", 0, digest()),
        ("out.commitments", 7, digest()),
    ]);
    f.push(("out.excess_value", 0, vec![0, 64, 127]));
    f
}

type Flips = Vec<Flip>;

/// No flip, or one flip done twice: the statement is unchanged.
fn controls() -> Vec<Flips> {
    vec![
        vec![],
        vec![("w.nonce", 0, 0); 2],
        vec![("out.excess_value", 0, 64); 2],
    ]
}

fn apply(base: &Statement, flips: &Flips) -> Statement {
    let mut s = base.clone();
    flips.iter().for_each(|f| flip(&mut s, f));
    s
}

/// The statement holds with the claimed outputs.
fn native(s: &Statement) -> bool {
    check_transfer(&s.p, &s.w).as_ref() == Ok(&s.out)
}

/// Accepted/rejected counts per category (witness, public and outputs,
/// control), and the accepted mutations.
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

fn singles() -> Vec<Flips> {
    fields()
        .into_iter()
        .flat_map(|(f, k, bits)| bits.into_iter().map(move |i| vec![(f, k, i)]))
        .collect()
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: builds a circuit per case")]
fn native_and_r1cs_agree_on_every_mutation() {
    let transfer = Transfer::new(named("transfer/conjectured").unwrap().params).unwrap();
    let base = honest();
    let mut cases = controls();
    let n_controls = cases.len();
    cases.extend(singles());
    let verdicts = parallel(8, &cases, |c| {
        let s = apply(&base, c);
        let cs = transfer_r1cs(&s.p, &s.out, &s.w);
        assert!(
            transfer.assign(&s.p, &s.out, &s.w) == Layout::of(&cs).witness(&cs),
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
    // Every flip in an active slot, of a flag, the root or an output is rejected.
    for (c, &v) in cases.iter().zip(&verdicts).skip(n_controls) {
        let (f, k, _) = c[0];
        let inert = f == "p.msg"
            || (k == 3 && f.starts_with("w.") && f != "w.value")
            || (k == 7 && f.starts_with("w.out.") && f != "w.out.value");
        assert_eq!(v, inert, "{c:?}");
    }
    report("native = r1cs", &cases, &base, &verdicts);
}

/// One mutation per field and slot (its first listed bit) and two controls,
/// proved by the cheating prover: the verifier accepts exactly what the
/// native check does, and the honest proof does not carry over to other
/// public values.
#[test]
#[ignore = "release, run on demand: one ZKTransfer proof per case"]
fn verifier_agrees_with_native() {
    const ENTROPY: [u8; 32] = [7; 32];
    let base = honest();
    let mut cases = controls();
    cases.truncate(2);
    cases.extend(
        fields()
            .into_iter()
            .map(|(f, k, bits)| vec![(f, k, bits[0])]),
    );
    let tr = Transfer::new(named("transfer/conjectured").unwrap().params).unwrap();
    let honest_proof = tr
        .prove_with_entropy(&base.p, &base.out, &base.w, || Ok(ENTROPY))
        .unwrap()
        .bytes;
    tr.verify(&base.p, &base.out, &honest_proof).unwrap();
    let verdicts = parallel(2, &cases, |c| {
        let s = apply(&base, c);
        let proof = tr
            .prove_unchecked(&s.p, &s.out, &s.w, || Ok(ENTROPY))
            .unwrap()
            .bytes;
        let accepted = tr.verify(&s.p, &s.out, &proof).is_ok();
        assert_eq!(accepted, native(&s), "{c:?}");
        if (&s.p, &s.out) != (&base.p, &base.out) {
            assert!(
                tr.verify(&s.p, &s.out, &honest_proof).is_err(),
                "honest proof carried over: {c:?}"
            );
        }
        accepted
    });
    report("verifier = native", &cases, &base, &verdicts);
}
