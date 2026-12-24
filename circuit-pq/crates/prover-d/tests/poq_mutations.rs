//! PoQ mutation inventory: for an honest instance of each role, single-bit
//! flips of every witness item, public value and the key nullifier, and
//! every other pattern of the three role flags (role-flag mixing), with
//! honest controls. The claim is agreement: the native verdict, the R1CS
//! and (ignored) the verifier give the same answer. Flags that are
//! not one-hot are no role, so natively no witness.

mod common;

use common::parallel;
use pq_prover_d::circuit::blocks::Layout;
use pq_prover_d::circuit::native::{
    Digest, PoqPublic, PoqWitness, QuotaRole, build_poq, check_poq,
};
use pq_prover_d::circuit::poq::{Poq, circuit_flags};
use pq_prover_d::config::named;
use rand::SeedableRng;
use rand::rngs::StdRng;

#[derive(Clone, PartialEq)]
struct Statement {
    p: PoqPublic,
    out: Digest,
    w: PoqWitness,
    flags: [bool; 3],
}

fn honest(role: QuotaRole) -> Statement {
    let (p, w) = build_poq(&mut StdRng::seed_from_u64(1), role);
    let out = check_poq(&p, &w).expect("honest instance");
    Statement {
        p,
        out,
        w,
        flags: role.flags(),
    }
}

/// `(field, bit)`: bit `i` from the lowest bit of byte 0 (of the integer for
/// quotas, the index, slots and the value); for path nodes `i = 256·level +
/// bit`; for selectors the level; for `flags` the new pattern `(c, l, p)`.
type Flip = (&'static str, usize);

fn flip(s: &mut Statement, &(field, i): &Flip) {
    let bit = |d: &mut [u8]| d[i / 8] ^= 1 << (i % 8);
    let Statement { p, out, w, flags } = s;
    let pol = &mut w.pol;
    match field {
        "p.core_quota" => p.core_quota ^= 1 << i,
        "p.leader_quota" => p.leader_quota ^= 1 << i,
        "p.pow_quota" => p.pow_quota ^= 1 << i,
        "p.core_root" => bit(&mut p.core_root),
        "p.k_part_one" => bit(&mut p.k_part_one),
        "p.k_part_two" => bit(&mut p.k_part_two),
        "p.pol_epoch_nonce" => bit(&mut p.pol_epoch_nonce),
        "p.pol_t0" => bit(&mut p.pol_t0),
        "p.pol_t1" => bit(&mut p.pol_t1),
        "p.pol_window_first_slot" => p.pol_window_first_slot ^= 1 << i,
        "p.pol_window_last_slot" => p.pol_window_last_slot ^= 1 << i,
        "p.pol_eligible_aged" => bit(&mut p.pol_eligible_aged),
        "p.pow_blend_difficulty" => bit(&mut p.pow_blend_difficulty),
        "out.key_nullifier" => bit(out),
        "w.index" => w.index ^= 1 << i,
        "w.core_sk" => bit(&mut w.core_sk),
        "w.core_path.nodes" => bit(w.core_path.nodes.as_flattened_mut()),
        "w.core_path.selectors" => w.core_path.selectors[i] ^= true,
        "w.pol_sl" => pol.pol_sl ^= 1 << i,
        "w.nf_key" => bit(&mut pol.nf_key),
        "w.staking_sk" => bit(&mut pol.staking_sk),
        "w.value" => pol.value ^= 1 << i,
        "w.nonce" => bit(&mut pol.nonce),
        "w.set_selectors" => pol.set_selectors[i] ^= true,
        "w.cm_aged_path.nodes" => bit(pol.cm_aged_path.nodes.as_flattened_mut()),
        "w.cm_aged_path.selectors" => pol.cm_aged_path.selectors[i] ^= true,
        "w.set_aged_path" => bit(pol.set_aged_path.as_flattened_mut()),
        "w.low_leaf_nf" => bit(&mut pol.low_leaf_nf),
        "w.low_leaf_next_nf" => bit(&mut pol.low_leaf_next_nf),
        "w.low_leaf_path.nodes" => bit(pol.low_leaf_path.nodes.as_flattened_mut()),
        "w.low_leaf_path.selectors" => pol.low_leaf_path.selectors[i] ^= true,
        "w.pow_nonce" => bit(&mut w.pow_nonce),
        "flags" => *flags = [i & 4 != 0, i & 2 != 0, i & 1 != 0],
        _ => panic!("unknown field {field}"),
    }
}

/// The private items of each role's branch.
const CORE: [&str; 3] = ["w.core_sk", "w.core_path.nodes", "w.core_path.selectors"];
const LEADER: [&str; 12] = [
    "w.nf_key",
    "w.staking_sk",
    "w.value",
    "w.nonce",
    "w.set_selectors",
    "w.cm_aged_path.nodes",
    "w.cm_aged_path.selectors",
    "w.set_aged_path",
    "w.low_leaf_nf",
    "w.low_leaf_next_nf",
    "w.low_leaf_path.nodes",
    "w.low_leaf_path.selectors",
];
const POW: [&str; 1] = ["w.pow_nonce"];

/// Every field with its bits: lowest, middle, highest (levels likewise).
fn fields() -> Vec<(&'static str, Vec<usize>)> {
    let digest = || vec![0, 128, 255];
    let u20 = || vec![0, 10, 19];
    let u64_ = || vec![0, 32, 63];
    let nodes = |d: usize| {
        [0, d / 2, d - 1]
            .iter()
            .flat_map(|l| [0, 128, 255].map(|b| 256 * l + b))
            .collect::<Vec<_>>()
    };
    let levels = |d: usize| vec![0, d / 2, d - 1];
    let mut f = vec![
        ("p.core_quota", u20()),
        ("p.leader_quota", u20()),
        ("p.pow_quota", u20()),
        ("p.core_root", digest()),
        ("p.k_part_one", vec![0, 64, 127]),
        ("p.k_part_two", vec![0, 64, 127]),
        ("p.pol_epoch_nonce", digest()),
        ("p.pol_t0", digest()),
        ("p.pol_t1", digest()),
        ("p.pol_window_first_slot", u64_()),
        ("p.pol_window_last_slot", u64_()),
        ("p.pol_eligible_aged", digest()),
        ("p.pow_blend_difficulty", digest()),
        ("out.key_nullifier", digest()),
        ("w.index", u20()),
        ("w.core_sk", digest()),
        ("w.core_path.nodes", nodes(20)),
        ("w.core_path.selectors", levels(20)),
        ("w.pol_sl", u64_()),
        ("w.value", u64_()),
        ("w.set_selectors", levels(40)),
        ("w.cm_aged_path.nodes", nodes(40)),
        ("w.cm_aged_path.selectors", levels(40)),
        ("w.set_aged_path", nodes(40)),
        ("w.low_leaf_path.nodes", nodes(40)),
        ("w.low_leaf_path.selectors", levels(40)),
    ];
    for d in [
        "w.nf_key",
        "w.staking_sk",
        "w.nonce",
        "w.low_leaf_nf",
        "w.low_leaf_next_nf",
        "w.pow_nonce",
    ] {
        f.push((d, digest()));
    }
    f
}

type Flips = Vec<Flip>;

/// No flip, or one flip done twice: the statement is unchanged.
fn controls() -> Vec<Flips> {
    vec![
        vec![],
        vec![("w.nonce", 0); 2],
        vec![("out.key_nullifier", 128); 2],
    ]
}

/// The other seven patterns of the flags.
fn mixings(role: QuotaRole) -> Vec<Flips> {
    let own = role.flags().iter().fold(0, |a, &b| 2 * a + b as usize);
    (0..8)
        .filter(|&i| i != own)
        .map(|i| vec![("flags", i)])
        .collect()
}

fn apply(base: &Statement, flips: &Flips) -> Statement {
    let mut s = base.clone();
    flips.iter().for_each(|f| flip(&mut s, f));
    s
}

/// The statement holds with the claimed key nullifier, for the role of the
/// flags; flags that are not one-hot are no witness.
fn native(s: &Statement) -> bool {
    QuotaRole::from_flags(s.flags).is_some_and(|role| {
        check_poq(
            &s.p,
            &PoqWitness {
                role,
                ..s.w.clone()
            },
        ) == Ok(s.out)
    })
}

/// The verdict a flip must get whatever the values, if any: the transcript's
/// bytes and another role's branch, root, lottery constants, difficulty and
/// quota are inert; the own branch, own root, the index, the key nullifier
/// and any change of the flags are rejected. The rest (the window, the slot,
/// the epoch nonce, the own quota, the own lottery constants or
/// difficulty) depends on the values.
fn expected(role: QuotaRole, field: &str) -> Option<bool> {
    use QuotaRole::*;
    let own = |r: QuotaRole| r == role;
    let branch = [(Core, &CORE[..]), (Leader, &LEADER[..]), (Pow, &POW[..])]
        .into_iter()
        .find(|(_, b)| b.contains(&field))
        .map(|(r, _)| r);
    let public_of = match field {
        "p.core_root" | "p.core_quota" => Some(Core),
        "p.pol_eligible_aged" | "p.leader_quota" | "p.pol_t0" | "p.pol_t1" => Some(Leader),
        "p.pow_blend_difficulty" | "p.pow_quota" => Some(Pow),
        _ => None,
    };
    match field {
        "p.k_part_one" | "p.k_part_two" => Some(true),
        "out.key_nullifier" | "w.index" | "flags" => Some(false),
        "p.core_root" | "p.pol_eligible_aged" if own(public_of.unwrap()) => Some(false),
        _ => match (branch, public_of) {
            (Some(r), _) => Some(!own(r)),
            (_, Some(r)) if !own(r) => Some(true),
            _ => None,
        },
    }
}

fn report(what: &str, role: QuotaRole, cases: &[Flips], base: &Statement, verdicts: &[bool]) {
    for category in ["w.", "p.|out.", "flags", "control"] {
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
            "{what} {role:?} {category}: {accepted} accepted, {} rejected",
            of.len() - accepted
        );
    }
    let data: Vec<_> = cases
        .iter()
        .zip(verdicts)
        .filter(|(c, _)| c.len() == 1 && expected(role, c[0].0).is_none())
        .map(|(c, v)| (c[0], *v))
        .collect();
    println!("  value-dependent: {data:?}");
}

fn singles() -> Vec<Flips> {
    fields()
        .into_iter()
        .flat_map(|(f, bits)| bits.into_iter().map(move |i| vec![(f, i)]))
        .collect()
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: builds a circuit per case")]
fn native_and_r1cs_agree_on_every_mutation() {
    let poq = Poq::new(named("poq/conjectured").unwrap().params).unwrap();
    for role in QuotaRole::ALL {
        let base = honest(role);
        let mut cases = controls();
        let n_controls = cases.len();
        cases.extend(mixings(role));
        cases.extend(singles());
        let verdicts = parallel(8, &cases, |c| {
            let s = apply(&base, c);
            let cs = circuit_flags(&s.p, &s.out, &s.w, s.flags, false);
            assert!(
                poq.assign_flags(&s.p, &s.out, &s.w, s.flags) == Layout::of(&cs).witness(&cs),
                "{c:?}: the fast witness differs from the circuit's"
            );
            (native(&s), cs.is_satisfied())
        });
        let disagree: Vec<_> = cases
            .iter()
            .zip(&verdicts)
            .filter(|(_, (n, r))| n != r)
            .collect();
        assert!(
            disagree.is_empty(),
            "{role:?} (flips, (native, r1cs)): {disagree:?}"
        );
        assert!(
            verdicts[..n_controls].iter().all(|v| v.0),
            "{role:?}: a control was rejected"
        );
        let verdicts: Vec<bool> = verdicts.iter().map(|v| v.0).collect();
        for (c, &v) in cases.iter().zip(&verdicts).skip(n_controls) {
            if let Some(e) = expected(role, c[0].0) {
                assert_eq!(v, e, "{role:?} {c:?}");
            }
        }
        report("native = r1cs", role, &cases, &base, &verdicts);
    }
}

/// For each role: the flag mixings, one mutation per field (its first listed
/// bit) and two controls, proved by the cheating prover: the verifier
/// accepts exactly what the native check does, and the honest proof does
/// not carry over to other public values.
#[test]
#[ignore = "release, run on demand: one PoQ proof per case"]
fn verifier_agrees_with_native() {
    const ENTROPY: [u8; 32] = [7; 32];
    let poq = Poq::new(named("poq/conjectured").unwrap().params).unwrap();
    for role in QuotaRole::ALL {
        let base = honest(role);
        let mut cases = controls();
        cases.truncate(2);
        cases.extend(mixings(role));
        cases.extend(fields().into_iter().map(|(f, bits)| vec![(f, bits[0])]));
        let honest_proof = poq
            .prove_with_entropy(&base.p, &base.out, &base.w, || Ok(ENTROPY))
            .unwrap()
            .bytes;
        poq.verify(&base.p, &base.out, &honest_proof).unwrap();
        let verdicts = parallel(2, &cases, |c| {
            let s = apply(&base, c);
            let proof = poq
                .prove_unchecked(&s.p, &s.out, &s.w, s.flags, || Ok(ENTROPY))
                .unwrap()
                .bytes;
            let accepted = poq.verify(&s.p, &s.out, &proof).is_ok();
            assert_eq!(accepted, native(&s), "{role:?} {c:?}");
            if (&s.p, &s.out) != (&base.p, &base.out) {
                assert!(
                    poq.verify(&s.p, &s.out, &honest_proof).is_err(),
                    "honest proof carried over: {role:?} {c:?}"
                );
            }
            accepted
        });
        report("verifier = native", role, &cases, &base, &verdicts);
    }
}
