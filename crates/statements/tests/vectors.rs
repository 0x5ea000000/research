//! Tests of the committed test vectors (spec §9).

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_statements::pol::check_pol;
use pq_statements::poq::check_poq;
use pq_statements::transfer::{MAX_INPUTS, MAX_OUTPUTS, check_transfer};
use pq_statements::vectors::{
    POQ_ROLES, SEED, Vectors, generate, read_supplement, read_vectors, write_supplement,
    write_vectors,
};
use serde_json::Value;

const FILES: [&str; 3] = ["pol.json", "transfer.json", "poq.json"];

/// The supplementary vectors' files.
const SUPPLEMENT: [&str; 4] = [
    "transfer_inactive.json",
    "pol_rejected.json",
    "transfer_rejected.json",
    "poq_rejected.json",
];

/// The committed vectors of `S`: its statement suite's.
fn committed<S: Suite>() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

/// A fresh scratch directory for test `name`.
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("vectors-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// A copy of the committed vectors of `S` in which `edit` changed `file`.
fn edited<S: Suite>(name: &str, file: &str, edit: impl FnOnce(&mut Value)) -> PathBuf {
    let dir = scratch(name);
    for f in FILES {
        fs::copy(committed::<S>().join(f), dir.join(f)).unwrap();
    }
    let path = dir.join(file);
    let mut value: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
    edit(&mut value);
    fs::write(&path, serde_json::to_string_pretty(&value).unwrap()).unwrap();
    dir
}

fn assert_invalid_data<T: std::fmt::Debug>(result: io::Result<T>, what: &str) {
    let err = result.expect_err(what);
    assert_eq!(err.kind(), io::ErrorKind::InvalidData, "{what}: {err}");
}

// ---------------------------------------------------------------- per suite

/// Every committed vector is honest under its suite and its outputs are the
/// statement's; the shapes are the committed ones.
fn committed_vectors_check<S: Suite>() {
    let v: Vectors<S::F> = read_vectors::<S>(&committed::<S>()).expect("committed vectors");
    assert_eq!(v.seed, SEED);
    assert_eq!(
        check_pol::<S>(&v.pol.public, &v.pol.witness),
        Ok(v.pol.outputs.clone())
    );
    assert_eq!(v.transfer.public.inputs_active, [true; MAX_INPUTS]);
    assert_eq!(v.transfer.public.outputs_active, [true; MAX_OUTPUTS]);
    assert_eq!(
        check_transfer::<S>(&v.transfer.public, &v.transfer.witness),
        Ok(v.transfer.outputs.clone())
    );
    for (case, role) in v.poq.iter().zip(POQ_ROLES) {
        assert_eq!(case.witness.role, role);
        assert_eq!(
            check_poq::<S>(&case.public, &case.witness),
            Ok(case.outputs.clone()),
            "{role:?}"
        );
    }
}

/// The supplementary vectors: the ZKTransfers with inactive slots are
/// honest, reproduce their outputs (zero in an inactive slot) and have the
/// flags stated, a prefix then not; every rejected instance is rejected with
/// the violation it names, and each relation's cases name every violation
/// of its checker once.
fn supplement_checks<S: Suite>() {
    let v = read_supplement::<S>(&committed::<S>()).expect("committed vectors");
    assert_eq!(v.seed, SEED);
    let flags = |bits: &str| bits.chars().map(|c| c == '1').collect::<Vec<_>>();
    let active = [("1100", "11100000"), ("0101", "01001010")];
    for (case, (inputs, outputs)) in v.transfer_inactive.iter().zip(active) {
        let (p, o) = (&case.public, &case.outputs);
        assert_eq!(p.inputs_active, flags(inputs));
        assert_eq!(p.outputs_active, flags(outputs));
        assert_eq!(check_transfer::<S>(p, &case.witness), Ok(o.clone()));
        let slots = (p.inputs_active.iter().zip(&o.nullifiers))
            .chain(p.outputs_active.iter().zip(&o.commitments));
        for (&active, digest) in slots {
            assert_eq!(digest.0.iter().any(|x| *x != S::F::ZERO), active);
        }
    }

    let names = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    let mut violations = Vec::new();
    for case in &v.pol_rejected {
        let violation = check_pol::<S>(&case.public, &case.witness).expect_err("rejected");
        assert_eq!(format!("{violation:?}"), case.violation);
        violations.push(case.violation.clone());
    }
    assert_eq!(
        violations,
        names(&[
            "PublicOutOfRange",
            "NotAged",
            "LosesLottery",
            "NotLatest",
            "LowLeafNotBelow",
            "NextLeafNotAbove",
        ])
    );
    violations.clear();
    for case in &v.transfer_rejected {
        let violation = check_transfer::<S>(&case.public, &case.witness).expect_err("rejected");
        assert_eq!(format!("{violation:?}"), case.violation);
        violations.push(case.violation.clone());
    }
    assert_eq!(
        violations,
        names(&[
            "InactiveInputHasValue(3)",
            "DuplicateNullifier(0, 1)",
            "InputNotInTree(2)",
            "InactiveOutputHasValue(7)",
            "Unbalanced",
        ])
    );
    violations.clear();
    for case in &v.poq_rejected {
        let violation = check_poq::<S>(&case.public, &case.witness).expect_err("rejected");
        assert_eq!(format!("{violation:?}"), case.violation);
        violations.push(case.violation.clone());
    }
    assert_eq!(
        violations,
        names(&[
            "PublicOutOfRange",
            "SlotOutOfWindow",
            "IndexOverQuota",
            "NotRegistered",
            "NotLeader",
            "PowNotWinning",
        ])
    );
}

/// Regenerating with the seed reproduces the committed files byte for byte.
fn regeneration_is_byte_identical<S: Suite>() {
    let dir = scratch(&format!("regen-{}", S::NAME));
    write_vectors::<S>(&dir, SEED).unwrap();
    write_supplement::<S>(&dir, SEED).unwrap();
    for f in FILES.into_iter().chain(SUPPLEMENT) {
        let fresh = fs::read(dir.join(f)).unwrap();
        let committed = fs::read(committed::<S>().join(f)).unwrap();
        assert!(
            fresh == committed,
            "{}/{f} differs from a regeneration",
            S::NAME
        );
    }
}

/// An element string `≥ p` is rejected, not reduced; `p − 1`
/// is read.
fn element_not_below_p_rejected<S: Suite>() {
    let p = S::F::ORDER_U64;
    let set =
        |x: String| move |v: &mut Value| v["cases"][0]["witness"]["nonce"][0] = Value::String(x);
    for (x, ok) in [(p - 1, true), (p, false), (p + 1, false), (u64::MAX, false)] {
        let dir = edited::<S>(
            &format!("elem-{}-{x}", S::NAME),
            "pol.json",
            set(x.to_string()),
        );
        let read = read_vectors::<S>(&dir);
        if ok {
            let v = read.expect("p - 1 is an element");
            assert_eq!(v.pol.witness.nonce.0[0].as_canonical_u64(), p - 1);
        } else {
            assert_invalid_data(read, &format!("element {x}"));
        }
    }
    // Beyond 64 bits, and the same element in a PoQ key and a transfer path.
    let big = edited::<S>(
        &format!("elem-{}-2^64", S::NAME),
        "pol.json",
        set("18446744073709551616".into()),
    );
    assert_invalid_data(read_vectors::<S>(&big), "element 2^64");
    let core_sk = edited::<S>(&format!("elem-{}-core-sk", S::NAME), "poq.json", |v| {
        v["cases"][0]["witness"]["core_sk"][0] = Value::String(p.to_string())
    });
    assert_invalid_data(read_vectors::<S>(&core_sk), "core_sk element p");
    let path = edited::<S>(&format!("elem-{}-path", S::NAME), "transfer.json", |v| {
        v["cases"][0]["witness"]["inputs"][3]["path"]["nodes"][39][0] = Value::String(p.to_string())
    });
    assert_invalid_data(read_vectors::<S>(&path), "path element p");
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn committed_vectors_check() { super::committed_vectors_check::<$S>() }
            #[test] fn supplement_checks() { super::supplement_checks::<$S>() }
            #[test] fn regeneration_is_byte_identical() { super::regeneration_is_byte_identical::<$S>() }
            #[test] fn element_not_below_p_rejected() { super::element_not_below_p_rejected::<$S>() }
        }
    )*};
}

suite_tests! {
    gl_p2 => GlP2,
    gl_rpo => GlRpo,
    kb_p2 => KbP2,
    kb_rpo => KbRpo,
    gl_rpo_p2 => GlRpoP2,
    kb_rpo_p2 => KbRpoP2,
}

// ---------------------------------------------------------------- suite mixing

/// A mixed suite `M` reads its RPO parent `R`'s committed vectors (no copy
/// of its own): the same instances and outputs, which `M`'s checkers
/// reproduce, and the same generated vectors; its reader refuses the files
/// of the field's Poseidon2 suite `P2`.
fn reads_the_parent_vectors<M: Suite, R: Suite<F = M::F>, P2: Suite<F = M::F>>() {
    assert_eq!(committed::<M>(), committed::<R>());
    assert!(
        !Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../vectors")
            .join(M::NAME)
            .exists(),
        "{}: no vectors of its own",
        M::NAME
    );
    let m = read_vectors::<M>(&committed::<R>()).expect("the parent's vectors");
    let r = read_vectors::<R>(&committed::<R>()).expect("vectors");
    assert_eq!(m, r);
    assert_eq!(generate::<M>(SEED), r);
    assert_eq!(
        check_pol::<M>(&m.pol.public, &m.pol.witness),
        Ok(r.pol.outputs.clone())
    );
    assert_eq!(
        check_transfer::<M>(&m.transfer.public, &m.transfer.witness),
        Ok(r.transfer.outputs.clone())
    );
    for (case, expected) in m.poq.iter().zip(&r.poq) {
        assert_eq!(
            check_poq::<M>(&case.public, &case.witness),
            Ok(expected.outputs.clone())
        );
    }
    assert_invalid_data(
        read_vectors::<M>(&committed::<P2>()),
        &format!("{} read as {}", P2::NAME, M::NAME),
    );
}

#[test]
fn mixed_suites_read_the_parent_vectors() {
    reads_the_parent_vectors::<GlRpoP2, GlRpo, GlP2>();
    reads_the_parent_vectors::<KbRpoP2, KbRpo, KbP2>();
}

/// The `gl-p2` vectors checked as `gl-rpo` (same field,
/// other permutation) fail every relation.
#[test]
fn gl_p2_vectors_fail_as_gl_rpo() {
    let v = read_vectors::<GlP2>(&committed::<GlP2>()).unwrap();
    assert!(check_pol::<GlRpo>(&v.pol.public, &v.pol.witness).is_err());
    assert!(check_transfer::<GlRpo>(&v.transfer.public, &v.transfer.witness).is_err());
    for case in &v.poq {
        assert!(check_poq::<GlRpo>(&case.public, &case.witness).is_err());
    }
    // And the reader of one suite refuses the files of another.
    assert_invalid_data(
        read_vectors::<GlRpo>(&committed::<GlP2>()),
        "gl-p2 read as gl-rpo",
    );
    assert_invalid_data(
        read_vectors::<KbP2>(&committed::<KbRpo>()),
        "kb-rpo read as kb-p2",
    );
}

/// The suites have distinct vectors: same seed, other digests.
#[test]
fn suites_have_distinct_vectors() {
    let gl_p2 = read_vectors::<GlP2>(&committed::<GlP2>()).unwrap();
    let gl_rpo = read_vectors::<GlRpo>(&committed::<GlRpo>()).unwrap();
    assert_ne!(gl_p2.pol.outputs, gl_rpo.pol.outputs);
    assert_ne!(gl_p2.poq[0].outputs, gl_rpo.poq[0].outputs);
}

// ---------------------------------------------------------------- format

/// The file format: canonical decimal strings only, known keys only, the
/// counts and the order of the cases.
#[test]
fn malformed_files_rejected() {
    type S = KbP2;
    type Edit = fn(&mut Value);
    let cases: [(&str, &str, Edit); 9] = [
        ("leading-zero", "pol.json", |v| {
            v["cases"][0]["witness"]["nonce"][0] = Value::String("01".into())
        }),
        ("number", "pol.json", |v| {
            v["cases"][0]["witness"]["nonce"][0] = Value::from(1u32)
        }),
        ("sign", "pol.json", |v| {
            v["cases"][0]["public"]["slot"] = Value::String("+1".into())
        }),
        ("unknown-key", "transfer.json", |v| {
            v["cases"][0]["public"]["extra"] = Value::Bool(true)
        }),
        ("missing-key", "transfer.json", |v| {
            v["cases"][0]["witness"]
                .as_object_mut()
                .unwrap()
                .remove("nonce_randomness");
        }),
        ("short-hex", "transfer.json", |v| {
            v["cases"][0]["public"]["msg"] = Value::String("00".into())
        }),
        ("u32-overflow", "poq.json", |v| {
            v["cases"][0]["public"]["core_quota"] = Value::String("4294967296".into())
        }),
        ("role-order", "poq.json", |v| {
            v["cases"].as_array_mut().unwrap().swap(0, 1)
        }),
        ("seed", "poq.json", |v| {
            v["seed"] = Value::String("2".into())
        }),
    ];
    for (name, file, edit) in cases {
        let dir = edited::<S>(&format!("malformed-{name}"), file, edit);
        assert_invalid_data(read_vectors::<S>(&dir), name);
    }
}

/// A KoalaBear element is written as its canonical integer, not its
/// Montgomery form (Plonky3's serde of the element): the strings of the
/// committed file are the canonical integers of the generated elements.
#[test]
fn committed_elements_are_canonical() {
    let generated = generate::<KbP2>(SEED);
    let text = fs::read_to_string(committed::<KbP2>().join("pol.json")).unwrap();
    let json: Value = serde_json::from_str(&text).unwrap();
    let written: Vec<u64> = json["cases"][0]["witness"]["nonce"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap().parse().unwrap())
        .collect();
    let canonical: Vec<u64> = generated
        .pol
        .witness
        .nonce
        .0
        .iter()
        .map(|x| x.as_canonical_u64())
        .collect();
    assert_eq!(written, canonical);
    // The serde of `Digest` writes the same canonical strings.
    assert_eq!(
        serde_json::to_value(&generated.pol.witness.nonce).unwrap(),
        json["cases"][0]["witness"]["nonce"]
    );
}
