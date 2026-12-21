//! C's dependencies: from Plonky3 only crates prover B uses, unpatched at the
//! workspace's revision, never a protocol crate; from prover A's crate only
//! the generators and their entropy, statement IDs, the binding's layout and
//! the byte-input error; the test hooks behind a feature that is off by
//! default; and never the calculator, whose figures C's lengths are compared
//! with (`tests/config.rs`).

use std::fs;
use std::path::{Path, PathBuf};

/// The Plonky3 crates prover B's sources may use (`crates/prover-b/tests/deps.rs`).
const PERMITTED: &[&str] = &[
    "p3-field",
    "p3-goldilocks",
    "p3-koala-bear",
    "p3-poseidon2",
    "p3-symmetric",
    "p3-dft",
    "p3-matrix",
    "p3-air",
    "p3-lookup",
];

/// What C takes from `pq_prover`.
const PQ_PROVER_ITEMS: &[&str] = &[
    "BulkRng",
    "ByteInputsError",
    "ProofRng",
    "StatementId",
    "binding_elems",
    "os_entropy",
];

fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The dependency names of the `[section]` of `manifest`.
fn section_deps(manifest: &str, section: &str) -> Vec<String> {
    let mut in_section = false;
    let mut out = Vec::new();
    for line in manifest.lines() {
        let line = line.trim();
        if line.starts_with('[') {
            in_section = line == format!("[{section}]");
        } else if in_section && !line.is_empty() && !line.starts_with('#') {
            let name = line.split(['=', '.', ' ']).next().expect("a dependency");
            out.push(name.to_owned());
        }
    }
    out
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("source directory") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// The identifiers of `src` that start with `prefix`.
fn idents<'a>(src: &'a str, prefix: &str) -> Vec<&'a str> {
    src.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|w| w.starts_with(prefix))
        .collect()
}

/// The items `src` takes from `pq_prover` (not `pq_prover_b`): the path
/// after each occurrence, a `{…}` group split at its commas.
fn pq_prover_items(src: &str) -> Vec<String> {
    let mut out = Vec::new();
    for (i, _) in src.match_indices("pq_prover") {
        let rest = &src[i + "pq_prover".len()..];
        if rest.starts_with('_') {
            continue;
        }
        let path = rest.strip_prefix("::").unwrap_or("(not a path)");
        let items = match path.strip_prefix('{') {
            Some(group) => group.split('}').next().unwrap_or(""),
            None => path
                .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
                .next()
                .unwrap_or(""),
        };
        out.extend(items.split(',').map(|s| s.trim().to_owned()));
    }
    out
}

/// What of `src` C's sources may not name.
fn refused(src: &str) -> Vec<String> {
    let mut out: Vec<String> = idents(src, "p3_")
        .into_iter()
        .filter(|w| !PERMITTED.contains(&w.replace('_', "-").as_str()))
        .map(str::to_owned)
        .collect();
    out.extend(idents(src, "pq_security").into_iter().map(str::to_owned));
    out.extend(
        pq_prover_items(src)
            .into_iter()
            .filter(|i| !PQ_PROVER_ITEMS.contains(&i.as_str()))
            .map(|i| format!("pq_prover::{i}")),
    );
    out
}

#[test]
fn only_the_plonky3_crates_of_prover_b() {
    let manifest = fs::read_to_string(crate_dir().join("Cargo.toml")).expect("manifest");
    let deps = section_deps(&manifest, "dependencies");
    assert!(deps.contains(&"p3-field".to_owned()), "the scan sees them");
    for d in deps.iter().filter(|d| d.starts_with("p3-")) {
        assert!(PERMITTED.contains(&d.as_str()), "{d} is not permitted");
    }
    assert!(
        !deps.contains(&"pq-security".to_owned()),
        "C computes its lengths from the specification, not with the calculator"
    );
    assert!(!manifest.contains("package ="), "no renamed dependency");
    let workspace =
        fs::read_to_string(crate_dir().join("../../Cargo.toml")).expect("workspace manifest");
    assert!(
        !workspace
            .lines()
            .any(|l| l.trim_start().starts_with("[patch")),
        "Plonky3 is not patched"
    );
}

/// The test entry points are a feature of their own, which the default
/// features leave out.
#[test]
fn test_hooks_are_off_by_default() {
    let manifest = fs::read_to_string(crate_dir().join("Cargo.toml")).expect("manifest");
    let lines: Vec<&str> = manifest.lines().collect();
    assert!(lines.contains(&"default = [\"parallel\"]"));
    assert!(lines.contains(&"parallel = [\"dep:rayon\", \"pq-prover-b/parallel\"]"));
    assert!(lines.contains(&"test-config = [\"pq-prover-b/log\", \"pq-prover-b/program\"]"));
}

#[test]
fn sources_name_nothing_refused() {
    let mut files = Vec::new();
    rust_files(&crate_dir().join("src"), &mut files);
    let mut uses = 0;
    for file in files {
        let src = fs::read_to_string(&file).expect("source");
        uses += idents(&src, "p3_").len();
        assert_eq!(refused(&src), Vec::<String>::new(), "{}", file.display());
    }
    assert!(uses > 0, "the scan sees C's uses of p3_field");
}

#[test]
fn the_scan_catches_what_it_must() {
    assert!(refused("use p3_field::Field; use pq_prover::{BulkRng, ProofRng};").is_empty());
    assert!(refused("use pq_prover_b::merkle::commit;").is_empty());
    assert_eq!(refused("use p3_whir::pcs;"), ["p3_whir"]);
    assert_eq!(refused("p3_fri::verify(x)"), ["p3_fri"]);
    assert_eq!(refused("use pq_security::prover_c;"), ["pq_security"]);
    assert_eq!(
        refused("use pq_prover::{ProofRng, ZkPrepared};"),
        ["pq_prover::ZkPrepared"]
    );
    assert_eq!(refused("use pq_prover::*;").len(), 1);
    assert_eq!(refused("use pq_prover as a;").len(), 1);
}
