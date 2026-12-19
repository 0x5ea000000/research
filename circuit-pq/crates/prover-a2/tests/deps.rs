//! A2's Plonky3 dependencies (spec §13.1): Plonky3 stays unpatched at the
//! workspace's one revision, A2 depends on the crates listed here and no
//! other, and of `p3-batch-stark` it calls only `prover::quotient_values`
//! and the constraint folders of its `folder` module (neither Plonky3's
//! batch prover and verifier nor its hiding PCS).

use std::fs;
use std::path::{Path, PathBuf};

/// The Plonky3 crates A2 depends on.
const PLONKY3: &[&str] = &[
    "p3-air",
    "p3-batch-stark",
    "p3-challenger",
    "p3-commit",
    "p3-dft",
    "p3-field",
    "p3-fri",
    "p3-lookup",
    "p3-matrix",
    "p3-maybe-rayon",
    "p3-merkle-tree",
    "p3-uni-stark",
];

/// The items of `p3-batch-stark` A2's sources may name.
const BATCH_STARK_ITEMS: &[&str] = &["prover::quotient_values", "folder::"];

/// Plonky3 items A2 never names: the batch STARK's prover, verifier and
/// transcript, the hiding PCS.
const FORBIDDEN: &[&str] = &[
    "prove_batch",
    "verify_batch",
    "BatchProverTranscript",
    "BatchVerifierTranscript",
    "HidingFriPcs",
];

/// Whether A2's sources may name `p3_batch_stark::<item>`.
fn allowed(item: &str) -> bool {
    BATCH_STARK_ITEMS.iter().any(|p| item.starts_with(p))
}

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
            continue;
        }
        if !in_section || line.is_empty() || line.starts_with('#') {
            continue;
        }
        let name = line
            .split(['=', '.', ' '])
            .next()
            .expect("a dependency line");
        out.push(name.to_owned());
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

#[test]
fn plonky3_dependencies_pinned() {
    let manifest = fs::read_to_string(crate_dir().join("Cargo.toml")).expect("manifest");
    let mut p3: Vec<String> = section_deps(&manifest, "dependencies")
        .into_iter()
        .filter(|d| d.starts_with("p3-"))
        .collect();
    p3.sort();
    assert_eq!(p3, PLONKY3, "A2's Plonky3 dependencies");

    // One unpatched revision for the workspace.
    let workspace =
        fs::read_to_string(crate_dir().join("../../Cargo.toml")).expect("workspace manifest");
    assert!(
        !workspace
            .lines()
            .any(|l| l.trim_start().starts_with("[patch")),
        "Plonky3 is not patched"
    );
    for line in workspace.lines().filter(|l| l.starts_with("p3-")) {
        assert!(
            line.contains("git = \"https://github.com/Plonky3/Plonky3\"")
                && line.contains("rev = \"0d803737b681774186cd283b1fd2d8e493655c82\""),
            "{line}: Plonky3 at the pinned revision"
        );
    }
}

#[test]
fn batch_stark_only_for_quotient_values_and_folders() {
    let mut files = Vec::new();
    rust_files(&crate_dir().join("src"), &mut files);
    assert!(!files.is_empty());
    let mut uses = 0;
    for file in files {
        let src = fs::read_to_string(&file).expect("source");
        let name = file.display();
        for (i, _) in src.match_indices("p3_batch_stark") {
            let rest = &src[i + "p3_batch_stark".len()..];
            let item = rest
                .strip_prefix("::")
                .unwrap_or_else(|| panic!("{name}: `p3_batch_stark` not followed by a path"));
            assert!(
                allowed(item),
                "{name}: p3_batch_stark::{}",
                item.lines().next().unwrap_or_default()
            );
            uses += 1;
        }
        for item in FORBIDDEN {
            assert!(!src.contains(item), "{name}: names {item}");
        }
    }
    assert!(uses > 0, "the scan sees the quotient's uses");
}

/// The scan's predicate refuses what it must.
#[test]
fn scan_catches_other_items() {
    assert!(allowed("prover::quotient_values"));
    assert!(allowed("folder::VerifierConstraintFolderWithLookups"));
    assert!(!allowed("prover::prove_batch"));
    assert!(!allowed("verifier::verify_batch"));
    assert!(!allowed("{folder, prover}"));
    assert!(!allowed("BatchProof"));
}
