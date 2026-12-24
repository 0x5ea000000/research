//! The published files carry no reference to unpublished material.
//!
//! `published_files_carry_no_internal_references` walks the files this
//! repository publishes (`crates/`, `vectors/`, `scripts/`, the Cargo
//! manifests and lock file, `docs/benchmarks/`, `README.md`,
//! `spec/pq-statements.md` and `spec/prover-d.md`) and fails on:
//!
//! - the names of the tools that helped write them;
//! - home and temporary directory paths;
//! - the paths of the internal documents (the design notes, the working
//!   notes and the security panel's files);
//! - working labels: numbered work items, review items and their tables,
//!   an `R` and a number in parentheses, and one of the capitals of
//!   internal finding and plan identifiers (`C`, `D`, `E`, `F`, `H`, `I`,
//!   `L`, `M`, `N`, `O`, `P`, `Q`, `S`, `T`, `V`, `Z`) followed by a number;
//! - "review §x" that does not say which review: the published convention
//!   is "security review §x" (README), or "statement-layer review §x".
//!   Comment markers are stripped and lines joined first, so a citation
//!   broken over two comment lines reads as one.
//!
//! Labels the published files define or use for their own purposes are
//! listed with their reason: the labels the spec defines, which any
//! published file may cite (ZKTransfer's, PoL's and PoQ's constraints, the
//! circuit obligations and their negative tests, the salt rule), in
//! [`SPEC_LABELS`]; the rest (the spec's permutation-input classes of §1.5,
//! its assumptions of §11.3, its Lagrange selectors, Rust type parameters),
//! file by file, in [`ALLOWED`]. An entry that no longer exempts anything
//! fails the test, and so does a spec label the spec no longer carries, so
//! neither list can go stale.
//!
//! This file is not scanned: it spells the patterns out, built from
//! fragments so that it holds none of them itself.

use std::fs;
use std::path::{Path, PathBuf};

/// A label of the shape `X12` (or `(X12)`) that a published file may carry.
struct Allowed {
    /// The file, relative to the repository root.
    path: &'static str,
    letter: char,
    numbers: &'static [u32],
    /// Whether the label is written in parentheses, `(X12)`.
    parenthesized: bool,
    reason: &'static str,
}

const ALLOWED: &[Allowed] = &[
    Allowed {
        path: "spec/pq-statements.md",
        letter: 'S',
        numbers: &[1, 2, 3],
        parenthesized: false,
        reason: "§1.5's classes of statement permutation inputs",
    },
    Allowed {
        path: "spec/pq-statements.md",
        letter: 'R',
        numbers: &[2, 3],
        parenthesized: true,
        reason: "§11.3's privacy assumptions, cited from §11.2 and §11.4",
    },
    Allowed {
        path: "spec/pq-statements.md",
        letter: 'L',
        numbers: &[1, 2],
        parenthesized: false,
        reason: "§8.4's Lagrange selector polynomials of the circom source",
    },
    Allowed {
        path: "crates/prover/tests/proof_hash.rs",
        letter: 'S',
        numbers: &[1, 2],
        parenthesized: false,
        reason: "cites §1.5's classes of statement permutation inputs",
    },
    Allowed {
        path: "crates/prover-b/tests/encode.rs",
        letter: 'E',
        numbers: &[1, 2],
        parenthesized: false,
        reason: "Rust type parameters (two extension fields)",
    },
    Allowed {
        path: "crates/prover-b/tests/negative.rs",
        letter: 'S',
        numbers: &[2],
        parenthesized: false,
        reason: "a Rust type parameter (the other suite of the field)",
    },
    Allowed {
        path: "crates/prover-b/tests/transcript.rs",
        letter: 'S',
        numbers: &[2],
        parenthesized: false,
        reason: "a Rust type parameter (the other suite of the field)",
    },
];

/// A family of labels the spec defines, which any published file may cite
/// (in parentheses or not). Numbers outside `numbers` are still caught.
struct SpecLabel {
    letter: char,
    numbers: &'static [u32],
    reason: &'static str,
}

const SPEC_LABELS: &[SpecLabel] = &[
    SpecLabel {
        letter: 'C',
        numbers: &[1, 2, 3, 4, 5],
        reason: "§6.5's ZKTransfer constraints",
    },
    SpecLabel {
        letter: 'P',
        numbers: &[0, 1, 2, 3, 4, 5],
        reason: "§7.5's PoL constraints; `P2` is also §1.5's Poseidon2 permutation",
    },
    SpecLabel {
        letter: 'Q',
        numbers: &[0, 1, 2, 3, 4, 5],
        reason: "§8.5's PoQ constraints",
    },
    SpecLabel {
        letter: 'O',
        numbers: &[1, 2, 3, 4, 5, 6],
        reason: "§2.6's circuit obligations",
    },
    SpecLabel {
        letter: 'N',
        numbers: &[1, 2, 3, 4, 5, 6],
        reason: "§2.6's negative tests of the obligations",
    },
    SpecLabel {
        letter: 'D',
        numbers: &[4],
        reason: "the salt rule of §1.5 and §12.6",
    },
    SpecLabel {
        letter: 'M',
        numbers: &[31],
        reason: "the field in the name RPO-M31 (eprint 2024/1635), §1.1",
    },
];

/// The repository root.
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("repository root")
}

/// Every published file, relative to the root.
fn published() -> Vec<String> {
    let root = root();
    let mut out = Vec::new();
    for top in ["crates", "vectors", "scripts", "docs/benchmarks"] {
        walk(&root, &root.join(top), &mut out);
    }
    for file in [
        "Cargo.toml",
        "Cargo.lock",
        "README.md",
        "spec/pq-statements.md",
        "spec/prover-d.md",
    ] {
        assert!(root.join(file).is_file(), "{file} missing");
        out.push(file.to_string());
    }
    out.sort();
    out
}

fn walk(root: &Path, dir: &Path, out: &mut Vec<String>) {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.expect("directory entry").path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.starts_with('.') || name == "target" || name == "__pycache__" {
            continue;
        }
        if path.is_dir() {
            walk(root, &path, out);
        } else {
            let rel = path.strip_prefix(root).expect("under the root");
            out.push(rel.to_string_lossy().replace('\\', "/"));
        }
    }
}

/// A finding: the file, the line (1-based) and what was found.
#[derive(Debug)]
struct Hit {
    path: String,
    line: usize,
    what: String,
}

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// The fixed phrases, matched without regard to case.
fn phrases() -> Vec<String> {
    let parts: &[&[&str]] = &[
        // Tool names.
        &["cla", "ude"],
        &["anthr", "opic"],
        &["sub", "agent"],
        &["super", "powers"],
        // Home and temporary paths.
        &["/ho", "me/"],
        &["/t", "mp/"],
        &["~/", "save"],
        // Internal documents.
        &["docs/", "plans"],
        &["docs/", "security"],
        &["docs/", "design"],
        // Working labels.
        &["hand", "over"],
        &["rul", "ing"],
        &["close", "-out"],
        &["review ", "focus"],
        &["Review ", "rows"],
        &["| Review", " |"],
    ];
    parts.iter().map(|p| p.concat().to_lowercase()).collect()
}

/// The labels of one line, as `(letter, number, parenthesized)`: an `R`
/// and a number in parentheses, and one of the capitals of internal finding
/// identifiers followed by a number (word boundaries on both sides, in
/// parentheses or not). The spec's own parenthesized labels of other
/// letters (§2.6, §6, §12) are not working labels.
fn labels(line: &str) -> Vec<(char, u32, bool)> {
    let chars: Vec<char> = line.chars().collect();
    let mut out = Vec::new();
    for i in 0..chars.len() {
        let c = chars[i];
        if !c.is_ascii_uppercase() || (i > 0 && is_word(chars[i - 1])) {
            continue;
        }
        let digits: String = chars[i + 1..]
            .iter()
            .take_while(|d| d.is_ascii_digit())
            .collect();
        if digits.is_empty() {
            continue;
        }
        let end = i + 1 + digits.len();
        if chars.get(end).is_some_and(|&n| is_word(n)) {
            continue;
        }
        let number = digits.parse().expect("digits");
        let paren = i > 0 && chars[i - 1] == '(' && chars.get(end) == Some(&')');
        if c == 'R' && paren {
            out.push((c, number, true));
        } else if "CDEFHILMNOPQSTVZ".contains(c) {
            out.push((c, number, false));
        }
    }
    out
}

/// Whether the spec carries the label `letter` `number`, alone or as the
/// head of a lettered item (`X1a`, `X1b`, …).
fn spec_carries(spec: &str, letter: char, number: u32) -> bool {
    let label = format!("{letter}{number}");
    spec.match_indices(label.as_str()).any(|(i, _)| {
        let before = spec[..i].chars().next_back();
        let after = spec[i + label.len()..].chars().next();
        !before.is_some_and(is_word)
            && !after.is_some_and(|c| c.is_ascii_digit() || c.is_ascii_uppercase() || c == '_')
    })
}

/// A numbered work item: `plan 3`, `Plan-3`, `plan3`, `Task 3`.
fn work_item(line: &str) -> Option<&'static str> {
    let bytes = line.as_bytes();
    let digit_at = |i: usize| bytes.get(i).is_some_and(u8::is_ascii_digit);
    for (i, _) in line.match_indices("lan") {
        if i == 0 || !matches!(bytes[i - 1], b'p' | b'P') {
            continue;
        }
        let after = i + 3;
        if digit_at(after) || (matches!(bytes.get(after), Some(b' ' | b'-')) && digit_at(after + 1))
        {
            return Some("a numbered plan");
        }
    }
    let task = ["Ta", "sk "].concat();
    for (i, _) in line.match_indices(task.as_str()) {
        if digit_at(i + task.len()) {
            return Some("a numbered task");
        }
    }
    None
}

/// "review §" not preceded by "security " or "statement-layer ", in the
/// text with comment markers stripped and lines joined.
fn bare_review_citations(text: &str) -> Vec<usize> {
    let mut joined = String::new();
    // The line (1-based) at each byte offset where a line starts.
    let mut starts = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let mut l = line.trim_start();
        for marker in ["//!", "///", "//"] {
            if let Some(rest) = l.strip_prefix(marker) {
                l = rest;
                break;
            }
        }
        starts.push((joined.len(), n + 1));
        joined.push_str(l.trim());
        joined.push(' ');
    }
    let line_of = |offset: usize| {
        starts
            .iter()
            .rev()
            .find(|(start, _)| *start <= offset)
            .map_or(1, |&(_, n)| n)
    };
    let lower = joined.to_lowercase();
    let mut out = Vec::new();
    for (i, _) in lower.match_indices("review §") {
        let before = &lower[..i];
        if !(before.ends_with("security ") || before.ends_with("statement-layer ")) {
            out.push(line_of(i));
        }
    }
    out
}

#[test]
fn published_files_carry_no_internal_references() {
    let root = root();
    let files = published();
    assert!(
        files.len() > 150,
        "only {} published files found",
        files.len()
    );
    let this = "crates/bench/tests/hygiene.rs";
    assert!(files.iter().any(|f| f == this));
    let phrases = phrases();
    let mut hits = Vec::new();
    let mut used = vec![false; ALLOWED.len()];
    let mut spec_used = vec![false; SPEC_LABELS.len()];
    for path in files.iter().filter(|f| *f != this) {
        let bytes = fs::read(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
        let text = String::from_utf8_lossy(&bytes);
        for (n, line) in text.lines().enumerate() {
            let hit = |what: String| Hit {
                path: path.clone(),
                line: n + 1,
                what,
            };
            let lower = line.to_lowercase();
            for p in &phrases {
                if lower.contains(p.as_str()) {
                    hits.push(hit(format!("the phrase {p:?}")));
                }
            }
            if let Some(what) = work_item(line) {
                hits.push(hit(what.to_string()));
            }
            for (letter, number, paren) in labels(line) {
                let spec = SPEC_LABELS
                    .iter()
                    .position(|a| a.letter == letter && a.numbers.contains(&number));
                if let Some(k) = spec {
                    spec_used[k] = true;
                    continue;
                }
                let allowed = ALLOWED.iter().position(|a| {
                    a.path == path
                        && a.letter == letter
                        && a.parenthesized == paren
                        && a.numbers.contains(&number)
                });
                match allowed {
                    Some(k) => used[k] = true,
                    None if paren => hits.push(hit(format!("the label ({letter}{number})"))),
                    None => hits.push(hit(format!("the label {letter}{number}"))),
                }
            }
        }
        for line in bare_review_citations(&text) {
            hits.push(Hit {
                path: path.clone(),
                line,
                what: "\"review §\" without \"security\" or \"statement-layer\"".to_string(),
            });
        }
    }
    let mut stale: Vec<String> = ALLOWED
        .iter()
        .zip(&used)
        .filter(|(_, u)| !**u)
        .map(|(a, _)| format!("{} {}{:?} ({})", a.path, a.letter, a.numbers, a.reason))
        .collect();
    stale.extend(
        SPEC_LABELS
            .iter()
            .zip(&spec_used)
            .filter(|(_, u)| !**u)
            .map(|(a, _)| format!("any file {}{:?} ({})", a.letter, a.numbers, a.reason)),
    );
    let spec = fs::read_to_string(root.join("spec/pq-statements.md")).expect("the spec");
    for a in SPEC_LABELS {
        for n in a.numbers {
            if !spec_carries(&spec, a.letter, *n) {
                stale.push(format!("{}{n}: not in the spec ({})", a.letter, a.reason));
            }
        }
    }
    let report: Vec<String> = hits
        .iter()
        .map(|h| format!("{}:{}: {}", h.path, h.line, h.what))
        .collect();
    assert!(
        report.is_empty(),
        "internal references in published files:\n{}",
        report.join("\n")
    );
    assert!(
        stale.is_empty(),
        "allowlist entries that exempt nothing:\n{}",
        stale.join("\n")
    );
}

#[test]
fn the_matchers_find_what_they_name() {
    // Built from fragments, as everywhere in this file.
    let line = format!("as ({}2) says, {}3 and {}12.", 'R', 'F', 'T');
    assert_eq!(
        labels(&line),
        [('R', 2, true), ('F', 3, false), ('T', 12, false)]
    );
    let line = format!("GL3 KB5 0x{f}2 x_{s}1 {s}1a A1 (r2)", f = 'F', s = 'S');
    assert!(labels(&line).is_empty());
    let line = format!("{}17, {}6 ({}2) {}5 {}3 {}4", 'C', 'P', 'I', 'M', 'Q', 'D');
    assert_eq!(
        labels(&line),
        [
            ('C', 17, false),
            ('P', 6, false),
            ('I', 2, false),
            ('M', 5, false),
            ('Q', 3, false),
            ('D', 4, false)
        ]
    );
    let (p, cap) = (["pl", "an"].concat(), ["Pl", "an"].concat());
    assert!(work_item(&format!("see {p} 3b")).is_some());
    assert!(work_item(&format!("the {cap}-2 notes")).is_some());
    assert!(work_item(&format!("{p}3")).is_some());
    assert!(work_item(&["Ta", "sk 4 of"].concat()).is_some());
    assert!(work_item("RepinPlan, an explanation 2, planar 3").is_none());
    let text =
        "//! the security\n//! review §4.8: rate\n// review §6B\n/// statement-layer review §3";
    assert_eq!(bare_review_citations(text), [3]);
}
