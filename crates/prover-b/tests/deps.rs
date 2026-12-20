//! The dependency rule of prover B: B's own code implements everything from
//! the arithmetization to Fiat–Shamir (Merkle tree, transcript, LogUp,
//! quotient, PCS, IOPP), and takes from Plonky3 only fields, permutations,
//! FFTs, matrices, the AIR builder traits and the symbolic interaction types.
//! Beside them B takes KB⁶'s arithmetic (`Kb6`) from our own `pq-field`, which
//! holds a field and no protocol.
//!
//! [`src_imports_only_permitted_plonky3`] scans every `crates/prover-b/src`
//! file and the crate's `Cargo.toml`:
//!
//! - **Plonky3.** A `p3_*` path names one of [`PERMITTED_P3`]; never a
//!   protocol crate ([`PROTOCOL_P3`]). `p3_dft` appears only in `src/ntt.rs`
//!   (the FFT wrapper). From `p3_symmetric` only `Permutation` and
//!   `CryptographicPermutation`. From `p3_lookup` only the builder traits and
//!   the symbolic interaction types ([`LOOKUP_ITEMS`]), never `logup`,
//!   `LogUpGadget` or the lookup protocol. From `p3_matrix` and `p3_air`
//!   only the items `src/` uses ([`MATRIX_ITEMS`], [`AIR_ITEMS`]: the matrix
//!   trait, the row-major matrix, bit reversal, the AIR builder traits).
//! - **Back doors through prover A's crates** (B depends on `pq-circuit` and
//!   `pq-prover`, which expose Plonky3's protocol). From `pq_prover` only
//!   [`PQ_PROVER_ITEMS`] (randomness, statement IDs, the circuit digest), so
//!   never `ProofChallenger` or `ZkPrepared`. From `pq_circuit` never
//!   `Prepared`, `prove`, `suite_config`, `CircuitConfig` or `Proof`, nor the
//!   other entry points into A's protocol ([`pq_circuit_forbidden`]). From
//!   `pq_air` never the Plonky3 configurations (`config`, `costs`).
//! - **Manifest.** Every `p3-*` dependency (normal, dev, build, target and
//!   renamed through `package = …`) is a permitted crate, and no `p3-*` or
//!   `pq-*` crate is renamed (`pqc = { package = "pq-circuit" }` would hide
//!   `pqc::Prepared`), neither in this manifest nor in the root
//!   `[workspace.dependencies]` that `name.workspace = true` inherits. Keys,
//!   table headers and `package` values are read in both of TOML's string
//!   forms (`"…"` and the literal `'…'`).
//!
//! The scanner tokenizes the source (comments, strings and character
//! literals are skipped), expands `use` trees (groups `a::{b, c::{d}}`,
//! `self`, globs, renames with `as`) and checks every path, fully qualified
//! (`::pq_circuit::Prepared`, `crate::x::pq_circuit::Prepared`) or not,
//! through generic arguments (a turbofish `pq_circuit::Circuit::<S>::prove`,
//! a qualified path `<pq_circuit::Circuit<S>>::prove` or `<X as
//! p3_commit::Pcs<…>>::open`: the segments after the arguments belong to
//! the path). Every
//! name a `use` or a `type` alias brings from a guarded path (`use
//! pq_circuit::statements as st;`, `use pq_circuit::statements;`, `type D =
//! p3_dft::…;`) is expanded crate-wide and at any position of a path, so a
//! re-export through modules (`crate::a::st::…`, `a::inner::statements::…`)
//! is checked as `pq_circuit::statements::…`; a name imported under several
//! targets (in several files) keeps them all and is checked against each;
//! the names are collected until nothing changes, so an alias chain
//! resolves whatever the file order.
//! `p3_dft` never leaves `ntt.rs`: a `pub` re-export of it (`pub use`,
//! `pub(crate) use`, `pub type`) is refused, in `ntt.rs` too, and a use of
//! such a re-export elsewhere is caught as well.
//! Renaming a guarded crate itself (`use pq_circuit as c;`, `extern crate
//! p3_lookup as l;`) and glob imports from a guarded crate (`use
//! pq_circuit::*;`) are refused, since they would hide the names checked.
//! [`scanner_catches_back_doors`] and the tests after it pin each of these
//! forms. [`bext_sealed_to_the_five_extensions`] checks that `BExt` is
//! sealed and implemented for GL³, GL⁵, KB⁵, KB⁶ and KB⁸ only.
//!
//! Limits (what the scan cannot see):
//!
//! - method calls are not paths: `circuit.prove(&config, …)` on an allowed
//!   type is invisible. It needs one of A's configurations, which B cannot
//!   name (`suite_config`, `CircuitConfig`, `pq_air::config` and the
//!   protocol crates are all refused), so the scan closes it indirectly;
//! - paths built by macros (`paste!`, `concat_idents!`) and code pulled from
//!   outside `src/` are out of reach: `include!` and `#[path = …]` are
//!   refused, and a `build.rs` is refused outright;
//! - an identifier that merely starts with `p3_` (a local variable) is read
//!   as a crate name: a false positive, never a miss;
//! - type inference: a value of a forbidden type reached through an allowed
//!   function is not named, so not seen. No allowed item returns one today
//!   (`ntt.rs` returns `Mat` only, never a `p3_dft` value);
//! - names are crate-wide, not scoped: a module of B that shares a name with
//!   an imported guarded module (B's own `statements` and an imported
//!   `pq_circuit::statements`) is read as the guarded one. A false positive,
//!   never a miss; import the guarded module under another name.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// The Plonky3 crates B's `src/` may use (the fields, the
/// permutations, FFTs and matrices, and the AIR and lookup builder traits).
const PERMITTED_P3: &[&str] = &[
    "p3_field",
    "p3_goldilocks",
    "p3_koala_bear",
    "p3_poseidon2",
    "p3_symmetric",
    "p3_dft",
    "p3_matrix",
    "p3_air",
    "p3_lookup",
];

/// Plonky3's protocol crates: named explicitly so that the message says why.
const PROTOCOL_P3: &[&str] = &[
    "p3_fri",
    "p3_commit",
    "p3_merkle_tree",
    "p3_challenger",
    "p3_uni_stark",
    "p3_batch_stark",
    "p3_stir",
    "p3_whir",
    "p3_sumcheck",
];

/// The only file that may use `p3_dft` (FFTs only, through one
/// wrapper).
const DFT_FILE: &str = "ntt.rs";

/// What B takes from `p3_symmetric`.
const SYMMETRIC_ITEMS: &[&str] = &["Permutation", "CryptographicPermutation"];

/// What B takes from `p3_lookup`: the builder traits and the symbolic
/// interaction types, at the crate root or in `p3_lookup::symbolic`.
const LOOKUP_ITEMS: &[&str] = &[
    "InteractionBuilder",
    "IndexedLookupBuilder",
    "InteractionSymbolicBuilder",
    "SymbolicInteraction",
    "SymbolicLocalInteraction",
    "SymbolicExclusiveInteraction",
    "SymbolicExclusiveBranch",
    "LocalTuple",
    "Count",
];

/// What B takes from `p3_matrix`: the matrix trait, the dense row-major
/// matrix and bit reversal (paths below the crate; a module on the way to
/// one of them, `p3_matrix::dense`, is allowed too).
const MATRIX_ITEMS: &[&[&str]] = &[
    &["Matrix"],
    &["dense", "RowMajorMatrix"],
    &["bitrev", "BitReversibleMatrix"],
];

/// What B takes from `p3_air`: the AIR builder traits.
const AIR_ITEMS: &[&[&str]] = &[&["Air"], &["AirBuilder"], &["BaseAir"], &["WindowAccess"]];

/// `p3_lookup` items named explicitly: Plonky3's LogUp and lookup protocol.
const LOOKUP_PROTOCOL: &[&str] = &["logup", "LogUpGadget", "protocol", "LookupProtocol"];

/// What B takes from `pq_prover`: the randomness, the statement IDs,
/// the byte-input check and the circuit digest. Nothing of A's protocol.
const PQ_PROVER_ITEMS: &[&str] = &[
    "ProofRng",
    "BulkRng",
    "os_entropy",
    "StatementId",
    "ByteInputsError",
    "circuit_digest",
];

/// `pq_air` modules that hold Plonky3 configurations (`StarkConfig`).
const PQ_AIR_FORBIDDEN: &[&str] = &["config", "costs"];

/// Guarded crates other than Plonky3's: their paths are checked.
const GUARDED_PQ: &[&str] = &["pq_prover", "pq_circuit", "pq_air"];

/// Whether a `pq_circuit` path segment reaches prover A's protocol: the
/// items of prover A's protocol (`Prepared`, `prove`, `suite_config`, `CircuitConfig`,
/// `Proof`), every other prove/verify entry point and prepared statement
/// (`prove_transfer`, `verify_poq`, `PreparedPoq`, `ProveError`, …), the
/// Keccak test configurations and the cost tables.
fn pq_circuit_forbidden(seg: &str) -> bool {
    const EXACT: &[&str] = &[
        "Prepared",
        "prove",
        "suite_config",
        "CircuitConfig",
        "Proof",
        "test_config",
        "TestConfigSuite",
        "costs",
    ];
    EXACT.contains(&seg)
        || seg.starts_with("prove")
        || seg.starts_with("verify")
        || seg.starts_with("Prove")
        || seg.starts_with("Verify")
        || seg.contains("Prepared")
}

fn is_guarded_root(seg: &str) -> bool {
    seg.starts_with("p3_") || GUARDED_PQ.contains(&seg)
}

// ---------------------------------------------------------------------------
// Tokenizer.

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    /// An identifier or keyword, and whether it was raw (`r#name`).
    Ident(String, bool),
    /// `::` or one punctuation character.
    Punct(String),
}

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The end of a string literal starting at `i` (`"…"`, `b"…"`, `c"…"`,
/// `r#"…"#`, `br"…"`, `cr#"…"#`), if one starts there.
fn string_end(b: &[char], i: usize) -> Option<usize> {
    let mut j = i;
    if j < b.len() && (b[j] == 'b' || b[j] == 'c') {
        j += 1;
    }
    let raw = j < b.len() && b[j] == 'r';
    if raw {
        j += 1;
    }
    let mut hashes = 0;
    while raw && j < b.len() && b[j] == '#' {
        hashes += 1;
        j += 1;
    }
    if j >= b.len() || b[j] != '"' {
        return None;
    }
    j += 1;
    while j < b.len() {
        if !raw && b[j] == '\\' {
            j += 2;
            continue;
        }
        if b[j] == '"' && (0..hashes).all(|h| b.get(j + 1 + h) == Some(&'#')) {
            return Some(j + 1 + hashes);
        }
        j += 1;
    }
    Some(b.len())
}

fn tokenize(src: &str) -> Vec<Tok> {
    let b: Vec<char> = src.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        let next = b.get(i + 1).copied();
        if c.is_whitespace() {
            i += 1;
        } else if c == '/' && next == Some('/') {
            while i < b.len() && b[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && next == Some('*') {
            let mut depth = 1;
            i += 2;
            while i < b.len() && depth > 0 {
                if b[i] == '/' && b.get(i + 1) == Some(&'*') {
                    depth += 1;
                    i += 2;
                } else if b[i] == '*' && b.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
        } else if let Some(end) = string_end(&b, i) {
            i = end;
        } else if c == 'b' && next == Some('\'') {
            // A byte literal: the character-literal branch reads the rest.
            i += 1;
        } else if c == '\'' {
            if next == Some('\\') {
                i += 3;
                while i < b.len() && b[i] != '\'' {
                    i += 1;
                }
                i += 1;
            } else if b.get(i + 2) == Some(&'\'') {
                i += 3;
            } else {
                // A lifetime or label.
                i += 1;
                while i < b.len() && is_ident_continue(b[i]) {
                    i += 1;
                }
            }
        } else if is_ident_start(c) {
            let raw =
                c == 'r' && next == Some('#') && b.get(i + 2).is_some_and(|&d| is_ident_start(d));
            if raw {
                i += 2;
            }
            let start = i;
            while i < b.len() && is_ident_continue(b[i]) {
                i += 1;
            }
            out.push(Tok::Ident(b[start..i].iter().collect(), raw));
        } else if c.is_ascii_digit() {
            while i < b.len() && is_ident_continue(b[i]) {
                i += 1;
            }
        } else if c == ':' && next == Some(':') {
            out.push(Tok::Punct("::".into()));
            i += 2;
        } else {
            out.push(Tok::Punct(c.to_string()));
            i += 1;
        }
    }
    out
}

fn is_punct(t: Option<&Tok>, p: &str) -> bool {
    matches!(t, Some(Tok::Punct(q)) if q == p)
}

fn ident(t: Option<&Tok>) -> Option<&str> {
    match t {
        Some(Tok::Ident(s, _)) => Some(s),
        _ => None,
    }
}

fn is_keyword(t: Option<&Tok>, kw: &str) -> bool {
    matches!(t, Some(Tok::Ident(s, false)) if s == kw)
}

// ---------------------------------------------------------------------------
// `use` trees and paths.

/// One leaf of a `use` tree.
#[derive(Clone, Debug)]
struct UseItem {
    path: Vec<String>,
    alias: Option<String>,
    glob: bool,
    /// Declared `pub` (any visibility: `pub`, `pub(crate)`, `pub(super)`).
    public: bool,
}

/// Whether the item whose keyword is `toks[i]` is declared `pub`, with or
/// without a restriction (`pub(crate)`, `pub(in …)`).
fn is_public(toks: &[Tok], i: usize) -> bool {
    let mut j = i;
    if j > 0 && is_punct(toks.get(j - 1), ")") {
        while j > 0 && !is_punct(toks.get(j - 1), "(") {
            j -= 1;
        }
        j = j.saturating_sub(1);
    }
    j > 0 && is_keyword(toks.get(j - 1), "pub")
}

/// Parses a `use` tree at `toks[*i]` under `prefix`.
fn parse_use_tree(
    toks: &[Tok],
    i: &mut usize,
    prefix: Vec<String>,
    public: bool,
    out: &mut Vec<UseItem>,
) {
    let mut path = prefix;
    if is_punct(toks.get(*i), "::") {
        *i += 1;
    }
    loop {
        match toks.get(*i) {
            Some(Tok::Punct(p)) if p == "{" => {
                *i += 1;
                while *i < toks.len() && !is_punct(toks.get(*i), "}") {
                    parse_use_tree(toks, i, path.clone(), public, out);
                    if is_punct(toks.get(*i), ",") {
                        *i += 1;
                    }
                }
                *i += 1;
                return;
            }
            Some(Tok::Punct(p)) if p == "*" => {
                *i += 1;
                out.push(UseItem {
                    path,
                    alias: None,
                    glob: true,
                    public,
                });
                return;
            }
            Some(Tok::Ident(s, raw)) => {
                // `self` in a group names the group's prefix itself.
                if !(s == "self" && !raw && !path.is_empty()) {
                    path.push(s.clone());
                }
                *i += 1;
                if is_punct(toks.get(*i), "::") {
                    *i += 1;
                    continue;
                }
                let mut alias = None;
                if is_keyword(toks.get(*i), "as") {
                    alias = ident(toks.get(*i + 1)).map(str::to_owned);
                    *i += 2;
                }
                out.push(UseItem {
                    path,
                    alias,
                    glob: false,
                    public,
                });
                return;
            }
            _ => {
                *i += 1;
                return;
            }
        }
    }
}

/// A source file, tokenized, with its `use` items and its other paths.
struct Parsed {
    /// The file's path relative to `src/`.
    name: String,
    uses: Vec<UseItem>,
    /// `extern crate a as b;` as `(a, b)`.
    extern_aliases: Vec<(String, String)>,
    paths: Vec<Vec<String>>,
    /// `include!` or `#[path = …]`.
    outside_code: bool,
}

fn parse(name: &str, src: &str) -> Parsed {
    let toks = tokenize(src);
    let mut parsed = Parsed {
        name: name.to_owned(),
        uses: Vec::new(),
        extern_aliases: Vec::new(),
        paths: Vec::new(),
        outside_code: false,
    };
    let mut i = 0;
    while i < toks.len() {
        if is_keyword(toks.get(i), "use") {
            let public = is_public(&toks, i);
            i += 1;
            parse_use_tree(&toks, &mut i, Vec::new(), public, &mut parsed.uses);
            continue;
        }
        // `type Name<…> = path…;` names `path` like `use path as Name;`.
        if is_keyword(toks.get(i), "type")
            && let Some(name) = ident(toks.get(i + 1))
        {
            let mut j = i + 2;
            while j < toks.len() && !is_punct(toks.get(j), "=") && !is_punct(toks.get(j), ";") {
                j += 1;
            }
            if is_punct(toks.get(j), "=") {
                j += 1;
                if is_punct(toks.get(j), "::") {
                    j += 1;
                }
                let mut path = Vec::new();
                while let Some(seg) = ident(toks.get(j)) {
                    path.push(seg.to_owned());
                    if !is_punct(toks.get(j + 1), "::") {
                        break;
                    }
                    j += 2;
                }
                if !path.is_empty() {
                    parsed.uses.push(UseItem {
                        path,
                        alias: Some(name.to_owned()),
                        glob: false,
                        public: is_public(&toks, i),
                    });
                }
            }
        }
        if is_keyword(toks.get(i), "extern") && is_keyword(toks.get(i + 1), "crate") {
            if let Some(krate) = ident(toks.get(i + 2)) {
                parsed.paths.push(vec![krate.to_owned()]);
                if is_keyword(toks.get(i + 3), "as")
                    && let Some(alias) = ident(toks.get(i + 4))
                {
                    parsed
                        .extern_aliases
                        .push((krate.to_owned(), alias.to_owned()));
                }
            }
            i += 3;
            continue;
        }
        if is_keyword(toks.get(i), "include") && is_punct(toks.get(i + 1), "!") {
            parsed.outside_code = true;
        }
        if is_punct(toks.get(i), "#")
            && is_punct(toks.get(i + 1), "[")
            && ident(toks.get(i + 2)) == Some("path")
            && is_punct(toks.get(i + 3), "=")
        {
            parsed.outside_code = true;
        }
        // A path starts at an identifier, unless it continues one: preceded
        // by `::` that follows an identifier or a turbofish's `>`. A leading
        // `::` (`::pq_circuit::…`) starts a path.
        let continues = i >= 2
            && is_punct(toks.get(i - 1), "::")
            && (matches!(toks.get(i - 2), Some(Tok::Ident(..))) || is_punct(toks.get(i - 2), ">"));
        let starts_path = matches!(toks.get(i), Some(Tok::Ident(..))) && !continues;
        if starts_path {
            let mut path = vec![ident(toks.get(i)).unwrap_or_default().to_owned()];
            i += 1;
            while is_punct(toks.get(i), "::") {
                match ident(toks.get(i + 1)) {
                    Some(s) => {
                        path.push(s.to_owned());
                        i += 2;
                    }
                    None => break,
                }
            }
            // The segments after generic arguments belong to the path too
            // (the tokens of the arguments are still scanned for paths of
            // their own).
            let rest = continuation(&toks, i);
            if !rest.is_empty() {
                let mut whole = path.clone();
                whole.extend(rest);
                parsed.paths.push(whole);
            }
            parsed.paths.push(path);
            continue;
        }
        i += 1;
    }
    parsed
}

/// The index after the balanced generic arguments `<…>` starting at
/// `toks[i]`, if they close before the end of the statement or block (a
/// `<` that is a comparison does not).
fn skip_generics(toks: &[Tok], i: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (j, t) in toks.iter().enumerate().skip(i) {
        match t {
            Tok::Punct(p) if p == "<" => depth += 1,
            // `->` and `=>` are not closing brackets.
            Tok::Punct(p)
                if p == ">"
                    && !(is_punct(toks.get(j - 1), "-") || is_punct(toks.get(j - 1), "=")) =>
            {
                depth -= 1;
                if depth == 0 {
                    return Some(j + 1);
                }
            }
            Tok::Punct(p) if p == ";" || p == "{" || p == "}" => return None,
            _ => {}
        }
    }
    None
}

/// The segments that continue a path ending before `toks[i]` past generic
/// arguments: after a turbofish (`a::T::<X>::f`), after a type's arguments
/// (`<a::T<X>>::f`) and at the end of a qualified path (`<a::T>::f`, `<X as
/// a::Tr<Y>>::f`), repeatedly.
fn continuation(toks: &[Tok], mut i: usize) -> Vec<String> {
    let mut segs = Vec::new();
    loop {
        if is_punct(toks.get(i), "::") && is_punct(toks.get(i + 1), "<") {
            match skip_generics(toks, i + 1) {
                Some(j) => i = j,
                None => break,
            }
        } else if is_punct(toks.get(i), "<") {
            match skip_generics(toks, i) {
                Some(j) => i = j,
                None => break,
            }
        }
        let mut j = i;
        while is_punct(toks.get(j), ">") && !is_punct(toks.get(j - 1), "-") {
            j += 1;
        }
        let Some(seg) = ident(toks.get(j + 1)).filter(|_| is_punct(toks.get(j), "::")) else {
            break;
        };
        segs.push(seg.to_owned());
        i = j + 2;
        while is_punct(toks.get(i), "::")
            && let Some(seg) = ident(toks.get(i + 1))
        {
            segs.push(seg.to_owned());
            i += 2;
        }
    }
    segs
}

/// Crate-wide names of guarded paths: every target a name is imported as,
/// in any file.
type Aliases = BTreeMap<String, BTreeSet<Vec<String>>>;

/// Drops the leading `crate`, `self` and `super` segments.
fn strip_relative(path: &[String]) -> &[String] {
    let skip = path
        .iter()
        .take_while(|s| matches!(s.as_str(), "crate" | "self" | "super" | "Self"))
        .count();
    &path[skip..]
}

/// Replaces an alias by its targets (repeatedly: an alias of an alias), one
/// expansion per target: a name imported under two targets (in two files)
/// is read both ways.
///
/// The alias may sit at any position before the first guarded crate, so a
/// re-export through modules is followed: with `mod a { pub use
/// pq_circuit::statements; }`, `crate::a::statements::x` becomes
/// `pq_circuit::statements::x` (the segments before the alias are module
/// names, dropped). After a guarded crate, segments are that crate's own.
fn expand(path: &[String], aliases: &Aliases) -> Vec<Vec<String>> {
    let mut done = Vec::new();
    let mut work = vec![(strip_relative(path).to_vec(), 0)];
    while let Some((path, depth)) = work.pop() {
        let hit = path
            .iter()
            .position(|s| is_guarded_root(s) || aliases.contains_key(s));
        match hit.filter(|&k| !is_guarded_root(&path[k])) {
            Some(k) if depth < 16 => {
                for target in &aliases[&path[k]] {
                    let mut expanded = target.clone();
                    expanded.extend_from_slice(&path[k + 1..]);
                    work.push((expanded, depth + 1));
                }
            }
            _ => done.push(path),
        }
    }
    done.sort();
    done.dedup();
    done
}

/// The violations of one path rooted at a guarded crate `root`.
fn check_rooted(file: &str, root: &str, rest: &[String], glob: bool, out: &mut Vec<String>) {
    let shown = if rest.is_empty() {
        root.to_owned()
    } else {
        format!("{root}::{}", rest.join("::"))
    };
    let shown = if glob { format!("{shown}::*") } else { shown };
    let mut fail = |why: &str| out.push(format!("{file}: `{shown}`: {why}"));
    if root.starts_with("p3_") {
        if PROTOCOL_P3.contains(&root) {
            fail("Plonky3 protocol crate");
            return;
        }
        if !PERMITTED_P3.contains(&root) {
            fail("not a permitted Plonky3 crate");
            return;
        }
        if root == "p3_dft" && file != DFT_FILE {
            fail("p3_dft only in src/ntt.rs (FFTs only)");
        }
        if root == "p3_symmetric" {
            if glob {
                fail("glob import from p3_symmetric");
            } else if rest
                .first()
                .is_some_and(|s| !SYMMETRIC_ITEMS.contains(&s.as_str()))
            {
                fail("p3_symmetric: only Permutation and CryptographicPermutation");
            }
        }
        if root == "p3_lookup" {
            if rest.iter().any(|s| LOOKUP_PROTOCOL.contains(&s.as_str())) {
                fail("Plonky3's LogUp / lookup protocol");
            } else if glob {
                fail("glob import from p3_lookup");
            } else if !rest.is_empty() {
                let item = match rest[0].as_str() {
                    "symbolic" => rest.get(1),
                    _ => rest.first(),
                };
                if !item.is_some_and(|s| LOOKUP_ITEMS.contains(&s.as_str())) {
                    fail("p3_lookup: only builder traits and symbolic interaction types");
                }
            }
        }
        for (krate, items, why) in [
            (
                "p3_matrix",
                MATRIX_ITEMS,
                "p3_matrix: only Matrix, dense::RowMajorMatrix and bitrev::BitReversibleMatrix",
            ),
            (
                "p3_air",
                AIR_ITEMS,
                "p3_air: only Air, AirBuilder, BaseAir and WindowAccess",
            ),
        ] {
            if root != krate {
                continue;
            }
            // `rest` reaches an allowed item, or is a module on the way to one.
            let allowed = items.iter().any(|item| {
                let n = item.len().min(rest.len());
                rest[..n].iter().zip(&item[..n]).all(|(a, b)| a == b)
            });
            if glob {
                fail(&format!("glob import from {krate}"));
            } else if !rest.is_empty() && !allowed {
                fail(why);
            }
        }
        return;
    }
    match root {
        "pq_prover" => {
            if rest
                .iter()
                .any(|s| s == "ProofChallenger" || s == "ZkPrepared")
            {
                fail("prover A's protocol");
            } else if glob {
                fail("glob import from pq_prover");
            } else if rest
                .first()
                .is_some_and(|s| !PQ_PROVER_ITEMS.contains(&s.as_str()))
            {
                fail(
                    "pq_prover: only ProofRng, BulkRng, os_entropy, StatementId, ByteInputsError, circuit_digest",
                );
            }
        }
        "pq_circuit" => {
            if rest.iter().any(|s| pq_circuit_forbidden(s)) {
                fail("prover A's protocol through pq_circuit");
            } else if glob {
                fail("glob import from pq_circuit");
            }
        }
        "pq_air" => {
            if rest
                .first()
                .is_some_and(|s| PQ_AIR_FORBIDDEN.contains(&s.as_str()))
            {
                fail("Plonky3 configurations through pq_air");
            } else if glob {
                fail("glob import from pq_air");
            }
        }
        _ => {}
    }
}

/// The violations of a path: each guarded crate it passes through is
/// checked on the rest of the path.
fn check_path(file: &str, path: &[String], glob: bool, aliases: &Aliases, out: &mut Vec<String>) {
    for path in expand(path, aliases) {
        for (k, seg) in path.iter().enumerate() {
            if is_guarded_root(seg) {
                check_rooted(file, seg, &path[k + 1..], glob, out);
            }
        }
    }
}

/// Every violation of the dependency rule in the files `(name, source)`,
/// `name` relative to `src/`.
fn check_sources(files: &[(String, String)]) -> Vec<String> {
    let parsed: Vec<Parsed> = files.iter().map(|(n, s)| parse(n, s)).collect();
    let mut out = Vec::new();

    // Crate-wide names of guarded paths: every `use` (or `type` alias) of a
    // guarded path brings a name (its alias, or its last segment) whose
    // paths are checked as the full path (`use pq_circuit::statements;`
    // then `statements::…`). A name keeps every target it is imported as.
    // Collected until nothing changes, so a chain of aliases across files
    // resolves whatever the file order.
    let mut aliases = Aliases::new();
    for _ in 0..32 {
        let before = aliases.clone();
        for p in &parsed {
            for u in p.uses.iter().filter(|u| !u.glob) {
                for target in expand(&u.path, &aliases) {
                    if !target.iter().any(|s| is_guarded_root(s)) {
                        continue;
                    }
                    let Some(name) = u.alias.as_ref().or(target.last()) else {
                        continue;
                    };
                    if name != "_" && !(target.len() == 1 && name == &target[0]) {
                        aliases.entry(name.clone()).or_default().insert(target);
                    }
                }
            }
        }
        if aliases == before {
            break;
        }
    }
    for p in &parsed {
        for (krate, alias) in &p.extern_aliases {
            if is_guarded_root(krate) && krate != alias {
                out.push(format!(
                    "{}: `extern crate {krate} as {alias}`: renaming a guarded crate",
                    p.name
                ));
            }
        }
        for u in p.uses.iter().filter(|u| !u.glob) {
            for target in expand(&u.path, &aliases) {
                if let (Some(alias), [root]) = (&u.alias, target.as_slice())
                    && is_guarded_root(root)
                    && alias != root
                {
                    out.push(format!(
                        "{}: `use {root} as {alias}`: renaming a guarded crate",
                        p.name
                    ));
                }
            }
        }
        // `p3_dft` stays inside ntt.rs: no file re-exports it (`pub use`,
        // `pub type`, any visibility), ntt.rs included.
        for u in p.uses.iter().filter(|u| u.public) {
            if expand(&u.path, &aliases)
                .iter()
                .any(|t| t.iter().any(|s| s == "p3_dft"))
            {
                out.push(format!(
                    "{}: `pub` re-export of `{}`: p3_dft must not leave ntt.rs",
                    p.name,
                    u.path.join("::")
                ));
            }
        }
    }

    for p in &parsed {
        if p.outside_code {
            out.push(format!(
                "{}: `include!` or `#[path]`: code from outside src/",
                p.name
            ));
        }
        for u in &p.uses {
            check_path(&p.name, &u.path, u.glob, &aliases, &mut out);
        }
        for path in &p.paths {
            check_path(&p.name, path, false, &aliases, &mut out);
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The violations in a manifest: every `p3-*` dependency, in every
/// dependency table, must be a permitted crate.
fn check_manifest(manifest: &str) -> Vec<String> {
    let permitted: Vec<String> = PERMITTED_P3.iter().map(|c| c.replace('_', "-")).collect();
    let mut out = Vec::new();
    let mut in_deps = false;
    let check = |name: &str, out: &mut Vec<String>| {
        if name.starts_with("p3-") && !permitted.iter().any(|c| c == name) {
            out.push(format!("Cargo.toml: dependency `{name}` is not permitted"));
        }
    };
    for line in manifest.lines() {
        let line = line.split('#').next().unwrap_or_default().trim();
        if line.starts_with('[') {
            let header = line.trim_matches(|c| c == '[' || c == ']').trim();
            in_deps = header.ends_with("dependencies") || header.contains("dependencies.");
            // `[dependencies.p3-foo]`
            if let Some(name) = header.split("dependencies.").nth(1) {
                check(name.trim_matches(['"', '\'']), &mut out);
            }
            continue;
        }
        if !in_deps || line.is_empty() {
            continue;
        }
        let key = line
            .split(['=', '.'])
            .next()
            .unwrap_or_default()
            .trim()
            .trim_matches(['"', '\'']);
        check(key, &mut out);
        if let Some(name) = renamed_package(line) {
            check(name, &mut out);
        }
    }
    out.extend(check_renames("Cargo.toml", manifest));
    out
}

/// The crate named by a `package = "…"` (or `'…'`, TOML's literal string)
/// key on `line`, if any.
fn renamed_package(line: &str) -> Option<&str> {
    let rest = line.split("package").nth(1)?;
    let rest = rest.trim_start().strip_prefix('=')?.trim_start();
    let quote = rest.chars().next().filter(|&c| c == '"' || c == '\'')?;
    rest[1..].split(quote).next()
}

/// The violations in a manifest's dependency tables (`[dependencies]`,
/// `[workspace.dependencies]`, …): a guarded crate (`p3-*`, `pq-*`) renamed
/// with `package = …` would hide its paths from the source scan
/// (`pqc = { package = "pq-circuit" }`, then `pqc::Prepared`).
fn check_renames(label: &str, manifest: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_deps = false;
    for line in manifest.lines() {
        let line = line.split('#').next().unwrap_or_default().trim();
        if line.starts_with('[') {
            let header = line.trim_matches(|c| c == '[' || c == ']').trim();
            in_deps = header.ends_with("dependencies") || header.contains("dependencies.");
            continue;
        }
        if in_deps
            && let Some(name) = renamed_package(line)
            && (name.starts_with("p3-") || name.starts_with("pq-"))
        {
            out.push(format!(
                "{label}: `{line}`: renaming the guarded crate `{name}`"
            ));
        }
    }
    out
}

fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("read src/") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

#[test]
fn src_imports_only_permitted_plonky3() {
    let src = crate_dir().join("src");
    let mut paths = Vec::new();
    rust_files(&src, &mut paths);
    paths.sort();
    let files: Vec<(String, String)> = paths
        .iter()
        .map(|p| {
            let name = p
                .strip_prefix(&src)
                .expect("under src/")
                .to_string_lossy()
                .replace('\\', "/");
            (name, fs::read_to_string(p).expect("read source"))
        })
        .collect();
    assert!(
        files.iter().any(|(n, _)| n == "lib.rs") && files.iter().any(|(n, _)| n == DFT_FILE),
        "the scan must see lib.rs and ntt.rs"
    );
    // The scanner sees the FFT wrapper's p3_dft import (it is not blind).
    let ntt = &files.iter().find(|(n, _)| n == DFT_FILE).expect("ntt.rs").1;
    assert!(
        parse(DFT_FILE, ntt)
            .uses
            .iter()
            .any(|u| u.path.first().is_some_and(|s| s == "p3_dft")),
        "ntt.rs imports p3_dft"
    );

    let mut violations = check_sources(&files);
    let manifest = fs::read_to_string(crate_dir().join("Cargo.toml")).expect("read Cargo.toml");
    violations.extend(check_manifest(&manifest));
    // The workspace's dependency table: a rename there reaches B through
    // `name.workspace = true`.
    let root =
        fs::read_to_string(crate_dir().join("../../Cargo.toml")).expect("read root Cargo.toml");
    assert!(root.contains("[workspace.dependencies]"), "root manifest");
    violations.extend(check_renames("../../Cargo.toml", &root));
    if crate_dir().join("build.rs").exists() {
        violations.push("build.rs: a build script could generate code".into());
    }
    assert!(
        violations.is_empty(),
        "dependency rule violated:\n{}",
        violations.join("\n")
    );
}

/// Each back door the scanner must catch, and each legitimate form it must
/// let through.
#[test]
fn scanner_catches_back_doors() {
    let one = |name: &str, src: &str| check_sources(&[(name.to_owned(), src.to_owned())]);
    let caught = |src: &str| {
        let v = one("x.rs", src);
        assert!(!v.is_empty(), "not caught: {src}");
    };
    let clean = |name: &str, src: &str| {
        let v = one(name, src);
        assert!(v.is_empty(), "false positive in {src}: {v:?}");
    };

    // Plonky3 protocol crates, in every form.
    caught("use p3_fri::FriParameters;");
    caught("fn f() { let x = ::p3_merkle_tree::MerkleTreeMmcs::new(); }");
    caught("type C = p3_uni_stark::StarkConfig<A, B, C>;");
    caught("use {p3_field::Field, p3_challenger::DuplexChallenger};");
    caught("use p3_field::{Field, ExtensionField}; use p3_commit::Pcs;");
    caught("extern crate p3_batch_stark;");
    caught("use p3_keccak::Keccak256Hash;");
    for krate in PROTOCOL_P3 {
        caught(&format!("use {krate}::X;"));
    }
    // p3_dft outside ntt.rs; allowed inside it.
    caught("use p3_dft::Radix2DitParallel;");
    clean(
        DFT_FILE,
        "use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};",
    );
    // p3_symmetric beyond the permutation traits.
    caught("use p3_symmetric::PaddingFreeSponge;");
    caught("use p3_symmetric::*;");
    clean(
        "x.rs",
        "use p3_symmetric::{Permutation, CryptographicPermutation};",
    );
    // p3_lookup's LogUp, protocol and anything not a builder or symbolic type.
    caught("use p3_lookup::logup::LogUpGadget;");
    caught("use p3_lookup::LogUpGadget;");
    caught("use p3_lookup::{Count, logup::{LogUpGadget as G}};");
    caught("fn f() { p3_lookup::LookupProtocol::x(); }");
    caught("use p3_lookup::Lookups;");
    caught("use p3_lookup::*;");
    clean(
        "x.rs",
        "use p3_lookup::{Count, InteractionBuilder, symbolic::InteractionSymbolicBuilder};",
    );
    // pq_prover: only the allow-list.
    caught("use pq_prover::ProofChallenger;");
    caught("use pq_prover::statements::ZkPrepared;");
    caught("use pq_prover::{ProofRng, ZkConfig};");
    caught("fn f() { ::pq_prover::retry::prove(); }");
    caught("use pq_prover::*;");
    clean(
        "x.rs",
        "use pq_prover::{BulkRng, ByteInputsError, ProofRng, StatementId, circuit_digest, os_entropy};",
    );
    // pq_circuit: prover A's protocol items, in groups, renamed, fully qualified, nested.
    caught("use pq_circuit::Prepared;");
    caught("use pq_circuit::{Trace, suite_config};");
    caught("use pq_circuit::{Circuit, prove::{CircuitConfig as Cfg}};");
    caught("use pq_circuit::Proof as P;");
    caught("fn f() -> crate::pq_circuit::Proof<C> { todo!() }");
    caught("fn f() { let p = pq_circuit::Prepared::new(c, cfg); }");
    caught("use pq_circuit::statements::transfer::prove_transfer;");
    caught("use pq_circuit::statements::poq::PreparedPoq;");
    caught("use pq_circuit::*;");
    clean(
        "x.rs",
        "use pq_circuit::{Circuit, Trace, statements::transfer::TransferInstance};",
    );
    // pq_air: the configurations.
    caught("use pq_air::config::GlSuiteConfig;");
    clean("x.rs", "use pq_air::AirSuite;");
    // Renaming a guarded crate hides its paths: refused.
    caught("use pq_circuit as c;");
    caught("use p3_lookup as l;");
    caught("use pq_circuit::{self as c};");
    caught("extern crate pq_circuit as c;");
    // A module alias is expanded, even across files.
    let two = check_sources(&[
        (
            "a.rs".to_owned(),
            "pub(crate) use pq_circuit::statements as st;".to_owned(),
        ),
        (
            "b.rs".to_owned(),
            "fn f() { crate::st::transfer::prove_transfer(); }".to_owned(),
        ),
    ]);
    assert!(!two.is_empty(), "alias across files not expanded");
    // Re-exports through submodules, with realistic `crate::a::…` paths.
    caught(
        "mod a { pub use pq_circuit::statements; }\n\
         fn f() { a::statements::transfer::prove_transfer(); }",
    );
    let files = |pairs: &[(&str, &str)]| {
        check_sources(
            &pairs
                .iter()
                .map(|(n, s)| ((*n).to_owned(), (*s).to_owned()))
                .collect::<Vec<_>>(),
        )
    };
    let missed = |v: Vec<String>, what: &str| assert!(!v.is_empty(), "not caught: {what}");
    missed(
        files(&[
            ("a.rs", "pub use pq_circuit::statements::transfer;"),
            ("b.rs", "fn f() { crate::a::transfer::prove_transfer(); }"),
        ]),
        "crate::a::transfer::prove_transfer",
    );
    missed(
        files(&[
            ("a.rs", "pub(crate) use pq_circuit::statements as st;"),
            (
                "b.rs",
                "fn f() { crate::a::st::transfer::prove_transfer(); }",
            ),
        ]),
        "crate::a::st::…",
    );
    missed(
        files(&[
            ("lib.rs", "pub mod a; pub mod b;"),
            ("a.rs", "pub mod inner { pub use pq_circuit::statements; }"),
            (
                "b.rs",
                "use crate::a::inner::statements::transfer::prove_transfer as p;",
            ),
        ]),
        "nested module re-export",
    );
    // Alias chains resolve whatever the file order (st is defined after).
    missed(
        files(&[
            (
                "a.rs",
                "use crate::b::st::transfer as tr; fn f() { tr::prove_transfer(); }",
            ),
            ("b.rs", "pub(crate) use pq_circuit::statements as st;"),
        ]),
        "alias chain against file order",
    );
    // p3_dft does not leave ntt.rs: its re-export is refused there, and a
    // use of it elsewhere is caught.
    missed(
        files(&[(DFT_FILE, "pub(crate) use p3_dft::Radix2DitParallel;")]),
        "pub(crate) re-export of p3_dft in ntt.rs",
    );
    missed(
        files(&[(DFT_FILE, "pub use p3_dft::{Radix2DitParallel as Dft};")]),
        "pub re-export of p3_dft in ntt.rs",
    );
    missed(
        files(&[(DFT_FILE, "pub type Dft<F> = p3_dft::Radix2DitParallel<F>;")]),
        "pub type alias of p3_dft in ntt.rs",
    );
    missed(
        files(&[
            (DFT_FILE, "pub(crate) use p3_dft::Radix2DitParallel;"),
            (
                "pcs.rs",
                "use crate::ntt::Radix2DitParallel; fn f() { Radix2DitParallel::default(); }",
            ),
        ])
        .into_iter()
        .filter(|v| v.starts_with("pcs.rs"))
        .collect(),
        "p3_dft re-export used in pcs.rs",
    );
    missed(
        files(&[
            (DFT_FILE, "type Dft<F> = p3_dft::Radix2DitParallel<F>;"),
            ("pcs.rs", "fn f() { crate::ntt::Dft::default(); }"),
        ]),
        "p3_dft type alias used in pcs.rs",
    );
    // Private imports of p3_dft in ntt.rs stay legitimate.
    clean(
        DFT_FILE,
        "use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};\n\
         fn f() { Radix2DitParallel::default().dft_batch(m); }",
    );
    // A plain module import is followed too.
    caught("use pq_circuit::statements; fn f() { statements::transfer::prove_transfer(); }");
    caught("use pq_air::config; type C = config::GlSuiteConfig<S>;");
    // Code from outside src/.
    caught("include!(\"../../prover/src/zk.rs\");");
    caught("#[path = \"../../prover/src/zk.rs\"] mod zk;");
    // Comments, doc comments, strings and character literals are not code.
    clean(
        "x.rs",
        "//! Unlike p3_fri, B ...\n/* p3_uni_stark /* nested */ pq_circuit::Prepared */\n\
         /// pq_prover::ProofChallenger\nconst S: &str = \"p3_merkle_tree::X\";\n\
         const R: &str = r#\"pq_circuit::prove\"#; const C: char = '\"'; const Q: u8 = b'\\'';\n\
         fn f<'a>(x: &'a str) -> &'a str { x }",
    );
    // B's own items of the same names are not A's.
    clean(
        "x.rs",
        "pub struct Proof; pub fn prove() -> Proof { Proof } mod stark { pub struct Prepared; }",
    );

    // The manifest: only permitted p3 crates, in every table and form.
    assert!(check_manifest("[dependencies]\np3-field.workspace = true\n").is_empty());
    assert!(!check_manifest("[dependencies]\np3-fri.workspace = true\n").is_empty());
    assert!(!check_manifest("[dev-dependencies]\np3-uni-stark = \"1\"\n").is_empty());
    assert!(!check_manifest("[dependencies.p3-commit]\nworkspace = true\n").is_empty());
    assert!(
        !check_manifest("[dependencies]\nfri = { package = \"p3-fri\", version = \"1\" }\n")
            .is_empty()
    );
    assert!(
        !check_manifest("[target.'cfg(unix)'.dependencies]\np3-challenger = \"1\"\n").is_empty()
    );
    assert!(check_manifest("[features]\nparallel = [\"p3-fri/parallel\"]\n").is_empty());
    // Renaming a guarded crate in a manifest hides it from the source scan.
    assert!(
        !check_manifest(
            "[dependencies]\npqc = { path = \"../circuit\", package = \"pq-circuit\" }\n"
        )
        .is_empty()
    );
    assert!(
        !check_manifest("[dependencies.pqc]\npath = \"../circuit\"\npackage = \"pq-circuit\"\n")
            .is_empty()
    );
    assert!(
        !check_renames(
            "root",
            "[workspace.dependencies]\npqc = { path = \"crates/circuit\", package = \"pq-circuit\" }\n"
        )
        .is_empty()
    );
    assert!(
        !check_renames(
            "root",
            "[workspace.dependencies]\nfield = { git = \"x\", package = \"p3-field\" }\n"
        )
        .is_empty()
    );
    assert!(
        check_renames(
            "root",
            "[workspace.dependencies]\npq-circuit = { path = \"crates/circuit\" }\n\
             p3-fri = { git = \"x\", rev = \"y\" }\n"
        )
        .is_empty()
    );
}

/// The violations reported against the file `name`.
fn in_file(v: Vec<String>, name: &str) -> Vec<String> {
    let prefix = format!("{name}: ");
    v.into_iter().filter(|m| m.starts_with(&prefix)).collect()
}

fn sources(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
    pairs
        .iter()
        .map(|(n, s)| ((*n).to_owned(), (*s).to_owned()))
        .collect()
}

/// Paths written with a turbofish or as a qualified path (`<T>::f`,
/// `<T as Trait>::f`) are checked whole: the segments after the generic
/// arguments are part of the path.
#[test]
fn turbofish_and_qualified_paths_checked() {
    let caught = |src: &str| {
        let v = check_sources(&sources(&[("x.rs", src)]));
        assert!(!v.is_empty(), "not caught: {src}");
    };
    caught("fn f() { p3_fri::prove::<T>(); }");
    caught("fn f() { <X as p3_commit::Pcs<A, B>>::open(); }");
    // An associated function of an allowed type, reached through generic
    // arguments.
    caught("fn f() { pq_circuit::Circuit::<S>::prove(&c, &cfg); }");
    caught("fn f() { <pq_circuit::Circuit<S>>::prove(&c, &cfg); }");
    caught("fn f() { <C as pq_circuit::Circuit<S>>::verify(&c); }");
    caught("fn f() { pq_circuit::Circuit::<Vec<u8>>::prove_with(&c); }");
    caught("fn f() { p3_lookup::Count::<F>::logup(); }");
    // Legitimate uses stay clean.
    for src in [
        "fn f() { let c = pq_circuit::Circuit::<S>::new(); }",
        "fn f() { let v = Vec::<p3_field::extension::Complex<F>>::new(); }",
        "fn f() -> Option<p3_lookup::Count<F>> { None }",
        "fn f<T: Fn() -> u8>(t: T) { if a::b < c && d > e { pq_air::AirSuite::x(); } }",
    ] {
        let v = check_sources(&sources(&[("x.rs", src)]));
        assert!(v.is_empty(), "false positive in {src}: {v:?}");
    }
}

/// Renaming a guarded crate is refused, and the paths through the new name
/// are still expanded and checked: `l::logup::…` is Plonky3's LogUp.
#[test]
fn alias_to_a_forbidden_module_flagged() {
    let v = check_sources(&sources(&[
        ("a.rs", "use p3_lookup as l;"),
        ("b.rs", "fn f() { l::logup::LogUpGadget::<F>::new(); }"),
    ]));
    assert!(!in_file(v.clone(), "a.rs").is_empty(), "the rename: {v:?}");
    let b = in_file(v, "b.rs");
    assert!(
        b.iter().any(|m| m.contains("p3_lookup::logup")),
        "the path through the alias: {b:?}"
    );
    // A module alias of an allowed module, then a forbidden item through it.
    let v = check_sources(&sources(&[
        ("a.rs", "pub(crate) use p3_lookup::symbolic as sy;"),
        ("b.rs", "use crate::sy::LogUpGadget;"),
    ]));
    assert!(
        in_file(v, "b.rs")
            .iter()
            .any(|m| m.contains("p3_lookup::symbolic::LogUpGadget")),
        "alias to p3_lookup::symbolic not expanded"
    );
}

/// Two imports under one name, of different targets, in two files: the
/// paths through the name are checked against both.
#[test]
fn same_name_aliases_all_checked() {
    for order in [["a.rs", "b.rs"], ["b.rs", "a.rs"]] {
        let v = check_sources(&sources(&[
            (order[0], "pub use pq_circuit::statements as m;"),
            (order[1], "pub use pq_air::AirSuite as m;"),
            ("c.rs", "fn f() { m::transfer::prove_transfer(); }"),
        ]));
        assert!(
            !in_file(v, "c.rs").is_empty(),
            "a same-named import hides another ({order:?})"
        );
    }
}

/// TOML's single-quoted (literal) strings are read like double-quoted ones,
/// in keys, table headers and `package = …`.
#[test]
fn single_quoted_toml_strings_parsed() {
    for manifest in [
        "[dependencies]\n'p3-fri' = { git = 'x' }\n",
        "[dependencies]\np3-fri = { git = 'x', rev = 'y' }\n",
        "[dependencies]\nfri = { git = 'x', package = 'p3-fri' }\n",
        "[dependencies.'p3-commit']\ngit = 'x'\n",
        "[dependencies]\npqc = { path = '../circuit', package = 'pq-circuit' }\n",
    ] {
        assert!(
            !check_manifest(manifest).is_empty(),
            "not caught: {manifest}"
        );
    }
    assert!(
        !check_renames(
            "root",
            "[workspace.dependencies]\nfield = { git = 'x', package = 'p3-field' }\n"
        )
        .is_empty()
    );
    assert!(check_manifest("[dependencies]\n'p3-field' = { git = 'x' }\n").is_empty());
}

/// From `p3_matrix` and `p3_air` only the items `src/` uses: the matrix
/// trait, the dense row-major matrix and bit reversal; the AIR builder
/// traits.
#[test]
fn p3_matrix_and_p3_air_items_allowlisted() {
    let one = |src: &str| check_sources(&sources(&[("x.rs", src)]));
    for src in [
        "use p3_matrix::interpolation::Interpolate;",
        "fn f() { p3_matrix::interpolation::interpolate_coset(m, s, p); }",
        "use p3_matrix::dense::DenseMatrix;",
        "use p3_matrix::extension::FlatMatrixView;",
        "use p3_matrix::*;",
        "use p3_air::utils::pack_bits_le;",
        "use p3_air::{AirBuilder, ExtensionBuilder};",
        "use p3_air::*;",
    ] {
        assert!(!one(src).is_empty(), "not caught: {src}");
    }
    for src in [
        "use p3_matrix::Matrix;",
        "use p3_matrix::bitrev::BitReversibleMatrix;",
        "pub type Mat<T> = p3_matrix::dense::RowMajorMatrix<T>;",
        "fn f() { p3_matrix::dense::RowMajorMatrix::new(v, w); }",
        "use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};",
    ] {
        let v = one(src);
        assert!(v.is_empty(), "false positive in {src}: {v:?}");
    }
}

/// `BExt` is sealed: its private supertrait `sealed::Sealed` and `BExt`
/// itself are implemented exactly for GL³, GL⁵, KB⁵, KB⁶ and KB⁸, in
/// `field.rs`, and nowhere else in `src/` (outside this crate the sealed
/// supertrait cannot be named, so no other crate can implement `BExt`).
#[test]
fn bext_sealed_to_the_five_extensions() {
    let src = crate_dir().join("src");
    let mut paths = Vec::new();
    rust_files(&src, &mut paths);
    let mut bext = Vec::new();
    let mut sealed = Vec::new();
    for path in &paths {
        let name = path
            .strip_prefix(&src)
            .expect("under src/")
            .to_string_lossy()
            .replace('\\', "/");
        let toks = tokenize(&fs::read_to_string(path).expect("read source"));
        for (trait_name, target) in impls(&toks) {
            match trait_name.as_str() {
                "BExt" => bext.push((name.clone(), target)),
                "Sealed" => sealed.push((name.clone(), target)),
                _ => {}
            }
        }
    }
    let five: Vec<(String, String)> = ["Gl3", "Gl5", "Kb5", "Kb6", "Kb8"]
        .iter()
        .map(|t| ("field.rs".to_owned(), (*t).to_owned()))
        .collect();
    bext.sort();
    sealed.sort();
    assert_eq!(bext, five, "impls of BExt");
    assert_eq!(sealed, five, "impls of the sealed supertrait");
    // The supertrait is private and bounds BExt.
    let field = tokenize(&fs::read_to_string(src.join("field.rs")).expect("field.rs"));
    let sealed_mod = field
        .windows(2)
        .position(|w| is_keyword(w.first(), "mod") && ident(w.get(1)) == Some("sealed"))
        .expect("mod sealed");
    assert!(!is_public(&field, sealed_mod), "mod sealed must be private");
    let decl = field
        .windows(3)
        .position(|w| {
            is_keyword(w.first(), "trait")
                && ident(w.get(1)) == Some("BExt")
                && is_punct(w.get(2), "<")
        })
        .expect("trait BExt");
    let body = field[decl..]
        .iter()
        .position(|t| *t == Tok::Punct("{".into()))
        .expect("BExt's body");
    let bounds = &field[decl..decl + body];
    assert!(
        bounds.windows(3).any(|w| ident(w.first()) == Some("sealed")
            && is_punct(w.get(1), "::")
            && ident(w.get(2)) == Some("Sealed")),
        "BExt is not bounded by sealed::Sealed"
    );
}

/// The `impl` blocks of a token stream that implement a trait, as `(the
/// trait's last segment, the type's last segment)`: `impl<…> a::T<…> for
/// b::X<…>`.
fn impls(toks: &[Tok]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for i in 0..toks.len() {
        if !is_keyword(toks.get(i), "impl") {
            continue;
        }
        let mut j = skip_angle(toks, i + 1);
        let mut trait_name = None;
        while let Some(seg) = ident(toks.get(j)) {
            if seg == "for" {
                break;
            }
            trait_name = Some(seg.to_owned());
            j = skip_angle(toks, j + 1);
            if is_punct(toks.get(j), "::") {
                j += 1;
            } else {
                break;
            }
        }
        if !is_keyword(toks.get(j), "for") {
            continue;
        }
        let mut target = None;
        j += 1;
        while let Some(seg) = ident(toks.get(j)) {
            target = Some(seg.to_owned());
            if is_punct(toks.get(j + 1), "::") {
                j += 2;
            } else {
                break;
            }
        }
        if let (Some(t), Some(x)) = (trait_name, target) {
            out.push((t, x));
        }
    }
    out
}

/// The index after the balanced `<…>` starting at `toks[i]`, or `i` if none
/// starts there.
fn skip_angle(toks: &[Tok], i: usize) -> usize {
    if !is_punct(toks.get(i), "<") {
        return i;
    }
    let mut depth = 0usize;
    let mut j = i;
    while j < toks.len() {
        if is_punct(toks.get(j), "<") {
            depth += 1;
        } else if is_punct(toks.get(j), ">") && !(j > 0 && is_punct(toks.get(j - 1), "-")) {
            depth -= 1;
            if depth == 0 {
                return j + 1;
            }
        }
        j += 1;
    }
    j
}
