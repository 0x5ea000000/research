//! Trace maps: where each statement circuit's trace goes, per suite, as one
//! SVG image and the tables of `docs/benchmarks/2026-12-09-trace-maps.md`
//! (binary `trace_map`).
//!
//! Each image draws the circuit at its real height `h` (zero knowledge
//! commits `2h`), rows from row 0 at the top:
//!
//! - **Coarse panel.** The committed columns side by side, to scale: the
//!   hash part's main columns, the gate part's (gate and byte), the
//!   preprocessed columns and the auxiliary LogUp columns (extension columns
//!   times the extension degree). The rows the hash and gate parts use are
//!   colored by component (`statements::COMPONENTS`, the first part of every
//!   row's label), padding rows grey with their count.
//! - **Fine panel.** The hash and gate parts again, one rectangle per hash
//!   call and per run of gate rows with one label, each with a tooltip
//!   (label, rows, permutations, share of `h`).
//! - **Byte strip.** For each regime, the expected bytes of the smallest
//!   zero-knowledge proof at the regime's winning FRI shape of the matrix
//!   document's AIR optimization (proven-UDR `ρ = 1/16`, proven-JB and
//!   conjectured `ρ = 1/128`; arity 8, final polynomial 128), over the
//!   suite's two extensions and the caps `0..=4`, with the calculator's own
//!   queries and grinding (`pq_security::tune`, `pq_security::size`), by
//!   part.
//!
//! The labels are metadata of the circuits (`pq_circuit::Circuit::trace_map`):
//! they change no constraint, trace cell or proof byte.

use std::fmt::Write;

use pq_air::AirSuite;
use pq_circuit::statements::COMPONENTS;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::{transfer_circuit, transfer_circuit_for};
use pq_circuit::{Circuit, Part, Segment, TraceMap};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_security::size::ProofSize;
use pq_security::{Instance, Regime};
use pq_statements::transfer::TransferShape;

use crate::report::{ext_label, group};
use crate::rows::{MAX_GRINDING, QUERY_POW, Status, evaluate, instance_of};
use crate::spec::{CircuitKind, Prover, Section, Spec, Statement, SuiteExt, regime_name};
use pq_prover_b::Batching;

/// The suites, in table order: the four suites, then the mixed ones (whose
/// circuits are their statement suite's).
pub const SUITES: [&str; 6] = [
    "gl-p2",
    "gl-rpo",
    "kb-p2",
    "kb-rpo",
    "gl-rpo-p2",
    "kb-rpo-p2",
];

/// The statements drawn: PoQ once, its one circuit serving the three roles.
pub const STATEMENTS: [Statement; 3] = [Statement::ZkTransfer, Statement::Pol, Statement::PoqCore];

/// The FRI shape of each regime's winners after the AIR optimization:
/// `(regime, log2 blowup)`, at arity 8 and final polynomial 128.
pub const REGIME_SHAPES: [(Regime, usize); 3] = [
    (Regime::ProvenUdr, 4),
    (Regime::ProvenJb, 7),
    (Regime::Conjectured, 7),
];
/// `log2` of the folding arity of [`REGIME_SHAPES`].
pub const LOG_ARITY: usize = 3;
/// `log2` of the final polynomial's length of [`REGIME_SHAPES`].
pub const LOG_FINAL: usize = 7;
/// The Merkle cap heights searched for the smallest proof.
pub const CAPS: [usize; 5] = [0, 1, 2, 3, 4];

/// The byte parts of the strip, in order.
pub const BYTE_PARTS: [&str; 6] = [
    "Merkle paths",
    "leaf openings",
    "FRI layers",
    "final polynomial",
    "PoW",
    "other",
];

/// The statement's short name in the tables and the images.
pub fn statement_name(statement: Statement) -> &'static str {
    match statement {
        Statement::ZkTransfer => "ZKTransfer",
        Statement::Pol => "PoL",
        _ => "PoQ",
    }
}

/// The image's file stem.
pub fn file_stem(statement: Statement, suite: &str) -> String {
    let s = match statement {
        Statement::ZkTransfer => "zktransfer",
        Statement::Pol => "pol",
        _ => "poq",
    };
    format!("{s}-{suite}")
}

/// The expected bytes of the smallest proof of one regime.
#[derive(Clone, Debug)]
pub struct RegimeBytes {
    /// The regime.
    pub regime: Regime,
    /// The suite and extension of the smallest proof.
    pub suite_ext: SuiteExt,
    /// `log2` of the blowup.
    pub log_blowup: usize,
    /// The Merkle cap height.
    pub cap: usize,
    /// FRI queries (tuned).
    pub queries: usize,
    /// Grinding bits `[lookup, ood, batch, commit per round, query]`.
    pub grinding: [usize; 5],
    /// The parts' bytes, in [`BYTE_PARTS`] order.
    pub parts: [f64; 6],
}

impl RegimeBytes {
    /// The total expected bytes.
    pub fn total(&self) -> f64 {
        self.parts.iter().sum()
    }
}

/// A proof's expected bytes by [`BYTE_PARTS`]: Merkle paths (the input
/// trees' and the FRI layers' multi-proofs), leaf openings (opened rows,
/// their salts, the random codewords' openings), FRI layers (commitments,
/// sibling values, salts), the final polynomial, the proof-of-work
/// witnesses, other (trace commitments, out-of-domain values, lengths).
pub fn byte_parts(s: &ProofSize) -> [f64; 6] {
    [
        s.input_merkle + s.fri_merkle,
        s.input_values + s.input_salts + s.random_openings,
        s.fri_commits + s.fri_siblings + s.fri_salts,
        s.final_poly,
        s.pow,
        s.commitments + s.ood + s.other,
    ]
}

/// The smallest feasible proof of `statement` on `suite` in `regime` at
/// `log_blowup` (arity 8, final 128), over the suite's extensions and
/// [`CAPS`]; `instance` is the statement's circuit on `suite`
/// ([`suite_instance`], built once for every regime and extension).
pub fn smallest_bytes(
    statement: Statement,
    suite: &str,
    instance: &Instance,
    regime: Regime,
    log_blowup: usize,
) -> Option<RegimeBytes> {
    let mut best: Option<RegimeBytes> = None;
    for suite_ext in SuiteExt::every().filter(|s| s.suite() == suite) {
        for cap in CAPS {
            let spec = Spec {
                section: Section::FriExtended,
                statement,
                suite_ext,
                regime: Some(regime),
                log_blowup,
                log_arity: LOG_ARITY,
                log_final: LOG_FINAL,
                cap,
                query_pow: QUERY_POW,
                max_grinding: MAX_GRINDING,
                prover: Prover::A,
                batching: Batching::Powers,
                coset_leaves: false,
                log_first_folding: 0,
            };
            let row = evaluate(&spec, instance);
            let (Status::Feasible, Some(model), Some(fri)) = (&row.status, row.model, row.fri)
            else {
                continue;
            };
            let g = fri.grinding;
            let candidate = RegimeBytes {
                regime,
                suite_ext,
                log_blowup,
                cap,
                queries: fri.num_queries,
                grinding: [g.lookup, g.ood, g.batch, g.commit_per_round, g.query],
                parts: byte_parts(&model),
            };
            if best.as_ref().is_none_or(|b| candidate.total() < b.total()) {
                best = Some(candidate);
            }
        }
    }
    best
}

/// One statement's circuit on one suite: its trace map, its column classes
/// and the byte strip.
#[derive(Clone, Debug)]
pub struct Map {
    /// The statement (PoQ: its one circuit).
    pub statement: Statement,
    /// The suite.
    pub suite: &'static str,
    /// The trace map.
    pub trace: TraceMap,
    /// Preprocessed columns.
    pub prep_columns: usize,
    /// Auxiliary LogUp columns over the extension in zero knowledge (the
    /// accumulator and the packed fraction columns).
    pub aux_ext_columns: usize,
    /// The degree of the suite's smaller extension (GL³, KB⁵), the one the
    /// auxiliary columns are drawn at.
    pub ext_degree: usize,
    /// The smallest proof per regime ([`REGIME_SHAPES`]); `None` if no
    /// configuration reaches 128 bits.
    pub bytes: Vec<(Regime, Option<RegimeBytes>)>,
}

fn suite_parts<S: AirSuite>(circuit: &Circuit<S>) -> (TraceMap, usize, usize) {
    (
        circuit.trace_map(),
        circuit.shape().prep,
        circuit.constraint_shape(true).lookups + 1,
    )
}

fn circuit_parts<S: AirSuite>(kind: CircuitKind) -> (TraceMap, usize, usize) {
    match kind {
        CircuitKind::Transfer => suite_parts(&transfer_circuit::<S>()),
        CircuitKind::Pol => suite_parts(&pol_circuit::<S>()),
        CircuitKind::Poq => suite_parts(&poq_circuit::<S>()),
    }
}

/// The zero-knowledge instance of `statement`'s circuit on `suite` (one
/// build: both extensions of the suite share it).
///
/// # Panics
///
/// For a suite that is not one of [`SUITES`].
pub fn suite_instance(statement: Statement, suite: &str) -> Instance {
    let suite_ext = SuiteExt::every()
        .find(|s| s.suite() == suite)
        .unwrap_or_else(|| panic!("unknown suite {suite}"));
    instance_of(suite_ext, statement)
}

/// The map of `statement` on `suite`, without the byte strip.
///
/// # Panics
///
/// For a suite that is not one of [`SUITES`].
pub fn trace_only(statement: Statement, suite: &'static str) -> Map {
    let kind = statement.circuit();
    let (trace, prep_columns, aux_ext_columns) = match suite {
        "gl-p2" => circuit_parts::<GlP2>(kind),
        "gl-rpo" => circuit_parts::<GlRpo>(kind),
        "kb-p2" => circuit_parts::<KbP2>(kind),
        "kb-rpo" => circuit_parts::<KbRpo>(kind),
        "gl-rpo-p2" => circuit_parts::<GlRpoP2>(kind),
        "kb-rpo-p2" => circuit_parts::<KbRpoP2>(kind),
        _ => panic!("unknown suite {suite}"),
    };
    let ext_degree = if suite.starts_with("gl") { 3 } else { 5 };
    Map {
        statement,
        suite,
        trace,
        prep_columns,
        aux_ext_columns,
        ext_degree,
        bytes: Vec::new(),
    }
}

/// The map of `statement` on `suite`, with the byte strip.
pub fn map(statement: Statement, suite: &'static str) -> Map {
    let mut m = trace_only(statement, suite);
    let instance = suite_instance(statement, suite);
    m.bytes = REGIME_SHAPES
        .iter()
        .map(|&(regime, lb)| {
            let best = smallest_bytes(statement, suite, &instance, regime, lb);
            (regime, best)
        })
        .collect();
    m
}

/// Every statement on every suite.
pub fn all_maps() -> Vec<Map> {
    STATEMENTS
        .iter()
        .flat_map(|&st| SUITES.iter().map(move |&su| map(st, su)))
        .collect()
}

// ---------------------------------------------------------------------------
// Components

/// One component's use of the trace.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ComponentUse {
    /// Hash calls.
    pub calls: usize,
    /// Permutations.
    pub permutations: usize,
    /// Hash-part rows.
    pub hash_rows: usize,
    /// Gate-part rows.
    pub gate_rows: usize,
}

/// Each component's use, in [`COMPONENTS`] order (components with no row
/// left out).
pub fn components(trace: &TraceMap) -> Vec<(&'static str, ComponentUse)> {
    COMPONENTS
        .iter()
        .filter_map(|&name| {
            let mut u = ComponentUse::default();
            for seg in trace.segments.iter().filter(|s| s.component() == name) {
                match seg.part {
                    Part::Hash => {
                        u.calls += 1;
                        u.permutations += seg.permutations;
                        u.hash_rows += seg.rows.len();
                    }
                    Part::Gate => u.gate_rows += seg.rows.len(),
                }
            }
            (u != ComponentUse::default()).then_some((name, u))
        })
        .collect()
}

/// The palette slot (1-based) of a component: its position in
/// [`COMPONENTS`]; 0 for none.
fn slot(component: &str) -> usize {
    COMPONENTS
        .iter()
        .position(|&c| c == component)
        .map_or(0, |i| i + 1)
}

// ---------------------------------------------------------------------------
// SVG

/// The categorical palette, light then dark (the validated default palette;
/// slot `i` is component `i` of [`COMPONENTS`]).
const SERIES: [(&str, &str); 8] = [
    ("#257de0", "#338ced"),
    ("#f47230", "#e76624"),
    ("#00b894", "#00a888"),
    ("#f2a600", "#d28e05"),
    ("#ee7fac", "#e24d8b"),
    ("#008a17", "#0aac23"),
    ("#6a4ce2", "#9887ef"),
    ("#ec4647", "#eb6263"),
];

/// The byte parts' fills, light then dark: Merkle paths in slot 1's blue,
/// the others in steps of grey (emphasis on the largest part).
const BYTE_FILLS: [(&str, &str); 6] = [
    ("#257de0", "#338ced"),
    ("#6e6e6e", "#767676"),
    ("#9a9a9a", "#5c5c5c"),
    ("#bdbdbd", "#4a4a4a"),
    ("#d4d4d4", "#3e3e3e"),
    ("#e6e6e6", "#323232"),
];

fn style() -> String {
    let mut light = String::from(
        ".bg{fill:#ffffff}.t1{fill:#191919}.t2{fill:#666666}.grid{stroke:#e7e7e7}\
         .axis{stroke:#c2c2c2}.pad{fill:#d6d6d6}.neutral{fill:#f0f0f0}.inw{fill:#ffffff}\
         .ink{fill:#0b0b0b}.bk1{fill:#ffffff}.bk2{fill:#0b0b0b}",
    );
    let mut dark = String::from(
        ".bg{fill:#191919}.t1{fill:#efefef}.t2{fill:#9c9c9c}.grid{stroke:#303030}\
         .axis{stroke:#474747}.pad{fill:#3d3d3d}.neutral{fill:#242424}.inw{fill:#ffffff}\
         .ink{fill:#0b0b0b}.bk1{fill:#ffffff}.bk2{fill:#ffffff}",
    );
    for (i, (l, d)) in SERIES.iter().enumerate() {
        let _ = write!(light, ".c{}{{fill:{l}}}", i + 1);
        let _ = write!(dark, ".c{}{{fill:{d}}}", i + 1);
    }
    for (i, (l, d)) in BYTE_FILLS.iter().enumerate() {
        let _ = write!(light, ".b{i}{{fill:{l}}}");
        let _ = write!(dark, ".b{i}{{fill:{d}}}");
    }
    format!(
        "<style>text{{font-family:system-ui,-apple-system,\"Segoe UI\",sans-serif}}\
         .num{{font-variant-numeric:tabular-nums}}.alt{{opacity:.72}}{light}\
         @media (prefers-color-scheme: dark){{{dark}}}</style>"
    )
}

/// The text class inside a fill of slot `s`: near-black on yellow (slot 4)
/// in light mode, white elsewhere.
fn in_fill(s: usize) -> &'static str {
    if s == 4 { "ink" } else { "inw" }
}

/// The text class inside byte part `i`'s fill.
fn in_byte(i: usize) -> &'static str {
    match i {
        0 | 1 => "bk1",
        _ => "bk2",
    }
}

fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// The approximate width of `text` at `size` px in the system sans.
fn text_width(text: &str, size: f64) -> f64 {
    text.chars().count() as f64 * size * 0.56
}

/// `text` cut to at most `width` px at `size`, with an ellipsis.
fn fit(text: &str, width: f64, size: f64) -> Option<String> {
    if text_width(text, size) <= width {
        return Some(text.to_string());
    }
    let max = (width / (size * 0.56)).floor() as usize;
    (max >= 6).then(|| {
        let mut t: String = text.chars().take(max - 1).collect();
        t.push('…');
        t
    })
}

fn pct(part: usize, whole: usize) -> String {
    format!("{:.1} %", 100.0 * part as f64 / whole as f64)
}

/// The SVG canvas.
struct Svg {
    out: String,
}

impl Svg {
    fn rect(&mut self, x: f64, y: f64, w: f64, h: f64, class: &str, title: Option<&str>) {
        let _ = write!(
            self.out,
            "<rect x=\"{x:.1}\" y=\"{y:.2}\" width=\"{w:.1}\" height=\"{h:.2}\" class=\"{class}\""
        );
        match title {
            Some(t) => {
                let _ = write!(self.out, "><title>{}</title></rect>", esc(t));
            }
            None => self.out.push_str("/>"),
        }
    }

    fn rounded(&mut self, x: f64, y: f64, w: f64, h: f64, class: &str, title: &str) {
        let r = 4f64.min(w / 2.0);
        let _ = write!(
            self.out,
            "<rect x=\"{x:.1}\" y=\"{y:.1}\" width=\"{w:.1}\" height=\"{h:.1}\" rx=\"{r:.1}\" \
             class=\"{class}\"><title>{}</title></rect>",
            esc(title)
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn text(&mut self, x: f64, y: f64, size: f64, class: &str, anchor: &str, weight: u32, t: &str) {
        let _ = write!(
            self.out,
            "<text x=\"{x:.1}\" y=\"{y:.1}\" font-size=\"{size}\" class=\"{class}\" \
             text-anchor=\"{anchor}\""
        );
        if weight != 400 {
            let _ = write!(self.out, " font-weight=\"{weight}\"");
        }
        let _ = write!(self.out, ">{}</text>", esc(t));
    }

    fn vtext(&mut self, x: f64, y: f64, size: f64, class: &str, t: &str) {
        let _ = write!(
            self.out,
            "<text transform=\"translate({x:.1},{y:.1}) rotate(-90)\" font-size=\"{size}\" \
             class=\"{class}\" text-anchor=\"middle\">{}</text>",
            esc(t)
        );
    }

    fn hline(&mut self, x0: f64, x1: f64, y: f64, class: &str) {
        let _ = write!(
            self.out,
            "<line x1=\"{x0:.1}\" x2=\"{x1:.1}\" y1=\"{y:.1}\" y2=\"{y:.1}\" class=\"{class}\" \
             stroke-width=\"1\"/>"
        );
    }
}

const W: f64 = 1120.0;
const PT: f64 = 214.0;
const PH: f64 = 600.0;
const A_X: f64 = 84.0;
const A_W: f64 = 470.0;
const B_X: f64 = 626.0;
const B_HASH_W: f64 = 300.0;
const B_GAP: f64 = 14.0;
const B_GATE_W: f64 = 156.0;
const GROUP_GAP: f64 = 6.0;
const MIN_GROUP_W: f64 = 28.0;

/// Consecutive segments of one part with one key ([`runs`]).
struct Run {
    /// The key (a prefix of the label).
    key: Vec<String>,
    /// The rows.
    rows: std::ops::Range<usize>,
    /// The permutations.
    permutations: usize,
    /// The segments.
    segments: usize,
}

/// Merges consecutive segments of one part with the same key.
fn runs(segs: &[&Segment], key: impl Fn(&Segment) -> Vec<String>) -> Vec<Run> {
    let mut out: Vec<Run> = Vec::new();
    for &s in segs {
        let k = key(s);
        match out.last_mut() {
            Some(last) if last.key == k && last.rows.end == s.rows.start => {
                last.rows.end = s.rows.end;
                last.permutations += s.permutations;
                last.segments += 1;
            }
            _ => out.push(Run {
                key: k,
                rows: s.rows.clone(),
                permutations: s.permutations,
                segments: 1,
            }),
        }
    }
    out
}

/// The image of `map` (module documentation).
pub fn svg(map: &Map) -> String {
    let t = &map.trace;
    let h = t.height;
    let rpp = t.rows_per_permutation;
    let y_of = |row: usize| PT + PH * row as f64 / h as f64;
    let height_px = |rows: usize| PH * rows as f64 / h as f64;
    let name = statement_name(map.statement);
    let permutations = t.hash_rows / rpp;
    let budget = h / rpp;
    let has_bytes = !map.bytes.is_empty();
    let total_h = if has_bytes {
        PT + PH + 300.0
    } else {
        PT + PH + 60.0
    };

    let mut s = Svg { out: String::new() };
    let _ = write!(
        s.out,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{W}\" height=\"{total_h}\" \
         viewBox=\"0 0 {W} {total_h}\" role=\"img\" aria-label=\"{name} trace map, {}\">",
        map.suite
    );
    s.out.push_str(&style());
    let _ = write!(
        s.out,
        "<rect x=\"0\" y=\"0\" width=\"{W}\" height=\"{total_h}\" rx=\"8\" class=\"bg\"/>"
    );

    // Header.
    let sets = if t.hash_rows >= t.gate_rows {
        "the hash part sets the height"
    } else {
        "the gate part sets the height"
    };
    s.text(
        24.0,
        36.0,
        20.0,
        "t1",
        "start",
        600,
        &format!("{name} · {} · trace map", map.suite),
    );
    s.text(
        24.0,
        60.0,
        13.0,
        "t2",
        "start",
        400,
        &format!(
            "Height h = {} rows (zero knowledge commits 2h = {}); {sets}.",
            group(h as f64),
            group(2.0 * h as f64),
        ),
    );
    s.text(
        24.0,
        78.0,
        13.0,
        "t2",
        "start",
        400,
        &format!(
            "Hash part: {permutations} of {budget} permutations × {rpp} rows = {} rows used. \
             Gate part: {} rows used.",
            group(t.hash_rows as f64),
            group(t.gate_rows as f64),
        ),
    );
    let pq_note = if map.statement.circuit() == CircuitKind::Poq {
        " One circuit for the three roles: every branch is in every proof."
    } else {
        ""
    };
    s.text(
        24.0,
        96.0,
        13.0,
        "t2",
        "start",
        400,
        &format!(
            "Columns: {} hash, {} gate and byte, {} preprocessed, {} LogUp × {} (extension degree \
             {}).{pq_note}",
            t.hash_columns,
            t.gate_columns,
            map.prep_columns,
            map.aux_ext_columns,
            map.ext_degree,
            map.ext_degree,
        ),
    );

    // Legend: the components present, in the fixed order, then padding.
    let used = components(t);
    let mut lx = 24.0;
    let ly = 128.0;
    for (comp, _) in &used {
        let label = (*comp).to_string();
        let w = 12.0 + 6.0 + text_width(&label, 12.0) + 18.0;
        if lx + w > W - 24.0 {
            break;
        }
        let _ = write!(
            s.out,
            "<rect x=\"{lx:.1}\" y=\"{:.1}\" width=\"12\" height=\"12\" rx=\"2\" class=\"c{}\"/>",
            ly - 10.0,
            slot(comp)
        );
        s.text(lx + 18.0, ly, 12.0, "t2", "start", 400, &label);
        lx += w;
    }
    let _ = write!(
        s.out,
        "<rect x=\"{lx:.1}\" y=\"{:.1}\" width=\"12\" height=\"12\" rx=\"2\" class=\"pad\"/>",
        ly - 10.0
    );
    s.text(lx + 18.0, ly, 12.0, "t2", "start", 400, "padding");

    // Panel titles.
    s.text(
        A_X,
        160.0,
        14.0,
        "t1",
        "start",
        600,
        "Coarse: components, columns to scale",
    );
    s.text(
        B_X,
        160.0,
        14.0,
        "t1",
        "start",
        600,
        "Fine: each hash call and gate-row run",
    );

    // Panel A: column groups.
    let groups = [
        ("hash part", t.hash_columns, format!("{}", t.hash_columns)),
        ("gate", t.gate_columns, format!("{}", t.gate_columns)),
        (
            "preprocessed",
            map.prep_columns,
            format!("{}", map.prep_columns),
        ),
        (
            "LogUp",
            map.aux_ext_columns * map.ext_degree,
            format!("{} × {}", map.aux_ext_columns, map.ext_degree),
        ),
    ];
    let total_cols: usize = groups.iter().map(|g| g.1).sum();
    let avail = A_W - GROUP_GAP * 3.0;
    let mut widths: Vec<f64> = groups
        .iter()
        .map(|g| avail * g.1 as f64 / total_cols as f64)
        .collect();
    // Widen narrow groups to the minimum, taking the width from the widest.
    let short: f64 = widths.iter().map(|&w| (MIN_GROUP_W - w).max(0.0)).sum();
    for w in widths.iter_mut() {
        *w = w.max(MIN_GROUP_W);
    }
    if let Some(widest) = widths.iter_mut().max_by(|a, b| a.total_cmp(b)) {
        *widest -= short;
    }
    let mut xs = Vec::new();
    let mut x = A_X;
    for w in &widths {
        xs.push(x);
        x += w + GROUP_GAP;
    }
    for (i, g) in groups.iter().enumerate() {
        let cx = xs[i] + widths[i] / 2.0;
        let title = if widths[i] < 60.0 && g.0 == "preprocessed" {
            "prep."
        } else {
            g.0
        };
        s.text(cx, 188.0, 11.0, "t2", "middle", 400, title);
        s.text(
            cx,
            202.0,
            11.0,
            "t2",
            "middle",
            400,
            &format!("{} cols", g.2),
        );
    }

    // Y axis: row ticks at quarters, gridlines across both panels.
    for q in 0..=4 {
        let row = h * q / 4;
        let y = y_of(row);
        s.hline(A_X - 4.0, B_X + B_HASH_W + B_GAP + B_GATE_W, y, "grid");
        let tick = if q == 2 {
            format!("h/2 = {}", group(row as f64))
        } else {
            group(row as f64)
        };
        s.text(A_X - 8.0, y + 4.0, 11.0, "t2 num", "end", 400, &tick);
    }
    s.text(A_X - 8.0, 202.0, 11.0, "t2", "end", 400, "row");

    // Preprocessed and LogUp: committed at every row.
    for i in 2..4 {
        s.rect(
            xs[i],
            PT,
            widths[i],
            PH,
            "neutral",
            Some(&format!(
                "{}: {} columns, committed at every row (h = {})",
                groups[i].0, groups[i].2, h
            )),
        );
        if widths[i] >= 16.0 {
            s.vtext(
                xs[i] + widths[i] / 2.0 + 4.0,
                PT + PH / 2.0,
                11.0,
                "t2",
                "every row",
            );
        }
    }

    // Coarse: the hash and gate parts by component.
    let hash: Vec<&Segment> = t.segments.iter().filter(|s| s.part == Part::Hash).collect();
    let gate: Vec<&Segment> = t.segments.iter().filter(|s| s.part == Part::Gate).collect();
    for (pi, (segs, used_rows)) in [(&hash, t.hash_rows), (&gate, t.gate_rows)]
        .into_iter()
        .enumerate()
    {
        let (gx, gw) = (xs[pi], widths[pi]);
        for Run {
            key,
            rows,
            permutations: perms,
            ..
        } in runs(segs, |s| vec![s.component().to_string()])
        {
            let comp = &key[0];
            let y = y_of(rows.start);
            let hp = height_px(rows.len());
            let draw_h = if hp >= 3.0 { hp - 1.0 } else { hp.max(0.4) };
            let what = if pi == 0 {
                format!(
                    "{comp} (hash part): rows {}–{}, {} rows, {perms} permutations, {} of h",
                    rows.start,
                    rows.end - 1,
                    rows.len(),
                    pct(rows.len(), h)
                )
            } else {
                format!(
                    "{comp} (gate part): rows {}–{}, {} rows, {} of h",
                    rows.start,
                    rows.end - 1,
                    rows.len(),
                    pct(rows.len(), h)
                )
            };
            s.rect(gx, y, gw, draw_h, &format!("c{}", slot(comp)), Some(&what));
            if pi == 0 && hp >= 15.0 {
                let label = format!("{comp} · {perms} perm.");
                if let Some(l) = fit(&label, gw - 10.0, 11.0) {
                    s.text(
                        gx + 6.0,
                        y + hp / 2.0 + 4.0,
                        11.0,
                        in_fill(slot(comp)),
                        "start",
                        400,
                        &l,
                    );
                }
            }
        }
        // Padding.
        let pad = h - used_rows;
        if pad > 0 {
            let y = y_of(used_rows);
            let hp = height_px(pad);
            let what = if pi == 0 {
                format!(
                    "padding (hash part): {} rows, {} permutations free, {} of h",
                    pad,
                    pad / rpp,
                    pct(pad, h)
                )
            } else {
                format!("padding (gate part): {pad} rows free, {} of h", pct(pad, h))
            };
            s.rect(gx, y, gw, hp, "pad", Some(&what));
            let label = format!("padding {} rows", group(pad as f64));
            let free = format!("{} permutations free", pad / rpp);
            let fits = |t: &str| text_width(t, 11.0) <= gw - 10.0;
            if pi == 0 && hp >= 34.0 && fits(&label) && fits(&free) {
                s.text(
                    gx + 6.0,
                    y + hp / 2.0 - 2.0,
                    11.0,
                    "t1",
                    "start",
                    400,
                    &label,
                );
                s.text(
                    gx + 6.0,
                    y + hp / 2.0 + 12.0,
                    11.0,
                    "t1",
                    "start",
                    400,
                    &free,
                );
            } else if hp >= 15.0 && fits(&label) {
                s.text(
                    gx + 6.0,
                    y + hp / 2.0 + 4.0,
                    11.0,
                    "t1",
                    "start",
                    400,
                    &label,
                );
            } else if hp >= text_width(&label, 11.0) + 8.0 && gw >= 14.0 {
                s.vtext(gx + gw / 2.0 + 4.0, y + hp / 2.0, 11.0, "t1", &label);
            } else if let Some(l) = fit(&group(pad as f64), gw - 4.0, 10.0)
                && hp >= 13.0
            {
                s.text(
                    gx + gw / 2.0,
                    y + hp / 2.0 + 4.0,
                    10.0,
                    "t1",
                    "middle",
                    400,
                    &l,
                );
            }
        }
    }

    // Panel B: fine.
    let parts = [
        (&hash, B_X, B_HASH_W, "hash part", t.hash_rows),
        (
            &gate,
            B_X + B_HASH_W + B_GAP,
            B_GATE_W,
            "gate part",
            t.gate_rows,
        ),
    ];
    for (segs, gx, gw, title, used_rows) in parts {
        s.text(gx + gw / 2.0, 188.0, 11.0, "t2", "middle", 400, title);
        s.text(
            gx + gw / 2.0,
            202.0,
            11.0,
            "t2",
            "middle",
            400,
            if title == "hash part" {
                "one rectangle per hash call"
            } else {
                "one rectangle per labelled run"
            },
        );
        for (i, seg) in segs.iter().enumerate() {
            let y = y_of(seg.rows.start);
            let hp = height_px(seg.rows.len());
            let draw_h = if hp >= 3.0 { hp - 1.0 } else { hp.max(0.4) };
            let label = seg.label.join(" / ");
            let what = if seg.part == Part::Hash {
                format!(
                    "{label}: rows {}–{}, {} rows, {} permutation{}, {} of h",
                    seg.rows.start,
                    seg.rows.end - 1,
                    seg.rows.len(),
                    seg.permutations,
                    if seg.permutations == 1 { "" } else { "s" },
                    pct(seg.rows.len(), h)
                )
            } else {
                format!(
                    "{label}: gate rows {}–{}, {} rows, {} of h",
                    seg.rows.start,
                    seg.rows.end - 1,
                    seg.rows.len(),
                    pct(seg.rows.len(), h)
                )
            };
            let class = if i % 2 == 1 {
                format!("c{} alt", slot(seg.component()))
            } else {
                format!("c{}", slot(seg.component()))
            };
            s.rect(gx, y, gw, draw_h, &class, Some(&what));
        }
        // Section labels: runs of one component and section.
        for Run {
            key,
            rows,
            permutations: perms,
            segments: members,
        } in runs(segs, |s| s.label.iter().take(2).cloned().collect())
        {
            let hp = height_px(rows.len());
            if hp < 14.0 || key.len() < 2 {
                continue;
            }
            let what = if title == "hash part" {
                format!("{} · {members} calls, {perms} perm.", key[1])
            } else {
                format!("{} · {} rows", key[1], rows.len())
            };
            if let Some(l) = fit(&what, gw - 10.0, 11.0) {
                s.text(
                    gx + 6.0,
                    y_of(rows.start) + hp / 2.0 + 4.0,
                    11.0,
                    in_fill(slot(&key[0])),
                    "start",
                    400,
                    &l,
                );
            }
        }
        let pad = h - used_rows;
        if pad > 0 {
            s.rect(
                gx,
                y_of(used_rows),
                gw,
                height_px(pad),
                "pad",
                Some(&format!("padding: {pad} rows, {} of h", pct(pad, h))),
            );
        }
    }

    // The half height, over both panels: what must go for h to halve.
    s.hline(
        A_X - 4.0,
        B_X + B_HASH_W + B_GAP + B_GATE_W,
        y_of(h / 2),
        "axis",
    );

    // Footnote.
    s.text(
        24.0,
        PT + PH + 22.0,
        11.0,
        "t2",
        "start",
        400,
        "Rows run from row 0 (top) to row h − 1; the hairline at h/2 marks what must go for the \
         height to halve. Coarse panel: committed columns to scale (narrow groups widened to 28 px);",
    );
    s.text(
        24.0,
        PT + PH + 37.0,
        11.0,
        "t2",
        "start",
        400,
        "preprocessed and LogUp columns are committed at every row. Fine panel: both parts \
         widened, alternate rectangles lighter; hover a rectangle for its label, rows and share.",
    );

    if has_bytes {
        byte_strip(&mut s, map, PT + PH + 72.0);
    }
    s.out.push_str("</svg>\n");
    s.out
}

/// The byte strip at `top`.
fn byte_strip(s: &mut Svg, map: &Map, top: f64) {
    s.text(
        24.0,
        top,
        14.0,
        "t1",
        "start",
        600,
        "Proof bytes by part, smallest zero-knowledge proof per regime: model (pq-security size), \
         within ±3 % of measured",
    );
    // Legend.
    let mut lx = 24.0;
    let ly = top + 26.0;
    for (i, part) in BYTE_PARTS.iter().enumerate() {
        let _ = write!(
            s.out,
            "<rect x=\"{lx:.1}\" y=\"{:.1}\" width=\"12\" height=\"12\" rx=\"2\" class=\"b{i}\"/>",
            ly - 10.0
        );
        s.text(lx + 18.0, ly, 12.0, "t2", "start", 400, part);
        lx += 18.0 + text_width(part, 12.0) + 22.0;
    }
    let max_total = map
        .bytes
        .iter()
        .filter_map(|(_, b)| b.as_ref().map(RegimeBytes::total))
        .fold(0.0, f64::max);
    let (bx, bw) = (330.0, W - 24.0 - 330.0);
    for (k, (regime, bytes)) in map.bytes.iter().enumerate() {
        let y = top + 48.0 + 56.0 * k as f64;
        let Some(b) = bytes else {
            s.text(
                24.0,
                y + 18.0,
                12.0,
                "t1",
                "start",
                600,
                regime_name(*regime),
            );
            s.text(
                bx,
                y + 18.0,
                12.0,
                "t2",
                "start",
                400,
                "no configuration reaches 128 bits",
            );
            continue;
        };
        let total = b.total();
        s.text(
            24.0,
            y + 12.0,
            12.0,
            "t1",
            "start",
            600,
            &format!("{} · {} B", regime_name(*regime), group(total)),
        );
        s.text(
            24.0,
            y + 28.0,
            11.0,
            "t2",
            "start",
            400,
            &format!(
                "{} ρ = 1/{}, arity 8, final 128, cap {}, {} queries",
                ext_label(b.suite_ext.ext_name()),
                1usize << b.log_blowup,
                b.cap,
                b.queries
            ),
        );
        let g = b.grinding;
        s.text(
            24.0,
            y + 42.0,
            11.0,
            "t2",
            "start",
            400,
            &format!(
                "grinding lookup/ood/batch/commit/query {}/{}/{}/{}/{}",
                g[0], g[1], g[2], g[3], g[4]
            ),
        );
        let scale = bw / max_total;
        let mut x = bx;
        for (i, &part) in b.parts.iter().enumerate() {
            let w = part * scale;
            if w <= 0.0 {
                continue;
            }
            let share = 100.0 * part / total;
            let title = format!(
                "{}: {} B, {share:.1} % of {} B",
                BYTE_PARTS[i],
                group(part),
                group(total)
            );
            let draw_w = if w >= 4.0 { w - 2.0 } else { w.max(0.6) };
            s.rounded(x, y + 4.0, draw_w, 28.0, &format!("b{i}"), &title);
            let label = format!("{share:.0} %");
            if text_width(&label, 11.0) + 10.0 <= draw_w {
                s.text(x + 5.0, y + 22.0, 11.0, in_byte(i), "start", 400, &label);
            }
            x += w;
        }
    }
}

// ---------------------------------------------------------------------------
// Capacity

/// The largest ZKTransfer shapes with `I ≥ 4` inputs and `O ≥ 8` outputs at
/// the default shape's height, per input count.
#[derive(Clone, Debug)]
pub struct Capacity {
    /// The suite.
    pub suite: &'static str,
    /// `(inputs, the most outputs, its permutations)`, `None` when even 8
    /// outputs change the height.
    pub shapes: Vec<(usize, Option<(usize, usize)>)>,
    /// The search stopped at one of its limits ([`CAPACITY_MAX_INPUTS`]
    /// inputs, [`CAPACITY_MAX_OUTPUTS`] outputs) with shapes still fitting:
    /// more may fit than `shapes` says (the document says so).
    pub limited: bool,
}

/// The most inputs the capacity search tries.
pub const CAPACITY_MAX_INPUTS: usize = 6;
/// The most outputs the capacity search tries.
pub const CAPACITY_MAX_OUTPUTS: usize = 64;

fn capacity_of<S: AirSuite>(suite: &'static str) -> Capacity {
    let h = transfer_circuit::<S>().height();
    let perms = |c: &Circuit<S>| c.shape().used_hash_rows / c.trace_map().rows_per_permutation;
    let mut shapes = Vec::new();
    let mut limited = false;
    for inputs in 4..=CAPACITY_MAX_INPUTS {
        let mut best = None;
        for outputs in 8..=CAPACITY_MAX_OUTPUTS {
            let c = transfer_circuit_for::<S>(TransferShape { inputs, outputs });
            if c.height() != h {
                break;
            }
            best = Some((outputs, perms(&c)));
        }
        limited |= best.is_some_and(|(o, _)| o == CAPACITY_MAX_OUTPUTS);
        shapes.push((inputs, best));
        if best.is_none() {
            break;
        }
        limited |= inputs == CAPACITY_MAX_INPUTS;
    }
    Capacity {
        suite,
        shapes,
        limited,
    }
}

/// The generated files, as `(path under the output directory, content)`:
/// one SVG per statement and suite under `trace-maps/`, then the document
/// [`DOC_FILE`]. The binary writes them; the staleness check compares them
/// with the committed ones.
pub fn files(maps: &[Map], capacity: &[Capacity]) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = maps
        .iter()
        .map(|m| {
            let path = format!("trace-maps/{}.svg", file_stem(m.statement, m.suite));
            (path, svg(m))
        })
        .collect();
    out.push((DOC_FILE.to_string(), markdown(maps, capacity)));
    out
}

/// The document's file name under the output directory.
pub const DOC_FILE: &str = "2026-12-09-trace-maps.md";

/// [`Capacity`] on every suite.
pub fn capacity() -> Vec<Capacity> {
    vec![
        capacity_of::<GlP2>("gl-p2"),
        capacity_of::<GlRpo>("gl-rpo"),
        capacity_of::<KbP2>("kb-p2"),
        capacity_of::<KbRpo>("kb-rpo"),
        capacity_of::<GlRpoP2>("gl-rpo-p2"),
        capacity_of::<KbRpoP2>("kb-rpo-p2"),
    ]
}

// ---------------------------------------------------------------------------
// Markdown

/// The document (`docs/benchmarks/2026-12-09-trace-maps.md`) for `maps`
/// (every statement on every suite) and the ZKTransfer `capacity`; the
/// images are `trace-maps/<stem>.svg`.
pub fn markdown(maps: &[Map], capacity: &[Capacity]) -> String {
    let mut md = String::new();
    let _ = writeln!(md, "# Trace maps per statement and suite\n");
    md.push_str(
        "Where each statement circuit's trace goes, by component, on every suite: which \
         components set the height and how much headroom is left. Generated by \
         `cargo run --release -p pq-bench --bin trace_map` from the circuits themselves \
         (`Circuit::trace_map`); every number below is the circuit's, none is typed in.\n\n",
    );
    md.push_str(
        "- **Rows and height.** Every row carries the hash part (one permutation every \
         `rows per permutation` rows, one block per call) and the gate part (one gate or byte \
         range check per row) side by side. The height `h` is the next power of two of the \
         larger of the two, and at least 256. The images are drawn at `h`; zero knowledge \
         (`HidingFriPcs`) commits `2h` rows, the hiding PCS interleaving `h` random rows with the \
         trace.\n\
         - **Labels.** Every hash call and gate row carries a label path \
         (`CircuitBuilder::scoped`): its component, then the statement's section (the module \
         documentation of `statements::{transfer, pol, poq}`, after the spec), down to one hash \
         call or gadget. The labels are metadata only: the AIR, the trace, the preprocessed \
         columns, the circuit digests and the proof bytes are unchanged (pinned for every \
         statement and suite by the circuit-digest and preprocessed-trace tests, and for PoL by \
         the proof-byte test).\n\
         - **Mixed suites.** gl-rpo-p2 and kb-rpo-p2 hash their statements with gl-rpo's and \
         kb-rpo's permutation and prove with Poseidon2 (spec §1.1): their circuits, and so \
         their maps, are gl-rpo's and kb-rpo's; their byte strips are sized with their own \
         proof hash.\n\
         - **ZKTransfer** is drawn at the spec's shape `(4, 8)`. **PoQ** has one circuit for \
         its three roles (Core, Leader, Pow): every branch is computed in every proof, so one \
         map serves the three.\n\
         - **Hover.** Every rectangle of an image has a tooltip (label, rows, permutations, share \
         of `h`): open the SVG on its own to read them.\n\n",
    );

    md.push_str("## How to read an image\n\n");
    md.push_str(
        "- **Coarse panel (left).** The committed columns, to scale (a group narrower than 28 px \
         is widened to 28 px): the hash part's main columns, the gate and byte part's, the \
         preprocessed columns and the auxiliary LogUp columns (extension columns × the degree \
         of the suite's smaller extension, GL³ or KB⁵). Rows run from row 0 at the top. The rows \
         each component uses in the hash and gate parts are colored by component; padding is \
         grey with its count; preprocessed and LogUp columns are committed at every row. A \
         hairline marks `h/2`: everything below it must go for the height to halve.\n\
         - **Fine panel (right).** The hash and gate parts again, widened: one rectangle per \
         hash call, one per run of gate rows with one label, alternate rectangles lighter, \
         sections named where they are tall enough.\n\
         - **Byte strip (bottom).** Per regime, the expected bytes of the smallest \
         zero-knowledge proof at the regime's winning FRI shape after the AIR optimization \
         ([matrix, AIR optimization](2026-12-09-prover-a-matrix.md#air-optimization)): \
         proven-UDR `ρ = 1/16`, proven-JB and conjectured `ρ = 1/128`, arity 8, final polynomial \
         128. The suite's two extensions and the caps 0–4 are searched; queries and grinding are \
         the calculator's own (`pq_security::tune`, query proof of work 16, other sites at most \
         16 bits), the bytes `pq_security::size` on the current circuit: the model, within ±3 % \
         of the measured proofs ([matrix, model accuracy](2026-12-09-prover-a-matrix.md#model-accuracy)). \
         The figures are calculator v2's ([calculator v2](2026-12-10-prover-a-fast.md#calculator-v2)), \
         regenerated when it replaced calculator v1: the matrix document's are v1's, so a query \
         count or a grinding site here can differ from the matrix's for the same shape. \
         Bars share one scale per image. Parts: Merkle paths (the input trees' and FRI layers' \
         multi-proofs), leaf openings (opened rows, their salts, the random codewords' \
         openings), FRI layers (commitments, sibling values, salts), the final polynomial, the \
         proof-of-work witnesses, other (trace commitments, out-of-domain values, lengths).\n\n",
    );

    md.push_str("## Components\n\n");
    md.push_str(
        "One color per component in every image (`statements::COMPONENTS`, in this order):\n\n",
    );
    for (comp, what) in COMPONENTS.iter().zip(COMPONENT_NOTES) {
        let _ = writeln!(md, "- **{comp}**: {what}");
    }
    md.push_str("- **padding** (grey): rows no component uses.\n\n");

    md.push_str("## What the maps show\n\n");
    for &statement in &STATEMENTS {
        let ms: Vec<&Map> = maps.iter().filter(|m| m.statement == statement).collect();
        let _ = writeln!(md, "- **{}.** {}", statement_name(statement), summary(&ms));
    }
    md.push('\n');

    for &statement in &STATEMENTS {
        let name = statement_name(statement);
        let _ = writeln!(md, "## {name}\n");
        let ms: Vec<&Map> = maps.iter().filter(|m| m.statement == statement).collect();
        for m in &ms {
            let _ = writeln!(
                md,
                "![{name} trace map, {}](trace-maps/{}.svg)\n",
                m.suite,
                file_stem(statement, m.suite)
            );
        }
        let _ = writeln!(md, "### {name}: components\n");
        md.push_str(
            "Per suite, each component's hash calls, permutations and rows in each part, as a \
             share of the height `h`.\n\n",
        );
        md.push_str(
            "| suite | component | hash calls | permutations | hash rows | share of h | gate rows | share of h |\n\
             |---|---|---:|---:|---:|---:|---:|---:|\n",
        );
        for m in &ms {
            let h = m.trace.height;
            for (comp, u) in components(&m.trace) {
                let _ = writeln!(
                    md,
                    "| {} | {comp} | {} | {} | {} | {} | {} | {} |",
                    m.suite,
                    u.calls,
                    u.permutations,
                    group(u.hash_rows as f64),
                    pct(u.hash_rows, h),
                    group(u.gate_rows as f64),
                    pct(u.gate_rows, h),
                );
            }
            let t = &m.trace;
            let _ = writeln!(
                md,
                "| {} | **total used** | {} | {} | {} | {} | {} | {} |",
                m.suite,
                t.segments.iter().filter(|s| s.part == Part::Hash).count(),
                t.hash_rows / t.rows_per_permutation,
                group(t.hash_rows as f64),
                pct(t.hash_rows, h),
                group(t.gate_rows as f64),
                pct(t.gate_rows, h),
            );
        }
        md.push('\n');
        let _ = writeln!(md, "### {name}: headroom\n");
        md.push_str(
            "The part that sets the height, what is left before the next power of two, and what \
             would have to go to halve the height.\n\n",
        );
        md.push_str(
            "| suite | h (ZK commits 2h) | rows per permutation | permutations used / budget | spare permutations | gate rows used / h | spare gate rows | sets h | to reach h/2 |\n\
             |---|---:|---:|---:|---:|---:|---:|---|---|\n",
        );
        for m in &ms {
            let t = &m.trace;
            let (h, rpp) = (t.height, t.rows_per_permutation);
            let perms = t.hash_rows / rpp;
            let half = h / 2;
            let cut = if h <= 256 {
                "at the 256-row minimum".to_string()
            } else {
                let mut parts = Vec::new();
                if t.hash_rows > half {
                    parts.push(format!(
                        "{} permutations",
                        (t.hash_rows - half).div_ceil(rpp)
                    ));
                }
                if t.gate_rows > half {
                    parts.push(format!("{} gate rows", group((t.gate_rows - half) as f64)));
                }
                format!("cut {}", parts.join(" and "))
            };
            let _ = writeln!(
                md,
                "| {} | {} ({}) | {rpp} | {perms} / {} | {} | {} / {} | {} | {} | {cut} |",
                m.suite,
                group(h as f64),
                group(2.0 * h as f64),
                h / rpp,
                h / rpp - perms,
                group(t.gate_rows as f64),
                group(h as f64),
                group((h - t.gate_rows) as f64),
                if t.hash_rows >= t.gate_rows {
                    "hash part"
                } else {
                    "gate part"
                },
            );
        }
        md.push('\n');
        if statement == Statement::ZkTransfer {
            md.push_str(
                "**Capacity.** `(4, 8)` is fixed by the logos-lips spec `zkTransfer(4, 8, 40)`; \
                 more slots would be a spec proposal. The spare permutations hold, at the same \
                 height (built with `transfer_circuit_for`, the most outputs for each input \
                 count; [AIR options, capacity](2026-12-09-air-options.md#capacity-at-equal-proof-size)):\n\n",
            );
            md.push_str("| suite | spare permutations at (4, 8) | 4 inputs | 5 inputs | 6 inputs |\n|---|---:|---|---|---|\n");
            for c in capacity {
                let m = ms
                    .iter()
                    .find(|m| m.suite == c.suite)
                    .expect("a map per suite");
                let t = &m.trace;
                let spare =
                    t.height / t.rows_per_permutation - t.hash_rows / t.rows_per_permutation;
                let cell = |i: usize| -> String {
                    match c.shapes.iter().find(|s| s.0 == i) {
                        Some((_, Some((o, p)))) => format!("up to ({i}, {o}): {p} permutations"),
                        _ => "—".to_string(),
                    }
                };
                let _ = writeln!(
                    md,
                    "| {} | {spare} | {} | {} | {} |",
                    c.suite,
                    cell(4),
                    cell(5),
                    cell(6)
                );
            }
            let limited: Vec<&str> = capacity
                .iter()
                .filter(|c| c.limited)
                .map(|c| c.suite)
                .collect();
            if !limited.is_empty() {
                let _ = writeln!(
                    md,
                    "\n{}: the search stopped at its limit ({CAPACITY_MAX_INPUTS} inputs, \
                     {CAPACITY_MAX_OUTPUTS} outputs) with shapes still fitting; more may fit.",
                    limited.join(", ")
                );
            }
            md.push('\n');
        }
        let _ = writeln!(md, "### {name}: proof bytes\n");
        md.push_str(
            "The byte strips' figures: the smallest zero-knowledge proof per regime and suite at \
             the winning FRI shape (model).\n\n",
        );
        md.push_str(
            "| suite | regime | extension | ρ | cap | queries | grinding l/o/b/c/q | expected bytes | Merkle paths | leaf openings | FRI layers |\n\
             |---|---|---|---|---:|---:|---|---:|---:|---:|---:|\n",
        );
        for m in &ms {
            for (regime, b) in &m.bytes {
                match b {
                    Some(b) => {
                        let total = b.total();
                        let g = b.grinding;
                        let _ = writeln!(
                            md,
                            "| {} | {} | {} | 1/{} | {} | {} | {}/{}/{}/{}/{} | {} | {:.1} % | {:.1} % | {:.1} % |",
                            m.suite,
                            regime_name(*regime),
                            ext_label(b.suite_ext.ext_name()),
                            1usize << b.log_blowup,
                            b.cap,
                            b.queries,
                            g[0],
                            g[1],
                            g[2],
                            g[3],
                            g[4],
                            group(total),
                            100.0 * b.parts[0] / total,
                            100.0 * b.parts[1] / total,
                            100.0 * b.parts[2] / total,
                        );
                    }
                    None => {
                        let _ = writeln!(
                            md,
                            "| {} | {} | — | — | — | — | — | infeasible | — | — | — |",
                            m.suite,
                            regime_name(*regime)
                        );
                    }
                }
            }
        }
        md.push('\n');
    }
    md
}

/// What each component of [`COMPONENTS`] holds.
const COMPONENT_NOTES: [&str; 8] = [
    "every Merkle path's levels, the set and IMT leaves they start from, and the comparisons of \
     their roots (ZKTransfer C3, PoL P1 and P3, PoQ Q3's `registered` and Q4's `aged`).",
    "`cm` of every note read or created, and ZKTransfer's masked output commitments `C_j`.",
    "the key derivations, the nullifiers, their masking, distinctness (C2) and non-membership \
     (PoL P4–P5, PoQ's `unspent`), PoQ's selection randomness and key nullifier.",
    "activity flags, limb ranges and the slot conditions on them (C1, C4), PoQ's role flags, \
     mux and role check, its slot window (Q1) and quota ranges (Q2).",
    "the ticket derivation, P0 (`t0`, `t1` below the VRF order), the threshold and the winning \
     comparison.",
    "ZKTransfer's nonce seed and output nonces, PoL's entropy contribution and reward nonce.",
    "ZKTransfer's C5 column equations and carries.",
    "PoQ's Q5: the PoW ticket, the difficulty and the comparison.",
];

/// One line on `maps` (one statement, every suite): what sets the height,
/// the largest components, the spare room.
fn summary(maps: &[&Map]) -> String {
    let mut out = Vec::new();
    for m in maps {
        let t = &m.trace;
        let h = t.height;
        let comps = components(t);
        let (part, used) = if t.hash_rows >= t.gate_rows {
            ("hash", t.hash_rows)
        } else {
            ("gate", t.gate_rows)
        };
        let top = comps
            .iter()
            .max_by_key(|(_, u)| {
                if part == "hash" {
                    u.hash_rows
                } else {
                    u.gate_rows
                }
            })
            .map(|(c, u)| {
                let rows = if part == "hash" {
                    u.hash_rows
                } else {
                    u.gate_rows
                };
                format!("{c}, {} of h", pct(rows, h))
            })
            .unwrap_or_default();
        out.push(format!(
            "{}: h = {}, set by the {part} part ({} of h used; its largest component: {top})",
            m.suite,
            group(h as f64),
            pct(used, h),
        ));
    }
    out.join("; ") + "."
}
