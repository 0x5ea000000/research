//! The layout compiler: assigns every gate to a row and every hash call to
//! its permutation rows, every wire cell to the wire bus with an id and a
//! count, fills the preprocessed trace, and checks the bus.
//!
//! # Rows and parts
//!
//! Every row carries the same parts side by side: the **gate part**, the
//! **byte part** and, in a circuit with hash calls, the **hash part**. The
//! parts run in parallel from row 0; the height is the next power of two of
//! `max(gate rows, hash rows, 256)` (the byte table needs 256 rows; the hash
//! rows are the calls' permutations, `PermutationAir::rows_per_permutation()`
//! rows each). Each part owns a contiguous range of main, preprocessed and
//! periodic columns: [`MAIN`] and [`PREP`] for the gate and byte parts,
//! [`HashCols`] after them for the hash part; the byte table is the last
//! periodic column.
//!
//! | part | main | preprocessed | periodic |
//! |------|------|--------------|----------|
//! | gate | `w0..w3` | `q_m, q_0..q_3, q_c`, `id_0..id_3`, `cnt_0..cnt_3` | |
//! | byte | `mult` | `q_rng` | `table` (`0..256`, period 256) |
//! | (all) | | `first` | |
//! | hash | `HashAir` main (state, S-box cells, absorbed `a`, digest `h`), `bit`, kb-rpo's port values (one per port) | `HashAir` preprocessed (Jive and block selectors, IV, mode selectors), per input port `pin_id`, `pin_cnt`, per output port `pout_id`, `pout_cnt`, then `link` | `HashAir` periodic (round constants and selectors, `Hold`, output row), per input port `pin_sel_0..pin_sel_W`, per output port `pout_sel_0..pout_sel_{D−1}` |
//!
//! The hash part's periodic columns have one period per permutation
//! (`PermutationAir::rows_per_permutation()`, a power of two dividing the
//! height): they hold what every permutation repeats; the byte table has
//! period 256 (the height is at least 256). The verifier evaluates them
//! itself. Preprocessed columns hold the schedule.
//!
//! Padding rows: every main and preprocessed cell zero, except the hash
//! part's main cells, which hold permutations of
//! the zero state (`HashAir::padding_rows`): the periodic round constraints
//! hold on every row.
//!
//! # The wire bus
//!
//! Bus `"wire"` carries tuples `(id, value)`, `id = wire index + 1`. Each wire
//! has one **source** and any number of **uses**: the source sends the tuple
//! with count `+n` (`n` = the wire's uses), each use receives it with count
//! `−1`, so the bus balances iff every use holds the source's value.
//!
//! - The source of a public wire is the row-0 tuple `(id, pv_i)` with count
//!   `first · n` (`pv_i` the proof's `i`-th public value), of a constant wire
//!   the row-0 tuple `(id, c)`; every cell of these wires is a use.
//! - The source of a digest wire is its output port (below); every cell of
//!   it is a use. A digest element with no use has no port.
//! - The source of any other wire (witness, hint output) is its first cell
//!   (gate cells first, then input ports in call order); its other cells are
//!   uses. A wire with a single cell is *local*: count `0`, not on the bus —
//!   a gate cell, or a hash data lane laid out as the wire (no port).
//!
//! In a gate cell the tuple is `(id_k, w_k)` with count `cnt_k`, all
//! preprocessed. An unbound slot and a local cell have `id_k = cnt_k = 0`.
//!
//! # Hash ports
//!
//! Each row of the hash part has [`pin_ports`] input ports (one on gl-p2
//! and kb-p2; two on gl-rpo and four on kb-rpo, whose permutations have 8
//! rows for `W + 1 = 13` and 25 slots) and
//! [`HashAir::digest_ports`] output ports (one, two on kb-rpo), all on the
//! wire bus, with one-hot **periodic** selectors (the same pattern in every
//! permutation) and preprocessed ids and counts (the schedule):
//!
//! - input port `p`: `(pin_id_p, Σ_l pin_sel_{p,l} · a_l + pin_sel_{p,W} ·
//!   bit)` with count `pin_cnt_p`. The `W` absorbed lanes and the bit are
//!   `W + 1` *slots*: slot `s < W` is lane `(D + s) mod W`, slot `W` the
//!   bit; slot `s` is read by port `⌊s / n⌋` on row `s mod n` of a
//!   permutation (`n = rows_per_permutation()`). So a sponge's input element
//!   `j·R + r` (its permutation `j`'s rate lane `D + r`) is slot `r`; a
//!   Jive input lane `l ∈ D..2D` slot `l − D`, `l ∈ 0..D` slot `W − D + l`;
//!   a Merkle level's bit slot `W` (held across the permutation, read by
//!   Link on row 0). With `n > W` (gl-p2, kb-p2) every slot is on port 0,
//!   row `s`; gl-rpo (`n = 8`, `W = 12`) has slots `0..8` on port 0 and
//!   `8..13` on port 1 (its bit on row 4); kb-rpo (`n = 8`, `W = 24`) slots
//!   `8p..8p + 8` on port `p < 3` and its bit alone on port 3, row 0.
//! - output port `q`: `(pout_id_q, Σ_e pout_sel_{q,e} · h_e)` with count
//!   `pout_cnt_q`: with `L` the rows of a call's digest window
//!   ([`HashAir::window_len`]: `D`, 5 on kb-rpo), the window's row `j`
//!   (row `rows_per_permutation() − L + j` of the call's last permutation)
//!   exposes digest element `q·L + j` on port `q`.
//!
//! A port is on the bus only where its preprocessed count is non-zero: the
//! periodic selector fixes which cell a row's port reads, the schedule
//! whether it reads it. The port values have degree 2 (selector times
//! cell): in zero knowledge (fraction columns of degree 4) each port tuple
//! but the first input port's sits alone in its LogUp fraction column, so
//! every port beyond two costs one auxiliary column.
//!
//! # The byte bus
//!
//! Bus `"byte"` carries 1-tuples: the query `(w0)` with count `q_rng` and the
//! table entry `(table)` with count `−mult`; `mult` (main) is the number of
//! queries of each byte on rows `0..256`, filled by the trace generator, and
//! zero on the rows where the periodic table repeats.

use std::ops::Range;
use std::sync::Arc;

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_matrix::dense::RowMajorMatrix;
use pq_air::{AirSuite, HashAir, HashCallShape, PermutationAir};

use crate::Circuit;
use crate::air::{HashPart, StatementAir};
#[cfg(any(test, feature = "test-config"))]
pub(crate) use crate::builder::LayoutFault;
use crate::builder::{Program, WireDef};
use crate::hash::{CallKind, LaneBinding};

/// Without the test hooks there is no fault to inject.
#[cfg(not(any(test, feature = "test-config")))]
#[derive(Clone, Copy, Debug)]
pub(crate) enum LayoutFault {}

/// The name of the wire bus.
pub(crate) const WIRE_BUS: &str = "wire";
/// The name of the byte bus.
pub(crate) const BYTE_BUS: &str = "byte";
/// The byte table's size: its entries are `0..256`.
pub(crate) const BYTE_TABLE: usize = 256;

/// Main columns of the gate and byte parts.
#[derive(Clone, Debug)]
pub(crate) struct MainCols {
    /// Gate part: `w0..w3`.
    pub(crate) w: Range<usize>,
    /// Byte part: the multiplicity of the table entry on this row.
    pub(crate) mult: usize,
    /// Width of the gate and byte parts.
    pub(crate) width: usize,
}

/// Preprocessed columns of the gate and byte parts.
#[derive(Clone, Debug)]
pub(crate) struct PrepCols {
    /// Gate part: `q_m`.
    pub(crate) q_m: usize,
    /// Gate part: `q_0..q_3`.
    pub(crate) q: Range<usize>,
    /// Gate part: `q_c`.
    pub(crate) q_c: usize,
    /// Gate part: the bus id of each slot.
    pub(crate) id: Range<usize>,
    /// Gate part: the bus count of each slot.
    pub(crate) cnt: Range<usize>,
    /// `1` on row 0 only: the row of the public and constant tuples.
    pub(crate) first: usize,
    /// Byte part: the byte query on `w0` is on.
    pub(crate) q_rng: usize,
    /// Width of the gate and byte parts.
    pub(crate) width: usize,
}

/// The main column map of the gate and byte parts.
pub(crate) const MAIN: MainCols = MainCols {
    w: 0..4,
    mult: 4,
    width: 5,
};

/// The preprocessed column map of the gate and byte parts.
pub(crate) const PREP: PrepCols = PrepCols {
    q_m: 0,
    q: 1..5,
    q_c: 5,
    id: 6..10,
    cnt: 10..14,
    first: 14,
    q_rng: 15,
    width: 16,
};

/// The columns of the hash part (absolute indices), after the gate and byte
/// parts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HashCols {
    /// Main: the `HashAir` columns.
    pub(crate) main: Range<usize>,
    /// Main: the Merkle path bit, held across a Jive permutation.
    pub(crate) bit: usize,
    /// Main: the value each port reads, input ports then output ports,
    /// where the ports' values have degree 1 ([`degree_one_ports`]); empty
    /// otherwise.
    pub(crate) port_values: Range<usize>,
    /// Preprocessed: the `HashAir` columns.
    pub(crate) prep: Range<usize>,
    /// Periodic: the `HashAir` columns.
    pub(crate) periodic: Range<usize>,
    /// The input ports ([`pin_ports`] of them).
    pub(crate) pins: Vec<PinCols>,
    /// The output ports ([`HashAir::digest_ports`] of them): periodic
    /// selectors over the digest elements `0..D`, preprocessed id and count.
    pub(crate) pouts: Vec<PinCols>,
    /// Preprocessed: the digest row of a call whose next call is a Merkle
    /// level it is the accumulator of.
    pub(crate) link: usize,
    /// Preprocessed: `HashAir`'s Jive selector, every row of a Jive
    /// permutation.
    pub(crate) jive: usize,
    /// The schedule's sponge block lengths (`HashAir::blocks`).
    pub(crate) blocks: Vec<usize>,
    /// Total main width.
    pub(crate) main_width: usize,
    /// Total preprocessed width.
    pub(crate) prep_width: usize,
    /// Total periodic width.
    pub(crate) periodic_width: usize,
}

/// The columns of one input or output port.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PinCols {
    /// Periodic: its selectors, lanes `0..W` then `bit` (an input port) or
    /// digest elements `0..D` (an output port).
    pub(crate) sel: Range<usize>,
    /// Preprocessed: its bus id.
    pub(crate) id: usize,
    /// Preprocessed: its bus count.
    pub(crate) cnt: usize,
}

impl HashCols {
    /// The hash part's columns for suite `S` and the schedule's sponge
    /// block lengths `blocks` (`HashAir::blocks`).
    pub(crate) fn of<S: AirSuite>(blocks: &[usize]) -> Self {
        let main = MAIN.width..MAIN.width + HashAir::<S>::main_width();
        let bit = main.end;
        let prep = PREP.width..PREP.width + HashAir::<S>::prep_width_of(blocks.len());
        let periodic = 0..HashAir::<S>::periodic_width();
        let ports = pin_ports::<S>();
        let pins: Vec<PinCols> = (0..ports)
            .map(|p| {
                let sel = periodic.end + p * (S::WIDTH + 1);
                PinCols {
                    sel: sel..sel + S::WIDTH + 1,
                    id: prep.end + 2 * p,
                    cnt: prep.end + 2 * p + 1,
                }
            })
            .collect();
        let after = prep.end + 2 * ports;
        let pin_end = periodic.end + ports * (S::WIDTH + 1);
        let (d, outs) = (S::DIGEST_LEN, HashAir::<S>::digest_ports());
        let pouts: Vec<PinCols> = (0..outs)
            .map(|p| PinCols {
                sel: pin_end + p * d..pin_end + (p + 1) * d,
                id: after + 2 * p,
                cnt: after + 2 * p + 1,
            })
            .collect();
        let after = after + 2 * outs;
        let link = after;
        let jive = prep.start + HashAir::<S>::jive_column();
        let n_ports = if degree_one_ports::<S>() {
            ports + outs
        } else {
            0
        };
        let port_values = bit + 1..bit + 1 + n_ports;
        Self {
            main,
            bit,
            prep,
            periodic,
            pins,
            pouts,
            link,
            jive,
            blocks: blocks.to_vec(),
            port_values: port_values.clone(),
            main_width: port_values.end,
            prep_width: link + 1,
            periodic_width: pin_end + outs * d,
        }
    }

    /// The hash part's periodic columns, one period per permutation: the
    /// `HashAir`'s, each input port's selectors ([`pin_lane`]), the
    /// output-port selectors ([`pout_elem`]).
    pub(crate) fn periodic_columns<S: AirSuite>(&self) -> Vec<Vec<S::F>> {
        let rpp = PermutationAir::<S>::rows_per_permutation();
        let one_hot = |at: &dyn Fn(usize) -> Option<usize>, n: usize| -> Vec<Vec<S::F>> {
            (0..n)
                .map(|k| {
                    (0..rpp)
                        .map(|r| S::F::from_bool(at(r) == Some(k)))
                        .collect()
                })
                .collect()
        };
        let mut columns = HashAir::<S>::periodic_table();
        for port in 0..self.pins.len() {
            columns.extend(one_hot(&|r| pin_lane::<S>(port, r), S::WIDTH + 1));
        }
        for port in 0..self.pouts.len() {
            columns.extend(one_hot(&|r| pout_elem::<S>(port, r), S::DIGEST_LEN));
        }
        debug_assert_eq!(columns.len(), self.periodic_width);
        columns
    }
}

/// Whether each port reads its value from a main column of its own (degree
/// 1, three tuples per LogUp fraction column) instead of the selector sum
/// (degree 2, a column each): where a row has more than three ports
/// (kb-rpo: four input, two output). The column `v` of a port is fixed by
/// `sel_l·(v − cell_l) = 0` for every cell `l` it may read and
/// `(1 − Σ_l sel_l)·v = 0` (degree 2).
pub(crate) fn degree_one_ports<S: AirSuite>() -> bool {
    pin_ports::<S>() + HashAir::<S>::digest_ports() > 3
}

/// The input ports per row: the `W` lanes and the bit take `W + 1` slots,
/// `rows_per_permutation()` per port (module documentation). One on every
/// suite whose permutations have more than `W` rows; two on gl-rpo (8 rows,
/// 13 slots), four on kb-rpo (8 rows, 25 slots).
pub(crate) fn pin_ports<S: AirSuite>() -> usize {
    (S::WIDTH + 1).div_ceil(PermutationAir::<S>::rows_per_permutation())
}

/// The input slot of absorbed lane `lane` (`W`: the bit): `(lane − D) mod
/// W`, the bit's `W`.
pub(crate) fn lane_slot<S: AirSuite>(lane: usize) -> usize {
    let w = S::WIDTH;
    if lane < w {
        (lane + w - S::DIGEST_LEN) % w
    } else {
        w
    }
}

/// The lane (`W`: the bit) input port `port` reads on row `r` of a
/// permutation: slot `port · rows_per_permutation() + r`, whose lane is
/// `(D + slot) mod W` for a slot below `W` and the bit for slot `W`; none
/// past it.
pub(crate) fn pin_lane<S: AirSuite>(port: usize, r: usize) -> Option<usize> {
    let (w, rpp) = (S::WIDTH, PermutationAir::<S>::rows_per_permutation());
    let slot = port * rpp + r;
    match slot {
        _ if r >= rpp => None,
        s if s < w => Some((S::DIGEST_LEN + s) % w),
        s if s == w => Some(w),
        _ => None,
    }
}

/// The digest element row `r` of a permutation exposes on output port
/// `port`: with `L` the window's rows ([`HashAir::window_len`]), element
/// `port · L + j` on the window's row `j` (row `rows_per_permutation() − L +
/// j`), if below `D`; none before the window.
pub(crate) fn pout_elem<S: AirSuite>(port: usize, r: usize) -> Option<usize> {
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let l = HashAir::<S>::window_len();
    if r >= rpp {
        return None;
    }
    let e = port * l + r.checked_sub(rpp - l)?;
    (e < S::DIGEST_LEN).then_some(e)
}

/// The value of a row-0 tuple.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Row0Value<F> {
    /// The `i`-th public value.
    Public(usize),
    /// A literal.
    Constant(F),
}

/// A row-0 tuple of the wire bus: `(id, value)` with count `first · n`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Row0Tuple<F> {
    pub(crate) id: u32,
    pub(crate) value: Row0Value<F>,
    pub(crate) n: u32,
}

/// The role of a wire's cell on the wire bus.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CellRole {
    /// The wire's source: count `+n`, `n ≥ 1` its uses.
    Source,
    /// A use: count `−1`.
    Use,
    /// The wire's only cell: count `0`, not on the bus.
    Local,
}

/// A main-trace cell holding a wire.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WireCell {
    /// Its row.
    pub row: usize,
    /// Its main column.
    pub column: usize,
    /// Its role on the wire bus.
    pub role: CellRole,
}

/// Where a bus entry of a wire is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Origin {
    /// The row-0 tuple of a public or constant wire.
    Row0,
    /// Gate slot `slot` of row `row`.
    Cell { row: usize, slot: usize },
    /// Input port `port` of row `row`, selector `sel` (lane `sel < W`, or
    /// the bit for `sel = W`).
    Pin { row: usize, port: usize, sel: usize },
    /// Output port `port` of row `row`, digest element `elem`.
    Pout {
        row: usize,
        port: usize,
        elem: usize,
    },
}

/// One bus entry of a wire.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    origin: Origin,
    count: i64,
    source: bool,
}

/// Where the hash calls sit in the rows: the `HashAir` of their schedule and
/// each call's input and output port positions.
struct HashPlan<S: AirSuite> {
    air: HashAir<S>,
}

impl<S: AirSuite> HashPlan<S> {
    /// The trace row of row `r` of permutation `perm` of `call`.
    fn row(&self, call: usize, perm: usize, r: usize) -> usize {
        let rpp = PermutationAir::<S>::rows_per_permutation();
        (self.air.first_permutation(call) + perm) * rpp + r
    }

    /// The input port of lane `lane` of `call` (hash module: sponge input
    /// `i`, Jive lane `l`, Merkle bit lane `2D`): the port and row whose
    /// periodic selector is that lane ([`lane_slot`], [`pin_lane`]).
    fn pin(&self, call: usize, lane: usize) -> Origin {
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let rpp = PermutationAir::<S>::rows_per_permutation();
        let (perm, sel) = match self.air.schedule[call] {
            HashCallShape::Sponge { .. } => (lane / (w - d), d + lane % (w - d)),
            HashCallShape::Jive if lane == 2 * d => (0, w),
            HashCallShape::Jive => (0, lane),
        };
        let slot = lane_slot::<S>(sel);
        Origin::Pin {
            row: self.row(call, perm, slot % rpp),
            port: slot / rpp,
            sel,
        }
    }

    /// The output port of digest element `elem` of `call`: port `elem / L`
    /// on row `elem mod L` of its window (`L` rows).
    fn pout(&self, call: usize, elem: usize) -> Origin {
        let l = HashAir::<S>::window_len();
        Origin::Pout {
            row: self.air.digest_row(call) + 1 - l + elem % l,
            port: elem / l,
            elem,
        }
    }
}

/// The cells of every wire, in declaration order: gate cells, then input
/// ports in call order.
fn wire_occurrences<S: AirSuite>(
    program: &Program<S::F>,
    plan: Option<&HashPlan<S>>,
) -> Vec<Vec<Origin>> {
    let mut cells: Vec<Vec<Origin>> = vec![Vec::new(); program.wires.len()];
    for (row, gate_row) in program.rows.iter().enumerate() {
        for (slot, w) in gate_row.wires.iter().enumerate() {
            if let Some(w) = w {
                cells[w.index()].push(Origin::Cell { row, slot });
            }
        }
    }
    if let Some(plan) = plan {
        for (call, rec) in program.calls.iter().enumerate() {
            for (lane, w) in rec.wire_lanes(S::DIGEST_LEN) {
                cells[w.index()].push(plan.pin(call, lane));
            }
        }
    }
    cells
}

/// The bus entries of every wire, in declaration order.
///
/// # Panics
///
/// If a public wire other than a `public_unconstrained` one has no use: a
/// public value nothing binds.
fn bus_entries<S: AirSuite>(
    program: &Program<S::F>,
    occurrences: Vec<Vec<Origin>>,
    plan: Option<&HashPlan<S>>,
) -> Vec<Vec<Entry>> {
    program
        .wires
        .iter()
        .zip(occurrences)
        .map(|(def, cells)| {
            let mut entries = Vec::with_capacity(cells.len() + 1);
            let mut uses = cells.into_iter();
            let source = match *def {
                // The row-0 tuple is the source; it exists only if used.
                WireDef::Public { .. } | WireDef::Constant(_) => Origin::Row0,
                // The output port is the source; it exists only if used.
                WireDef::Digest { call, elem } => plan
                    .expect("a digest wire has a hash call")
                    .pout(call, elem),
                WireDef::Witness(_) | WireDef::Hint { .. } => match uses.next() {
                    Some(first) => first,
                    None => return entries,
                },
            };
            let uses: Vec<Origin> = uses.collect();
            let defined = !matches!(def, WireDef::Witness(_) | WireDef::Hint { .. });
            if defined && uses.is_empty() {
                if let WireDef::Public {
                    index,
                    transcript_only: false,
                } = def
                {
                    panic!(
                        "public wire {index} has no use (declare it with \
                         `public_unconstrained` if only the transcript binds it)"
                    );
                }
                return entries;
            }
            entries.push(Entry {
                origin: source,
                count: uses.len() as i64,
                source: true,
            });
            entries.extend(uses.into_iter().map(|origin| Entry {
                origin,
                count: -1,
                source: false,
            }));
            entries
        })
        .collect()
}

/// Without the test hooks there is no fault to inject.
#[cfg(not(any(test, feature = "test-config")))]
fn inject(_: &mut [Vec<Entry>], faults: &[LayoutFault]) {
    if let Some(&fault) = faults.first() {
        match fault {}
    }
}

/// Applies the injected faults (tests of [`check_bus`] only).
#[cfg(any(test, feature = "test-config"))]
fn inject(entries: &mut [Vec<Entry>], faults: &[LayoutFault]) {
    for fault in faults {
        match *fault {
            LayoutFault::ExtraSource(w) => {
                let entry = entries[w.index()]
                    .iter_mut()
                    .find(|e| !e.source)
                    .expect("ExtraSource: the wire has a use");
                entry.source = true;
                entry.count = 1;
            }
            LayoutFault::SourceCount(w, delta) => {
                let entry = entries[w.index()]
                    .iter_mut()
                    .find(|e| e.source)
                    .expect("SourceCount: the wire has a source");
                entry.count += delta;
            }
        }
    }
}

/// The bus check: every wire on the bus has exactly one source, every
/// other entry is a use of count `−1`, and its counts sum to zero.
///
/// # Panics
///
/// On the first wire that breaks a rule.
fn check_bus(entries: &[Vec<Entry>]) {
    for (index, entries) in entries.iter().enumerate() {
        if entries.is_empty() {
            continue;
        }
        let sources = entries.iter().filter(|e| e.source).count();
        assert!(
            sources <= 1,
            "wire {index}: two sources on the wire bus ({sources})"
        );
        assert_eq!(
            sources, 1,
            "wire {index}: uses but no source on the wire bus"
        );
        for e in entries.iter().filter(|e| !e.source) {
            assert_eq!(e.count, -1, "wire {index}: a use of count {}", e.count);
        }
        let sum: i64 = entries.iter().map(|e| e.count).sum();
        assert_eq!(sum, 0, "wire {index}: bus counts sum to {sum}, not 0");
    }
}

/// The Merkle siblings are laid out as their lanes (free witness): each must
/// be a witness or hint wire with no cell and no other sibling slot.
///
/// # Panics
///
/// On the first sibling wire that breaks the rule.
fn check_siblings<F>(program: &Program<F>, occurrences: &[Vec<Origin>]) {
    let mut seen = vec![false; program.wires.len()];
    for rec in &program.calls {
        if let CallKind::MerkleLevel { sibling, .. } = &rec.kind {
            for &w in sibling {
                let i = w.index();
                assert!(
                    matches!(program.wires[i], WireDef::Witness(_) | WireDef::Hint { .. }),
                    "Merkle sibling wire {i} is not a witness or hint wire"
                );
                assert!(
                    occurrences[i].is_empty() && !seen[i],
                    "Merkle sibling wire {i} has another use: a sibling lane is a free \
                     witness and binds no other cell"
                );
                seen[i] = true;
            }
        }
    }
}

/// The trace height for `used` rows.
fn height_for(used: usize) -> usize {
    used.max(BYTE_TABLE).next_power_of_two()
}

/// A field element from a signed count.
fn from_count<F: PrimeCharacteristicRing>(count: i64) -> F {
    if count < 0 {
        -F::from_u64(count.unsigned_abs())
    } else {
        F::from_u64(count as u64)
    }
}

/// The lane bindings of every call (hash module), from its wires' cells.
fn lane_bindings<S: AirSuite>(
    program: &Program<S::F>,
    occurrences: &[Vec<Origin>],
) -> Vec<Vec<LaneBinding>> {
    let d = S::DIGEST_LEN;
    let bind = |w: crate::Wire| {
        let free = matches!(
            program.wires[w.index()],
            WireDef::Witness(_) | WireDef::Hint { .. }
        );
        if free && occurrences[w.index()].len() == 1 {
            LaneBinding::Witness(w)
        } else {
            LaneBinding::Port
        }
    };
    program
        .calls
        .iter()
        .map(|rec| match &rec.kind {
            CallKind::Sponge { input, .. } => input.iter().map(|&w| bind(w)).collect(),
            CallKind::Compress { left, right } => {
                left.iter().chain(right).map(|&w| bind(w)).collect()
            }
            CallKind::MerkleLevel { sibling, .. } => (0..d)
                .map(|_| LaneBinding::Link)
                .chain(sibling.iter().map(|&w| LaneBinding::Witness(w)))
                .collect(),
        })
        .collect()
}

/// The preprocessed trace under construction: `height` rows of `width`
/// cells.
struct PrepTrace<F> {
    values: Vec<F>,
    width: usize,
}

impl<F: Field> PrepTrace<F> {
    fn new(height: usize, width: usize) -> Self {
        Self {
            values: vec![F::ZERO; height * width],
            width,
        }
    }

    fn get(&self, row: usize, col: usize) -> F {
        self.values[row * self.width + col]
    }

    fn set(&mut self, row: usize, col: usize, value: F) {
        self.values[row * self.width + col] = value;
    }
}

/// The hash calls' plan, if any. The input ports' slots expose the input
/// lanes and the bit ([`pin_lane`]), the output ports the digest on the
/// window ([`pout_elem`]); Jive's `2D` lanes fit in `W`.
fn hash_plan<S: AirSuite>(program: &Program<S::F>) -> Option<HashPlan<S>> {
    if program.calls.is_empty() {
        return None;
    }
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    assert!(2 * d <= w, "{}: Jive's 2D lanes exceed W", S::NAME);
    Some(HashPlan {
        air: HashAir::<S>::new(program.calls.iter().map(|c| c.shape()).collect()),
    })
}

/// The gate and byte parts' preprocessed cells: `first`, each gate's
/// coefficients and range flag.
fn fill_gate_prep<F: Field>(prep: &mut PrepTrace<F>, program: &Program<F>) {
    prep.set(0, PREP.first, F::ONE);
    for (r, gate_row) in program.rows.iter().enumerate() {
        let g = &gate_row.gate;
        prep.set(r, PREP.q_m, g.q_m);
        for k in 0..4 {
            prep.set(r, PREP.q.start + k, g.q[k]);
        }
        prep.set(r, PREP.q_c, g.q_c);
        if gate_row.range {
            prep.set(r, PREP.q_rng, F::ONE);
        }
    }
}

/// The hash part's schedule cells (the ports aside): the `HashAir`
/// preprocessed rows, `link` on the digest row of a call linked into the
/// next.
fn fill_hash_prep<S: AirSuite>(
    prep: &mut PrepTrace<S::F>,
    program: &Program<S::F>,
    plan: &HashPlan<S>,
    cols: &HashCols,
) {
    let hp = plan.air.prep_width();
    for (r, row) in plan.air.preprocessed_rows().chunks_exact(hp).enumerate() {
        for (c, &v) in row.iter().enumerate() {
            prep.set(r, cols.prep.start + c, v);
        }
    }
    for (call, rec) in program.calls.iter().enumerate() {
        if rec.link_next {
            prep.set(plan.air.digest_row(call), cols.link, S::F::ONE);
        }
    }
}

/// The wire-bus entries placed in the trace: the row-0 tuples, the
/// preprocessed ids and counts, the per-slot and per-port count bounds, and
/// every wire's cells.
struct Placement<F> {
    row0: Vec<Row0Tuple<F>>,
    weights: [u32; 4],
    /// The count bound of each input port.
    pin_weight: Vec<u32>,
    /// The count bound of each output port.
    pout_weight: Vec<u32>,
    cells: Vec<Vec<WireCell>>,
}

impl<F: Field> Placement<F> {
    /// Places every entry of every wire (per origin: [`Self::place`]).
    fn new<S: AirSuite<F = F>>(
        program: &Program<F>,
        entries: &[Vec<Entry>],
        prep: &mut PrepTrace<F>,
        cols: Option<&HashCols>,
    ) -> Self {
        let mut placement = Self {
            row0: Vec::new(),
            weights: [0; 4],
            pin_weight: vec![0; cols.map_or(0, |c| c.pins.len())],
            pout_weight: vec![0; cols.map_or(0, |c| c.pouts.len())],
            cells: vec![Vec::new(); program.wires.len()],
        };
        for (index, wire_entries) in entries.iter().enumerate() {
            let local = wire_entries.len() == 1;
            for e in wire_entries {
                let Some((row, column)) = placement.place::<S>(program, index, e, prep, cols)
                else {
                    continue;
                };
                let role = match (e.source, local) {
                    (_, true) => CellRole::Local,
                    (true, false) => CellRole::Source,
                    (false, false) => CellRole::Use,
                };
                placement.cells[index].push(WireCell { row, column, role });
            }
        }
        placement
    }

    /// Places one entry of wire `index`: its row-0 tuple (no cell), or its
    /// gate cell or port, with the cell's `(row, main column)`.
    fn place<S: AirSuite<F = F>>(
        &mut self,
        program: &Program<F>,
        index: usize,
        e: &Entry,
        prep: &mut PrepTrace<F>,
        cols: Option<&HashCols>,
    ) -> Option<(usize, usize)> {
        let id = F::from_u32(index as u32 + 1);
        let count = u32::try_from(e.count.unsigned_abs()).expect("a count below 2^32");
        // A local cell (count 0) is off the bus: no id, count or port
        // selector.
        let on_bus = e.count != 0;
        match e.origin {
            Origin::Row0 => {
                let value = match program.wires[index] {
                    WireDef::Public { index, .. } => Row0Value::Public(index),
                    WireDef::Constant(c) => Row0Value::Constant(c),
                    _ => unreachable!("only public and constant wires have a row-0 tuple"),
                };
                self.row0.push(Row0Tuple {
                    id: index as u32 + 1,
                    value,
                    n: count,
                });
                None
            }
            Origin::Cell { row, slot } => {
                if on_bus {
                    prep.set(row, PREP.id.start + slot, id);
                    prep.set(row, PREP.cnt.start + slot, from_count(e.count));
                }
                self.weights[slot] = self.weights[slot].max(count);
                Some((row, MAIN.w.start + slot))
            }
            Origin::Pin { row, port, sel } => {
                let cols = cols.expect("a hash part");
                let rpp = PermutationAir::<S>::rows_per_permutation();
                assert_eq!(
                    pin_lane::<S>(port, row % rpp),
                    Some(sel),
                    "the periodic selector of input port {port} on row {row}"
                );
                let pin = &cols.pins[port];
                if on_bus {
                    assert!(
                        prep.get(row, pin.id).is_zero(),
                        "one use of each input port per row"
                    );
                    prep.set(row, pin.id, id);
                    prep.set(row, pin.cnt, from_count(e.count));
                }
                self.pin_weight[port] = self.pin_weight[port].max(count);
                let column = if sel == S::WIDTH {
                    cols.bit
                } else {
                    cols.main.start + HashAir::<S>::absorbed_columns().start + sel
                };
                Some((row, column))
            }
            Origin::Pout { row, port, elem } => {
                let cols = cols.expect("a hash part");
                let rpp = PermutationAir::<S>::rows_per_permutation();
                assert_eq!(
                    pout_elem::<S>(port, row % rpp),
                    Some(elem),
                    "the periodic selector of output port {port} on row {row}"
                );
                let pout = &cols.pouts[port];
                assert!(
                    prep.get(row, pout.id).is_zero(),
                    "one use of each output port per row"
                );
                prep.set(row, pout.id, id);
                prep.set(row, pout.cnt, from_count(e.count));
                self.pout_weight[port] = self.pout_weight[port].max(count);
                Some((
                    row,
                    cols.main.start + HashAir::<S>::digest_columns().start + elem,
                ))
            }
        }
    }
}

/// Plonky3's LogUp multiplicity bound `Σ weight · height < p`, checked by
/// the prover (panic) and the verifier: fail at build time instead. Plonky3
/// checks it at the base height `h` in both modes (the LogUp constraints
/// hold on the trace domain, not on the hiding PCS's `2h` rows); the check
/// here is at `2h`, one bit of deliberate headroom.
///
/// # Panics
///
/// If the circuit's total count weight times `2h` reaches `p`.
fn check_weight_bound<S: AirSuite>(air: &StatementAir<S>) {
    let (total_weight, zk_height) = (air.total_count_weight(), 2 * air.height());
    assert!(
        u128::from(total_weight) * zk_height as u128 <= u128::from(S::F::ORDER_U64 - 1),
        "LogUp multiplicity bound: total count weight {total_weight} × ZK height {zk_height} \
         reaches the field order"
    );
}

/// Compiles `program` (with the test-only `faults`) into a circuit.
pub(crate) fn compile<S: AirSuite>(program: Program<S::F>, faults: &[LayoutFault]) -> Circuit<S> {
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let plan = hash_plan::<S>(&program);
    let occurrences = wire_occurrences(&program, plan.as_ref());
    check_siblings(&program, &occurrences);
    let lanes = lane_bindings::<S>(&program, &occurrences);
    let mut entries = bus_entries(&program, occurrences, plan.as_ref());
    inject(&mut entries, faults);
    check_bus(&entries);

    let gate_rows = program.rows.len();
    let hash_rows = plan.as_ref().map_or(0, |p| p.air.num_perms() * rpp);
    let height = height_for(gate_rows.max(hash_rows));
    let cols = plan.as_ref().map(|p| HashCols::of::<S>(p.air.blocks()));
    let width = cols.as_ref().map_or(PREP.width, |c| c.prep_width);
    let mut prep = PrepTrace::new(height, width);
    fill_gate_prep(&mut prep, &program);
    if let (Some(plan), Some(cols)) = (&plan, &cols) {
        fill_hash_prep(&mut prep, &program, plan, cols);
    }
    let placed = Placement::new::<S>(&program, &entries, &mut prep, cols.as_ref());

    // The periodic columns: the hash part's, then the byte table (`0..256`,
    // period 256).
    let mut periodic = cols
        .as_ref()
        .map_or(Vec::new(), |c| c.periodic_columns::<S>());
    periodic.push((0..BYTE_TABLE).map(S::F::from_usize).collect());
    let hash = cols.map(|cols| HashPart {
        cols,
        pin_weight: placed.pin_weight,
        pout_weight: placed.pout_weight,
    });
    let air = StatementAir::new(
        height,
        program.n_public,
        placed.row0,
        placed.weights,
        hash,
        Arc::new(RowMajorMatrix::new(prep.values, width)),
        Arc::new(periodic),
    );
    check_weight_bound(&air);
    Circuit {
        air,
        hash: plan.map(|p| p.air),
        program: Arc::new(program),
        cells: placed.cells,
        lanes,
        gate_rows,
        hash_rows,
    }
}
