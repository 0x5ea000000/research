//! The circuit builder of the PQ Logos statements: a statement is written
//! against wires, gates, hints, byte range checks and hash calls
//! ([`CircuitBuilder`]), compiled into **one AIR** ([`StatementAir`]) and
//! proven by Plonky3's batch STARK as a single instance ([`Circuit::prove`]).
//!
//! Each row carries parallel parts — a 4-wire arithmetic gate, a byte range
//! check and the hash AIR (`pq_air::HashAir`) with input and output
//! ports — and values move between cells on one LogUp bus `"wire"` with
//! preprocessed ids and counts; public values and constants enter it as
//! row-0 tuples. Merkle levels are chained by adjacency (`Link`), not by the
//! bus. The layout is described in the `layout` module, the constraints and
//! interactions in the `air` module, the hash calls in the `hash` module.
//! The integer and digest gadgets (limbs, canonical decompositions, borrow
//! chains, digest order and distinctness) are in [`gadgets`].
//! The same recorded circuit also compiles to a rank-1 constraint system
//! ([`Circuit::r1cs`], the `r1cs` module).
//! Normative description: `spec/pq-statements.md` §2.6.

#![forbid(unsafe_code)]

mod air;
mod builder;
#[cfg(feature = "costs")]
pub mod costs;
pub mod gadgets;
mod hash;
mod labels;
mod layout;
#[cfg(feature = "test-config")]
#[doc(hidden)]
pub mod mutations;
mod prove;
mod r1cs;
pub mod statements;
mod trace;

pub use air::StatementAir;
#[cfg(any(test, feature = "test-config"))]
pub use builder::LayoutFault;
pub use builder::{CircuitBuilder, Gate, HintFn, Wire};
pub use hash::{HashOut, LaneBinding};
pub use labels::{Part, Segment, TraceMap};
pub use layout::{CellRole, WireCell};
pub use prove::{CircuitConfig, Prepared, Proof, ProveError, VerifyError, suite_config};
#[cfg(feature = "test-config")]
pub use prove::{TestConfigSuite, test_config};
pub use r1cs::R1cs;
pub use trace::{CheckError, Trace, WitnessError};

use std::ops::Range;
use std::sync::Arc;

use pq_air::{AirSuite, HashAir, HashCallShape, PermutationAir};

use crate::builder::Program;

/// The sizes of a circuit's AIR and trace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape {
    /// Main columns.
    pub main: usize,
    /// Preprocessed columns.
    pub prep: usize,
    /// Auxiliary (LogUp) columns over the challenge extension, as Plonky3
    /// packs them for a non-ZK configuration: the accumulator and one column
    /// per packed fraction.
    pub aux_ext_cols: usize,
    /// Trace rows (the height).
    pub rows: usize,
    /// Rows used by hash permutations.
    pub used_hash_rows: usize,
    /// Rows used by gates (range checks included).
    pub used_gate_rows: usize,
}

/// The constraint system of a circuit as Plonky3's batch STARK proves it,
/// for a configuration with or without zero knowledge
/// ([`Circuit::constraint_shape`]): what a soundness calculator needs
/// beyond [`Shape`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConstraintShape {
    /// Constraints folded with the powers of one challenge: the AIR's and
    /// the packed LogUp columns', base and extension.
    pub constraints: usize,
    /// The largest constraint degree, the packed LogUp columns included.
    pub max_degree: usize,
    /// Committed quotient chunks (the ZK doubling included).
    pub quotient_chunks: usize,
    /// Whether a constraint reads the next main row.
    pub main_next: bool,
    /// Whether a constraint reads the next preprocessed row.
    pub preprocessed_next: bool,
    /// Packed LogUp fraction columns (the permutation trace has one more:
    /// the accumulator).
    pub lookups: usize,
    /// LogUp denominators per row (tuples of every packed column).
    pub interactions: usize,
    /// The widest tuple.
    pub max_message_width: usize,
}

/// The hash part's columns of a circuit, absolute (negative tests).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HashColumns {
    /// Main: the absorbed cells `a`, lane by lane.
    pub absorbed: Range<usize>,
    /// Main: the digest cells `h`.
    pub digest: Range<usize>,
    /// Main: the Merkle bit.
    pub bit: usize,
    /// Preprocessed: the `HashAir` columns (`HashAir::selector_column` and
    /// the other accessors are relative to their start).
    pub prep: Range<usize>,
    /// Preprocessed: `link`.
    pub link: usize,
    /// Periodic: each input port's selectors, lanes `0..W` then the bit
    /// (one period per permutation; `BaseAir::periodic_columns` of the AIR).
    pub pin_sel: Vec<Range<usize>>,
    /// Preprocessed: each input port's bus id (`0` on a row without one).
    pub pin_id: Vec<usize>,
}

/// A compiled circuit of suite `S`: its AIR, and the program its traces are
/// generated from.
pub struct Circuit<S: AirSuite> {
    pub(crate) air: StatementAir<S>,
    /// The hash calls' AIR (their schedule), if any.
    pub(crate) hash: Option<HashAir<S>>,
    /// Shared with the rank-1 form ([`Circuit::r1cs`]).
    pub(crate) program: Arc<Program<S::F>>,
    /// The main-trace cells of each wire, in declaration order.
    pub(crate) cells: Vec<Vec<WireCell>>,
    /// The binding of every data lane of every call.
    pub(crate) lanes: Vec<Vec<LaneBinding>>,
    pub(crate) gate_rows: usize,
    pub(crate) hash_rows: usize,
}

impl<S: AirSuite> Circuit<S> {
    /// The AIR.
    pub fn air(&self) -> &StatementAir<S> {
        &self.air
    }

    /// The serialization of the AIR that the circuit digest hashes (spec
    /// §2.6 O6 item 4): the shape `[log2 h, w_main, w_prep, n_pub, n_per,
    /// n_pin]`; each periodic column (its length, then its values); the
    /// row-0 tuples of the wire bus (their number, then `[id, 0, i, n]` for
    /// public value `i` or `[id, 1, c, n]` for the constant `c`); the count
    /// bounds (the four gate cells', then each input port's and the output
    /// port's); the suite's constraint constants (`c_fin` then `M⁻¹` on
    /// kb-rpo). Prover A hashes it with the proof leaf sponge
    /// (`pq_prover::circuit_digest`).
    pub fn digest_input(&self) -> Vec<S::F> {
        self.air.digest_input()
    }

    /// The trace height: the next power of two of `max(gate rows, hash
    /// rows, 256)`.
    pub fn height(&self) -> usize {
        self.air.height()
    }

    /// The public values' count.
    pub fn num_public(&self) -> usize {
        self.program.n_public
    }

    /// The witness values' count.
    pub fn num_witness(&self) -> usize {
        self.program.n_witness
    }

    /// The sizes of the AIR and trace.
    pub fn shape(&self) -> Shape {
        use p3_air::BaseAir;
        let lookups = self.air.packed_lookups();
        Shape {
            main: BaseAir::<S::F>::width(&self.air),
            prep: BaseAir::<S::F>::preprocessed_width(&self.air),
            aux_ext_cols: if lookups.is_empty() {
                0
            } else {
                lookups.len() + 1
            },
            rows: self.height(),
            used_hash_rows: self.hash_rows,
            used_gate_rows: self.gate_rows,
        }
    }

    /// The constraint system as Plonky3's batch STARK packs and folds it
    /// under a configuration with (`zk`) or without zero knowledge: the
    /// lookups packed within the quotient bucket of
    /// `ProverData::from_airs_and_degrees` (which differs with `zk`).
    pub fn constraint_shape(&self, zk: bool) -> ConstraintShape {
        self.air.constraint_shape(usize::from(zk))
    }

    /// The lookups as [`Self::constraint_shape`] packs them for the same
    /// `zk`: the packed LogUp columns whose constraints and degree it counts
    /// (empty without bus interactions).
    pub fn packed_lookups(&self, zk: bool) -> p3_lookup::Lookups<S::F> {
        self.air.packed_lookups_for(usize::from(zk)).0
    }

    /// The row-0 tuples of the wire bus, each a public value or a constant
    /// (the count that opens their section of [`Self::digest_input`]): LogUp
    /// interactions whose denominator is the same on every row.
    pub fn row0_tuples(&self) -> usize {
        self.air.row0_tuples()
    }

    /// Plonky3's LogUp multiplicity weight: the sum of the declared per-row
    /// count bounds (`build()` asserts `weight · 2h < p`, the zero-knowledge
    /// height `2h`).
    pub fn logup_count_weight(&self) -> u64 {
        self.air.total_count_weight()
    }

    /// The largest constraint degree of the AIR, the packed LogUp columns
    /// included (non-ZK configuration): 3 on the Poseidon2 suites; 5 on the
    /// RPO suites, whose rows check one round at degree 4, so that Plonky3
    /// packs the LogUp columns up to `2^2 + 1` in their quotient bucket.
    pub fn max_constraint_degree(&self) -> usize {
        self.air.max_constraint_degree()
    }

    /// Plonky3's check, as its prover and verifier run it, that the AIR
    /// declares every next-row column its constraints read (the hash part's
    /// `Absorb`, `Hold`, `DigestWindow` and Link constraints): `Err` names an
    /// undeclared column, which the prover would refuse.
    pub fn check_next_row_reads(&self) -> Result<(), String> {
        self.air.check_next_row_reads()
    }

    /// The main-trace cells holding `wire`, with their bus roles (negative
    /// tests): gate cells, input-port lanes and output-port digest cells.
    /// Empty for a wire in no cell (a public or constant wire's source is its
    /// row-0 tuple, not a cell).
    ///
    /// # Panics
    ///
    /// For a wire of another builder's circuit.
    pub fn wire_cells(&self, wire: Wire) -> Vec<WireCell> {
        self.program.assert_wire(wire);
        self.cells[wire.index()].clone()
    }

    /// The hash calls' AIR (their schedule, its preprocessed layout), if
    /// any.
    pub fn hash_air(&self) -> Option<&HashAir<S>> {
        self.hash.as_ref()
    }

    /// The hash calls' shapes, in schedule order (empty without hash calls).
    pub fn hash_schedule(&self) -> &[HashCallShape] {
        self.hash.as_ref().map_or(&[], |h| &h.schedule)
    }

    /// The trace rows of hash call `call`: from row 0 of its first
    /// permutation to its digest row (the last).
    ///
    /// # Panics
    ///
    /// Without hash calls, or for a call index out of the schedule.
    pub fn hash_call_rows(&self, call: usize) -> Range<usize> {
        let hash = self.hash.as_ref().expect("a circuit with hash calls");
        let rpp = PermutationAir::<S>::rows_per_permutation();
        hash.first_permutation(call) * rpp..hash.digest_row(call) + 1
    }

    /// The binding of data lane `lane` of hash call `call` (`hash` module
    /// documentation): a sponge's input `lane`, or lane `lane` of a Jive
    /// input `l ‖ r`. For a Merkle level, lanes `0..D` are `Link` and lanes
    /// `D..2D` the sibling's `Witness` as laid out for bit `0`; for bit `1`
    /// the halves swap, the Link constraints selecting by the bit. `None`
    /// for a lane that is not a data lane of the call.
    pub fn lane_binding(&self, call: usize, lane: usize) -> Option<LaneBinding> {
        self.lanes.get(call)?.get(lane).copied()
    }

    /// The hash part's columns, if the circuit has hash calls.
    pub fn hash_columns(&self) -> Option<HashColumns> {
        let cols = self.air.hash_cols()?;
        let offset = |r: Range<usize>| cols.main.start + r.start..cols.main.start + r.end;
        Some(HashColumns {
            absorbed: offset(HashAir::<S>::absorbed_columns()),
            digest: offset(HashAir::<S>::digest_columns()),
            bit: cols.bit,
            prep: cols.prep.clone(),
            link: cols.link,
            pin_sel: cols.pins.iter().map(|p| p.sel.clone()).collect(),
            pin_id: cols.pins.iter().map(|p| p.id).collect(),
        })
    }
}
