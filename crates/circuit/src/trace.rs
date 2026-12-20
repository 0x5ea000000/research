//! The trace generator and the constraint and bus check.

use std::collections::HashMap;

use p3_air::{Air, AirBuilder, BaseAir, RowWindow, check_all_constraints};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::{Count, InteractionBuilder};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use pq_air::{AirSuite, HashAir, HashCall, PermutationWitness};
use pq_primitives::Digest;

use crate::Circuit;
use crate::builder::{Program, Wire, WireDef};
use crate::hash::CallKind;
use crate::layout::{BYTE_BUS, BYTE_TABLE, MAIN, WIRE_BUS};

/// A main trace of a circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace<F: Clone + Send + Sync> {
    /// The main trace: `height` rows of the circuit's main width.
    pub main: RowMajorMatrix<F>,
}

impl<F: Clone + Send + Sync + Copy> Trace<F> {
    /// The cell at `(row, column)`.
    pub fn get(&self, row: usize, column: usize) -> F {
        self.main.values[row * self.main.width + column]
    }

    /// Sets the cell at `(row, column)` (negative tests).
    pub fn set(&mut self, row: usize, column: usize, value: F) {
        let width = self.main.width;
        self.main.values[row * width + column] = value;
    }
}

/// A public or witness vector that does not fit the circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// The public vector's length is not the circuit's public count.
    PublicLength { expected: usize, got: usize },
    /// The witness vector's length is not the circuit's witness count.
    WitnessLength { expected: usize, got: usize },
    /// A hint returned the wrong number of values.
    HintArity {
        hint: usize,
        expected: usize,
        got: usize,
    },
}

/// Why a trace does not satisfy its circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckError {
    /// The public vector or the trace does not have the circuit's shape.
    Shape,
    /// The wire bus does not balance: a use cell differs from its source.
    Bus,
    /// The byte bus does not balance: a byte query outside `0..256`, or
    /// multiplicities that do not count the queries.
    Byte,
    /// A gate constraint fails on `row` (the first failing row).
    Constraint { row: usize },
}

/// The witness of the hash permutations, as `HashAir` takes it: a test hook
/// edits it ([`Circuit::trace_with_hash_witness`]).
type PermWitness<F> = Vec<PermutationWitness<F>>;

impl<S: AirSuite> Circuit<S> {
    /// The main trace for `publics` and `witness`: every wire's value (hints
    /// and hash calls evaluated in declaration order), the gate cells, the
    /// hash part (every call's permutations, absorbed cells, digest window
    /// and Merkle bit, then permutations of the zero state), and the byte
    /// multiplicities. A query outside
    /// `0..256` has no table entry to count it: the trace is produced and
    /// [`Self::check`] reports [`CheckError::Byte`].
    pub fn trace(&self, publics: &[S::F], witness: &[S::F]) -> Result<Trace<S::F>, WitnessError> {
        self.trace_edited(publics, witness, &[], |_| {})
    }

    /// [`Self::trace`] with the values of some wires replaced, as a cheating
    /// prover would choose them (negative tests only): each `(wire, value)`
    /// is assigned right after `wire` is evaluated, so every later hint,
    /// gate cell and byte multiplicity follows the replaced value. Meant for
    /// hint outputs and witnesses, the values a prover chooses; nothing
    /// binds a hint output but the gates and range checks on it.
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn trace_with_overrides(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        overrides: &[(Wire, S::F)],
    ) -> Result<Trace<S::F>, WitnessError> {
        self.trace_edited(publics, witness, overrides, |_| {})
    }

    /// [`Self::trace`] with the hash permutations' witness (input and
    /// absorbed cells of each permutation, in trace order) changed by `edit`
    /// before the hash part is generated from it, as a cheating prover would
    /// (negative tests only): every permutation's rows and every call's
    /// digest window follow the edited witness; nothing else changes.
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn trace_with_hash_witness(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        edit: impl FnOnce(&mut PermWitness<S::F>),
    ) -> Result<Trace<S::F>, WitnessError> {
        self.trace_edited(publics, witness, &[], edit)
    }

    /// [`Self::trace_with_overrides`] and [`Self::trace_with_hash_witness`]
    /// together (negative tests only): a cheating prover that changes a hash
    /// call's permutation witness and carries the call's new digest into
    /// every later use, by overriding the digest wires with it.
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn trace_with_overrides_and_hash_witness(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        overrides: &[(Wire, S::F)],
        edit: impl FnOnce(&mut PermWitness<S::F>),
    ) -> Result<Trace<S::F>, WitnessError> {
        self.trace_edited(publics, witness, overrides, edit)
    }

    fn trace_edited(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        overrides: &[(Wire, S::F)],
        edit: impl FnOnce(&mut PermWitness<S::F>),
    ) -> Result<Trace<S::F>, WitnessError> {
        let program = &self.program;
        let mut calls = CallValues::default();
        let values = program.evaluate(publics, witness, overrides, |call, elem, values| {
            calls.eval_until::<S>(program, call, values);
            calls.digests[call][elem]
        })?;
        calls.eval_until::<S>(program, program.calls.len().saturating_sub(1), &values);

        let height = self.air.height();
        let width = BaseAir::<S::F>::width(&self.air);
        let mut main = RowMajorMatrix::new(vec![S::F::ZERO; height * width], width);
        for (r, gate_row) in program.rows.iter().enumerate() {
            for (k, w) in gate_row.wires.iter().enumerate() {
                if let Some(w) = w {
                    main.values[r * width + MAIN.w.start + k] = values[w.index()];
                }
            }
        }
        if let (Some(hash), Some(cols)) = (&self.hash, self.air.hash_cols()) {
            let mut perms = hash.witness(&calls.calls);
            edit(&mut perms);
            // The calls' rows, then padding permutations up to the height:
            // the periodic round constraints hold on every row.
            let part = hash.trace_from_witness(&perms);
            let hw = part.width;
            let padding = HashAir::<S>::padding_rows();
            let rows = part.values.iter().chain(padding.iter().cycle());
            let rows = rows.take(height * hw).copied().collect::<Vec<_>>();
            for (r, row) in rows.chunks_exact(hw).enumerate() {
                main.values[r * width + cols.main.start..r * width + cols.main.end]
                    .copy_from_slice(row);
            }
            for (call, rec) in program.calls.iter().enumerate() {
                if let CallKind::MerkleLevel { bit, .. } = &rec.kind {
                    for r in self.hash_call_rows(call) {
                        main.values[r * width + cols.bit] = values[bit.index()];
                    }
                }
            }
        }
        let mut trace = Trace { main };
        self.fill_port_values(&mut trace);
        self.fill_byte_multiplicities(&mut trace);
        Ok(trace)
    }

    /// The port value columns of `trace`, where the hash part has them
    /// (`layout::degree_one_ports`): each port's selected cell on its row,
    /// zero where it reads none, read from the trace's own cells.
    fn fill_port_values(&self, trace: &mut Trace<S::F>) {
        let Some(cols) = self.air.hash_cols() else {
            return;
        };
        if cols.port_values.is_empty() {
            return;
        }
        let periodic = BaseAir::<S::F>::periodic_columns(&self.air);
        let width = trace.main.width;
        let a = cols.main.start + HashAir::<S>::absorbed_columns().start;
        let h = cols.main.start + HashAir::<S>::digest_columns().start;
        let cell_of_pin = |l: usize| if l < S::WIDTH { a + l } else { cols.bit };
        for r in 0..trace.main.height() {
            let row = &mut trace.main.values[r * width..(r + 1) * width];
            let ports = cols
                .pins
                .iter()
                .map(|p| (p, true))
                .chain(cols.pouts.iter().map(|p| (p, false)));
            for ((port, input), v) in ports.zip(cols.port_values.clone()) {
                let mut value = S::F::ZERO;
                for (k, sel) in port.sel.clone().enumerate() {
                    let column = &periodic[sel];
                    if !column[r % column.len()].is_zero() {
                        let cell = if input { cell_of_pin(k) } else { h + k };
                        value = row[cell];
                    }
                }
                row[v] = value;
            }
        }
    }

    /// Recomputes the port value columns of a tampered `trace` from its
    /// cells, as a cheating prover would (negative tests only).
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn recompute_port_values(&self, trace: &mut Trace<S::F>) {
        self.fill_port_values(trace);
    }

    /// The byte multiplicities of `trace`: the count of each table entry
    /// among the byte queries, read from the trace's own query cells. A
    /// query outside `0..256` has no entry to count it.
    fn fill_byte_multiplicities(&self, trace: &mut Trace<S::F>) {
        let width = trace.main.width;
        let mut mult = vec![0u64; BYTE_TABLE];
        for (r, gate_row) in self.program.rows.iter().enumerate() {
            if gate_row.range {
                let v = trace.main.values[r * width + MAIN.w.start];
                if let Some(m) = usize::try_from(v.as_canonical_u64())
                    .ok()
                    .and_then(|i| mult.get_mut(i))
                {
                    *m += 1;
                }
            }
        }
        for (r, m) in mult.into_iter().enumerate() {
            trace.main.values[r * width + MAIN.mult] = S::F::from_u64(m);
        }
    }

    /// Recomputes the byte multiplicities of a tampered `trace` from its
    /// query cells, as a cheating prover would (negative tests only).
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn recount_bytes(&self, trace: &mut Trace<S::F>) {
        self.fill_byte_multiplicities(trace);
    }

    /// Checks `trace` against the circuit with `publics`: the wire bus
    /// balance, the byte bus balance, then every constraint on every row
    /// (Plonky3's constraint checker), reporting the first failure in that
    /// order. A tampered cell usually breaks a gate as well; the buses come
    /// first so that a bus failure is reported as such. Fast: no proof.
    pub fn check(&self, trace: &Trace<S::F>, publics: &[S::F]) -> Result<(), CheckError> {
        let main = &trace.main;
        if publics.len() != self.program.n_public
            || main.width() != BaseAir::<S::F>::width(&self.air)
            || main.height() != self.air.height()
        {
            return Err(CheckError::Shape);
        }
        let balances = bus_balances(&self.air, main, publics);
        for (bus, error) in [(WIRE_BUS, CheckError::Bus), (BYTE_BUS, CheckError::Byte)] {
            if balances
                .get(bus)
                .is_some_and(|tuples| tuples.values().any(|m| !m.is_zero()))
            {
                return Err(error);
            }
        }
        self.check_constraints(trace, publics)
    }

    /// Every constraint on every row, as [`Self::check`] runs them, with no
    /// bus check (negative tests: a trace rejected by a bus satisfies every
    /// gate and hash constraint).
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn constraints_hold(
        &self,
        trace: &Trace<S::F>,
        publics: &[S::F],
    ) -> Result<(), CheckError> {
        self.check_constraints(trace, publics)
    }

    fn check_constraints(&self, trace: &Trace<S::F>, publics: &[S::F]) -> Result<(), CheckError> {
        let report = check_all_constraints(&self.air, &trace.main, publics, Some(1));
        match report.failures.first() {
            Some(failure) => Err(CheckError::Constraint { row: failure.row }),
            None => Ok(()),
        }
    }

    /// The wires whose wire-bus tuples do not balance in `trace`, in wire
    /// order (negative tests: which cells disagree with their source), and
    /// whether the byte bus balances.
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn bus_report(&self, trace: &Trace<S::F>, publics: &[S::F]) -> (Vec<Wire>, bool) {
        let balances = bus_balances(&self.air, &trace.main, publics);
        let mut wires: Vec<Wire> = balances
            .get(WIRE_BUS)
            .into_iter()
            .flatten()
            .filter(|(_, m)| !m.is_zero())
            .map(|(tuple, _)| {
                let id = u32::try_from(tuple[0].as_canonical_u64()).expect("a bus id");
                self.program.wire(id - 1)
            })
            .collect();
        wires.sort_unstable_by_key(|w| w.index());
        wires.dedup();
        let bytes_balance = balances
            .get(BYTE_BUS)
            .is_none_or(|tuples| tuples.values().all(|m| m.is_zero()));
        (wires, bytes_balance)
    }
}

impl<F: PrimeField64> Program<F> {
    /// The value of every wire, in declaration order, for `publics` and
    /// `witness`, with the values of `overrides` replaced: each right after
    /// its wire is evaluated. `digest(call, elem, values)` is element `elem`
    /// of call `call`'s digest, the earlier wires holding `values`.
    pub(crate) fn evaluate(
        &self,
        publics: &[F],
        witness: &[F],
        overrides: &[(Wire, F)],
        mut digest: impl FnMut(usize, usize, &[F]) -> F,
    ) -> Result<Vec<F>, WitnessError> {
        let overrides: HashMap<usize, F> = overrides
            .iter()
            .map(|&(w, v)| {
                self.assert_wire(w);
                (w.index(), v)
            })
            .collect();
        if publics.len() != self.n_public {
            return Err(WitnessError::PublicLength {
                expected: self.n_public,
                got: publics.len(),
            });
        }
        if witness.len() != self.n_witness {
            return Err(WitnessError::WitnessLength {
                expected: self.n_witness,
                got: witness.len(),
            });
        }

        let mut values: Vec<F> = Vec::with_capacity(self.wires.len());
        for (index, def) in self.wires.iter().enumerate() {
            match *def {
                WireDef::Public { index, .. } => values.push(publics[index]),
                WireDef::Constant(c) => values.push(c),
                WireDef::Witness(j) => values.push(witness[j]),
                // A hint's outputs are consecutive wires: all are pushed with
                // its first one. Its inputs are earlier wires, all known.
                WireDef::Hint { out, .. } if out > 0 => {}
                WireDef::Hint { hint, .. } => {
                    let h = &self.hints[hint];
                    debug_assert_eq!(h.first_output as usize, values.len());
                    let inputs: Vec<F> = h.inputs.iter().map(|w| values[w.index()]).collect();
                    let outputs = (h.f)(&inputs);
                    if outputs.len() != h.n_out {
                        return Err(WitnessError::HintArity {
                            hint,
                            expected: h.n_out,
                            got: outputs.len(),
                        });
                    }
                    values.extend(outputs);
                }
                // A call's inputs are earlier wires: the calls up to it are
                // evaluated in schedule order.
                WireDef::Digest { call, elem } => {
                    let value = digest(call, elem, &values);
                    values.push(value);
                }
            }
            // Wire `index` is evaluated (a hint's later outputs with its
            // first) and no later wire has read it yet.
            if let Some(&v) = overrides.get(&index) {
                values[index] = v;
            }
        }
        Ok(values)
    }
}

/// The net multiplicity of every tuple of every bus over the trace: each
/// row's interactions, as the AIR declares them, evaluated on the trace.
fn bus_balances<F: Field, A>(
    air: &A,
    main: &RowMajorMatrix<F>,
    publics: &[F],
) -> HashMap<String, HashMap<Vec<F>, F>>
where
    A: for<'a> Air<BalanceBuilder<'a, F>>,
{
    let prep = air.preprocessed_trace();
    let height = main.height();
    let mut balances = HashMap::new();
    for row in 0..height {
        let next = (row + 1) % height;
        let row_of = |m: &RowMajorMatrix<F>, r: usize| -> Vec<F> {
            m.values[r * m.width..(r + 1) * m.width].to_vec()
        };
        let (main_local, main_next) = (row_of(main, row), row_of(main, next));
        let (prep_local, prep_next) = match &prep {
            Some(p) => (row_of(p, row), row_of(p, next)),
            None => (Vec::new(), Vec::new()),
        };
        let periodic = air.periodic_values(row);
        let mut builder = BalanceBuilder {
            main: RowWindow::from_two_rows(&main_local, &main_next),
            prep: RowWindow::from_two_rows(&prep_local, &prep_next),
            periodic: &periodic,
            publics,
            row,
            height,
            balances: &mut balances,
        };
        air.eval(&mut builder);
    }
    balances
}

/// Evaluates one row's interactions on the trace and adds them to the bus
/// balances; ignores the constraints (checked separately).
struct BalanceBuilder<'a, F> {
    main: RowWindow<'a, F>,
    prep: RowWindow<'a, F>,
    periodic: &'a [F],
    publics: &'a [F],
    row: usize,
    height: usize,
    balances: &'a mut HashMap<String, HashMap<Vec<F>, F>>,
}

impl<'a, F: Field> AirBuilder for BalanceBuilder<'a, F> {
    type F = F;
    type Expr = F;
    type Var = F;
    type PreprocessedWindow = RowWindow<'a, F>;
    type MainWindow = RowWindow<'a, F>;
    type PublicVar = F;
    type PeriodicVar = F;

    fn main(&self) -> Self::MainWindow {
        self.main
    }

    fn preprocessed(&self) -> &Self::PreprocessedWindow {
        &self.prep
    }

    fn is_first_row(&self) -> F {
        F::from_bool(self.row == 0)
    }

    fn is_last_row(&self) -> F {
        F::from_bool(self.row + 1 == self.height)
    }

    fn is_transition(&self) -> F {
        F::from_bool(self.row + 1 < self.height)
    }

    fn assert_zero<I: Into<F>>(&mut self, _x: I) {}

    fn public_values(&self) -> &[F] {
        self.publics
    }

    fn periodic_values(&self) -> &[F] {
        self.periodic
    }
}

impl<F: Field> InteractionBuilder for BalanceBuilder<'_, F> {
    fn push_interaction<E: Into<F>>(
        &mut self,
        bus_name: &str,
        fields: impl IntoIterator<Item = E>,
        count: impl Into<Count<F>>,
    ) {
        let (count, _) = count.into().into_parts();
        if count.is_zero() {
            return;
        }
        let key: Vec<F> = fields.into_iter().map(Into::into).collect();
        *self
            .balances
            .entry(bus_name.to_string())
            .or_default()
            .entry(key)
            .or_insert(F::ZERO) += count;
    }

    fn push_local_interaction(&mut self, tuples: impl IntoIterator<Item = (Vec<F>, Count<F>)>) {
        // The statement AIR declares no local interaction.
        assert!(
            tuples.into_iter().next().is_none(),
            "unexpected local interaction"
        );
    }
}

/// The hash calls evaluated so far, in schedule order: each call with its
/// input values (as `HashAir` takes them) and its digest.
struct CallValues<F> {
    calls: Vec<HashCall<F>>,
    digests: Vec<Vec<F>>,
}

impl<F> Default for CallValues<F> {
    fn default() -> Self {
        Self {
            calls: Vec::new(),
            digests: Vec::new(),
        }
    }
}

impl<F: Copy + PartialEq + PrimeCharacteristicRing> CallValues<F> {
    /// Evaluates the calls up to `last` (included) not evaluated yet, from
    /// the wire values known so far. A Merkle level compresses the previous
    /// call's digest with its sibling, on the right for bit `1` and on the
    /// left otherwise (`bit ∉ {0, 1}` is rejected by the AIR, not here).
    fn eval_until<S: AirSuite<F = F>>(&mut self, program: &Program<F>, last: usize, values: &[F]) {
        let get = |ws: &[crate::Wire]| -> Vec<F> { ws.iter().map(|w| values[w.index()]).collect() };
        while self.calls.len() <= last && self.calls.len() < program.calls.len() {
            let c = self.calls.len();
            let (call, digest) = match &program.calls[c].kind {
                CallKind::Sponge { dst, input } => {
                    let input = get(input);
                    let digest = S::hash(*dst, &input).0;
                    (HashCall::Sponge { dst: *dst, input }, digest)
                }
                CallKind::Compress { left, right } => jive::<S>(get(left), get(right)),
                CallKind::MerkleLevel { sibling, bit } => {
                    let acc = self.digests[c - 1].clone();
                    if values[bit.index()] == F::ONE {
                        jive::<S>(get(sibling), acc)
                    } else {
                        jive::<S>(acc, get(sibling))
                    }
                }
            };
            self.calls.push(call);
            self.digests.push(digest);
        }
    }
}

/// `compress(left, right)` as a call and its digest.
fn jive<S: AirSuite>(left: Vec<S::F>, right: Vec<S::F>) -> (HashCall<S::F>, Vec<S::F>) {
    let digest = S::compress(&Digest(left.clone()), &Digest(right.clone())).0;
    (HashCall::Jive { left, right }, digest)
}
