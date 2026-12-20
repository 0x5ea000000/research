//! The inventory of negative traces (test configurations only): every
//! mutation of an honest trace or witness that the circuit tests reject,
//! in one list ([`inventory`]) that the circuit's own tests and prover B's
//! tests run alike.
//!
//! A [`Mutation`] is named, belongs to a statement (or a test circuit of
//! one), and builds its [`Case`]s: a circuit, public values and a trace,
//! with the verdict [`Circuit::check`] must return ([`Verdict`]) and, where
//! a test pins them, the verdicts of [`Circuit::constraints_hold`] and
//! [`Circuit::bus_report`]. A case may be an honest control (accepted):
//! a consumer compares its own verdict with `check`'s, rejection for
//! rejection.
//!
//! The list:
//!
//! - **Link** (`link`) and **Hold** (`hold`): a Merkle level's linked
//!   accumulator lane changed, and the bit-hold attack, on [`path_circuit`];
//! - **byte-range** (`byte-range`): a byte range check on `256` and `p − 1`
//!   (the byte query);
//! - **the single-wire sweep** (`sweep/…`): for every wire, its first main
//!   cell increased by one, on [`path_circuit`] and on each statement
//!   ([`sweep`]);
//! - **the statement negatives**: ZKTransfer's ([`transfer`]), PoL's
//!   ([`pol`]) and PoQ's ([`poq`]), each the negative test of that name in
//!   `tests/transfer.rs`, `tests/pol.rs`, `tests/poq.rs`.
//!
//! Negative cases are built as a cheating prover would: changed witness
//! values or public inputs, overridden hint outputs
//! ([`Circuit::trace_with_overrides`]) or a changed permutation witness
//! ([`Circuit::trace_with_hash_witness`]).

use std::borrow::Cow;
use std::fmt;
use std::ops::Range;
use std::sync::Arc;

use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, PermutationAir, PermutationWitness};
use pq_primitives::{Digest, Dst, MerklePath, path_root, vrf_order};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use crate::gadgets::{CANONICAL_LIMBS, ChainWires, ThresholdWires, mul_limb_bits};
use crate::{CellRole, CheckError, Circuit, CircuitBuilder, HashOut, Trace, Wire};

pub mod pol;
pub mod poq;
pub mod transfer;

/// A shared circuit: a [`Circuit`] or a statement's circuit with its wires.
pub type CircuitRef<S> = Arc<dyn AsRef<Circuit<S>> + Send + Sync>;

impl<S: AirSuite> AsRef<Circuit<S>> for Circuit<S> {
    fn as_ref(&self) -> &Circuit<S> {
        self
    }
}

/// What a check returns on a case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// `Ok(())`.
    Accepted,
    /// Exactly this error.
    Rejected(CheckError),
    /// A constraint failure on a row of the range.
    ConstraintIn(Range<usize>),
    /// Some error.
    AnyRejection,
    /// Not pinned: any result (a sweep case on a cell off the bus, which an
    /// honest alternative witness may hold).
    Unpinned,
}

impl Verdict {
    /// The verdict `r` is.
    pub fn exact(r: Result<(), CheckError>) -> Self {
        match r {
            Ok(()) => Self::Accepted,
            Err(e) => Self::Rejected(e),
        }
    }

    /// A constraint failure on `row`.
    pub fn constraint(row: usize) -> Self {
        Self::Rejected(CheckError::Constraint { row })
    }

    /// The rejection of an element `x` decomposed as `[x] + p` (limbs in
    /// their container): a canonical-gate failure on `rows` below
    /// [`alias_bound`], else the top-byte range check (KoalaBear).
    pub fn alias<S: AirSuite>(x: u64, rows: &Range<usize>) -> Self {
        if x < alias_bound::<S>() {
            Self::ConstraintIn(rows.clone())
        } else {
            Self::Rejected(CheckError::Byte)
        }
    }

    /// Whether `r` is this verdict.
    pub fn matches(&self, r: &Result<(), CheckError>) -> bool {
        match (self, r) {
            (Self::Accepted, Ok(())) => true,
            (Self::Rejected(e), Err(got)) => e == got,
            (Self::ConstraintIn(rows), Err(CheckError::Constraint { row })) => rows.contains(row),
            (Self::AnyRejection, Err(_)) | (Self::Unpinned, _) => true,
            _ => false,
        }
    }
}

/// Witness values and replaced wires, as [`Circuit::trace_with_overrides`]
/// takes them.
pub type WireInputs<F> = (Vec<F>, Vec<(Wire, F)>);

/// One trace of a mutation, with its expected verdicts.
#[derive(Clone)]
pub struct Case<S: AirSuite> {
    /// What the case is (unique within its mutation).
    pub label: String,
    circuit: CircuitRef<S>,
    /// The public values.
    pub publics: Vec<S::F>,
    base: Arc<Trace<S::F>>,
    edits: Vec<(usize, usize, S::F)>,
    /// The witness values and the replaced wires the trace was generated
    /// from, if from nothing else.
    inputs: Option<WireInputs<S::F>>,
    /// What [`Circuit::check`] returns.
    pub check: Verdict,
    /// What [`Circuit::constraints_hold`] returns, where pinned.
    pub constraints: Option<Verdict>,
    /// What [`Circuit::bus_report`] returns, where pinned.
    pub bus: Option<(Vec<Wire>, bool)>,
}

impl<S: AirSuite> fmt::Debug for Case<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Case")
            .field("label", &self.label)
            .field("check", &self.check)
            .finish_non_exhaustive()
    }
}

impl<S: AirSuite> Case<S> {
    /// The case `trace` of `circuit` under `publics`, whose `check` verdict
    /// is `check`.
    pub fn new(
        label: impl Into<String>,
        circuit: &CircuitRef<S>,
        publics: &[S::F],
        trace: Trace<S::F>,
        check: Verdict,
    ) -> Self {
        Self {
            label: label.into(),
            circuit: Arc::clone(circuit),
            publics: publics.to_vec(),
            base: Arc::new(trace),
            edits: Vec::new(),
            inputs: None,
            check,
            constraints: None,
            bus: None,
        }
    }

    /// The trace of `publics`, `witness` with `overrides`
    /// ([`Circuit::trace_with_overrides`]).
    pub fn with_overrides(
        label: impl Into<String>,
        circuit: &CircuitRef<S>,
        publics: &[S::F],
        witness: &[S::F],
        overrides: &[(Wire, S::F)],
        check: Verdict,
    ) -> Self {
        let trace = circuit
            .as_ref()
            .as_ref()
            .trace_with_overrides(publics, witness, overrides)
            .expect("trace");
        Self {
            inputs: Some((witness.to_vec(), overrides.to_vec())),
            ..Self::new(label, circuit, publics, trace, check)
        }
    }

    /// Pins [`Circuit::constraints_hold`]'s verdict.
    #[must_use]
    pub fn constraints(mut self, verdict: Verdict) -> Self {
        self.constraints = Some(verdict);
        self
    }

    /// Pins [`Circuit::bus_report`]'s result.
    #[must_use]
    pub fn bus(mut self, wires: Vec<Wire>, bytes_balance: bool) -> Self {
        self.bus = Some((wires, bytes_balance));
        self
    }

    /// The circuit.
    pub fn circuit(&self) -> &Circuit<S> {
        (*self.circuit).as_ref()
    }

    /// The shared circuit: a prover that holds its circuit (prover B's
    /// cross-check) shares it rather than rebuilding it.
    pub fn circuit_ref(&self) -> &CircuitRef<S> {
        &self.circuit
    }

    /// The witness values and the replaced wires of a case that is nothing
    /// else ([`Self::with_overrides`]): a form of the circuit without a trace
    /// takes it too. `None` for a case that edits the trace or the hash
    /// permutations' witness.
    pub fn wire_inputs(&self) -> Option<&WireInputs<S::F>> {
        self.inputs.as_ref()
    }

    /// The trace.
    pub fn trace(&self) -> Cow<'_, Trace<S::F>> {
        if self.edits.is_empty() {
            return Cow::Borrowed(&self.base);
        }
        let mut trace = (*self.base).clone();
        for &(row, column, value) in &self.edits {
            trace.set(row, column, value);
        }
        Cow::Owned(trace)
    }

    /// The trace [`Self::edits`] apply to: the honest trace of a sweep
    /// case (shared by the sweep's cases), the case's trace otherwise.
    pub fn base(&self) -> &Trace<S::F> {
        &self.base
    }

    /// The cells the case changes in [`Self::base`], `(row, column,
    /// value)`: one for a sweep case, none otherwise.
    pub fn edits(&self) -> &[(usize, usize, S::F)] {
        &self.edits
    }

    /// Asserts the case's pinned verdicts.
    ///
    /// # Panics
    ///
    /// On a verdict that differs, naming the case.
    pub fn assert_verdicts(&self) {
        let circuit = self.circuit();
        let trace = self.trace();
        let r = circuit.check(&trace, &self.publics);
        assert!(
            self.check.matches(&r),
            "{}: check returned {r:?}, expected {:?}",
            self.label,
            self.check
        );
        if let Some(v) = &self.constraints {
            let r = circuit.constraints_hold(&trace, &self.publics);
            assert!(
                v.matches(&r),
                "{}: constraints_hold returned {r:?}, expected {v:?}",
                self.label
            );
        }
        if let Some(bus) = &self.bus {
            assert_eq!(
                &circuit.bus_report(&trace, &self.publics),
                bus,
                "{}: bus report",
                self.label
            );
        }
    }
}

/// A named mutation and the builder of its cases.
pub struct Mutation<S: AirSuite> {
    /// Its name, unique in the inventory.
    pub name: &'static str,
    /// The statement (`transfer`, `pol`, `poq`) or test circuit (`path`,
    /// `range`) it mutates.
    pub statement: &'static str,
    /// Builds its cases.
    pub cases: fn() -> Vec<Case<S>>,
}

impl<S: AirSuite> fmt::Debug for Mutation<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Mutation")
            .field("name", &self.name)
            .field("statement", &self.statement)
            .finish_non_exhaustive()
    }
}

/// Every mutation, in a fixed order: Link, Hold, byte-range, the sweeps,
/// then the statement negatives.
pub fn inventory<S: AirSuite>() -> Vec<Mutation<S>> {
    let m = |name, statement, cases| Mutation {
        name,
        statement,
        cases,
    };
    let mut list = vec![
        m("link", "path", link::<S> as fn() -> Vec<Case<S>>),
        m("hold", "path", hold::<S>),
        m("byte-range", "range", byte_range::<S>),
        m("sweep/path", "path", sweep_path::<S>),
        m("sweep/transfer", "transfer", transfer::sweep::<S>),
        m("sweep/pol", "pol", pol::sweep::<S>),
        m("sweep/poq", "poq", poq::sweep::<S>),
    ];
    list.extend(transfer::negatives::<S>());
    list.extend(pol::negatives::<S>());
    list.extend(poq::negatives::<S>());
    list
}

/// The mutation `name`.
///
/// # Panics
///
/// For a name not in the inventory.
pub fn mutation<S: AirSuite>(name: &str) -> Mutation<S> {
    inventory::<S>()
        .into_iter()
        .find(|m| m.name == name)
        .unwrap_or_else(|| panic!("no mutation {name:?}"))
}

/// Builds the cases of mutation `name` and asserts their verdicts (the
/// circuit tests). A mutation may have no case in a suite (a Goldilocks
/// hash-output digit has no alias in 64 bits; the KoalaBear PoW ticket has
/// no tail lane).
///
/// # Panics
///
/// On a verdict that differs, or for a name not in the inventory.
pub fn assert_mutation<S: AirSuite>(name: &str) {
    for case in &(mutation::<S>(name).cases)() {
        case.assert_verdicts();
    }
}

/// The single-wire sweep of `circuit` from the honest `publics`,
/// `witness`: for every wire with a main cell, its first cell increased by
/// one. A cell on the wire bus (a source or a use) is rejected: the bus no
/// longer balances, or, where a port reads the cell through a value column
/// (kb-rpo), the port's selection constraint fails. A cell off the bus
/// (`CellRole::Local`, the wire's only cell) is rejected only if a
/// constraint reads it with a non-zero coefficient: its verdict is not
/// pinned (`active · b` with `active = 0` leaves `b` free, an honest
/// alternative witness).
pub fn sweep<S: AirSuite>(
    circuit: &CircuitRef<S>,
    publics: &[S::F],
    witness: &[S::F],
) -> Vec<Case<S>> {
    let c: &Circuit<S> = (**circuit).as_ref();
    let honest = Arc::new(c.trace(publics, witness).expect("trace"));
    assert_eq!(c.check(&honest, publics), Ok(()), "the honest trace");
    c.cells
        .iter()
        .enumerate()
        .filter_map(|(wire, cells)| {
            let cell = cells.first()?;
            let value = honest.get(cell.row, cell.column) + S::F::ONE;
            Some(Case {
                label: format!("wire {wire}: cell ({}, {}) + 1", cell.row, cell.column),
                circuit: Arc::clone(circuit),
                publics: publics.to_vec(),
                base: Arc::clone(&honest),
                edits: vec![(cell.row, cell.column, value)],
                inputs: None,
                check: match cell.role {
                    CellRole::Local => Verdict::Unpinned,
                    CellRole::Source | CellRole::Use => Verdict::AnyRejection,
                },
                constraints: None,
                bus: None,
            })
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Shared helpers

/// Whether `S` is over Goldilocks.
pub fn is_goldilocks<S: AirSuite>() -> bool {
    S::F::ORDER_U64 > 1 << 63
}

/// The least element `x` such that the alias `[x] + p` of an element below
/// it passes every range check of the canonical decomposition, the
/// canonical gate then rejecting it: `2^32 − 1` on Goldilocks (4 limbs of
/// 16 bits), `2^24 − 1` on KoalaBear (the top byte below `2^7`).
pub fn alias_bound<S: AirSuite>() -> u64 {
    if is_goldilocks::<S>() {
        (1 << 32) - 1
    } else {
        (1 << 24) - 1
    }
}

/// The permutation index of `call`'s first permutation.
pub fn first_perm<S: AirSuite>(circuit: &Circuit<S>, call: usize) -> usize {
    circuit.hash_call_rows(call).start / PermutationAir::<S>::rows_per_permutation()
}

/// The digest row of `call`: the last row of its rows.
pub fn digest_row<S: AirSuite>(circuit: &Circuit<S>, call: usize) -> usize {
    circuit.hash_call_rows(call).end - 1
}

/// The honest permutation witness of `publics`, `witness`.
pub fn perm_witness<S: AirSuite>(
    circuit: &Circuit<S>,
    publics: &[S::F],
    witness: &[S::F],
) -> Vec<PermutationWitness<S::F>> {
    let mut captured = None;
    circuit
        .trace_with_hash_witness(publics, witness, |p| captured = Some(p.clone()))
        .expect("trace");
    captured.expect("the witness")
}

/// The value of `w` in `trace` (a wire with a cell).
pub fn value<S: AirSuite>(circuit: &Circuit<S>, trace: &Trace<S::F>, w: Wire) -> S::F {
    let cell = circuit.wire_cells(w)[0];
    trace.get(cell.row, cell.column)
}

/// The rows holding `w`.
pub fn rows_of<S: AirSuite>(circuit: &Circuit<S>, w: Wire) -> Vec<usize> {
    circuit.wire_cells(w).iter().map(|c| c.row).collect()
}

/// The equation row of a required borrow chain's last column: the last row
/// holding its difference bytes.
pub fn last_chain_row<S: AirSuite>(circuit: &Circuit<S>, chain: &ChainWires) -> usize {
    let bytes = chain.diffs.last().expect("a column");
    bytes
        .iter()
        .flat_map(|&w| rows_of(circuit, w))
        .max()
        .expect("a row")
}

/// The `m`-bit canonical-limb container of `x` (`CANONICAL_LIMBS` limbs),
/// or `None` if `x` does not fit it.
pub fn container_limbs<S: AirSuite>(x: u128) -> Option<Vec<S::F>> {
    let m = mul_limb_bits::<S::F>();
    if x >> (m * CANONICAL_LIMBS) != 0 {
        return None;
    }
    Some(
        (0..CANONICAL_LIMBS)
            .map(|j| S::F::from_u64(((x >> (m * j)) & ((1 << m) - 1)) as u64))
            .collect(),
    )
}

/// `x + k` in `F_p`, checked not to wrap (`[x] + k < p`).
pub fn up<S: AirSuite>(x: S::F, k: u64) -> S::F {
    assert!(x.as_canonical_u64() + k < S::F::ORDER_U64);
    x + S::F::from_u64(k)
}

/// `x − k` in `F_p`, checked not to wrap (`[x] ≥ k`).
pub fn down<S: AirSuite>(x: S::F, k: u64) -> S::F {
    assert!(x.as_canonical_u64() >= k);
    x - S::F::from_u64(k)
}

/// The limbs `(q − 1)` of `q` and `(r + V)` of `r` (each `m` bits), as
/// overrides of `thr`'s quotient and residue: N3a's forged residue.
pub fn forged_residue_overrides<S: AirSuite>(
    thr: &ThresholdWires,
    q: &BigUint,
    r: &BigUint,
) -> Vec<(Wire, S::F)> {
    let m = mul_limb_bits::<S::F>();
    let order = vrf_order::<S>();
    let limbs = |x: &BigUint, n: usize| -> Vec<S::F> {
        (0..n)
            .map(|j| {
                let limb = (x >> (m * j)) & ((BigUint::from(1u8) << m) - 1u8);
                S::F::from_u64(u64::try_from(limb).expect("a limb"))
            })
            .collect()
    };
    let mut overrides: Vec<(Wire, S::F)> = thr
        .q
        .limbs()
        .iter()
        .copied()
        .zip(limbs(&(q - 1u8), thr.q.limbs().len()))
        .collect();
    overrides.extend(
        thr.r
            .limbs()
            .iter()
            .copied()
            .zip(limbs(&(r + &order), thr.r.limbs().len())),
    );
    overrides
}

/// `n` field elements, each a uniform `u64` reduced mod `p`.
pub fn random_elems<S: AirSuite>(rng: &mut SmallRng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
        .collect()
}

// ---------------------------------------------------------------------------
// The Merkle path circuit: Link, Hold

/// A Merkle path circuit: `leaf = hash(KDF, sk)`, then `merkle_root` over
/// `depth` levels, its root exposed. The bits of even levels also enter a
/// gate (`assert_bool`), so they are port-bound; the odd ones are laid out
/// as their lane.
pub struct PathCircuit<S: AirSuite> {
    /// The circuit.
    pub circuit: Circuit<S>,
    /// The root call.
    pub root: HashOut,
    /// The number of levels.
    pub depth: usize,
}

impl<S: AirSuite> AsRef<Circuit<S>> for PathCircuit<S> {
    fn as_ref(&self) -> &Circuit<S> {
        &self.circuit
    }
}

/// `D` public wires bound to `out`'s digest.
pub fn expose<S: AirSuite>(b: &mut CircuitBuilder<S>, out: &HashOut) {
    let publics = b.public(S::DIGEST_LEN);
    for (&p, &h) in publics.iter().zip(&out.digest) {
        b.assert_eq(p, h);
    }
}

/// The Merkle path circuit of `depth` levels.
pub fn path_circuit<S: AirSuite>(depth: usize) -> PathCircuit<S> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let siblings: Vec<Vec<Wire>> = (0..depth)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..depth).map(|_| b.witness()).collect();
    for &bit in bits.iter().step_by(2) {
        b.assert_bool(bit);
    }
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    expose(&mut b, &root);
    PathCircuit {
        circuit: b.build(),
        root,
        depth,
    }
}

/// A secret, a Merkle path and the leaf `hash(KDF, secret)`.
pub type PathIo<F> = (Vec<F>, MerklePath<F>, Digest<F>);

/// A random secret, path and leaf for [`path_circuit`], with
/// `selectors[level] = bit` where given.
pub fn path_io<S: AirSuite>(depth: usize, seed: u64, fix: &[(usize, bool)]) -> PathIo<S::F> {
    let mut rng = SmallRng::seed_from_u64(seed);
    let d = S::DIGEST_LEN;
    let sk = random_elems::<S>(&mut rng, S::SECRET_LEN);
    let mut path = MerklePath {
        nodes: (0..depth)
            .map(|_| Digest(random_elems::<S>(&mut rng, d)))
            .collect(),
        selectors: (0..depth).map(|_| rng.random::<bool>()).collect(),
    };
    for &(level, bit) in fix {
        path.selectors[level] = bit;
    }
    let leaf = S::hash(Dst::Kdf, &sk);
    (sk, path, leaf)
}

/// The witness of [`path_circuit`]: the secret, the siblings, the bits.
pub fn path_witness<S: AirSuite>(sk: &[S::F], path: &MerklePath<S::F>) -> Vec<S::F> {
    let mut witness = sk.to_vec();
    for node in &path.nodes {
        witness.extend_from_slice(&node.0);
    }
    witness.extend(path.selectors.iter().map(|&b| S::F::from_bool(b)));
    witness
}

/// The call of Merkle level `level` of `p`.
pub fn level_call<S: AirSuite>(p: &PathCircuit<S>, level: usize) -> usize {
    p.root.call() + 1 + level - p.depth
}

/// A path trace whose level-`level` accumulator lane (lane 0 for bit 0,
/// lane `D` for bit 1) is increased by one in the permutation input and the
/// absorbed cells together, that level recomputed (its permutation rows and
/// digest window), nothing else changed.
pub fn link_tampered<S: AirSuite>(
    p: &PathCircuit<S>,
    level: usize,
    bit: bool,
) -> (Trace<S::F>, Vec<S::F>) {
    link_tampered_with(p, level, bit, None)
}

/// [`link_tampered`] with the publics `publics` in place of the honest root.
pub fn link_tampered_with<S: AirSuite>(
    p: &PathCircuit<S>,
    level: usize,
    bit: bool,
    publics: Option<&[S::F]>,
) -> (Trace<S::F>, Vec<S::F>) {
    let (sk, path, leaf) = path_io::<S>(p.depth, 7, &[(level, bit)]);
    let root = path_root::<S>(&leaf, &path);
    let publics = publics.map_or(root.0, <[S::F]>::to_vec);
    let witness = path_witness::<S>(&sk, &path);
    let k = first_perm(&p.circuit, level_call(p, level));
    let lane = if bit { S::DIGEST_LEN } else { 0 };
    let trace = p
        .circuit
        .trace_with_hash_witness(&publics, &witness, |perms| {
            perms[k].input[lane] += S::F::ONE;
            perms[k].absorbed[lane] += S::F::ONE;
        })
        .expect("trace");
    (trace, publics)
}

/// Link: a linked accumulator lane changed (bit 0 and bit 1), on
/// every level of a 4-level path. The Link of the level below fails on its
/// digest row; level 0's accumulator is linked to the leaf call. The last
/// level changes the root: with the honest root the bus rejects; with the
/// tampered root published (and the root wires' gate cells holding it, as
/// a prover would write them) the bus balances and the Link into the last
/// level rejects alone.
pub fn link<S: AirSuite>() -> Vec<Case<S>> {
    let p = Arc::new(path_circuit::<S>(4));
    let c: CircuitRef<S> = p.clone();
    let mut cases = Vec::new();
    for bit in [false, true] {
        for level in 0..p.depth - 1 {
            let (trace, publics) = link_tampered(&p, level, bit);
            // The first failing row (the root, a public, is unchanged).
            let row = digest_row(&p.circuit, level_call(&p, level) - 1);
            cases.push(Case::new(
                format!("level {level}, bit {bit}"),
                &c,
                &publics,
                trace,
                Verdict::constraint(row),
            ));
        }
        let last = p.depth - 1;
        let (trace, honest_root) = link_tampered(&p, last, bit);
        let digest = p.circuit.hash_columns().expect("hash part").digest;
        let root_row = digest_row(&p.circuit, p.root.call());
        let root: Vec<S::F> = digest.map(|c| trace.get(root_row, c)).collect();
        assert_ne!(root, honest_root, "bit {bit}: the root changed");
        cases.push(Case::new(
            format!("last level, bit {bit}, honest root"),
            &c,
            &honest_root,
            trace,
            Verdict::Rejected(CheckError::Bus),
        ));
        let (mut trace, root) = link_tampered_with(&p, last, bit, Some(&root));
        for (&w, &v) in p.root.digest.iter().zip(&root) {
            for cell in p.circuit.wire_cells(w) {
                trace.set(cell.row, cell.column, v);
            }
        }
        let row = digest_row(&p.circuit, level_call(&p, last) - 1);
        cases.push(Case::new(
            format!("last level, bit {bit}"),
            &c,
            &root,
            trace,
            Verdict::constraint(row),
        ));
    }
    cases
}

/// Hold, the attack the bit hold blocks: the last level's bit wire is
/// `b` (port-bound: `assert_bool` on even levels), and rows `1..` of the
/// level, its port row included, hold `b`; row 0, which Link reads, holds
/// `¬b`, with the level's halves swapped to match `¬b` (the accumulator
/// where Link expects it). The tampered root is published and the root
/// wires' gate cells hold it, so the bus balances and Link holds: only the
/// hold rejects, on the level's first row. Without the row-0 flip, Link
/// rejects the swap on the previous level's digest row.
pub fn hold<S: AirSuite>() -> Vec<Case<S>> {
    let p = Arc::new(path_circuit::<S>(3));
    let c: CircuitRef<S> = p.clone();
    let d = S::DIGEST_LEN;
    let last = p.depth - 1;
    assert_eq!(last % 2, 0, "a port-bound bit");
    let call = level_call(&p, last);
    let (start, k) = (
        p.circuit.hash_call_rows(call).start,
        first_perm(&p.circuit, call),
    );
    let bit = p.circuit.hash_columns().expect("hash part").bit;
    let mut cases = Vec::new();
    for b in [false, true] {
        let (sk, path, leaf) = path_io::<S>(p.depth, 11, &[(last, b)]);
        let honest_root = path_root::<S>(&leaf, &path).0;
        let witness = path_witness::<S>(&sk, &path);
        let swap = |perms: &mut Vec<PermutationWitness<S::F>>| {
            for lane in 0..d {
                perms[k].input.swap(lane, d + lane);
                perms[k].absorbed.swap(lane, d + lane);
            }
        };
        let trace = p
            .circuit
            .trace_with_hash_witness(&honest_root, &witness, swap)
            .expect("trace");
        let digest = p.circuit.hash_columns().expect("hash part").digest;
        let root_row = digest_row(&p.circuit, p.root.call());
        let root: Vec<S::F> = digest.map(|c| trace.get(root_row, c)).collect();
        assert_ne!(root, honest_root, "b = {b}: the root changed");
        let mut trace = p
            .circuit
            .trace_with_hash_witness(&root, &witness, swap)
            .expect("trace");
        for (&w, &v) in p.root.digest.iter().zip(&root) {
            for cell in p.circuit.wire_cells(w) {
                trace.set(cell.row, cell.column, v);
            }
        }
        // The swap alone: Link (reading bit b) rejects on the previous
        // level's digest row.
        let link_row = digest_row(&p.circuit, call - 1);
        cases.push(Case::new(
            format!("b = {b}: the swap without the flip"),
            &c,
            &root,
            trace.clone(),
            Verdict::constraint(link_row),
        ));
        // Row 0 holds ¬b: Link and the port both hold, the hold does not.
        // Where the bit's port is on row 0 itself (kb-rpo: slot W = 24 on
        // row 0 of port 3), Link and the port read one cell and the flip
        // unbalances the bus.
        trace.set(start, bit, S::F::from_bool(!b));
        // As a cheating prover: the ports' value columns (kb-rpo) follow.
        p.circuit.recompute_port_values(&mut trace);
        let port_on_row_0 = S::WIDTH.is_multiple_of(PermutationAir::<S>::rows_per_permutation());
        let expected = if port_on_row_0 {
            Verdict::Rejected(CheckError::Bus)
        } else {
            Verdict::constraint(start)
        };
        // The hold, on its own: whatever the bus says first (kb-rpo: the
        // bus), the bit is not held across the permutation's rows.
        cases.push(
            Case::new(
                format!("b = {b}: the bit read by Link differs from the port's"),
                &c,
                &root,
                trace,
                expected,
            )
            .constraints(Verdict::constraint(start)),
        );
    }
    cases
}

/// The single-wire sweep of a 4-level [`path_circuit`].
pub fn sweep_path<S: AirSuite>() -> Vec<Case<S>> {
    let p = path_circuit::<S>(4);
    let (sk, path, leaf) = path_io::<S>(p.depth, 3, &[]);
    let root = path_root::<S>(&leaf, &path).0;
    let witness = path_witness::<S>(&sk, &path);
    sweep(&(Arc::new(p) as CircuitRef<S>), &root, &witness)
}

// ---------------------------------------------------------------------------
// Byte range

/// `range_byte(w)` (`k = None`) or `range_bits(w, k)` on one witness `w`.
pub fn range_circuit<S: AirSuite>(k: Option<usize>) -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let w = b.witness();
    match k {
        None => b.range_byte(w),
        Some(k) => {
            b.range_bits(w, k);
        }
    }
    b.build()
}

/// The byte range check on `256` and on `p − 1`: rejected by the byte
/// bus.
pub fn byte_range<S: AirSuite>() -> Vec<Case<S>> {
    let c: CircuitRef<S> = Arc::new(range_circuit::<S>(None));
    [("256", S::F::from_u64(256)), ("p − 1", S::F::NEG_ONE)]
        .into_iter()
        .map(|(what, v)| {
            let rejected = Verdict::Rejected(CheckError::Byte);
            Case::with_overrides(what, &c, &[], &[v], &[], rejected)
        })
        .collect()
}
