//! Prover B's arithmetization (`arith`) against `pq-circuit`, on the four
//! suites (GL³ for the Goldilocks suites, KB⁵ for the KoalaBear ones, and
//! `packed_eval_equals_scalar` over KB⁶ too).
//!
//! - `compiler_matches_pq_circuit_on_honest_traces`: on an honest trace of
//!   every statement every constraint of B's program is zero on every row,
//!   the LogUp auxiliary trace builds and closes, and every LogUp
//!   constraint is zero on every row.
//! - `compiler_rejects_every_circuit_mutation`: for every case of the
//!   circuit's mutation inventory (Link, Hold, byte-range, the single-wire
//!   sweeps, the statement negatives), B's row and bus check rejects iff
//!   `Circuit::check` does. A sweep case (one cell of an honest trace
//!   changed) is checked on the rows that read the cell and by the change
//!   of the LogUp sum on them; every other case on the whole trace.
//! - `constraint_count_and_degree_equal_constraint_shape`: B's program has
//!   the AIR's constraints (count and largest degree, as Plonky3's symbolic
//!   builder reads them without LogUp), and B's LogUp its pinned fraction
//!   columns and constraints.
//! - `interaction_set_equals_circuit`: the same buses, tuples and counts,
//!   in order.
//! - `no_public_partial_sum`: the accumulator is 0 on the first row, and
//!   the running sum after the last row is 0: nothing to publish.
//! - `quotient_is_low_degree`: the numerator divided by `Z_H` has degree
//!   `< (D − 1)·N`, with both batchings; a tampered trace's does not.
//! - `packed_eval_equals_scalar`: the packed evaluation is the scalar one,
//!   lane by lane, and the numerator is the scalar combination at every
//!   point.
//!
//! Debug builds run the Merkle path circuit (and the byte-range and Link
//! and Hold mutations); release builds every statement and every mutation.

use std::collections::HashSet;
use std::sync::Arc;

use p3_air::symbolic::{AirLayout, BaseEntry, BaseLeaf, SymbolicExpr, SymbolicExpression};
use p3_field::{ExtensionField, Field, PackedValue, PrimeCharacteristicRing, TwoAdicField};
use p3_lookup::InteractionSymbolicBuilder;
use p3_matrix::Matrix;
use pq_air::AirSuite;
use pq_circuit::mutations::{self, Case, CircuitRef, inventory};
use pq_circuit::statements::pol::pol_circuit_wires;
use pq_circuit::statements::poq::poq_circuit_wires;
use pq_circuit::statements::transfer::transfer_circuit_wires;
use pq_circuit::{Circuit, Trace};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, path_root};
use pq_prover_b::arith::quotient::{self, Alphas, Ldes};
use pq_prover_b::arith::{LogUpLayout, Program, RowView, logup};
use pq_prover_b::field::{Gl3, Kb5, Kb6};
use pq_prover_b::{Coset, Mat, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};
use rayon::prelude::*;

/// An honest trace of a circuit.
struct Fixture<S: AirSuite> {
    name: &'static str,
    circuit: CircuitRef<S>,
    publics: Vec<S::F>,
    trace: Trace<S::F>,
}

impl<S: AirSuite> Fixture<S> {
    fn new(
        name: &'static str,
        circuit: CircuitRef<S>,
        publics: Vec<S::F>,
        witness: &[S::F],
    ) -> Self {
        let trace = (*circuit).as_ref().trace(&publics, witness).expect("trace");
        Self {
            name,
            circuit,
            publics,
            trace,
        }
    }

    fn circuit(&self) -> &Circuit<S> {
        (*self.circuit).as_ref()
    }
}

/// The Merkle path circuit (every build), and in release builds every
/// statement: ZKTransfer, PoL, PoQ in each role.
fn fixtures<S: AirSuite>() -> Vec<Fixture<S>> {
    let p = mutations::path_circuit::<S>(4);
    let (sk, path, leaf) = mutations::path_io::<S>(p.depth, 1, &[]);
    let root = path_root::<S>(&leaf, &path).0;
    let witness = mutations::path_witness::<S>(&sk, &path);
    let mut list = vec![Fixture::new("path", Arc::new(p), root, &witness)];
    if cfg!(debug_assertions) {
        return list;
    }
    let (p, w) = mutations::transfer::instance::<S>(1, 2, 3);
    let [publics, witness] = mutations::transfer::honest_io::<S>(&p, &w);
    list.push(Fixture::new(
        "transfer",
        Arc::new(transfer_circuit_wires::<S>()),
        publics,
        &witness,
    ));
    let (_, p, w) = mutations::pol::instance::<S>(1);
    let [publics, witness] = mutations::pol::io::<S>(&p, &w);
    list.push(Fixture::new(
        "pol",
        Arc::new(pol_circuit_wires::<S>()),
        publics,
        &witness,
    ));
    let poq: CircuitRef<S> = Arc::new(poq_circuit_wires::<S>());
    for (name, role) in ["poq-core", "poq-leader", "poq-pow"]
        .into_iter()
        .zip(mutations::poq::ROLES)
    {
        let (p, w) = mutations::poq::instance::<S>(1, role);
        let [publics, witness] = mutations::poq::io::<S>(&p, &w);
        list.push(Fixture::new(name, Arc::clone(&poq), publics, &witness));
    }
    list
}

fn random_ef<F: Field, EF: ExtensionField<F>>(rng: &mut StdRng) -> EF {
    EF::from_basis_coefficients_fn(|_| F::from_u64(rng.random::<u64>()))
}

fn challenges<F: Field, EF: ExtensionField<F>>(seed: u64) -> (EF, EF) {
    let mut rng = StdRng::seed_from_u64(seed);
    (random_ef(&mut rng), random_ef(&mut rng))
}

fn compile<S: AirSuite>(circuit: &Circuit<S>) -> (Program<S::F>, LogUpLayout) {
    let program = Program::compile(circuit.air());
    let layout = LogUpLayout::new(&program);
    (program, layout)
}

/// Every LogUp constraint at row `r` of `H`.
fn logup_row<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    layout: &LogUpLayout,
    main: &Mat<F>,
    aux: &Mat<EF>,
    publics: &[F],
    r: usize,
    challenges: (EF, EF),
) -> Vec<EF> {
    let n = program.height();
    let w = aux.width();
    let values = program.trace_row_values(main, publics, r);
    let row = &aux.values[r * w..(r + 1) * w];
    let acc_next = aux.values[((r + 1) % n) * w + layout.accumulator()];
    let mut out = Vec::new();
    logup::constraints::<F, EF, F, EF>(
        program,
        layout,
        &values,
        row,
        acc_next,
        F::from_bool(r == 0),
        publics,
        challenges,
        &mut out,
    );
    out
}

// ---------------------------------------------------------------------------
// Honest traces

fn compiler_matches_pq_circuit_on_honest_traces<S, EF>()
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
{
    for f in fixtures::<S>() {
        let circuit = f.circuit();
        assert_eq!(circuit.check(&f.trace, &f.publics), Ok(()), "{}", f.name);
        let (program, layout) = compile(circuit);
        assert_eq!(
            program.first_failing_row(&f.trace.main, &f.publics),
            None,
            "{}",
            f.name
        );
        let ch = challenges::<S::F, EF>(1);
        let aux = logup::aux_trace(&program, &layout, &f.trace.main, &f.publics, ch)
            .expect("no zero fingerprint");
        assert_eq!(aux.width(), layout.num_columns());
        assert!(layout.num_columns() > 0, "{}: a bus", f.name);
        assert_eq!(logup::closing(&layout, &aux), EF::ZERO, "{}", f.name);
        for r in 0..program.height() {
            let c = logup_row(&program, &layout, &f.trace.main, &aux, &f.publics, r, ch);
            assert_eq!(c.len(), layout.num_constraints());
            assert!(c.iter().all(|x| x.is_zero()), "{}: row {r}", f.name);
        }
    }
}

fn no_public_partial_sum<S, EF>()
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
{
    for f in fixtures::<S>() {
        let (program, layout) = compile(f.circuit());
        let aux = logup::aux_trace(
            &program,
            &layout,
            &f.trace.main,
            &f.publics,
            challenges::<S::F, EF>(2),
        )
        .expect("no zero fingerprint");
        let (w, acc) = (aux.width(), layout.accumulator());
        let n = program.height();
        // The first row's accumulator is 0, the last row's is minus the
        // last row's own fractions: the running sum after it is 0.
        assert_eq!(aux.values[acc], EF::ZERO, "{}: first row", f.name);
        let last: EF = aux.values[(n - 1) * w..(n - 1) * w + acc]
            .iter()
            .copied()
            .sum();
        assert_eq!(aux.values[(n - 1) * w + acc], -last, "{}: last row", f.name);
        assert_eq!(logup::closing(&layout, &aux), EF::ZERO, "{}", f.name);
        // The bus sum is not trivially zero: some row adds a term.
        assert!(
            (0..n).any(|r| !aux.values[r * w + acc].is_zero()),
            "{}: a non-zero partial sum",
            f.name
        );
    }
}

// ---------------------------------------------------------------------------
// Mutations

/// B's verdict on a whole trace: a constraint not zero on some row, a zero
/// fingerprint, or a LogUp sum that does not close.
fn b_rejects<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    layout: &LogUpLayout,
    main: &Mat<F>,
    publics: &[F],
    ch: (EF, EF),
) -> bool {
    if program.first_failing_row(main, publics).is_some() {
        return true;
    }
    match logup::aux_trace(program, layout, main, publics, ch) {
        Err(_) => true,
        Ok(aux) => aux.width() > 0 && !logup::closing(layout, &aux).is_zero(),
    }
}

/// B's verdict on `edited`, an honest (B-accepted) `base` with cell row
/// `r` changed: the rows that read the cell (`r`, and `r − 1` through the
/// next row) are checked, and the LogUp sum changes by the difference of
/// their terms.
fn b_rejects_edit<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    base: &Mat<F>,
    edited: &Mat<F>,
    publics: &[F],
    r: usize,
    ch: (EF, EF),
) -> bool {
    let n = program.height();
    let rows = [r, (r + n - 1) % n];
    for &row in &rows {
        let values = program.trace_row_values(edited, publics, row);
        if program.constraints().iter().any(|&c| !values[c].is_zero()) {
            return true;
        }
    }
    let mut delta = EF::ZERO;
    for &row in &rows {
        let (Ok(new), Ok(old)) = (
            logup::row_sum(program, edited, publics, row, ch),
            logup::row_sum(program, base, publics, row, ch),
        ) else {
            return true;
        };
        delta += new - old;
    }
    !delta.is_zero()
}

fn compiler_rejects_every_circuit_mutation<S, EF>()
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
{
    let ch = challenges::<S::F, EF>(3);
    let (mut total, mut rejected) = (0, 0);
    for m in inventory::<S>() {
        if cfg!(debug_assertions)
            && !matches!(m.name, "link" | "hold" | "byte-range" | "sweep/path")
        {
            continue;
        }
        let cases: Vec<Case<S>> = (m.cases)();
        // One program per circuit of the mutation (its cases share it).
        let address = |c: &Case<S>| core::ptr::from_ref(c.circuit()).addr();
        let mut circuits: Vec<usize> = Vec::new();
        let mut programs: Vec<(Program<S::F>, LogUpLayout)> = Vec::new();
        let index: Vec<usize> = cases
            .iter()
            .map(|case| {
                let a = address(case);
                circuits.iter().position(|&p| p == a).unwrap_or_else(|| {
                    circuits.push(a);
                    programs.push(compile(case.circuit()));
                    circuits.len() - 1
                })
            })
            .collect();
        // The sweep's honest base is accepted by B as a whole.
        let mut bases: HashSet<usize> = HashSet::new();
        for (case, &i) in cases.iter().zip(&index) {
            if !case.edits().is_empty() && bases.insert(core::ptr::from_ref(case.base()).addr()) {
                let (program, layout) = &programs[i];
                assert!(
                    !b_rejects(program, layout, &case.base().main, &case.publics, ch),
                    "{}: the honest base",
                    m.name
                );
            }
        }
        let verdicts: Vec<(bool, bool, &str)> = cases
            .par_iter()
            .zip(&index)
            .map(|(case, &i)| {
                let (program, layout) = &programs[i];
                let trace = case.trace();
                let a = case.circuit().check(&trace, &case.publics).is_err();
                let b = match case.edits() {
                    [] => b_rejects(program, layout, &trace.main, &case.publics, ch),
                    [(r, _, _)] => b_rejects_edit(
                        program,
                        &case.base().main,
                        &trace.main,
                        &case.publics,
                        *r,
                        ch,
                    ),
                    _ => unreachable!("one edit per sweep case"),
                };
                (a, b, case.label.as_str())
            })
            .collect();
        for (a, b, label) in verdicts {
            assert_eq!(b, a, "{}: {label}: B rejects iff check does", m.name);
            total += 1;
            rejected += usize::from(a);
        }
    }
    assert!(
        rejected > 0 && (cfg!(debug_assertions) || total > rejected),
        "{total} cases, {rejected} rejected (release: honest controls and free cells too)"
    );
}

// ---------------------------------------------------------------------------
// Constraint shape and interactions

/// B's LogUp in each suite, the same for every fixture (the row-0 tuples
/// add no degree): `(suite, fraction columns, LogUp constraints)`. The
/// budget is the AIR's degree, 3 on the Poseidon2 suites, 4 on the RPO
/// suites.
const LOGUP_PINS: &[(&str, usize, usize)] = &[
    ("gl-p2", 5, 7),
    ("kb-p2", 5, 7),
    ("gl-rpo", 5, 7),
    ("kb-rpo", 4, 6),
];

fn constraint_count_and_degree_equal_constraint_shape<S>()
where
    S: AirSuite<F: TwoAdicField>,
{
    for f in fixtures::<S>() {
        let circuit = f.circuit();
        let air = circuit.air();
        let symbolic = InteractionSymbolicBuilder::<S::F>::from_air(air, AirLayout::from_air(air));
        let base = symbolic.base_constraints();
        assert!(symbolic.extension_constraints().is_empty());
        let (program, layout) = compile(circuit);
        // The AIR alone: Plonky3's symbolic builder without LogUp.
        assert_eq!(program.constraints().len(), base.len(), "{}", f.name);
        let degree = base.iter().map(|c| c.degree_multiple()).max().unwrap_or(0);
        assert_eq!(program.degree(), degree, "{}", f.name);
        // Within the AIR's figure with Plonky3's packed LogUp columns.
        assert!(program.degree() <= circuit.constraint_shape(false).max_degree);
        // B's own LogUp: its pinned columns and constraints, of degree
        // within the AIR's budget.
        let got = (layout.fractions().len(), layout.num_constraints());
        assert_eq!(layout.num_constraints(), layout.fractions().len() + 2);
        assert!(layout.degree() <= program.degree().max(2), "{}", f.name);
        let pin = LOGUP_PINS
            .iter()
            .find(|p| p.0 == S::NAME)
            .map(|p| (p.1, p.2));
        assert_eq!(
            pin,
            Some(got),
            "{} {}: LogUp columns and constraints",
            f.name,
            S::NAME
        );
    }
}

/// A Plonky3 symbolic expression at `row`.
fn eval_p3<F: Field>(e: &SymbolicExpression<F>, row: &RowView<'_, F, F>) -> F {
    match e {
        SymbolicExpr::Leaf(leaf) => match leaf {
            BaseLeaf::Variable(v) => match v.entry {
                BaseEntry::Main { offset: 0 } => row.main[v.index],
                BaseEntry::Main { offset: 1 } => row.next[v.index],
                BaseEntry::Preprocessed { offset: 0 } => row.prep[v.index],
                BaseEntry::Preprocessed { offset: 1 } => row.prep_next[v.index],
                BaseEntry::Periodic => row.periodic[v.index],
                BaseEntry::Public => row.publics[v.index],
                other => panic!("{other:?}"),
            },
            BaseLeaf::IsFirstRow => row.first,
            BaseLeaf::IsLastRow => row.last,
            BaseLeaf::IsTransition => row.transition,
            BaseLeaf::Constant(c) => *c,
        },
        SymbolicExpr::Add { x, y, .. } => eval_p3(x, row) + eval_p3(y, row),
        SymbolicExpr::Sub { x, y, .. } => eval_p3(x, row) - eval_p3(y, row),
        SymbolicExpr::Neg { x, .. } => -eval_p3(x, row),
        SymbolicExpr::Mul { x, y, .. } => eval_p3(x, row) * eval_p3(y, row),
    }
}

/// Random row values for `program`'s widths.
struct RandomRow<F> {
    main: Vec<F>,
    next: Vec<F>,
    prep: Vec<F>,
    prep_next: Vec<F>,
    periodic: Vec<F>,
    publics: Vec<F>,
    selectors: [F; 3],
}

/// A column group of a random row.
type Column<F> = dyn Fn(&RandomRow<F>) -> &[F];

impl<F: Field> RandomRow<F> {
    fn new(program: &Program<F>, rng: &mut StdRng) -> Self {
        let mut v =
            |n: usize| -> Vec<F> { (0..n).map(|_| F::from_u64(rng.random::<u64>())).collect() };
        let (w, p) = (program.main_width(), program.prep().width());
        Self {
            main: v(w),
            next: v(w),
            prep: v(p),
            prep_next: v(p),
            periodic: v(program.periodic().len()),
            publics: v(program.num_publics()),
            selectors: [v(1)[0], v(1)[0], v(1)[0]],
        }
    }

    fn view(&self) -> RowView<'_, F, F> {
        RowView {
            main: &self.main,
            next: &self.next,
            prep: &self.prep,
            prep_next: &self.prep_next,
            periodic: &self.periodic,
            publics: &self.publics,
            first: self.selectors[0],
            last: self.selectors[1],
            transition: self.selectors[2],
        }
    }
}

fn interaction_set_equals_circuit<S>()
where
    S: AirSuite<F: TwoAdicField>,
{
    let mut rng = StdRng::seed_from_u64(4);
    for f in fixtures::<S>() {
        let circuit = f.circuit();
        let air = circuit.air();
        let symbolic = InteractionSymbolicBuilder::<S::F>::from_air(air, AirLayout::from_air(air));
        let theirs = symbolic.global_interactions();
        assert!(symbolic.local_interactions().is_empty());
        let (program, _) = compile(circuit);
        let ours = program.interactions();
        assert_eq!(ours.len(), theirs.len(), "{}", f.name);
        let shape = circuit.constraint_shape(false);
        assert_eq!(shape.interactions, ours.len(), "{}", f.name);
        assert_eq!(
            shape.max_message_width,
            ours.iter().map(|i| i.fields.len()).max().unwrap_or(0)
        );
        for (b, a) in ours.iter().zip(theirs) {
            assert_eq!(program.buses()[b.bus], a.bus_name, "{}", f.name);
            assert_eq!(b.fields.len(), a.fields.len(), "{}", f.name);
            assert_eq!(b.count_weight, a.count_weight, "{}", f.name);
        }
        for _ in 0..3 {
            let row = RandomRow::new(&program, &mut rng);
            let view = row.view();
            let mut values = Vec::new();
            program.eval_nodes(&view, &mut values);
            for (k, (b, a)) in ours.iter().zip(theirs).enumerate() {
                assert_eq!(values[b.count], eval_p3(&a.count, &view), "{} #{k}", f.name);
                for (&x, y) in b.fields.iter().zip(&a.fields) {
                    assert_eq!(values[x], eval_p3(y, &view), "{} #{k}", f.name);
                }
            }
            // The constraints too, in order.
            for (&c, e) in program
                .constraints()
                .iter()
                .zip(symbolic.base_constraints().iter())
            {
                assert_eq!(values[c], eval_p3(e, &view), "{}", f.name);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Quotient

/// The traces' extensions on a quotient domain of `2^log_blowup · N`
/// points, and the numerator under `alphas`.
struct Quotient<F, EF> {
    domain: Coset<F>,
    main: Mat<F>,
    prep: Mat<F>,
    aux: Mat<EF>,
    periodic: Vec<Vec<F>>,
}

impl<F: TwoAdicField + Ord, EF: ExtensionField<F>> Quotient<F, EF> {
    fn new(program: &Program<F>, main: &Mat<F>, aux: &Mat<EF>, log_blowup: usize) -> Self {
        let n = program.height();
        let shift = ntt::default_shift::<F>();
        let domain = Coset::new(n.trailing_zeros() as usize + log_blowup, shift);
        let prep = if program.prep().width() == 0 {
            Mat::new(Vec::new(), 0)
        } else {
            ntt::lde_batch(program.prep().clone(), log_blowup, shift)
        };
        Self {
            domain,
            main: ntt::lde_batch(main.clone(), log_blowup, shift),
            prep,
            aux: quotient::lde_ext(aux, log_blowup, shift),
            periodic: quotient::periodic_on(program, &domain),
        }
    }

    fn ldes(&self) -> Ldes<'_, F, EF> {
        Ldes {
            domain: self.domain,
            main: &self.main,
            prep: &self.prep,
            aux: &self.aux,
            periodic: &self.periodic,
        }
    }
}

/// The reversal of the low `bits` bits of `x`.
fn rev(x: usize, bits: usize) -> usize {
    x.reverse_bits() >> (usize::BITS as usize - bits)
}

/// The degree bound of `numerator / Z_H`: whether every coefficient from
/// `bound` on is zero.
fn quotient_below<F: TwoAdicField + Ord, EF: ExtensionField<F>>(
    domain: &Coset<F>,
    n: usize,
    numerator: &[EF],
    bound: usize,
) -> bool {
    let log_q = domain.log_n();
    let natural = domain.elements();
    // Natural order: point j is stored row rev(j).
    let values: Vec<F> = (0..natural.len())
        .flat_map(|j| {
            let x = natural[j];
            let z = domain_vanishing(x, n);
            let q = numerator[rev(j, log_q)] * z.inverse();
            q.as_basis_coefficients_slice().to_vec()
        })
        .collect();
    let coeffs = ntt::coeffs_from_evals(Mat::new(values, EF::DIMENSION));
    coeffs.values[bound * EF::DIMENSION..]
        .iter()
        .all(|c| c.is_zero())
}

/// `Z_H(x) = x^N − 1`.
fn domain_vanishing<F: Field>(x: F, n: usize) -> F {
    x.exp_u64(n as u64) - F::ONE
}

fn quotient_is_low_degree<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: ExtensionField<S::F>,
{
    let mut rng = StdRng::seed_from_u64(5);
    for f in fixtures::<S>() {
        let (program, layout) = compile(f.circuit());
        let ch = challenges::<S::F, EF>(6);
        let aux = logup::aux_trace(&program, &layout, &f.trace.main, &f.publics, ch)
            .expect("no zero fingerprint");
        let d = program.degree().max(layout.degree());
        let n = program.height();
        // A domain of at least D·N points: the bound (D − 1)·N is checkable.
        let log_blowup = d.next_power_of_two().trailing_zeros() as usize;
        let q = Quotient::new(&program, &f.trace.main, &aux, log_blowup);
        let total = quotient::num_constraints(&program, &layout);
        for alphas in [
            Alphas::Powers(random_ef::<S::F, EF>(&mut rng)),
            Alphas::Independent((0..total).map(|_| random_ef(&mut rng)).collect()),
        ] {
            let num = quotient::numerator(&program, &layout, &q.ldes(), &f.publics, ch, &alphas);
            assert!(
                quotient_below(&q.domain, n, &num, (d - 1) * n),
                "{} {:?}: degree < (D − 1)·N",
                f.name,
                alphas.batching()
            );
        }
        if f.name == "path" {
            // A tampered cell: the quotient is no polynomial of that degree.
            let mut main = f.trace.main.clone();
            main.values[3 * main.width] += S::F::ONE;
            let q = Quotient::new(&program, &main, &aux, log_blowup);
            let alphas = Alphas::Powers(random_ef::<S::F, EF>(&mut rng));
            let num = quotient::numerator(&program, &layout, &q.ldes(), &f.publics, ch, &alphas);
            assert!(!quotient_below(&q.domain, n, &num, (d - 1) * n));
        }
    }
}

fn packed_eval_equals_scalar<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: ExtensionField<S::F>,
{
    type P<F> = <F as Field>::Packing;
    let mut rng = StdRng::seed_from_u64(8);
    let f = fixtures::<S>().swap_remove(0);
    let (program, layout) = compile(f.circuit());
    // Program::eval_packed lane by lane.
    let width = P::<S::F>::WIDTH;
    let rows: Vec<RandomRow<S::F>> = (0..width)
        .map(|_| RandomRow::new(&program, &mut rng))
        .collect();
    let pack = |get: &Column<S::F>, c: usize| P::<S::F>::from_fn(|l| get(&rows[l])[c]);
    let cols =
        |get: &Column<S::F>, n: usize| -> Vec<P<S::F>> { (0..n).map(|c| pack(get, c)).collect() };
    let main = cols(&|r| &r.main, program.main_width());
    let next = cols(&|r| &r.next, program.main_width());
    let prep = cols(&|r| &r.prep, program.prep().width());
    let prep_next = cols(&|r| &r.prep_next, program.prep().width());
    let periodic = cols(&|r| &r.periodic, program.periodic().len());
    let sel = |i: usize| P::<S::F>::from_fn(|l| rows[l].selectors[i]);
    let publics = rows[0].publics.clone();
    let packed = program.eval_packed(RowView {
        main: &main,
        next: &next,
        prep: &prep,
        prep_next: &prep_next,
        periodic: &periodic,
        publics: &publics,
        first: sel(0),
        last: sel(1),
        transition: sel(2),
    });
    for (l, row) in rows.iter().enumerate() {
        let view = RowView {
            publics: &publics,
            ..row.view()
        };
        let scalar = program.eval_row(view);
        let lane: Vec<S::F> = packed.iter().map(|p| p.as_slice()[l]).collect();
        assert_eq!(lane, scalar, "lane {l}");
    }

    // The numerator is combine_at at every point of the domain.
    let ch = challenges::<S::F, EF>(9);
    let aux = logup::aux_trace(&program, &layout, &f.trace.main, &f.publics, ch)
        .expect("no zero fingerprint");
    // The smallest domain the numerator accepts: Q ≥ (D − 1)·N.
    let d = quotient::quotient_degree(&program, &layout);
    let log_blowup = (d - 1).next_power_of_two().trailing_zeros() as usize;
    let q = Quotient::new(&program, &f.trace.main, &aux, log_blowup);
    let total = quotient::num_constraints(&program, &layout);
    let alphas = Alphas::Independent((0..total).map(|_| random_ef(&mut rng)).collect());
    let num = quotient::numerator(&program, &layout, &q.ldes(), &f.publics, ch, &alphas);
    let coefficients = alphas.coefficients(total);
    let n = program.height();
    let log_q = q.domain.log_n();
    let natural = q.domain.elements();
    // The selectors as the verifier computes them at ζ (`domain.rs`), so
    // that the numerator's batch-inverted selectors are tied to them.
    let h = Coset::<S::F>::subgroup(n.trailing_zeros() as usize);
    let lift = |v: &[S::F]| -> Vec<EF> { v.iter().map(|&x| EF::from(x)).collect() };
    let row_of =
        |m: &Mat<S::F>, r: usize| -> Vec<EF> { lift(&m.values[r * m.width..(r + 1) * m.width]) };
    let aw = q.aux.width();
    for (r, &got) in num.iter().enumerate() {
        let x = natural[rev(r, log_q)];
        let next = quotient::next_row(r, log_q, log_blowup);
        let first = h.first_row_selector_at(x);
        let last = h.last_row_selector_at(x);
        let (main, main_next) = (row_of(&q.main, r), row_of(&q.main, next));
        let (prep, prep_next) = (row_of(&q.prep, r), row_of(&q.prep, next));
        let periodic: Vec<EF> = q.periodic.iter().map(|c| EF::from(c[r])).collect();
        let view = RowView {
            main: &main,
            next: &main_next,
            prep: &prep,
            prep_next: &prep_next,
            periodic: &periodic,
            publics: &f.publics,
            first: EF::from(first),
            last: EF::from(last),
            transition: EF::from(x - h.generator().inverse()),
        };
        let want = quotient::combine_at(
            &program,
            &layout,
            &view,
            &q.aux.values[r * aw..(r + 1) * aw],
            q.aux.values[next * aw + layout.accumulator()],
            ch,
            &coefficients,
        );
        assert_eq!(got, want, "point {r}");
    }
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty, $ef:ty) => {
        mod $module {
            use super::*;

            type S = $suite;
            type EF = $ef;

            #[test]
            fn compiler_matches_pq_circuit_on_honest_traces() {
                super::compiler_matches_pq_circuit_on_honest_traces::<S, EF>();
            }

            #[test]
            fn compiler_rejects_every_circuit_mutation() {
                super::compiler_rejects_every_circuit_mutation::<S, EF>();
            }

            #[test]
            fn constraint_count_and_degree_equal_constraint_shape() {
                super::constraint_count_and_degree_equal_constraint_shape::<S>();
            }

            #[test]
            fn interaction_set_equals_circuit() {
                super::interaction_set_equals_circuit::<S>();
            }

            #[test]
            fn no_public_partial_sum() {
                super::no_public_partial_sum::<S, EF>();
            }

            #[test]
            fn quotient_is_low_degree() {
                super::quotient_is_low_degree::<S, EF>();
            }

            #[test]
            fn packed_eval_equals_scalar() {
                super::packed_eval_equals_scalar::<S, EF>();
            }
        }
    };
}

suite_tests!(gl_p2, GlP2, Gl3);
suite_tests!(kb_p2, KbP2, Kb5);
suite_tests!(gl_rpo, GlRpo, Gl3);
suite_tests!(kb_rpo, KbRpo, Kb5);

#[test]
fn packed_eval_equals_scalar_on_kb6() {
    packed_eval_equals_scalar::<KbP2, Kb6>();
}
