//! Tests of the rank-1 form of the circuits (`Circuit::r1cs`) on the six
//! suites.
//!
//! - The committed vectors of the three statements satisfy it, their public
//!   values included, and it computes the native sponge, Jive and Merkle
//!   path on random inputs.
//! - Nothing is free: every variable changed alone is refused (all of them
//!   on small circuits, samples on the statements), and for every kind of
//!   row a forged assignment that violates that row only is refused.
//! - The evaluators are the matrices: `products` and `transposed` are
//!   adjoint, and both equal the sparse matrices that [`Expanded`] builds,
//!   independently, from `R1cs::digest_input` alone. So the system is a
//!   function of that serialization.
//! - Every case of the mutation inventory made of public values, witness
//!   values and replaced wires gets the AIR's verdict.
//! - The sizes of the three statements are pinned.
//! - On a toy field, every mask of the first stage of spec §14 is
//!   enumerated: its sumcheck messages are uniform over the transcripts
//!   the verifier's checks allow, and masks confined to the base field
//!   are not.
//! - On the same toy field, every mask of §14's reduction, whose masking
//!   degree is six: its messages reach every transcript those checks allow,
//!   each equally often, while a mask in the base field alone or of a lower
//!   masking degree does not.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::Arc;

use p3_field::extension::{CubicTrinomialExtensionField, QuinticTrinomialExtensionField};
use p3_field::{ExtensionField, Field, PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_air::AirSuite;
use pq_circuit::mutations::{
    CircuitRef, expose, inventory, path_circuit, path_io, path_witness, random_elems, range_circuit,
};
use pq_circuit::statements::encoding::{
    pol_public_layout, pol_public_values, pol_witness, poq_public_layout, poq_public_values,
    poq_witness, transfer_public_layout, transfer_public_values, transfer_witness,
};
use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
use pq_circuit::{Circuit, CircuitBuilder, R1cs, Wire, WitnessError};
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, bytes_to_elems, path_root,
};
use pq_statements::poq::QuotaRole;
use pq_statements::vectors::read_vectors;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

/// The smallest challenge field of each base field.
type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;

/// An honest instance of a circuit.
struct Honest<S: AirSuite> {
    name: String,
    circuit: Arc<Circuit<S>>,
    r1cs: Arc<R1cs<S::F>>,
    publics: Vec<S::F>,
    witness: Vec<S::F>,
    /// The positions of the public values that no constraint fixes here: the
    /// byte inputs (bound by the transcript only), the quotas of the PoQ
    /// roles other than the prover's.
    free_publics: Vec<usize>,
}

impl<S: AirSuite> Honest<S> {
    fn new(name: &str, circuit: Circuit<S>, publics: &[S::F], witness: &[S::F]) -> Self {
        Self {
            name: name.into(),
            r1cs: Arc::new(circuit.r1cs()),
            circuit: Arc::new(circuit),
            publics: publics.to_vec(),
            witness: witness.to_vec(),
            free_publics: Vec::new(),
        }
    }

    fn assignment(&self) -> Vec<S::F> {
        self.r1cs
            .assign(&self.publics, &self.witness, &[])
            .expect("an assignment")
    }
}

/// The committed vectors of the three statements, PoQ in its three roles.
fn statements<S: AirSuite>() -> Vec<Honest<S>> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME);
    let v = read_vectors::<S>(&dir).expect("vectors");
    let (t, p) = (&v.transfer, &v.pol);
    let mut out = vec![
        Honest {
            free_publics: transfer_public_layout::<S>().msg.collect(),
            ..Honest::new(
                "transfer",
                transfer_circuit::<S>(),
                &transfer_public_values::<S>(&t.public, &t.outputs).expect("encodable"),
                &transfer_witness::<S>(&t.witness),
            )
        },
        Honest {
            free_publics: pol_public_layout::<S>().msg.collect(),
            ..Honest::new(
                "pol",
                pol_circuit::<S>(),
                &pol_public_values::<S>(&p.public, &p.outputs).expect("encodable"),
                &pol_witness::<S>(&p.witness),
            )
        },
    ];
    let poq = Arc::new(poq_circuit::<S>());
    let r1cs = Arc::new(poq.r1cs());
    let l = poq_public_layout::<S>();
    out.extend(v.poq.iter().map(|case| {
        let role = case.witness.role;
        let quotas = [
            (QuotaRole::Core, &l.core_quota),
            (QuotaRole::Leader, &l.leader_quota),
            (QuotaRole::Pow, &l.pow_quota),
        ];
        let others = quotas.into_iter().filter(|(r, _)| *r != role);
        Honest {
            name: format!("poq, {role:?}"),
            circuit: Arc::clone(&poq),
            r1cs: Arc::clone(&r1cs),
            publics: poq_public_values::<S>(&case.public, &case.outputs).expect("encodable"),
            witness: poq_witness::<S>(&case.witness),
            free_publics: others
                .flat_map(|(_, quota)| quota.clone())
                .chain(l.k_part_one.clone())
                .chain(l.k_part_two.clone())
                .collect(),
        }
    }));
    assert_eq!(out.len(), 5, "PoQ has three roles");
    out
}

/// An honest [`path_circuit`] of `depth` levels.
fn path<S: AirSuite>(depth: usize) -> Honest<S> {
    let (sk, path, leaf) = path_io::<S>(depth, 5, &[]);
    Honest::new(
        "path",
        path_circuit::<S>(depth).circuit,
        &path_root::<S>(&leaf, &path).0,
        &path_witness::<S>(&sk, &path),
    )
}

/// A circuit with every kind of row, and its wires.
struct Kinds<S: AirSuite> {
    circuit: Circuit<S>,
    /// The product of the multiplication gate, read by nothing else.
    product: Wire,
    /// Witness positions of the checked byte and of the level-1 bit.
    byte: usize,
    bit: usize,
    num_witness: usize,
}

/// `a·b`, `a + b`, a byte check, then a two-permutation hash that absorbs a
/// constant, its compression with a witness digest, and the two-level Merkle
/// path of that leaf; the root is public. No gate repeats the boolean row of
/// the levels' bits.
fn kinds<S: AirSuite>() -> Kinds<S> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let root = b.public(d);
    let witness: Vec<Wire> = (0..5 + 3 * d + (S::WIDTH - d))
        .map(|_| b.witness())
        .collect();
    let (head, tail) = witness.split_at(5);
    let product = b.mul(head[0], head[1]);
    b.add(head[0], head[1]);
    b.range_byte(head[2]);
    let seven = b.constant(S::F::from_u64(7));
    let mut input = tail[3 * d..].to_vec();
    input.extend([head[0], head[1], head[2], seven]);
    let hash = b.hash(Dst::NoteCmV1, &input);
    let leaf = b.compress(&hash.digest, &tail[2 * d..3 * d]);
    let siblings = [tail[..d].to_vec(), tail[d..2 * d].to_vec()];
    let out = b.merkle_root(&leaf, &siblings, &head[3..5]);
    for (&p, &h) in root.iter().zip(&out.digest) {
        b.assert_eq(p, h);
    }
    Kinds {
        circuit: b.build(),
        product,
        byte: 2,
        bit: 4,
        num_witness: witness.len(),
    }
}

fn random_ext<F: Field, EF: ExtensionField<F>>(rng: &mut SmallRng) -> EF {
    EF::from_basis_coefficients_fn(|_| F::from_u64(rng.random::<u64>() >> 1))
}

fn random_exts<F: Field, EF: ExtensionField<F>>(rng: &mut SmallRng, n: usize) -> Vec<EF> {
    (0..n).map(|_| random_ext(rng)).collect()
}

fn dot<EF: Field>(x: &[EF], y: &[EF]) -> EF {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).map(|(&x, &y)| x * y).sum()
}

// ---------------------------------------------------------------------------
// The expanded matrices

/// A linear form of `z`: the non-zero coefficients by column.
type Lin<F> = BTreeMap<usize, F>;

fn add<F: Field>(to: &mut Lin<F>, form: &Lin<F>, by: F) {
    for (&column, &x) in form {
        let entry = to.entry(column).or_insert(F::ZERO);
        *entry += x * by;
        if entry.is_zero() {
            to.remove(&column);
        }
    }
}

fn sum<F: Field>(terms: &[(F, &Lin<F>)]) -> Lin<F> {
    let mut out = Lin::new();
    for &(by, form) in terms {
        add(&mut out, form, by);
    }
    out
}

fn eval<F: Field, EF: ExtensionField<F>>(form: &Lin<F>, z: &[EF]) -> EF {
    form.iter().map(|(&column, &x)| z[column] * x).sum()
}

/// A cell-defining operation of the hash calls, in order.
#[derive(Clone, Debug)]
enum Op {
    /// The left input of a Merkle level: its row and its column.
    Select { row: usize, cell: usize },
    /// An S-box: its first row, its first column, whether it is a root, and
    /// its permutation and step.
    Sbox {
        row: usize,
        cell: usize,
        root: bool,
        step: (usize, usize),
    },
}

/// The matrices of a system, row by row, from its serialization alone
/// (`R1cs::digest_input`), by the rules of the `r1cs` module documentation:
/// shares no code with the evaluators.
struct Expanded<F> {
    /// `ℓ`.
    half: usize,
    alpha: usize,
    rows: Vec<[Lin<F>; 3]>,
    /// The gate rows.
    gates: Vec<usize>,
    /// The first row and the first bit's column of each byte check.
    bytes: Vec<(usize, usize)>,
    /// The boolean row of each Merkle level.
    bits: Vec<usize>,
    ops: Vec<Op>,
}

/// Reads a serialization.
struct Reader<F>(std::vec::IntoIter<F>);

impl<F: PrimeField64> Reader<F> {
    fn elem(&mut self) -> F {
        self.0.next().expect("an element")
    }
    fn int(&mut self) -> usize {
        usize::try_from(self.elem().as_canonical_u64()).expect("an integer")
    }
    fn elems(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.elem()).collect()
    }
}

impl<F: PrimeField64> Expanded<F> {
    fn new(serialized: Vec<F>) -> Self {
        let mut r = Reader(serialized.into_iter());
        let tag = bytes_to_elems::<F>(b"R1CS_V1");
        assert_eq!(r.elems(tag.len()), tag);
        let [constraints, variables, publics, gates, calls] = [(); 5].map(|()| r.int());
        let half = variables
            .max(publics + 1)
            .max(constraints.div_ceil(2))
            .next_power_of_two();

        let [width, d, alpha, layers, steps] = [(); 5].map(|()| r.int());
        let layers: Vec<Vec<F>> = (0..layers).map(|_| r.elems(width * width)).collect();
        let steps: Vec<(usize, usize, Vec<F>)> = (0..steps)
            .map(|_| {
                let (kind, argument) = (r.int(), r.int());
                let constants = r.elems(if kind == 1 { argument } else { 0 });
                (kind, argument, constants)
            })
            .collect();

        // The gates and calls, their wires as (kind, value).
        type Pair<F> = (usize, F);
        type Gate<F> = (Option<Vec<F>>, Vec<Pair<F>>);
        type Call<F> = (usize, Vec<F>, Vec<Pair<F>>);
        let pair = |r: &mut Reader<F>| -> Pair<F> { (r.int(), r.elem()) };
        let pairs = |r: &mut Reader<F>, n| (0..n).map(|_| pair(r)).collect::<Vec<_>>();
        let gate_records: Vec<Gate<F>> = (0..gates)
            .map(|_| match r.int() {
                0 => (Some(r.elems(6)), pairs(&mut r, 4)),
                _ => (None, pairs(&mut r, 1)),
            })
            .collect();
        let call_records: Vec<Call<F>> = (0..calls)
            .map(|_| match r.int() {
                0 => {
                    let n = r.int();
                    let mut capacity = vec![F::from_usize(n)];
                    capacity.extend(r.elems(d - 1));
                    (0, capacity, pairs(&mut r, n))
                }
                1 => (1, Vec::new(), pairs(&mut r, 2 * d)),
                _ => (2, Vec::new(), pairs(&mut r, d + 1)),
            })
            .collect();
        assert!(r.0.next().is_none(), "trailing elements");

        let one = Lin::from([(0, F::ONE)]);
        let column = |j: usize| Lin::from([(j, F::ONE)]);
        let mut digests: Vec<Lin<F>> = Vec::new();
        let wire = |digests: &[Lin<F>], &(kind, value): &Pair<F>| {
            let index = value.as_canonical_u64() as usize;
            match kind {
                0 => sum(&[(value, &one)]),
                1 => column(1 + index),
                2 => column(half + index),
                _ => digests[index].clone(),
            }
        };

        // The calls, whose rows and cells come last.
        let bytes_count = gate_records.iter().filter(|g| g.0.is_none()).count();
        let first_call_row = gates + 8 * bytes_count;
        let per_sbox = if alpha == 3 { 2 } else { 4 };
        let sboxes: usize = steps.iter().filter(|s| s.0 >= 2).map(|s| s.1).sum();
        let blocks = |n: usize| n.div_ceil(width - d).max(1);
        let call_cells: usize = call_records
            .iter()
            .map(|(kind, _, inputs)| match kind {
                0 => blocks(inputs.len()) * sboxes * per_sbox,
                1 => sboxes * per_sbox,
                _ => d + sboxes * per_sbox,
            })
            .sum();
        let mut cell = half + variables - call_cells;
        let first_bit = cell - 8 * bytes_count;

        let mut call_rows: Vec<[Lin<F>; 3]> = Vec::new();
        let (mut bits, mut ops) = (Vec::new(), Vec::new());
        let mut permutations = 0;
        let mut permute = |state: &mut Vec<Lin<F>>,
                           rows: &mut Vec<[Lin<F>; 3]>,
                           ops: &mut Vec<Op>,
                           cell: &mut usize| {
            for (at, (kind, argument, constants)) in steps.iter().enumerate() {
                match kind {
                    0 => {
                        let layer = &layers[*argument];
                        *state = layer
                            .chunks(width)
                            .map(|row| {
                                sum(&row.iter().copied().zip(state.iter()).collect::<Vec<_>>())
                            })
                            .collect();
                    }
                    1 => {
                        for (s, &c) in state.iter_mut().zip(constants) {
                            add(s, &one, c);
                        }
                    }
                    _ => {
                        for s in &mut state[..*argument] {
                            ops.push(Op::Sbox {
                                row: first_call_row + rows.len(),
                                cell: *cell,
                                root: *kind == 3,
                                step: (permutations, at),
                            });
                            let cells: Vec<Lin<F>> =
                                (*cell..*cell + per_sbox).map(column).collect();
                            *cell += per_sbox;
                            let (u, v) = (s.clone(), cells[per_sbox - 1].clone());
                            let (x, y) = if *kind == 2 { (&u, &v) } else { (&v, &u) };
                            let mut row = |a: &Lin<F>, b: &Lin<F>, c: &Lin<F>| {
                                rows.push([a.clone(), b.clone(), c.clone()]);
                            };
                            row(x, x, &cells[0]);
                            if alpha == 3 {
                                row(&cells[0], x, y);
                            } else {
                                row(&cells[0], x, &cells[1]);
                                row(&cells[1], &cells[1], &cells[2]);
                                row(&cells[2], x, y);
                            }
                            *s = v;
                        }
                    }
                }
            }
            permutations += 1;
        };
        for (kind, capacity, inputs) in &call_records {
            let inputs: Vec<Lin<F>> = inputs.iter().map(|w| wire(&digests, w)).collect();
            let mut state = vec![Lin::new(); width];
            if *kind == 0 {
                for (s, &c) in state.iter_mut().zip(capacity) {
                    add(s, &one, c);
                }
                for block in 0..blocks(inputs.len()) {
                    let block = inputs.iter().skip(block * (width - d));
                    for (s, x) in state[d..].iter_mut().zip(block) {
                        add(s, x, F::ONE);
                    }
                    permute(&mut state, &mut call_rows, &mut ops, &mut cell);
                }
                digests.extend_from_slice(&state[d..2 * d]);
                continue;
            }
            let jive = if *kind == 1 {
                inputs
            } else {
                let acc = digests[digests.len() - d..].to_vec();
                let bit = &inputs[d];
                bits.push(first_call_row + call_rows.len());
                call_rows.push([bit.clone(), bit.clone(), bit.clone()]);
                let (mut left, mut right) = (Vec::new(), Vec::new());
                for (acc, sibling) in acc.iter().zip(&inputs) {
                    ops.push(Op::Select {
                        row: first_call_row + call_rows.len(),
                        cell,
                    });
                    let l = column(cell);
                    cell += 1;
                    call_rows.push([
                        bit.clone(),
                        sum(&[(F::ONE, sibling), (F::NEG_ONE, acc)]),
                        sum(&[(F::ONE, &l), (F::NEG_ONE, acc)]),
                    ]);
                    right.push(sum(&[(F::ONE, acc), (F::ONE, sibling), (F::NEG_ONE, &l)]));
                    left.push(l);
                }
                left.extend(right);
                left
            };
            state[..2 * d].clone_from_slice(&jive);
            permute(&mut state, &mut call_rows, &mut ops, &mut cell);
            digests.extend((0..d).map(|i| {
                sum(&[
                    (F::ONE, &jive[i]),
                    (F::ONE, &jive[d + i]),
                    (F::ONE, &state[i]),
                    (F::ONE, &state[d + i]),
                ])
            }));
        }
        assert_eq!(cell, half + variables, "every cell is used");

        // The gates and byte checks, which may read any digest.
        let mut this = Self {
            half,
            alpha,
            rows: Vec::new(),
            gates: Vec::new(),
            bytes: Vec::new(),
            bits,
            ops,
        };
        for (gate, wires) in &gate_records {
            let w: Vec<Lin<F>> = wires.iter().map(|w| wire(&digests, w)).collect();
            let Some(q) = gate else {
                let bit = first_bit + 8 * this.bytes.len();
                this.bytes.push((this.rows.len(), bit));
                let mut rest = w[0].clone();
                for i in 0..8 {
                    let b = column(bit + i);
                    add(&mut rest, &b, -F::from_u64(1 << i));
                    this.rows.push([b.clone(), b.clone(), b]);
                }
                this.rows.push([Lin::new(), Lin::new(), rest]);
                continue;
            };
            this.gates.push(this.rows.len());
            let mut c = sum(&[(-q[5], &one)]);
            for k in 0..4 {
                add(&mut c, &w[k], -q[1 + k]);
            }
            let (a, b) = if q[0].is_zero() {
                (Lin::new(), Lin::new())
            } else {
                (sum(&[(q[0], &w[0])]), w[1].clone())
            };
            this.rows.push([a, b, c]);
        }
        assert_eq!(this.rows.len(), first_call_row);
        this.rows.extend(call_rows);
        assert_eq!(this.rows.len(), constraints);
        this
    }

    fn products<EF: ExtensionField<F>>(&self, z: &[EF]) -> [Vec<EF>; 3] {
        [0, 1, 2].map(|m| {
            let mut out: Vec<EF> = self.rows.iter().map(|row| eval(&row[m], z)).collect();
            out.resize(2 * self.half, EF::ZERO);
            out
        })
    }

    fn transposed<EF: ExtensionField<F>>(&self, weights: &[EF], abc: [EF; 3]) -> Vec<EF> {
        let mut out = vec![EF::ZERO; 2 * self.half];
        for (row, &w) in self.rows.iter().zip(weights) {
            for (form, &m) in row.iter().zip(&abc) {
                for (&column, &x) in form {
                    out[column] += m * w * x;
                }
            }
        }
        out
    }

    /// Every violated row.
    fn violated(&self, z: &[F]) -> Vec<usize> {
        let holds = |[a, b, c]: &[Lin<F>; 3]| eval(a, z) * eval(b, z) == eval(c, z);
        (0..self.rows.len())
            .filter(|&r| !holds(&self.rows[r]))
            .collect()
    }

    /// `x^{1/α}`.
    fn root(&self, x: F) -> F {
        let alpha = self.alpha as u128;
        let order = u128::from(F::ORDER_U64 - 1);
        let e = (1..).find(|k| (k * order + 1) % alpha == 0).expect("k");
        x.exp_u64(u64::try_from((e * order + 1) / alpha).expect("below p"))
    }

    /// Writes into `z` the cells of every operation from `ops[from]` on that
    /// follow from the cells before, then the public root (the last gates,
    /// `p_e = h_e`): a prover that goes on honestly from what `z` holds.
    fn follow(&self, z: &mut [F], from: usize) {
        for op in &self.ops[from..] {
            match *op {
                Op::Select { row, cell } => {
                    let [a, b, c] = &self.rows[row];
                    z[cell] = F::ZERO;
                    z[cell] = eval(a, z) * eval(b, z) - eval(c, z);
                }
                Op::Sbox {
                    row, cell, root, ..
                } => {
                    let last = cell + self.per_sbox() - 1;
                    let x = if root {
                        let y = eval(&self.rows[row + self.per_sbox() - 1][2], z);
                        self.root(y)
                    } else {
                        eval(&self.rows[row][0], z)
                    };
                    z[cell] = x * x;
                    if self.alpha == 7 {
                        z[cell + 1] = z[cell] * x;
                        z[cell + 2] = z[cell + 1] * z[cell + 1];
                    }
                    z[last] = if root { x } else { z[last - 1] * x };
                }
            }
        }
        for &row in &self.gates {
            let c = &self.rows[row][2];
            if let Some((&column, &coefficient)) = c.range(1..self.half).next() {
                z[column] = F::ZERO;
                z[column] = -eval(c, z) * coefficient.inverse();
            }
        }
    }

    fn per_sbox(&self) -> usize {
        if self.alpha == 3 { 2 } else { 4 }
    }
}

// ---------------------------------------------------------------------------
// Completeness

/// The vectors of the statements, outputs included, satisfy the system. With
/// `every_public`, one public value changed is refused, but for those that
/// no constraint fixes, which the AIR leaves free too.
fn honest_vectors_satisfy<S: AirSuite>(every_public: bool) {
    for mut h in statements::<S>() {
        let assignment = h.assignment();
        assert_eq!(assignment.len(), h.r1cs.num_witness());
        assert_eq!(h.publics.len(), h.r1cs.num_public());
        assert_eq!(h.r1cs.check(&h.publics, &assignment), Ok(()), "{}", h.name);
        if !every_public {
            continue;
        }
        let mut free = Vec::new();
        for i in 0..h.publics.len() {
            h.publics[i] += S::F::ONE;
            if h.r1cs.check(&h.publics, &assignment).is_ok() {
                free.push(i);
                let trace = h.circuit.trace(&h.publics, &h.witness).expect("trace");
                let air = h.circuit.check(&trace, &h.publics);
                assert_eq!(air, Ok(()), "{}: public {i} is free here only", h.name);
            }
            h.publics[i] -= S::F::ONE;
        }
        assert_eq!(free, h.free_publics, "{}: the free publics", h.name);
    }
}

/// The sponge (no input, part of a block, one block, one element more, two
/// blocks), Jive and a Merkle path, on 1 000 random inputs: the system's
/// digests are the native ones, and no others.
fn permutation_matches_native<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let rate = S::WIDTH - d;
    let lengths = [0, 1, rate, rate + 1, 2 * rate];
    let mut b = CircuitBuilder::<S>::new();
    let witnesses =
        |b: &mut CircuitBuilder<S>, n| -> Vec<Wire> { (0..n).map(|_| b.witness()).collect() };
    for n in lengths {
        let input = witnesses(&mut b, n);
        let out = b.hash(Dst::LeadV1, &input);
        expose(&mut b, &out);
    }
    let [left, right] = [(); 2].map(|()| witnesses(&mut b, d));
    let leaf = b.compress(&left, &right);
    expose(&mut b, &leaf);
    let siblings = [(); 2].map(|()| witnesses(&mut b, d));
    let bits = witnesses(&mut b, 2);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    expose(&mut b, &root);
    let r1cs = b.build().r1cs();

    let mut rng = SmallRng::seed_from_u64(1);
    for i in 0..1000 {
        let (mut publics, mut witness) = (Vec::new(), Vec::new());
        for n in lengths {
            let input = random_elems::<S>(&mut rng, n);
            publics.extend(S::hash(Dst::LeadV1, &input).0);
            witness.extend(input);
        }
        let mut digest = || Digest(random_elems::<S>(&mut rng, d));
        let (left, right, nodes) = (digest(), digest(), [digest(), digest()]);
        let leaf = S::compress(&left, &right);
        publics.extend(&leaf.0);
        let selectors = [i & 1 == 1, i & 2 == 2];
        for x in [&left, &right, &nodes[0], &nodes[1]] {
            witness.extend(&x.0);
        }
        witness.extend(selectors.map(S::F::from_bool));
        let path = pq_primitives::MerklePath {
            nodes: nodes.to_vec(),
            selectors: selectors.to_vec(),
        };
        publics.extend(path_root::<S>(&leaf, &path).0);
        let assignment = r1cs.assign(&publics, &witness, &[]).expect("assignment");
        assert_eq!(r1cs.check(&publics, &assignment), Ok(()), "input {i}");
        let at = i % publics.len();
        publics[at] += S::F::ONE;
        assert!(r1cs.check(&publics, &assignment).is_err(), "input {i}");
    }
}

fn wrong_lengths_are_errors<S: AirSuite>() {
    let h = path::<S>(1);
    let (p, w) = (h.publics.len(), h.witness.len());
    assert_eq!(
        h.r1cs.assign(&h.publics[1..], &h.witness, &[]),
        Err(WitnessError::PublicLength {
            expected: p,
            got: p - 1
        })
    );
    assert_eq!(
        h.r1cs.assign(&h.publics, &h.witness[1..], &[]),
        Err(WitnessError::WitnessLength {
            expected: w,
            got: w - 1
        })
    );
}

// ---------------------------------------------------------------------------
// Nothing is free

/// The variables among `sample` that can be changed alone by a random
/// non-zero amount without violating a row, with that amount.
fn free_variables<S: AirSuite>(
    h: &Honest<S>,
    sample: impl Iterator<Item = usize>,
    rng: &mut SmallRng,
) -> Vec<(usize, S::F)> {
    let mut assignment = h.assignment();
    assert_eq!(h.r1cs.check(&h.publics, &assignment), Ok(()), "{}", h.name);
    sample
        .filter_map(|j| {
            let by = S::F::from_u64(rng.random_range(1..S::F::ORDER_U64));
            assignment[j] += by;
            let accepted = h.r1cs.check(&h.publics, &assignment).is_ok();
            assignment[j] -= by;
            accepted.then_some((j, by))
        })
        .collect()
}

/// Every variable of the path and range circuits.
fn every_variable_is_bound<S: AirSuite>() {
    let mut rng = SmallRng::seed_from_u64(2);
    let mut circuits = vec![path::<S>(2)];
    for k in [None, Some(5), Some(8), Some(20)] {
        let circuit = range_circuit::<S>(k);
        circuits.push(Honest::new(
            &format!("range {k:?}"),
            circuit,
            &[],
            &[S::F::from_u64(19)],
        ));
    }
    for h in &circuits {
        let all = 0..h.r1cs.num_witness();
        let free = free_variables(h, all, &mut rng);
        assert!(free.is_empty(), "{}: {free:?}", h.name);
    }
}

/// 2 000 sampled variables of each statement, and 2 000 of those that are
/// wires (the rest, most of them, are cells of permutations). An honest
/// witness may leave a hint free (the inverse of `x − y` where `x = y`): a
/// variable that is free here is a wire whose cells are free in the AIR too,
/// by the same change.
fn every_statement_variable_is_bound<S: AirSuite>() {
    let mut rng = SmallRng::seed_from_u64(3);
    for h in &statements::<S>() {
        let n = h.r1cs.num_witness();
        let all: Vec<usize> = (0..n).collect();
        let wires = all.partition_point(|&j| h.r1cs.variable_wire(j).is_some());
        let sample: Vec<usize> = [n, wires]
            .iter()
            .flat_map(|&n| (0..2000).map(move |_| n))
            .map(|n| rng.random_range(0..n))
            .collect();
        let free = free_variables(h, sample.into_iter(), &mut rng);
        println!(
            "{}, {}: {n} variables, {wires} wires, {} of 4000 free",
            S::NAME,
            h.name,
            free.len()
        );
        for (j, by) in free {
            let wire = h.r1cs.variable_wire(j);
            let wire = wire.unwrap_or_else(|| panic!("{}: free cell {j}", h.name));
            let mut trace = h.circuit.trace(&h.publics, &h.witness).expect("trace");
            for cell in h.circuit.wire_cells(wire) {
                let value = trace.get(cell.row, cell.column) + by;
                trace.set(cell.row, cell.column, value);
            }
            let air = h.circuit.check(&trace, &h.publics);
            assert_eq!(air, Ok(()), "{}: {wire:?} is free here only", h.name);
        }
    }
}

/// For each kind of row, an assignment that violates one row and no other:
/// `check` names it.
fn every_row_matters<S: AirSuite>() {
    let k = kinds::<S>();
    let r1cs = k.circuit.r1cs();
    let e = Expanded::new(r1cs.digest_input());
    let mut rng = SmallRng::seed_from_u64(4);
    let mut witness = random_elems::<S>(&mut rng, k.num_witness);
    witness[k.byte] = S::F::TWO;
    witness[k.bit - 1] = S::F::ONE;
    witness[k.bit] = S::F::ZERO;

    // `z` for `witness` and `overrides`, the public root included.
    let z_of = |witness: &[S::F], overrides: &[(Wire, S::F)]| {
        let publics = vec![S::F::ZERO; r1cs.num_public()];
        let assignment = r1cs.assign(&publics, witness, overrides).expect("lengths");
        let mut z = r1cs.z(&publics, &assignment);
        e.follow(&mut z, e.ops.len());
        z
    };
    let refused = |what: &str, z: &[S::F], row: usize| {
        assert_eq!(e.violated(z), [row], "{what}: the violated rows");
        let (publics, variables) = (&z[1..=r1cs.num_public()], &z[e.half..]);
        assert_eq!(
            r1cs.check(publics, &variables[..r1cs.num_witness()]),
            Err(row),
            "{what}"
        );
    };
    let honest = z_of(&witness, &[]);
    assert!(e.violated(&honest).is_empty());

    let product = witness[0] * witness[1] + S::F::ONE;
    refused("gate", &z_of(&witness, &[(k.product, product)]), e.gates[0]);

    // 2 = 0·1 + 1·2, as 2·1 + 0·2.
    let (row, bit) = e.bytes[0];
    let mut z = honest.clone();
    (z[bit], z[bit + 1]) = (S::F::TWO, S::F::ZERO);
    refused("byte bit", &z, row);
    let mut w = witness.clone();
    w[k.byte] = S::F::from_u64(256);
    refused("byte sum", &z_of(&w, &[]), row + 8);

    for level in 0..2 {
        let mut w = witness.clone();
        w[k.bit - 1 + level] = S::F::TWO;
        refused("Merkle bit", &z_of(&w, &[]), e.bits[level]);
    }

    let mut steps = std::collections::BTreeSet::new();
    let (mut selects, mut sboxes) = (0, 0);
    for (i, op) in e.ops.iter().enumerate() {
        match *op {
            Op::Select { row, cell } => {
                let mut z = honest.clone();
                z[cell] += S::F::ONE;
                e.follow(&mut z, i + 1);
                refused("Merkle swap", &z, row);
                selects += 1;
            }
            // One S-box per step of the first permutation and of the last.
            Op::Sbox {
                row,
                cell,
                root,
                step: step @ (permutation, _),
            } if matches!(permutation, 0 | 4) && steps.insert(step) => {
                for at in 0..e.per_sbox() {
                    let mut z = honest.clone();
                    forge_sbox(&e, &mut z, (row, cell, root), at, &mut rng);
                    e.follow(&mut z, i + 1);
                    refused(&format!("S-box of step {step:?}"), &z, row + at);
                    sboxes += 1;
                }
            }
            Op::Sbox { .. } => {}
        }
    }
    assert_eq!(selects, 2 * S::DIGEST_LEN);
    assert_eq!(sboxes, 2 * S::ROUND_KINDS.len() * e.per_sbox());
}

/// Cells of the S-box `(row, cell, root)` that violate its row `at` only.
fn forge_sbox<F: PrimeField64>(
    e: &Expanded<F>,
    z: &mut [F],
    (row, cell, root): (usize, usize, bool),
    at: usize,
    rng: &mut SmallRng,
) {
    let last = e.per_sbox() - 1;
    let mut cells = vec![F::ZERO; last + 1];
    if !root {
        // Each cell is the product of its row; the cell of row `at` is not.
        let x = eval(&e.rows[row][0], z);
        for i in 0..=last {
            cells[i] = match i {
                0 => x * x,
                2 => cells[1] * cells[1],
                _ => cells[i - 1] * x,
            };
            if i == at {
                cells[i] += F::ONE;
            }
        }
    } else {
        // The output x is free, the input y is not.
        let y = eval(&e.rows[row + last][2], z);
        let t = F::from_u64(rng.random_range(2..F::ORDER_U64 - 1));
        let x = y * t * t;
        cells[last] = x;
        cells[0] = x * x;
        if e.alpha == 3 {
            if at == 0 {
                cells[0] = y * x.inverse();
            }
        } else {
            cells[1] = cells[0] * x;
            if at <= 1 {
                // n² · x = y.
                cells[1] = t.inverse();
            }
            if at == 0 {
                cells[0] = cells[1] * x.inverse();
            }
            cells[2] = cells[1] * cells[1];
            if at == 2 {
                cells[2] = y * x.inverse();
            }
        }
    }
    z[cell..=cell + last].copy_from_slice(&cells);
}

// ---------------------------------------------------------------------------
// The evaluators

/// `⟨transposed(w), z⟩ = a⟨w, Az⟩ + b⟨w, Bz⟩ + c⟨w, Cz⟩` for random `w`,
/// `z` (its first element too) and `(a, b, c)`.
fn assert_adjoint<F: PrimeField64, EF: ExtensionField<F>>(
    what: &str,
    r1cs: &R1cs<F>,
    rng: &mut SmallRng,
) {
    let size = 2 << r1cs.log_witness();
    let (w, z) = (
        random_exts::<F, EF>(rng, size),
        random_exts::<F, EF>(rng, size),
    );
    let abc: [EF; 3] = [(); 3].map(|()| random_ext(rng));
    let products = r1cs.products(&z);
    let expected: EF = (0..3).map(|m| abc[m] * dot(&w, &products[m])).sum();
    assert_eq!(dot(&r1cs.transposed(&w, abc), &z), expected, "{what}");
}

fn transposed_is_the_adjoint<S: AirSuite, EF: ExtensionField<S::F>>() {
    let mut rng = SmallRng::seed_from_u64(6);
    for h in &statements::<S>()[..3] {
        assert_adjoint::<S::F, EF>(&h.name, &h.r1cs, &mut rng);
    }
    let small = [
        ("path", path_circuit::<S>(2).circuit.r1cs()),
        ("every kind of row", kinds::<S>().circuit.r1cs()),
        ("range", range_circuit::<S>(Some(20)).r1cs()),
    ];
    for (what, r1cs) in &small {
        assert_adjoint::<S::F, EF>(what, r1cs, &mut rng);
        let e = Expanded::new(r1cs.digest_input());
        assert_eq!(e.half, 1 << r1cs.log_witness(), "{what}");
        assert_eq!(e.rows.len(), r1cs.num_constraints(), "{what}");
        let z: Vec<EF> = random_exts(&mut rng, 2 * e.half);
        assert!(r1cs.products(&z) == e.products(&z), "{what}: products");
        let abc = [(); 3].map(|()| random_ext(&mut rng));
        let transposed: Vec<EF> = r1cs.transposed(&z, abc);
        assert!(transposed == e.transposed(&z, abc), "{what}: transposed");
    }
}

// ---------------------------------------------------------------------------
// The mutation inventory

/// Every inventory case that is public values, witness values and replaced
/// wires, `compared` of them, gets the AIR's verdict. The others edit the
/// trace and have no counterpart: `edited` of them, the single-wire sweeps'
/// and the rest.
fn wire_mutations_agree<S: AirSuite>(compared: usize, edited: [usize; 2]) {
    let (mut agreed, mut accepted, mut skipped) = (0, 0, [0, 0]);
    for mutation in inventory::<S>() {
        let mut compiled: Option<(CircuitRef<S>, R1cs<S::F>)> = None;
        for case in (mutation.cases)() {
            let Some((witness, overrides)) = case.wire_inputs() else {
                skipped[usize::from(!mutation.name.starts_with("sweep/"))] += 1;
                continue;
            };
            if !matches!(&compiled, Some((c, _)) if Arc::ptr_eq(c, case.circuit_ref())) {
                compiled = Some((Arc::clone(case.circuit_ref()), case.circuit().r1cs()));
            }
            let (_, r1cs) = compiled.as_ref().expect("compiled above");
            let assignment = r1cs
                .assign(&case.publics, witness, overrides)
                .expect("lengths");
            let got = r1cs.check(&case.publics, &assignment);
            let air = case.circuit().check(&case.trace(), &case.publics);
            assert_eq!(
                got.is_ok(),
                air.is_ok(),
                "{}, {}: rows {got:?}, AIR {air:?}",
                mutation.name,
                case.label
            );
            agreed += 1;
            accepted += usize::from(air.is_ok());
        }
    }
    println!(
        "{}: {agreed} cases agree ({accepted} accepted), {} + {} edit the trace",
        S::NAME,
        skipped[0],
        skipped[1]
    );
    assert!(accepted > 0 && agreed > accepted);
    assert_eq!(agreed, compared, "{}: cases compared", S::NAME);
    assert_eq!(skipped, edited, "{}: cases without a counterpart", S::NAME);
}

// ---------------------------------------------------------------------------
// Sizes

/// `[constraints, variables, log_witness]` of ZKTransfer, PoL and PoQ.
fn r1cs_sizes<S: AirSuite>(expected: [[usize; 3]; 3]) {
    let sizes = [
        ("ZKTransfer", transfer_circuit::<S>()),
        ("PoL", pol_circuit::<S>()),
        ("PoQ", poq_circuit::<S>()),
    ]
    .map(|(statement, circuit)| {
        let r = circuit.r1cs();
        let size = [r.num_constraints(), r.num_witness(), r.log_witness()];
        println!(
            "| {} | {statement} | {} | {} | {} | {} |",
            S::NAME,
            size[0],
            size[1],
            r.num_public(),
            size[2]
        );
        let least = size[1].max(r.num_public() + 1).max(size[0].div_ceil(2));
        assert!(1 << size[2] >= least && 1 << size[2] < 2 * least);
        size
    });
    assert_eq!(sizes, expected, "{}", S::NAME);
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty, $ext:ty, compared: $compared:expr, edited: $edited:expr, sizes: $sizes:expr) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn honest_vectors_satisfy() {
                super::honest_vectors_satisfy::<S>(false);
            }

            #[test]
            #[cfg_attr(
                debug_assertions,
                ignore = "a check per public value: release builds only"
            )]
            fn every_public_is_bound() {
                super::honest_vectors_satisfy::<S>(true);
            }

            #[test]
            fn permutation_matches_native() {
                super::permutation_matches_native::<S>();
            }

            #[test]
            fn wrong_lengths_are_errors() {
                super::wrong_lengths_are_errors::<S>();
            }

            #[test]
            fn every_variable_is_bound() {
                super::every_variable_is_bound::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "a check per variable: release builds only")]
            fn every_statement_variable_is_bound() {
                super::every_statement_variable_is_bound::<S>();
            }

            #[test]
            fn every_row_matters() {
                super::every_row_matters::<S>();
            }

            #[test]
            fn transposed_is_the_adjoint() {
                super::transposed_is_the_adjoint::<S, $ext>();
            }

            #[test]
            fn wire_mutations_agree() {
                super::wire_mutations_agree::<S>($compared, $edited);
            }

            #[test]
            fn r1cs_sizes() {
                super::r1cs_sizes::<S>($sizes);
            }
        }
    };
}

/// `r1cs_sizes`. A mixed suite has its statement suite's.
const GL_P2: [[usize; 3]; 3] = [[99760, 100427, 17], [88864, 89334, 17], [80663, 81032, 17]];
const GL_RPO: [[usize; 3]; 3] = [
    [141160, 141827, 18],
    [123864, 124334, 17],
    [111263, 111632, 17],
];
const KB_P2: [[usize; 3]; 3] = [[97245, 98767, 17], [85211, 86358, 17], [77748, 78631, 17]];
const KB_RPO: [[usize; 3]; 3] = [
    [171267, 172789, 18],
    [146051, 147198, 18],
    [130814, 131697, 18],
];

suite_tests!(gl_p2, GlP2, Gl3, compared: 112, edited: [3877, 28], sizes: GL_P2);
suite_tests!(gl_rpo, GlRpo, Gl3, compared: 112, edited: [3877, 28], sizes: GL_RPO);
suite_tests!(kb_p2, KbP2, Kb5, compared: 165, edited: [5721, 27], sizes: KB_P2);
suite_tests!(kb_rpo, KbRpo, Kb5, compared: 165, edited: [5721, 27], sizes: KB_RPO);
suite_tests!(gl_rpo_p2, GlRpoP2, Gl3, compared: 112, edited: [3877, 28], sizes: GL_RPO);
suite_tests!(kb_rpo_p2, KbRpoP2, Kb5, compared: 165, edited: [5721, 27], sizes: KB_RPO);

/// A digest element follows from the call's inputs: no prover chooses it.
#[test]
#[should_panic(expected = "not a witness or hint wire")]
fn a_digest_wire_is_not_replaced() {
    let p = path_circuit::<GlP2>(1);
    let h = path::<GlP2>(1);
    let _ = p.circuit.r1cs().assign(
        &h.publics,
        &h.witness,
        &[(p.root.digest[0], Goldilocks::ONE)],
    );
}

/// The masks of the first stage of prover C (spec §14), on a toy instance.
///
/// The first oracle holds base elements, so §14 writes every extension-field
/// mask coordinate as its `k` base coordinates. The obligation that covers:
/// the messages of the first stage's sumcheck must still be uniform over the
/// transcripts the verifier's checks allow, whatever message the oracle
/// encodes, so that nothing of the witness survives in them.
///
/// Here the base field is `GF(3)`, the extension is `GF(3)[t]/(t² + 1)` of
/// degree two, a row holds two main and one auxiliary coordinate, and every
/// mask is enumerated for the folding parameters one and two. Two messages
/// that make the same claim must give the very same distribution of
/// transcripts, and that distribution must be the uniform one on the set the
/// checks allow.
///
/// `a_mask_confined_to_the_base_field_leaks` is the control: with each mask
/// coordinate drawn from the base field alone, instead of from the
/// extension, the reachable transcripts are only part of that set and the
/// part depends on the message.
mod stage_one_masks {
    use std::collections::{HashMap, HashSet};

    /// The toy base field is `GF(BASE)`.
    pub(super) const BASE: u8 = 3;
    /// Main-block coordinates of a row.
    const MAIN: usize = 2;
    /// Auxiliary-block coordinates of a row.
    const AUX: usize = 1;

    /// An element `a + b·t` of `GF(3)[t]/(t² + 1)`, in the basis `1, t`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub(super) struct Ef {
        pub(super) a: u8,
        pub(super) b: u8,
    }

    impl Ef {
        pub(super) const ZERO: Self = Self { a: 0, b: 0 };
        pub(super) const ONE: Self = Self { a: 1, b: 0 };

        /// The base element `a`, i.e. its image in the extension.
        pub(super) fn base(a: u8) -> Self {
            Self { a: a % BASE, b: 0 }
        }

        pub(super) fn new(a: u8, b: u8) -> Self {
            Self {
                a: a % BASE,
                b: b % BASE,
            }
        }

        pub(super) fn add(self, o: Self) -> Self {
            Self {
                a: (self.a + o.a) % BASE,
                b: (self.b + o.b) % BASE,
            }
        }

        pub(super) fn sub(self, o: Self) -> Self {
            Self {
                a: (self.a + BASE - o.a) % BASE,
                b: (self.b + BASE - o.b) % BASE,
            }
        }

        /// `(a + b·t)·(c + d·t) = (a·c − b·d) + (a·d + b·c)·t`, as `t² = −1`.
        pub(super) fn mul(self, o: Self) -> Self {
            let re = (self.a * o.a + BASE * BASE - self.b * o.b) % BASE;
            let im = (self.a * o.b + self.b * o.a) % BASE;
            Self { a: re, b: im }
        }

        /// The index of the element, `0 .. 9`.
        pub(super) fn index(self) -> u64 {
            u64::from(self.a) + u64::from(BASE) * u64::from(self.b)
        }
    }

    /// Every element of the extension, in index order.
    pub(super) fn all_ef() -> Vec<Ef> {
        (0..BASE)
            .flat_map(|b| (0..BASE).map(move |a| Ef::new(a, b)))
            .collect()
    }

    /// A transcript as one integer: its slots in base nine.
    fn pack(slots: &[Ef]) -> u64 {
        slots.iter().fold(0, |acc, e| acc * 9 + e.index())
    }

    /// The public part of the stage: the claim's coefficients on the main
    /// block (`c`) and on the auxiliary block (`d`), the sumcheck's batching
    /// randomness `eps` and its challenges `gamma`.
    struct Instance {
        fold: usize,
        c: Vec<Ef>,
        d: Vec<Ef>,
        eps: Ef,
        gamma: Vec<Ef>,
    }

    impl Instance {
        fn rows(&self) -> usize {
            1 << self.fold
        }

        /// The coefficients of the claim on the message `(f ‖ v)`.
        fn coefficients(&self) -> Vec<Ef> {
            self.c.iter().chain(self.d.iter()).copied().collect()
        }
    }

    /// A message of the oracle: the main block of every row, then the
    /// auxiliary block of every row, as base-field digits.
    type Message = Vec<u8>;

    /// A fixed stream of extension elements, so that the instance is the
    /// same on every run.
    pub(super) fn pseudo(seed: &mut u64) -> Ef {
        *seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let v = (*seed >> 33) % 9;
        Ef::new((v % 3) as u8, (v / 3) as u8)
    }

    fn instance(fold: usize) -> Instance {
        let rows = 1usize << fold;
        let mut seed = 1;
        Instance {
            fold,
            c: (0..rows * MAIN).map(|_| pseudo(&mut seed)).collect(),
            d: (0..rows * AUX).map(|_| pseudo(&mut seed)).collect(),
            eps: Ef::new(2, 1),
            gamma: (0..fold).map(|_| pseudo(&mut seed)).collect(),
        }
    }

    /// `eq(b, x)` for the hypercube point `b`, its first bit the most
    /// significant, as §14 indexes the rows.
    fn eq(b: usize, fold: usize, x: &[Ef]) -> Ef {
        let mut acc = Ef::ONE;
        for (u, &xu) in x.iter().enumerate().take(fold) {
            let bit = (b >> (fold - 1 - u)) & 1;
            acc = acc.mul(if bit == 1 { xu } else { Ef::ONE.sub(xu) });
        }
        acc
    }

    /// The hypercube point `b` as a point of the extension.
    fn vertex(b: usize, fold: usize) -> Vec<Ef> {
        (0..fold)
            .map(|u| Ef::base(((b >> (fold - 1 - u)) & 1) as u8))
            .collect()
    }

    /// The mask polynomial of `sigma` at `x`, with masking degree three:
    /// `ŝ_0(x) + ŝ_1(x)·(x_1 + … + x_k)`, where
    /// `ŝ_e(x) = Σ_{i=0}^{k} σ_{i,e}·x_{i+1}···x_k`.
    fn mask_poly(sigma: &[[Ef; 2]], x: &[Ef]) -> Ef {
        let k = x.len();
        let mut suffix = vec![Ef::ONE; k + 1];
        for i in (0..k).rev() {
            suffix[i] = x[i].mul(suffix[i + 1]);
        }
        let mut hat = [Ef::ZERO; 2];
        for (i, pair) in sigma.iter().enumerate().take(k + 1) {
            for e in 0..2 {
                hat[e] = hat[e].add(pair[e].mul(suffix[i]));
            }
        }
        let sum = x.iter().fold(Ef::ZERO, |acc, &xu| acc.add(xu));
        hat[0].add(hat[1].mul(sum))
    }

    /// The claim's part of the stage polynomial at `x`: the main block's
    /// `Σ_p (Σ_b c[(b,p)]·eq(b,x))·(Σ_b f[(b,p)]·eq(b,x))`, then the
    /// auxiliary block's.
    fn claim_poly(inst: &Instance, msg: &Message, x: &[Ef]) -> Ef {
        let rows = inst.rows();
        let weights: Vec<Ef> = (0..rows).map(|b| eq(b, inst.fold, x)).collect();
        let mut acc = Ef::ZERO;
        for (block, (coeffs, width)) in [(&inst.c, MAIN), (&inst.d, AUX)].into_iter().enumerate() {
            let offset = block * rows * MAIN;
            for p in 0..width {
                let mut left = Ef::ZERO;
                let mut right = Ef::ZERO;
                for (b, &w) in weights.iter().enumerate() {
                    left = left.add(coeffs[b * width + p].mul(w));
                    right = right.add(Ef::base(msg[offset + b * width + p]).mul(w));
                }
                acc = acc.add(left.mul(right));
            }
        }
        acc
    }

    /// The claim `⟨c, f⟩ + ⟨d, v⟩` of a message.
    fn claim(inst: &Instance, msg: &Message) -> Ef {
        inst.coefficients()
            .iter()
            .zip(msg)
            .fold(Ef::ZERO, |acc, (&co, &m)| acc.add(co.mul(Ef::base(m))))
    }

    /// The messages of the stage's sumcheck: the mask sum `µ̃`, then, for each
    /// round, the round polynomial's values at `0`, `1` and `2`. A polynomial
    /// of degree at most two is those three values.
    fn transcript(inst: &Instance, msg: &Message, sigma: &[[Ef; 2]]) -> Vec<Ef> {
        let fold = inst.fold;
        let mut out = Vec::with_capacity(1 + 3 * fold);
        let mut mask_sum = Ef::ZERO;
        for b in 0..(1usize << fold) {
            mask_sum = mask_sum.add(mask_poly(sigma, &vertex(b, fold)));
        }
        out.push(mask_sum);
        for round in 0..fold {
            let tail = fold - 1 - round;
            for value in 0..BASE {
                let mut acc = Ef::ZERO;
                for a in 0..(1usize << tail) {
                    let mut x = inst.gamma[..round].to_vec();
                    x.push(Ef::base(value));
                    x.extend((0..tail).map(|u| Ef::base(((a >> u) & 1) as u8)));
                    let whole = mask_poly(sigma, &x).add(inst.eps.mul(claim_poly(inst, msg, &x)));
                    acc = acc.add(whole);
                }
                out.push(acc);
            }
        }
        out
    }

    /// The value at `x` of the polynomial of degree at most two whose values
    /// at `0`, `1`, `2` are `y`. Every Lagrange denominator is `2` in
    /// `GF(3)`, and `2` is its own inverse there.
    fn eval(y: [Ef; 3], x: Ef) -> Ef {
        let two = Ef::base(2);
        let (x1, x2) = (x.sub(Ef::ONE), x.sub(two));
        let t0 = y[0].mul(x1).mul(x2);
        let t1 = y[1].mul(x).mul(x2);
        let t2 = y[2].mul(x).mul(x1);
        two.mul(t0.add(t1).add(t2))
    }

    /// Every transcript the verifier's checks accept for this claim:
    /// `ĥ_1(0) + ĥ_1(1) = µ̃ + claim·eps`, then
    /// `ĥ_j(0) + ĥ_j(1) = ĥ_{j−1}(γ_{j−1})`.
    fn allowed(inst: &Instance, value: Ef) -> HashSet<u64> {
        fn extend(
            inst: &Instance,
            round: usize,
            target: Ef,
            partial: &mut Vec<Ef>,
            out: &mut HashSet<u64>,
        ) {
            if round == inst.fold {
                out.insert(pack(partial));
                return;
            }
            for first in all_ef() {
                for last in all_ef() {
                    let middle = target.sub(first);
                    partial.extend_from_slice(&[first, middle, last]);
                    let next = eval([first, middle, last], inst.gamma[round]);
                    extend(inst, round + 1, next, partial, out);
                    partial.truncate(partial.len() - 3);
                }
            }
        }

        let mut out = HashSet::new();
        for mask_sum in all_ef() {
            let target = mask_sum.add(value.mul(inst.eps));
            extend(inst, 0, target, &mut vec![mask_sum], &mut out);
        }
        out
    }

    /// Every transcript the prover can send, with its multiplicity, over all
    /// masks. `width` is the number of base coordinates drawn per mask
    /// coordinate: `2` is §14's rule, `1` the control that keeps the masks in
    /// the base field.
    fn enumerate(inst: &Instance, msg: &Message, width: usize) -> HashMap<u64, u64> {
        let pairs = 2 * (inst.fold + 1);
        let zero = vec![[Ef::ZERO; 2]; inst.fold + 1];
        let constant = transcript(inst, msg, &zero);

        // The transcript is linear in the mask, so one response per base
        // coordinate of the mask gives every transcript by addition.
        let mut contribution = Vec::with_capacity(pairs * width);
        for slot in 0..pairs {
            for coordinate in 0..width {
                let mut sigma = zero.clone();
                sigma[slot / 2][slot % 2] = if coordinate == 0 {
                    Ef::ONE
                } else {
                    Ef::new(0, 1)
                };
                let unit = transcript(inst, msg, &sigma);
                let step: Vec<Ef> = unit
                    .iter()
                    .zip(&constant)
                    .map(|(&u, &c)| u.sub(c))
                    .collect();
                let twice: Vec<Ef> = step.iter().map(|&s| s.add(s)).collect();
                contribution.push([step, twice]);
            }
        }

        let digits = pairs * width;
        let mut odometer = vec![0usize; digits];
        let mut counts: HashMap<u64, u64> = HashMap::new();
        loop {
            let mut slots = constant.clone();
            for (position, &digit) in odometer.iter().enumerate() {
                if digit != 0 {
                    let add = &contribution[position][digit - 1];
                    for (acc, &step) in slots.iter_mut().zip(add) {
                        *acc = acc.add(step);
                    }
                }
            }
            *counts.entry(pack(&slots)).or_default() += 1;

            let mut carry = 0;
            while carry < digits {
                odometer[carry] += 1;
                if odometer[carry] < BASE as usize {
                    break;
                }
                odometer[carry] = 0;
                carry += 1;
            }
            if carry == digits {
                break;
            }
        }
        counts
    }

    /// Two different messages that make the same claim and differ as
    /// polynomials, so that only the masks can hide them apart.
    fn two_messages(inst: &Instance) -> (Message, Message) {
        let len = inst.rows() * (MAIN + AUX);
        let mut seed = 99;
        let first: Message = (0..len).map(|_| pseudo(&mut seed).a).collect();
        let coefficients = inst.coefficients();
        let support = len.min(6);
        let probes: Vec<Vec<Ef>> = [Ef::new(1, 2), Ef::new(2, 0)]
            .iter()
            .map(|&e| vec![e; inst.fold])
            .collect();
        for code in 1..3usize.pow(support as u32) {
            let mut rest = code;
            let mut second = first.clone();
            let mut shift = Ef::ZERO;
            for (position, slot) in second.iter_mut().enumerate().take(support) {
                let digit = (rest % 3) as u8;
                rest /= 3;
                *slot = (*slot + digit) % BASE;
                shift = shift.add(coefficients[position].mul(Ef::base(digit)));
            }
            if shift != Ef::ZERO {
                continue;
            }
            let moved = probes
                .iter()
                .any(|x| claim_poly(inst, &first, x) != claim_poly(inst, &second, x));
            if moved {
                return (first, second);
            }
        }
        panic!("no second message with the same claim");
    }

    /// The masks of §14 hide the message: the transcripts are uniform over
    /// the set the verifier's checks allow, and two messages with the same
    /// claim give the same distribution.
    #[test]
    fn the_masks_hide_the_message() {
        for fold in [1usize, 2] {
            let inst = instance(fold);
            let (first, second) = two_messages(&inst);
            assert_ne!(first, second, "fold {fold}: the messages must differ");
            let value = claim(&inst, &first);
            assert_eq!(value, claim(&inst, &second), "fold {fold}: one claim");

            let allowed = allowed(&inst, value);
            assert_eq!(allowed.len(), 9usize.pow(1 + 2 * fold as u32));

            let counts = enumerate(&inst, &first, 2);
            let reached: HashSet<u64> = counts.keys().copied().collect();
            assert!(
                reached.is_subset(&allowed),
                "fold {fold}: {} transcripts the checks refuse",
                reached.difference(&allowed).count()
            );
            assert_eq!(
                reached.len(),
                allowed.len(),
                "fold {fold}: allowed transcripts the prover never sends"
            );

            let total: u64 = counts.values().sum();
            assert_eq!(total, 3u64.pow(4 * (fold as u32 + 1)));
            let each = total / allowed.len() as u64;
            assert!(
                counts.values().all(|&n| n == each),
                "fold {fold}: the transcripts are not equally often"
            );

            assert_eq!(
                counts,
                enumerate(&inst, &second, 2),
                "fold {fold}: the distribution depends on the message"
            );
        }
    }

    /// The control: a mask coordinate drawn from the base field alone
    /// reaches only part of the allowed set, and the part it reaches depends
    /// on the message. This is what the `k` base coordinates of §14 buy.
    #[test]
    fn a_mask_confined_to_the_base_field_leaks() {
        for fold in [1usize, 2] {
            let inst = instance(fold);
            let (first, second) = two_messages(&inst);
            let value = claim(&inst, &first);
            let allowed = allowed(&inst, value);

            let reached: HashSet<u64> = enumerate(&inst, &first, 1).keys().copied().collect();
            let other: HashSet<u64> = enumerate(&inst, &second, 1).keys().copied().collect();

            assert!(reached.is_subset(&allowed), "fold {fold}: still consistent");
            assert!(
                reached.len() < allowed.len(),
                "fold {fold}: the base field is enough"
            );
            assert_ne!(reached, other, "fold {fold}: the message does not show");
        }
    }
}

/// The masks of the reduction of prover C (spec §14), on a toy field.
///
/// The reduction (§14.6, *The reduction*) sends `µ̃ = Σ_b U^ξ(b)` and, in each
/// of its `nvar` rounds, the coefficients of degrees 0, 2, 3, 4 and 5 of the
/// round polynomial; the verifier defines the one of degree 1 by the round's
/// own check, so that check refuses nothing and the transcripts the
/// verifier's checks allow are all of `EF^{1 + 5·nvar}`. The obligation that
/// covers: those messages must be uniform over that set whatever the witness,
/// which is what the outer mask `ξ` of masking degree `d_r1cs = 6` is for.
///
/// Every message of the sumcheck is the sum of a part the mask does not
/// touch and of the mask's own transcript, which is linear in `ξ`
/// (`the_mask_transcript_is_linear`). So over a uniform `ξ` the messages are
/// that linear map's image, translated by the witness's part: they are
/// uniform over the whole allowed set, whatever the witness, exactly when the
/// map is onto, and then every allowed transcript comes from the same number
/// of masks (the fibers of a linear map). `the_masks_reach_every_transcript`
/// settles that by the map's rank over the toy base field, which accounts for
/// every one of the `3^{10·(nvar + 1)}` masks without running them.
///
/// The base field here is `GF(3)` and the extension `GF(3)[t]/(t² + 1)` of
/// degree two, as in `stage_one_masks`, whose field this module reuses.
///
/// The controls: `a_mask_confined_to_the_base_field_leaks` draws each mask
/// coordinate from the base field alone, and `a_lower_masking_degree_leaks`
/// drops the term of `pow_4` (`d_r1cs = 5`). Neither map is onto, so neither
/// reaches every transcript the checks allow, and the part of the set it
/// reaches is shifted by the witness's own part.
mod reduction_masks {
    use super::stage_one_masks::{BASE, Ef, all_ef, pseudo};

    /// The terms `ŝ_e·pow_e` of the outer mask polynomial: `d_r1cs − 1` of
    /// them (spec §14.6, *The reduction*).
    const TERMS: usize = 5;

    /// `x⁻¹`, by search over the nine elements.
    fn inv(x: Ef) -> Ef {
        all_ef()
            .into_iter()
            .find(|&y| x.mul(y) == Ef::ONE)
            .expect("a nonzero element")
    }

    /// `x^e`.
    fn pow(x: Ef, e: usize) -> Ef {
        (0..e).fold(Ef::ONE, |acc, _| acc.mul(x))
    }

    /// `U^ξ(x) = Σ_{e<terms} ŝ_e(x)·pow_e(x)` by its definition, with
    /// `ŝ_e(X_1, …, X_nvar) = Σ_{u=0}^{nvar} ξ_{u,e}·X_{u+1}···X_nvar`,
    /// `pow_0 = 1` and `pow_e(X) = X_1^e + … + X_nvar^e`.
    fn mask_poly(xi: &[[Ef; TERMS]], x: &[Ef], terms: usize) -> Ef {
        let nvar = x.len();
        assert_eq!(xi.len(), nvar + 1, "one ξ_u per u = 0 … nvar");
        (0..terms)
            .map(|e| {
                let hat = xi.iter().enumerate().fold(Ef::ZERO, |acc, (u, xi)| {
                    let monomial = x[u..].iter().fold(Ef::ONE, |acc, &xu| acc.mul(xu));
                    acc.add(xi[e].mul(monomial))
                });
                let power = if e == 0 {
                    Ef::ONE
                } else {
                    x.iter().fold(Ef::ZERO, |acc, &xu| acc.add(pow(xu, e)))
                };
                hat.mul(power)
            })
            .fold(Ef::ZERO, Ef::add)
    }

    /// The hypercube point `b` of `nvar` bits, `b_1` the most significant, as
    /// a point of the extension.
    fn vertex(b: usize, nvar: usize) -> Vec<Ef> {
        (0..nvar)
            .map(|u| Ef::base(((b >> (nvar - 1 - u)) & 1) as u8))
            .collect()
    }

    /// The coefficients of the polynomial of degree below `points.len()` whose
    /// value at `points[i]` is `values[i]`: the Vandermonde system solved by
    /// elimination. The points must be distinct.
    fn interpolate(points: &[Ef], values: &[Ef]) -> Vec<Ef> {
        let n = points.len();
        assert_eq!(values.len(), n, "one value per point");
        // Row i: the powers of points[i], then values[i].
        let mut rows: Vec<Vec<Ef>> = points
            .iter()
            .zip(values)
            .map(|(&x, &y)| (0..n).map(|j| pow(x, j)).chain([y]).collect())
            .collect();
        for col in 0..n {
            let pivot = (col..n)
                .find(|&r| rows[r][col] != Ef::ZERO)
                .expect("distinct points");
            rows.swap(col, pivot);
            let factor = inv(rows[col][col]);
            for x in &mut rows[col] {
                *x = x.mul(factor);
            }
            let pivot = rows[col].clone();
            for (r, row) in rows.iter_mut().enumerate() {
                if r != col && row[col] != Ef::ZERO {
                    let factor = row[col];
                    for (x, &p) in row[col..].iter_mut().zip(&pivot[col..]) {
                        *x = x.sub(factor.mul(p));
                    }
                }
            }
        }
        rows.iter().map(|r| r[n]).collect()
    }

    /// The mask's own transcript at the challenges `alpha`: `µ̃ = Σ_b U^ξ(b)`,
    /// then, per round, the coefficients of degrees 0, 2, 3, 4 and 5 of
    /// `Σ_a U^ξ(α_{<j}, X, a)`, the five values the prover sends.
    fn transcript(xi: &[[Ef; TERMS]], alpha: &[Ef], terms: usize) -> Vec<Ef> {
        let nvar = alpha.len();
        let mask_sum = (0..1usize << nvar)
            .map(|b| mask_poly(xi, &vertex(b, nvar), terms))
            .fold(Ef::ZERO, Ef::add);
        let mut out = vec![mask_sum];
        for round in 0..nvar {
            let tail = nvar - 1 - round;
            // Six points for a polynomial of degree at most five.
            let points: Vec<Ef> = all_ef().into_iter().take(6).collect();
            let values: Vec<Ef> = points
                .iter()
                .map(|&value| {
                    (0..1usize << tail)
                        .map(|a| {
                            let mut x = alpha[..round].to_vec();
                            x.push(value);
                            x.extend(vertex(a, tail));
                            mask_poly(xi, &x, terms)
                        })
                        .fold(Ef::ZERO, Ef::add)
                })
                .collect();
            let coefficients = interpolate(&points, &values);
            out.extend([0, 2, 3, 4, 5].map(|d| coefficients[d]));
        }
        out
    }

    /// A transcript as its coordinates over the base field.
    fn coordinates(slots: &[Ef]) -> Vec<u8> {
        slots.iter().flat_map(|e| [e.a, e.b]).collect()
    }

    /// The rank over `GF(3)` of `rows`.
    fn rank(rows: &[Vec<u8>]) -> usize {
        let width = rows[0].len();
        let mut rows: Vec<Vec<u8>> = rows.to_vec();
        let mut rank = 0;
        for col in 0..width {
            let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][col] != 0) else {
                continue;
            };
            rows.swap(rank, pivot);
            // 1 and 2 are their own inverses in GF(3).
            let factor = rows[rank][col];
            for x in &mut rows[rank] {
                *x = (*x * factor) % BASE;
            }
            let pivot = rows[rank].clone();
            for (r, row) in rows.iter_mut().enumerate() {
                if r != rank && row[col] != 0 {
                    let factor = row[col];
                    for (x, &p) in row[col..].iter_mut().zip(&pivot[col..]) {
                        *x = (*x + (BASE - p * factor % BASE)) % BASE;
                    }
                }
            }
            rank += 1;
        }
        rank
    }

    /// The challenges of the instance, the same on every run.
    fn challenges(nvar: usize) -> Vec<Ef> {
        let mut seed = 7;
        (0..nvar).map(|_| pseudo(&mut seed)).collect()
    }

    /// A mask with `xi[u][e]` set and nothing else.
    fn unit(nvar: usize, u: usize, e: usize, coordinate: usize) -> Vec<[Ef; TERMS]> {
        let mut xi = vec![[Ef::ZERO; TERMS]; nvar + 1];
        xi[u][e] = if coordinate == 0 {
            Ef::ONE
        } else {
            Ef::new(0, 1)
        };
        xi
    }

    /// The transcripts of every unit mask: `width` base coordinates per mask
    /// coordinate (`2` is §14's rule, `1` the control that keeps the masks in
    /// the base field) and `terms` terms (`TERMS` is `d_r1cs − 1`).
    fn generators(nvar: usize, width: usize, terms: usize) -> Vec<Vec<u8>> {
        let alpha = challenges(nvar);
        let mut out = Vec::new();
        for u in 0..=nvar {
            for e in 0..terms {
                for coordinate in 0..width {
                    let xi = unit(nvar, u, e, coordinate);
                    out.push(coordinates(&transcript(&xi, &alpha, terms)));
                }
            }
        }
        out
    }

    /// The slots of a transcript: `µ̃` and five coefficients per round.
    fn slots(nvar: usize) -> usize {
        1 + TERMS * nvar
    }

    /// A pseudo-random mask, the same on every run.
    fn mask(seed: &mut u64, nvar: usize) -> Vec<[Ef; TERMS]> {
        (0..=nvar)
            .map(|_| [(); TERMS].map(|()| pseudo(seed)))
            .collect()
    }

    /// The mask's transcript is linear in the mask: that is what makes the
    /// rank below account for every mask.
    #[test]
    fn the_mask_transcript_is_linear() {
        let mut seed = 11;
        for nvar in 1..=3 {
            let alpha = challenges(nvar);
            let zero = vec![[Ef::ZERO; TERMS]; nvar + 1];
            assert!(
                transcript(&zero, &alpha, TERMS)
                    .iter()
                    .all(|&x| x == Ef::ZERO),
                "nvar {nvar}: a zero mask sends zeros"
            );
            for _ in 0..50 {
                let (x, y) = (mask(&mut seed, nvar), mask(&mut seed, nvar));
                let sum: Vec<[Ef; TERMS]> = x
                    .iter()
                    .zip(&y)
                    .map(|(x, y)| core::array::from_fn(|e| x[e].add(y[e])))
                    .collect();
                let (tx, ty) = (transcript(&x, &alpha, TERMS), transcript(&y, &alpha, TERMS));
                let added: Vec<Ef> = tx.iter().zip(&ty).map(|(&a, &b)| a.add(b)).collect();
                assert_eq!(transcript(&sum, &alpha, TERMS), added, "nvar {nvar}");
            }
        }
    }

    /// A round polynomial of the mask has degree at most five, so `d_r1cs =
    /// 6` leaves the coefficient of degree 1 free for the round's check: six
    /// points and seven agree.
    #[test]
    fn a_round_polynomial_has_degree_below_six() {
        let mut seed = 13;
        for nvar in 1..=3 {
            let alpha = challenges(nvar);
            let xi = mask(&mut seed, nvar);
            for round in 0..nvar {
                let tail = nvar - 1 - round;
                let at = |value: Ef| {
                    (0..1usize << tail)
                        .map(|a| {
                            let mut x = alpha[..round].to_vec();
                            x.push(value);
                            x.extend(vertex(a, tail));
                            mask_poly(&xi, &x, TERMS)
                        })
                        .fold(Ef::ZERO, Ef::add)
                };
                let points: Vec<Ef> = all_ef();
                let values: Vec<Ef> = points.iter().map(|&x| at(x)).collect();
                let six = interpolate(&points[..6], &values[..6]);
                let all = interpolate(&points[..7], &values[..7]);
                assert_eq!(all[6], Ef::ZERO, "nvar {nvar}, round {round}");
                assert_eq!(all[..6], six[..], "nvar {nvar}, round {round}");
            }
        }
    }

    /// The masks of §14 reach every transcript the verifier's checks allow,
    /// each of them equally often: the map is onto, so its fibers all hold
    /// `3^{generators − rank}` of the `3^{generators}` masks.
    #[test]
    fn the_masks_reach_every_transcript() {
        for nvar in 1..=3 {
            let rows = generators(nvar, 2, TERMS);
            let allowed = 2 * slots(nvar);
            let rank = rank(&rows);
            println!(
                "nvar {nvar}: rank {rank} of {allowed}, {} masks",
                rows.len()
            );
            assert_eq!(rank, allowed, "nvar {nvar}: transcripts out of reach");
            assert!(rows.len() >= rank, "nvar {nvar}");
        }
    }

    /// The control: a mask coordinate drawn from the base field alone cannot
    /// reach every transcript, whatever `nvar`.
    #[test]
    fn a_mask_confined_to_the_base_field_leaks() {
        for nvar in 1..=3 {
            let rank = rank(&generators(nvar, 1, TERMS));
            let allowed = 2 * slots(nvar);
            println!("nvar {nvar}: base field, rank {rank} of {allowed}");
            assert!(rank < allowed, "nvar {nvar}: the base field is enough");
        }
    }

    /// The control: one term fewer (`d_r1cs = 5`) leaves the coefficient of
    /// degree 5 unmasked, and the transcripts out of reach are exactly those
    /// whose last coefficient the witness's own part decides.
    #[test]
    fn a_lower_masking_degree_leaks() {
        for nvar in 1..=3 {
            let rows = generators(nvar, 2, TERMS - 1);
            let allowed = 2 * slots(nvar);
            let rank = rank(&rows);
            println!("nvar {nvar}: four terms, rank {rank} of {allowed}");
            assert!(rank < allowed, "nvar {nvar}: four terms are enough");
            // The coefficient of degree 5 of every round is always zero.
            for row in &rows {
                for round in 0..nvar {
                    let slot = 1 + TERMS * round + 4;
                    assert_eq!(row[2 * slot], 0, "nvar {nvar}, round {round}");
                    assert_eq!(row[2 * slot + 1], 0, "nvar {nvar}, round {round}");
                }
            }
        }
    }
}
