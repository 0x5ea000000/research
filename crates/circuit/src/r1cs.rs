//! The second compiled form of a circuit: a rank-1 constraint system
//! ([`Circuit::r1cs`]), from the same recorded gates, byte checks and hash
//! calls as the AIR.
//!
//! # The system
//!
//! Three square matrices `A`, `B`, `C` of size `2ℓ`, `ℓ = 2^log_witness`
//! ([`R1cs::log_witness`]), and the vector
//!
//! ```text
//! z = (1, publics, 0, …, 0 ; variables, 0, …, 0)
//! ```
//!
//! of two halves of `ℓ` elements; the system holds iff `Az ∘ Bz = Cz`. The
//! rows after the last constraint are zero. The public values and the
//! constants are no variables: a constant `c` is `c` times the first
//! element of `z`.
//!
//! # Linear forms
//!
//! A wire is a linear form of `z`: a public value, a constant, one variable
//! (a witness or a hint output), or a digest element. A digest element, like
//! every state of a permutation, is a sum of earlier forms: linear layers,
//! round constants, absorptions, the sponge's capacity and Jive's
//! feed-forward cost no row and no variable. Every use of a wire reads the
//! same form, so no equality between copies needs a row. A wire that no
//! gate, byte check or hash call reads is in no row and is no variable.
//!
//! # Variables
//!
//! In this order:
//!
//! 1. the witness and hint wires that are read, in declaration order;
//! 2. eight bits per byte check, least significant first, in declaration
//!    order;
//! 3. the cells of the hash calls, in schedule order: for a Merkle level its
//!    `D` left inputs `l_i`; then, permutation by permutation, the cells of
//!    each S-box (`permutation` module).
//!
//! # Rows
//!
//! In this order, written `A · B = C`:
//!
//! 1. the gates and the byte checks, in declaration order:
//!    - a gate: `q_m·w0 · w1 = −(Σ_k q_k·w_k + q_c)`, with `A = B = 0` if
//!      `q_m = 0`;
//!    - a byte check of `w`: `b_i · b_i = b_i` for its eight bits, then
//!      `0 · 0 = w − Σ_i 2^i·b_i`;
//! 2. the hash calls, in schedule order:
//!    - a Merkle level first: `bit · bit = bit`, then for `i < D`
//!      `bit · (sibling_i − acc_i) = l_i − acc_i`, with `acc` the digest of
//!      the previous call. The compression's inputs are `l` and
//!      `r_i = acc_i + sibling_i − l_i`: `(acc, sibling)` for bit 0,
//!      `(sibling, acc)` for bit 1;
//!    - each permutation, S-box by S-box.
//!
//! # Cost
//!
//! The matrices are never built. [`R1cs::products`] walks the program
//! forwards and [`R1cs::transposed`] backwards, applying each linear layer
//! (or its transpose) once per round.

mod permutation;

use std::sync::Arc;

use p3_field::{ExtensionField, PrimeField64};
use pq_air::AirSuite;
use pq_primitives::{Dst, bytes_to_elems, dst_tag};

use crate::builder::{Program, WireDef};
use crate::hash::CallKind;
use crate::{Circuit, Wire, WitnessError};
use permutation::{AssignCells, Nonlinear, Permutation, ReadCells, Rows, Weights};

/// The tag that opens [`R1cs::digest_input`].
const VERSION: &[u8] = b"R1CS_V1";
/// Bits of a byte check.
const BYTE_BITS: usize = 8;
/// Rows of a byte check: one per bit and the sum.
const BYTE_ROWS: usize = BYTE_BITS + 1;

/// The linear form a wire is (module documentation).
#[derive(Clone, Copy, Debug)]
enum Form<F> {
    /// The `i`-th public value.
    Public(usize),
    /// A constant.
    Constant(F),
    /// A variable.
    Variable(usize),
    /// Element `elem` of call `call`'s digest.
    Digest { call: usize, elem: usize },
    /// A witness or hint wire that nothing reads.
    Unread,
}

/// A circuit as a rank-1 constraint system (module documentation).
pub struct R1cs<F> {
    program: Arc<Program<F>>,
    /// The form of each wire, in declaration order.
    forms: Vec<Form<F>>,
    /// The first digest wire of each call that has digest wires.
    digest_wires: Vec<Option<usize>>,
    permutation: Permutation<F>,
    /// The digest length `D`.
    d: usize,
    /// The sponge tag of each `Dst`, in the order of `Dst::ALL`.
    tags: Vec<Vec<F>>,
    /// The first variable that is a bit of a byte check.
    first_bit: usize,
    /// The first variable that is a cell of a hash call.
    first_cell: usize,
    /// The first row of the hash calls.
    first_call_row: usize,
    num_constraints: usize,
    num_witness: usize,
    log_witness: usize,
}

impl<S: AirSuite> Circuit<S> {
    /// The circuit as a rank-1 constraint system: the same statement as the
    /// AIR, for the same public values and witness.
    pub fn r1cs(&self) -> R1cs<S::F> {
        R1cs::new::<S>(Arc::clone(&self.program))
    }
}

impl<F: PrimeField64> R1cs<F> {
    fn new<S: AirSuite<F = F>>(program: Arc<Program<F>>) -> Self {
        let permutation = Permutation::of::<S>();
        let d = S::DIGEST_LEN;

        let mut read = vec![false; program.wires.len()];
        for w in program.rows.iter().flat_map(|r| r.wires).flatten() {
            read[w.index()] = true;
        }
        for rec in &program.calls {
            call_wires(&rec.kind).for_each(|w| read[w.index()] = true);
        }
        let mut wire_variables = 0;
        let mut digest_wires = vec![None; program.calls.len()];
        let forms = program
            .wires
            .iter()
            .enumerate()
            .map(|(i, def)| match *def {
                WireDef::Public { index, .. } => Form::Public(index),
                WireDef::Constant(c) => Form::Constant(c),
                WireDef::Digest { call, elem } => {
                    if elem == 0 {
                        digest_wires[call] = Some(i);
                    }
                    Form::Digest { call, elem }
                }
                WireDef::Witness(_) | WireDef::Hint { .. } if !read[i] => Form::Unread,
                WireDef::Witness(_) | WireDef::Hint { .. } => {
                    wire_variables += 1;
                    Form::Variable(wire_variables - 1)
                }
            })
            .collect();

        let bytes = program.rows.iter().filter(|r| r.range).count();
        let first_bit = wire_variables;
        let first_cell = first_bit + BYTE_BITS * bytes;
        let first_call_row = program.rows.len() - bytes + BYTE_ROWS * bytes;
        let mut this = Self {
            forms,
            digest_wires,
            permutation,
            d,
            tags: Dst::ALL.map(dst_tag::<S>).to_vec(),
            first_bit,
            first_cell,
            first_call_row,
            num_constraints: 0,
            num_witness: 0,
            log_witness: 0,
            program,
        };
        let (cells, rows) = this
            .program
            .calls
            .iter()
            .map(|rec| this.call_size(&rec.kind))
            .fold((0, 0), |(c, r), (cells, rows)| (c + cells, r + rows));
        this.num_witness = first_cell + cells;
        this.num_constraints = first_call_row + rows;
        this.log_witness = this
            .num_witness
            .max(this.program.n_public + 1)
            .max(this.num_constraints.div_ceil(2))
            .next_power_of_two()
            .ilog2() as usize;
        this
    }

    /// The constraints: the rows before the zero ones.
    pub fn num_constraints(&self) -> usize {
        self.num_constraints
    }

    /// The variables, without the padding.
    pub fn num_witness(&self) -> usize {
        self.num_witness
    }

    /// The public values, without the leading one.
    pub fn num_public(&self) -> usize {
        self.program.n_public
    }

    /// `log2 ℓ`, for the least power of two `ℓ` that is at least the number
    /// of variables, the number of public values plus one, and half the
    /// number of constraints.
    pub fn log_witness(&self) -> usize {
        self.log_witness
    }

    /// `2ℓ`: the length of `z` and the number of rows.
    fn size(&self) -> usize {
        2 << self.log_witness
    }

    /// The permutations of a sponge of `n` elements.
    fn blocks(&self, n: usize) -> usize {
        n.div_ceil(self.permutation.width() - self.d).max(1)
    }

    /// The cells and the rows of a call.
    fn call_size(&self, kind: &CallKind) -> (usize, usize) {
        let cells = self.permutation.cells();
        match kind {
            CallKind::Sponge { input, .. } => {
                let n = self.blocks(input.len()) * cells;
                (n, n)
            }
            CallKind::Compress { .. } => (cells, cells),
            CallKind::MerkleLevel { .. } => (self.d + cells, 1 + self.d + cells),
        }
    }

    /// The variables ([`R1cs::num_witness`] of them) for `publics` and
    /// `witness`, the circuit's public values and witness values as
    /// [`Circuit::trace`] takes them. With `overrides`, the values of some
    /// wires are replaced as a cheating prover would choose them: each right
    /// after its wire is evaluated, so every later hint and cell follows it.
    /// Whether the result satisfies the system is for [`Self::check`].
    ///
    /// # Panics
    ///
    /// For an override of a wire that is not a witness or a hint output: a
    /// public value, a constant and a digest element are fixed by the rest
    /// of the system. For a wire of another builder's circuit.
    pub fn assign(
        &self,
        publics: &[F],
        witness: &[F],
        overrides: &[(Wire, F)],
    ) -> Result<Vec<F>, WitnessError> {
        for &(w, _) in overrides {
            self.program.assert_wire(w);
            assert!(
                matches!(self.forms[w.index()], Form::Variable(_) | Form::Unread),
                "{w:?} is not a witness or hint wire: no prover chooses its value"
            );
        }
        let mut variables = F::zero_vec(self.num_witness);
        let (read, cells) = variables.split_at_mut(self.first_cell);
        let mut walk = Walk::new(self);
        let mut cells = AssignCells::new(&self.permutation, cells);
        // The digests of the calls evaluated so far, in schedule order.
        let mut digests: Vec<F> = Vec::with_capacity(self.d * self.program.calls.len());
        let mut digest = |call: usize, elem: usize, values: &[F]| {
            while digests.len() <= self.d * call {
                walk.call(digests.len() / self.d, values, F::ONE, &mut cells);
                digests.extend(&walk.digest);
            }
            digests[self.d * call + elem]
        };
        let values = self
            .program
            .evaluate(publics, witness, overrides, &mut digest)?;
        if let Some(last) = self.program.calls.len().checked_sub(1) {
            digest(last, 0, &values);
        }
        for (form, &value) in self.forms.iter().zip(&values) {
            if let Form::Variable(j) = *form {
                read[j] = value;
            }
        }
        // The low byte of a value that is no byte: its sum fails.
        let bits = read[self.first_bit..].chunks_exact_mut(BYTE_BITS);
        for (bits, w) in bits.zip(self.byte_checks()) {
            let x = values[w.index()].as_canonical_u64();
            for (i, bit) in bits.iter_mut().enumerate() {
                *bit = F::from_bool((x >> i) & 1 == 1);
            }
        }
        Ok(variables)
    }

    /// The wires of the byte checks, in declaration order.
    fn byte_checks(&self) -> impl Iterator<Item = Wire> {
        let rows = self.program.rows.iter().filter(|r| r.range);
        rows.map(|r| r.wires[0].expect("a byte check reads slot 0"))
    }

    /// The wire that variable `j` is, `None` for a bit of a byte check or a
    /// cell of a hash call (negative tests).
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn variable_wire(&self, j: usize) -> Option<Wire> {
        let is_j = |form: &Form<F>| matches!(form, Form::Variable(k) if *k == j);
        let index = self.forms.iter().position(is_j)?;
        Some(self.program.wire(u32::try_from(index).expect("a wire")))
    }

    /// `z = (1, publics, 0, …; assignment, 0, …)`.
    ///
    /// # Panics
    ///
    /// Unless there are [`Self::num_public`] public values and
    /// [`Self::num_witness`] variables.
    pub fn z(&self, publics: &[F], assignment: &[F]) -> Vec<F> {
        assert_eq!(publics.len(), self.num_public(), "public values");
        assert_eq!(assignment.len(), self.num_witness(), "variables");
        let mut z = vec![F::ZERO; self.size()];
        z[0] = F::ONE;
        z[1..=publics.len()].copy_from_slice(publics);
        let half = self.size() / 2;
        z[half..half + assignment.len()].copy_from_slice(assignment);
        z
    }

    /// Whether the variables `assignment` satisfy every row under `publics`:
    /// the first violated row otherwise.
    ///
    /// # Panics
    ///
    /// As [`Self::z`].
    pub fn check(&self, publics: &[F], assignment: &[F]) -> Result<(), usize> {
        let [a, b, c] = self.products(&self.z(publics, assignment));
        let violated = a
            .iter()
            .zip(&b)
            .zip(&c)
            .position(|((&a, &b), &c)| a * b != c);
        violated.map_or(Ok(()), Err)
    }

    /// `[Az, Bz, Cz]`, `2ℓ` elements each, for any `z` of `2ℓ` elements.
    ///
    /// # Panics
    ///
    /// On another length.
    pub fn products<EF: ExtensionField<F>>(&self, z: &[EF]) -> [Vec<EF>; 3] {
        assert_eq!(z.len(), self.size(), "z has 2ℓ elements");
        let (inputs, variables) = z.split_at(self.size() / 2);
        let one = inputs[0];
        let mut out = [(); 3].map(|()| EF::zero_vec(self.size()));
        // The wires' values; the digests' follow from the calls.
        let mut values: Vec<EF> = self
            .forms
            .iter()
            .map(|form| match *form {
                Form::Public(i) => inputs[1 + i],
                Form::Constant(c) => one * c,
                Form::Variable(j) => variables[j],
                Form::Digest { .. } | Form::Unread => EF::ZERO,
            })
            .collect();

        let mut walk = Walk::new(self);
        let mut cells = ReadCells::new(
            &self.permutation,
            &variables[self.first_cell..],
            Rows::new(&mut out, self.first_call_row),
        );
        for call in 0..self.program.calls.len() {
            walk.call(call, &values, one, &mut cells);
            if let Some(first) = self.digest_wires[call] {
                values[first..first + self.d].copy_from_slice(&walk.digest);
            }
        }

        let mut rows = Rows::new(&mut out, 0);
        let mut bits = variables[self.first_bit..self.first_cell].chunks_exact(BYTE_BITS);
        for row in &self.program.rows {
            let value = |k: usize| row.wires[k].map_or(EF::ZERO, |w| values[w.index()]);
            if row.range {
                let mut rest = value(0);
                for (i, &bit) in bits.next().expect("bits of a byte").iter().enumerate() {
                    rows.push(bit, bit, bit);
                    rest -= bit * F::from_u64(1 << i);
                }
                rows.push(EF::ZERO, EF::ZERO, rest);
                continue;
            }
            let gate = &row.gate;
            let mut linear = one * gate.q_c;
            for (k, w) in row.wires.iter().enumerate() {
                if let Some(w) = w {
                    linear += values[w.index()] * gate.q[k];
                }
            }
            if gate.q_m.is_zero() {
                rows.push(EF::ZERO, EF::ZERO, -linear);
            } else {
                rows.push(value(0) * gate.q_m, value(1), -linear);
            }
        }
        out
    }

    /// `(a·A + b·B + c·C)ᵀ · w` for the weights `w` of the `2ℓ` rows and
    /// `abc = [a, b, c]`: `2ℓ` elements, in the order of `z`.
    ///
    /// # Panics
    ///
    /// On another number of weights.
    pub fn transposed<EF: ExtensionField<F>>(&self, row_weights: &[EF], abc: [EF; 3]) -> Vec<EF> {
        assert_eq!(row_weights.len(), self.size(), "2ℓ row weights");
        let [a, b, c] = abc;
        let mut out = EF::zero_vec(self.size());
        let (inputs, variables) = out.split_at_mut(self.size() / 2);
        let mut one = EF::ZERO;
        // The coefficient of each wire, accumulated from its readers.
        let mut wires = EF::zero_vec(self.forms.len());

        let mut weights = row_weights.iter().copied();
        let mut next = || weights.next().expect("a weight per row");
        let mut bits = variables[self.first_bit..self.first_cell].chunks_exact_mut(BYTE_BITS);
        for row in &self.program.rows {
            if row.range {
                let bits = bits.next().expect("bits of a byte");
                for bit in bits.iter_mut() {
                    *bit = (a + b + c) * next();
                }
                let sum = c * next();
                for (i, bit) in bits.iter_mut().enumerate() {
                    *bit -= sum * F::from_u64(1 << i);
                }
                wires[row.wires[0].expect("a byte check reads slot 0").index()] += sum;
                continue;
            }
            let (gate, weight) = (&row.gate, next());
            let linear = c * weight;
            one -= linear * gate.q_c;
            for (k, w) in row.wires.iter().enumerate() {
                if let Some(w) = w {
                    wires[w.index()] -= linear * gate.q[k];
                }
            }
            if let ([Some(left), Some(right), ..], false) = (row.wires, gate.q_m.is_zero()) {
                wires[left.index()] += a * weight * gate.q_m;
                wires[right.index()] += b * weight;
            }
        }

        self.transposed_calls(
            &mut Weights::new(
                &row_weights[self.first_call_row..self.num_constraints],
                abc,
                &mut variables[self.first_cell..self.num_witness],
            ),
            &mut wires,
            &mut one,
        );

        for (form, &x) in self.forms.iter().zip(&wires) {
            match *form {
                Form::Public(i) => inputs[1 + i] += x,
                Form::Constant(c) => one += x * c,
                Form::Variable(j) => variables[j] += x,
                // Passed on to the call's inputs; read by nothing.
                Form::Digest { .. } | Form::Unread => {}
            }
        }
        inputs[0] = one;
        out
    }

    /// The hash calls of [`Self::transposed`], last to first: the
    /// coefficients of each call's digest become those of its cells
    /// (`rows`), of its input `wires` and of the constant `one`.
    fn transposed_calls<EF: ExtensionField<F>>(
        &self,
        rows: &mut Weights<'_, EF>,
        wires: &mut [EF],
        one: &mut EF,
    ) {
        let (d, width) = (self.d, self.permutation.width());
        let rate = width - d;
        let mut state = EF::zero_vec(width);
        let mut scratch = EF::zero_vec(width);
        let mut digest = EF::zero_vec(d);
        // What the next call, if a Merkle level, reads of this digest.
        let mut acc = EF::zero_vec(d);
        for (call, rec) in self.program.calls.iter().enumerate().rev() {
            digest.copy_from_slice(&acc);
            acc.fill(EF::ZERO);
            if let Some(first) = self.digest_wires[call] {
                for (x, &w) in digest.iter_mut().zip(&wires[first..first + d]) {
                    *x += w;
                }
            }
            state.fill(EF::ZERO);
            if let CallKind::Sponge { dst, input } = &rec.kind {
                state[d..2 * d].copy_from_slice(&digest);
                for block in (0..self.blocks(input.len())).rev() {
                    self.permutation
                        .transposed(&mut state, &mut scratch, one, rows);
                    for (w, &x) in input.iter().skip(block * rate).zip(&state[d..]) {
                        wires[w.index()] += x;
                    }
                }
                *one += state[0] * F::from_usize(input.len());
                for (&x, &t) in state[1..d].iter().zip(&self.tags[*dst as usize]) {
                    *one += x * t;
                }
                continue;
            }
            // Jive: the digest reads both halves of the output and the input.
            state[..d].copy_from_slice(&digest);
            state[d..2 * d].copy_from_slice(&digest);
            self.permutation
                .transposed(&mut state, &mut scratch, one, rows);
            let (left, right) = state[..2 * d].split_at_mut(d);
            for (i, &x) in digest.iter().enumerate() {
                left[i] += x;
                right[i] += x;
            }
            match &rec.kind {
                CallKind::Sponge { .. } => unreachable!("handled above"),
                CallKind::Compress { left: l, right: r } => {
                    for (w, &x) in l.iter().zip(&*left).chain(r.iter().zip(&*right)) {
                        wires[w.index()] += x;
                    }
                }
                CallKind::MerkleLevel { sibling, bit } => {
                    // r = acc + sibling − l.
                    let mut selector = EF::ZERO;
                    for i in (0..d).rev() {
                        let [a, b, c] = rows.row();
                        selector += a;
                        wires[sibling[i].index()] += right[i] + b;
                        acc[i] = right[i] - b - c;
                        *rows.cell() += left[i] - right[i] + c;
                    }
                    let [a, b, c] = rows.row();
                    wires[bit.index()] += selector + a + b + c;
                }
            }
        }
    }

    /// The serialization of the system that a circuit digest hashes. The
    /// system is a fixed function of it:
    ///
    /// - the tag `"R1CS_V1"` (`bytes_to_elems`), then `[num_constraints,
    ///   num_witness, num_public, gates and byte checks, hash calls]`;
    /// - the permutation: `[W, D, α, linear layers, steps]`; each linear
    ///   layer's `W × W` matrix, row by row; each step, `[0, layer]` (apply
    ///   it), `[1, n, c_0, …, c_{n−1}]` (add `c` to the first `n` lanes),
    ///   `[2, n]` (`x ↦ x^α` on the first `n` lanes) or `[3, n]`
    ///   (`x ↦ x^{1/α}`);
    /// - the gates and byte checks, in declaration order: `[0, q_m, q_0, …,
    ///   q_3, q_c, w0, …, w3]` or `[1, w]`;
    /// - the hash calls, in schedule order: `[0, n, tag (D − 1), inputs
    ///   (n)]` for a sponge, `[1, left (D), right (D)]` for a compression,
    ///   `[2, sibling (D), bit]` for a Merkle level.
    ///
    /// A wire is a pair: `[0, c]` a constant, `[1, i]` a public value,
    /// `[2, j]` a variable, `[3, D·call + e]` a digest element. A slot that
    /// a gate does not read is the constant 0.
    ///
    /// # Panics
    ///
    /// If an integer of it is not below `p`.
    pub fn digest_input(&self) -> Vec<F> {
        let program = &self.program;
        let int = int::<F>;
        let mut out = bytes_to_elems::<F>(VERSION);
        out.extend([
            int(self.num_constraints),
            int(self.num_witness),
            int(self.num_public()),
            int(program.rows.len()),
            int(program.calls.len()),
        ]);
        self.permutation.digest_input(self.d, &mut out);

        let wire = |w: Wire| match self.forms[w.index()] {
            Form::Constant(c) => [F::ZERO, c],
            Form::Public(i) => [F::ONE, int(i)],
            Form::Variable(j) => [F::TWO, int(j)],
            Form::Digest { call, elem } => [int(3), int(self.d * call + elem)],
            Form::Unread => unreachable!("a wire that is read"),
        };
        for row in &program.rows {
            if row.range {
                out.push(F::ONE);
                out.extend(wire(row.wires[0].expect("a byte check reads slot 0")));
                continue;
            }
            out.extend([F::ZERO, row.gate.q_m]);
            out.extend(row.gate.q);
            out.push(row.gate.q_c);
            out.extend(row.wires.iter().flat_map(|w| w.map_or([F::ZERO; 2], wire)));
        }
        for rec in &program.calls {
            match &rec.kind {
                CallKind::Sponge { dst, input } => {
                    out.extend([F::ZERO, int(input.len())]);
                    out.extend(&self.tags[*dst as usize]);
                }
                CallKind::Compress { .. } => out.push(F::ONE),
                CallKind::MerkleLevel { .. } => out.push(F::TWO),
            }
            out.extend(call_wires(&rec.kind).flat_map(wire));
        }
        out
    }
}

/// An integer of [`R1cs::digest_input`]. Panics unless `x < p`: two integers
/// equal mod `p` would serialize alike.
fn int<F: PrimeField64>(x: usize) -> F {
    assert!((x as u64) < F::ORDER_U64, "circuit digest: {x} ≥ p");
    F::from_usize(x)
}

/// The wires a call reads, in the order of [`R1cs::digest_input`].
fn call_wires(kind: &CallKind) -> impl Iterator<Item = Wire> {
    let (first, second, bit): (&[Wire], &[Wire], _) = match kind {
        CallKind::Sponge { input, .. } => (input, &[], None),
        CallKind::Compress { left, right } => (left, right, None),
        CallKind::MerkleLevel { sibling, bit } => (sibling, &[], Some(*bit)),
    };
    first.iter().chain(second).copied().chain(bit)
}

/// A walk of the hash calls in schedule order, on values: the linear part of
/// each call, its rows and cells left to a [`Nonlinear`].
struct Walk<'a, F, V> {
    r1cs: &'a R1cs<F>,
    state: Vec<V>,
    scratch: Vec<V>,
    /// The inputs `l ‖ r` of a compression.
    jive: Vec<V>,
    /// The last call's digest.
    digest: Vec<V>,
}

impl<'a, F: PrimeField64, V: ExtensionField<F>> Walk<'a, F, V> {
    fn new(r1cs: &'a R1cs<F>) -> Self {
        let width = r1cs.permutation.width();
        Self {
            r1cs,
            state: V::zero_vec(width),
            scratch: V::zero_vec(width),
            jive: V::zero_vec(2 * r1cs.d),
            digest: V::zero_vec(r1cs.d),
        }
    }

    /// Evaluates call `call` (the one after the last evaluated) into
    /// [`Self::digest`], from the wires' `values`; `one` is the value of the
    /// constant 1.
    fn call(&mut self, call: usize, values: &[V], one: V, cells: &mut impl Nonlinear<V>) {
        let d = self.r1cs.d;
        let permutation = &self.r1cs.permutation;
        let value = |w: &Wire| values[w.index()];
        match &self.r1cs.program.calls[call].kind {
            CallKind::Sponge { dst, input } => {
                self.state.fill(V::ZERO);
                self.state[0] = one * F::from_usize(input.len());
                for (s, &t) in self.state[1..d]
                    .iter_mut()
                    .zip(&self.r1cs.tags[*dst as usize])
                {
                    *s = one * t;
                }
                let rate = permutation.width() - d;
                for block in 0..self.r1cs.blocks(input.len()) {
                    let input = input.iter().skip(block * rate);
                    for (s, w) in self.state[d..].iter_mut().zip(input) {
                        *s += value(w);
                    }
                    permutation.forward(&mut self.state, &mut self.scratch, one, cells);
                }
                self.digest.copy_from_slice(&self.state[d..2 * d]);
                return;
            }
            CallKind::Compress { left, right } => {
                for (x, w) in self.jive.iter_mut().zip(left.iter().chain(right)) {
                    *x = value(w);
                }
            }
            CallKind::MerkleLevel { sibling, bit } => {
                let bit = value(bit);
                cells.boolean(bit);
                for (i, w) in sibling.iter().enumerate() {
                    let (acc, sibling) = (self.digest[i], value(w));
                    let left = cells.select(bit, acc, sibling);
                    self.jive[i] = left;
                    self.jive[d + i] = acc + sibling - left;
                }
            }
        }
        self.state[..2 * d].copy_from_slice(&self.jive);
        self.state[2 * d..].fill(V::ZERO);
        permutation.forward(&mut self.state, &mut self.scratch, one, cells);
        for i in 0..d {
            self.digest[i] = self.jive[i] + self.jive[d + i] + self.state[i] + self.state[d + i];
        }
    }
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeField64;
    use p3_koala_bear::KoalaBear;

    use super::int;

    const P: usize = 0x7f00_0001;

    #[test]
    fn an_integer_below_the_order_is_serialized() {
        assert_eq!(int::<KoalaBear>(P - 1).as_canonical_u64(), P as u64 - 1);
    }

    #[test]
    #[should_panic(expected = "circuit digest: 2130706433 ≥ p")]
    fn an_integer_is_not_reduced() {
        let _ = int::<KoalaBear>(P);
    }
}
