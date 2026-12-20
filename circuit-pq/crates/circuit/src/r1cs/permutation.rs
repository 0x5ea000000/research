//! The permutations of the suites as rows and cells of the rank-1 constraint
//! system: a sequence of steps on a state of linear forms, of which only the
//! S-boxes have rows.
//!
//! # Steps
//!
//! From the same round descriptions and constants as the AIR
//! ([`AirSuite`]), with `E`, `I` Poseidon2's external and internal layers
//! and `M` the MDS matrix of RPO:
//!
//! - Poseidon2: `E`; then per round, add the constants, `x ↦ x^α` (every
//!   lane of a full round, lane 0 of a partial one), `E` or `I`;
//! - RPO: per half-round, `M`, add the constants, `x ↦ x^α` (forward) or
//!   `x ↦ x^{1/α}` (inverse), every lane; on kb-rpo then `M` and the
//!   concluding constants.
//!
//! # S-boxes
//!
//! An S-box of input `u` and output `v` has one cell per row, its inner
//! cells then `v`. With `(x, y) = (u, v)` for `x ↦ x^α` and `(v, u)` for
//! `x ↦ x^{1/α}`, which is checked forwards (`v^α = u` has one solution,
//! `gcd(α, p − 1) = 1`):
//!
//! | `α` | inner cells | rows `A · B = C` |
//! |---|---|---|
//! | 3 | `m = x²` | `x·x = m`, `m·x = y` |
//! | 7 | `m = x²`, `n = x³`, `o = x⁶` | `x·x = m`, `m·x = n`, `n·n = o`, `o·x = y` |
//!
//! The S-boxes come step by step, lane by lane.

use p3_field::{ExtensionField, PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, RoundKind};

/// A linear layer of width `W`, with its transpose.
#[derive(Clone, Debug)]
enum Layer<F> {
    /// Poseidon2's external layer: `circ(2·K, K, …, K)` on blocks of four
    /// lanes, `K = circ(2, 3, 1, 1)`.
    External,
    /// Poseidon2's internal layer: the all-ones matrix plus this diagonal.
    Internal(Vec<F>),
    /// Any matrix and its transpose, row by row.
    Dense(Vec<F>, Vec<F>),
}

impl<F: PrimeField64> Layer<F> {
    /// The layer of `matrix` (`width × width`, row by row): the structured
    /// form whose matrix it is, the dense one otherwise.
    fn of(matrix: Vec<F>, width: usize) -> Self {
        let diagonal = matrix.iter().step_by(width + 1).map(|&x| x - F::ONE);
        let internal = Self::Internal(diagonal.collect());
        let external = width.is_multiple_of(4).then_some(Self::External);
        external
            .into_iter()
            .chain([internal])
            .find(|layer| layer.matrix(width) == matrix)
            .unwrap_or_else(|| {
                let transpose = (0..width * width)
                    .map(|i| matrix[(i % width) * width + i / width])
                    .collect();
                Self::Dense(matrix, transpose)
            })
    }

    /// The matrix, row by row.
    fn matrix(&self, width: usize) -> Vec<F> {
        matrix_of(width, |state| {
            self.apply(state, &mut F::zero_vec(width));
        })
    }

    /// `state ← L · state`.
    fn apply<V: ExtensionField<F>>(&self, state: &mut [V], scratch: &mut [V]) {
        match self {
            Self::External => external(state, |i| (i + 1) % 4),
            Self::Internal(diagonal) => internal(diagonal, state),
            Self::Dense(matrix, _) => dense(matrix, state, scratch),
        }
    }

    /// `state ← Lᵀ · state`.
    fn apply_transposed<V: ExtensionField<F>>(&self, state: &mut [V], scratch: &mut [V]) {
        match self {
            Self::External => external(state, |i| (i + 3) % 4),
            Self::Internal(diagonal) => internal(diagonal, state),
            Self::Dense(_, transpose) => dense(transpose, state, scratch),
        }
    }
}

/// The external layer: `K` on every block (`K · x` is `Σx + x_i +
/// 2·x_{next(i)}` with `next(i) = i + 1 mod 4`, its transpose with
/// `next(i) = i − 1 mod 4`), then the sum of the blocks added to each.
fn external<F: PrimeField64, V: ExtensionField<F>>(state: &mut [V], next: impl Fn(usize) -> usize) {
    let mut sums = [V::ZERO; 4];
    for block in state.chunks_exact_mut(4) {
        let x = [block[0], block[1], block[2], block[3]];
        let sum = x[0] + x[1] + x[2] + x[3];
        for i in 0..4 {
            block[i] = sum + x[i] + x[next(i)].double();
            sums[i] += block[i];
        }
    }
    for block in state.chunks_exact_mut(4) {
        for (x, &sum) in block.iter_mut().zip(&sums) {
            *x += sum;
        }
    }
}

fn internal<F: PrimeField64, V: ExtensionField<F>>(diagonal: &[F], state: &mut [V]) {
    let sum: V = state.iter().copied().sum();
    for (x, &d) in state.iter_mut().zip(diagonal) {
        *x = sum + *x * d;
    }
}

fn dense<F: PrimeField64, V: ExtensionField<F>>(matrix: &[F], state: &mut [V], scratch: &mut [V]) {
    scratch.copy_from_slice(state);
    for (x, row) in state.iter_mut().zip(matrix.chunks_exact(scratch.len())) {
        *x = V::batched_linear_combination(scratch, row);
    }
}

/// The matrix, row by row, of a linear map of `F^width`: column `j` is the
/// image of the unit vector `e_j`.
fn matrix_of<F: PrimeField64>(width: usize, apply: impl Fn(&mut [F])) -> Vec<F> {
    let mut matrix = F::zero_vec(width * width);
    for j in 0..width {
        let mut e = F::zero_vec(width);
        e[j] = F::ONE;
        apply(&mut e);
        for (i, &x) in e.iter().enumerate() {
            matrix[i * width + j] = x;
        }
    }
    matrix
}

/// A step of a permutation.
#[derive(Clone, Debug)]
enum Step<F> {
    /// Apply this linear layer.
    Linear(usize),
    /// Add these constants to the first lanes.
    Constants(Vec<F>),
    /// `x ↦ x^α` on the first lanes.
    Power(usize),
    /// `x ↦ x^{1/α}` on the first lanes.
    Root(usize),
}

/// The exponent of the S-box: 3 or 7.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Alpha {
    Three,
    Seven,
}

impl Alpha {
    /// Rows, and cells, of an S-box.
    const fn cells(self) -> usize {
        match self {
            Self::Three => 2,
            Self::Seven => 4,
        }
    }
}

/// A suite's permutation (module documentation).
#[derive(Clone, Debug)]
pub(super) struct Permutation<F> {
    width: usize,
    alpha: Alpha,
    /// `α^{−1} mod (p − 1)`: `x^{1/α} = x^root`.
    root: u64,
    layers: Vec<Layer<F>>,
    steps: Vec<Step<F>>,
    cells: usize,
}

impl<F: PrimeField64> Permutation<F> {
    /// The permutation of suite `S`.
    pub(super) fn of<S: AirSuite<F = F>>() -> Self {
        let alpha = match S::ALPHA {
            3 => Alpha::Three,
            7 => Alpha::Seven,
            other => panic!("{}: no rows for x^{other}", S::NAME),
        };
        let mut layers = Layers::<S>(Vec::new());
        let mut steps = Vec::new();
        if let Some(kind) = S::INITIAL_LAYER {
            steps.push(layers.step(kind));
        }
        for (round, &kind) in S::ROUND_KINDS.iter().enumerate() {
            let constants = constants(S::round_constants(round));
            match kind {
                RoundKind::Full => {
                    steps.extend([constants, Step::Power(S::WIDTH), layers.step(kind)]);
                }
                RoundKind::Partial => {
                    steps.extend([constants, Step::Power(1), layers.step(kind)]);
                }
                RoundKind::RpoForward => {
                    steps.extend([layers.step(kind), constants, Step::Power(S::WIDTH)]);
                }
                RoundKind::RpoInverse => {
                    steps.extend([layers.step(kind), constants, Step::Root(S::WIDTH)]);
                }
            }
        }
        if let Some(c) = S::concluding_constants() {
            steps.extend([layers.step(RoundKind::RpoForward), constants(c)]);
        }
        let sboxes: usize = steps
            .iter()
            .map(|step| match step {
                Step::Power(lanes) | Step::Root(lanes) => *lanes,
                Step::Linear(_) | Step::Constants(_) => 0,
            })
            .sum();
        // α·root = 1 + k·(p − 1) for one k < α.
        let order = u128::from(F::ORDER_U64 - 1);
        let root = (0..S::ALPHA)
            .map(|k| 1 + u128::from(k) * order)
            .find(|x| x.is_multiple_of(S::ALPHA.into()))
            .expect("x^α is a permutation of the field")
            / u128::from(S::ALPHA);
        Self {
            width: S::WIDTH,
            alpha,
            root: u64::try_from(root).expect("below p − 1"),
            layers: layers.0.into_iter().map(|(_, layer)| layer).collect(),
            steps,
            cells: alpha.cells() * sboxes,
        }
    }

    /// The width `W`.
    pub(super) fn width(&self) -> usize {
        self.width
    }

    /// The cells, and the rows, of one permutation.
    pub(super) fn cells(&self) -> usize {
        self.cells
    }

    /// `state ← P(state)`, the S-boxes left to `cells`; `one` is the value
    /// of the constant 1, `scratch` has the state's length.
    pub(super) fn forward<V: ExtensionField<F>>(
        &self,
        state: &mut [V],
        scratch: &mut [V],
        one: V,
        cells: &mut impl Nonlinear<V>,
    ) {
        for step in &self.steps {
            match step {
                Step::Linear(layer) => self.layers[*layer].apply(state, scratch),
                Step::Constants(c) => {
                    for (x, &c) in state.iter_mut().zip(c) {
                        *x += one * c;
                    }
                }
                Step::Power(lanes) => {
                    for x in &mut state[..*lanes] {
                        *x = cells.power(*x);
                    }
                }
                Step::Root(lanes) => {
                    for x in &mut state[..*lanes] {
                        *x = cells.root(*x);
                    }
                }
            }
        }
    }

    /// The transpose of [`Self::forward`]: from the coefficients `state` of
    /// the output to those of the input; the coefficients of the cells and
    /// of the constant 1 are added to `rows` and `one`.
    pub(super) fn transposed<V: ExtensionField<F>>(
        &self,
        state: &mut [V],
        scratch: &mut [V],
        one: &mut V,
        rows: &mut Weights<'_, V>,
    ) {
        for step in self.steps.iter().rev() {
            match step {
                Step::Linear(layer) => self.layers[*layer].apply_transposed(state, scratch),
                Step::Constants(c) => {
                    for (&x, &c) in state.iter().zip(c) {
                        *one += x * c;
                    }
                }
                Step::Power(lanes) => {
                    for v in state[..*lanes].iter_mut().rev() {
                        let cell = rows.cells(self.alpha.cells());
                        let [x, y] = rows.sbox(self.alpha, cell);
                        rows.cells[cell + self.alpha.cells() - 1] += *v + y;
                        *v = x;
                    }
                }
                Step::Root(lanes) => {
                    for v in state[..*lanes].iter_mut().rev() {
                        let cell = rows.cells(self.alpha.cells());
                        let [x, y] = rows.sbox(self.alpha, cell);
                        rows.cells[cell + self.alpha.cells() - 1] += *v + x;
                        *v = y;
                    }
                }
            }
        }
    }

    /// The permutation's part of the serialization
    /// ([`super::R1cs::digest_input`]).
    pub(super) fn digest_input(&self, d: usize, out: &mut Vec<F>) {
        let alpha = match self.alpha {
            Alpha::Three => 3,
            Alpha::Seven => 7,
        };
        let header = [self.width, d, alpha, self.layers.len(), self.steps.len()];
        out.extend(header.map(F::from_usize));
        for layer in &self.layers {
            out.extend(layer.matrix(self.width));
        }
        for step in &self.steps {
            let (kind, argument) = match step {
                Step::Linear(layer) => (0, *layer),
                Step::Constants(c) => (1, c.len()),
                Step::Power(lanes) => (2, *lanes),
                Step::Root(lanes) => (3, *lanes),
            };
            out.extend([kind, argument].map(F::from_usize));
            if let Step::Constants(c) = step {
                out.extend(c);
            }
        }
    }
}

/// The distinct linear layers of a suite, in order of first use.
struct Layers<S: AirSuite>(Vec<(RoundKind, Layer<S::F>)>);

impl<S: AirSuite> Layers<S> {
    /// The step that applies the layer of rounds of kind `kind`.
    fn step(&mut self, kind: RoundKind) -> Step<S::F> {
        // Both half-rounds of RPO apply `M`.
        let kind = match kind {
            RoundKind::RpoInverse => RoundKind::RpoForward,
            other => other,
        };
        let at = self.0.iter().position(|(k, _)| *k == kind);
        Step::Linear(at.unwrap_or_else(|| {
            let matrix = matrix_of(S::WIDTH, |state| S::linear_layer(kind, state));
            self.0.push((kind, Layer::of(matrix, S::WIDTH)));
            self.0.len() - 1
        }))
    }
}

/// The step that adds `c`, without its trailing zeros (a partial round has
/// one constant).
fn constants<F: PrimeField64>(c: &[F]) -> Step<F> {
    let n = c.iter().rposition(|x| !x.is_zero()).map_or(0, |i| i + 1);
    Step::Constants(c[..n].to_vec())
}

/// The nonlinear operations of the hash calls, in the order of their rows:
/// each returns a value that a cell holds.
pub(super) trait Nonlinear<V> {
    /// The row that makes a Merkle bit boolean.
    fn boolean(&mut self, bit: V);
    /// `l`, the left input of a Merkle level: `acc` for bit 0, `sibling` for
    /// bit 1.
    fn select(&mut self, bit: V, acc: V, sibling: V) -> V;
    /// `u^α`.
    fn power(&mut self, u: V) -> V;
    /// `u^{1/α}`.
    fn root(&mut self, u: V) -> V;
}

/// Computes the cells ([`super::R1cs::assign`]).
pub(super) struct AssignCells<'a, F> {
    alpha: Alpha,
    root: u64,
    cells: std::slice::IterMut<'a, F>,
}

impl<'a, F: PrimeField64> AssignCells<'a, F> {
    pub(super) fn new(permutation: &Permutation<F>, cells: &'a mut [F]) -> Self {
        Self {
            alpha: permutation.alpha,
            root: permutation.root,
            cells: cells.iter_mut(),
        }
    }

    fn set(&mut self, x: F) -> F {
        *self.cells.next().expect("a cell per value") = x;
        x
    }

    /// Sets the inner cells of the S-box of `x`; returns `x^α`.
    fn inner(&mut self, x: F) -> F {
        let m = self.set(x * x);
        match self.alpha {
            Alpha::Three => m * x,
            Alpha::Seven => {
                let n = self.set(m * x);
                self.set(n * n) * x
            }
        }
    }
}

impl<F: PrimeField64> Nonlinear<F> for AssignCells<'_, F> {
    fn boolean(&mut self, _bit: F) {}

    fn select(&mut self, bit: F, acc: F, sibling: F) -> F {
        self.set(acc + bit * (sibling - acc))
    }

    fn power(&mut self, u: F) -> F {
        let v = self.inner(u);
        self.set(v)
    }

    fn root(&mut self, u: F) -> F {
        let v = u.exp_u64(self.root);
        self.inner(v);
        self.set(v)
    }
}

/// The rows of the three products, written in order.
pub(super) struct Rows<'a, V>([std::slice::IterMut<'a, V>; 3]);

impl<'a, V> Rows<'a, V> {
    /// The rows of `out` from row `first`.
    pub(super) fn new(out: &'a mut [Vec<V>; 3], first: usize) -> Self {
        Self(out.each_mut().map(|m| m[first..].iter_mut()))
    }

    #[inline]
    pub(super) fn push(&mut self, a: V, b: V, c: V) {
        for (column, x) in self.0.iter_mut().zip([a, b, c]) {
            *column.next().expect("a row per constraint") = x;
        }
    }
}

/// Reads the cells and writes their rows ([`super::R1cs::products`]).
pub(super) struct ReadCells<'a, V> {
    alpha: Alpha,
    cells: &'a [V],
    rows: Rows<'a, V>,
}

impl<'a, V: PrimeCharacteristicRing + Copy> ReadCells<'a, V> {
    pub(super) fn new<F>(permutation: &Permutation<F>, cells: &'a [V], rows: Rows<'a, V>) -> Self {
        Self {
            alpha: permutation.alpha,
            cells,
            rows,
        }
    }

    /// The rows of an S-box of input `u`: `u^α` if `is_power`, `u^{1/α}`
    /// otherwise. Returns its output cell.
    #[inline]
    fn sbox(&mut self, u: V, is_power: bool) -> V {
        let (cells, rest) = self.cells.split_at(self.alpha.cells());
        self.cells = rest;
        let v = cells[cells.len() - 1];
        let (x, y) = if is_power { (u, v) } else { (v, u) };
        self.rows.push(x, x, cells[0]);
        match self.alpha {
            Alpha::Three => self.rows.push(cells[0], x, y),
            Alpha::Seven => {
                self.rows.push(cells[0], x, cells[1]);
                self.rows.push(cells[1], cells[1], cells[2]);
                self.rows.push(cells[2], x, y);
            }
        }
        v
    }
}

impl<V: PrimeCharacteristicRing + Copy> Nonlinear<V> for ReadCells<'_, V> {
    fn boolean(&mut self, bit: V) {
        self.rows.push(bit, bit, bit);
    }

    fn select(&mut self, bit: V, acc: V, sibling: V) -> V {
        let (&left, rest) = self.cells.split_first().expect("a cell per value");
        self.cells = rest;
        self.rows.push(bit, sibling - acc, left - acc);
        left
    }

    fn power(&mut self, u: V) -> V {
        self.sbox(u, true)
    }

    fn root(&mut self, u: V) -> V {
        self.sbox(u, false)
    }
}

/// The weights of the rows of the hash calls and the coefficients of their
/// cells, taken from the last to the first ([`super::R1cs::transposed`]).
pub(super) struct Weights<'a, V> {
    weights: &'a [V],
    abc: [V; 3],
    cells: &'a mut [V],
    /// The cells not taken yet.
    left: usize,
}

impl<'a, V: PrimeCharacteristicRing + Copy> Weights<'a, V> {
    pub(super) fn new(weights: &'a [V], abc: [V; 3], cells: &'a mut [V]) -> Self {
        let left = cells.len();
        Self {
            weights,
            abc,
            cells,
            left,
        }
    }

    fn weight(&mut self) -> V {
        let (&w, rest) = self.weights.split_last().expect("a weight per row");
        self.weights = rest;
        w
    }

    /// `[a·w, b·w, c·w]` for the weight `w` of the last row not taken.
    pub(super) fn row(&mut self) -> [V; 3] {
        let w = self.weight();
        self.abc.map(|m| m * w)
    }

    /// The coefficient of the last cell not taken.
    pub(super) fn cell(&mut self) -> &mut V {
        let at = self.cells(1);
        &mut self.cells[at]
    }

    /// Takes the last `n` cells: the index of the first.
    fn cells(&mut self, n: usize) -> usize {
        self.left -= n;
        self.left
    }

    /// Takes the rows of an S-box whose cells start at `cell`: adds the
    /// coefficients of its inner cells, returns those of `x` and `y`.
    #[inline]
    fn sbox(&mut self, alpha: Alpha, cell: usize) -> [V; 2] {
        let [a, b, c] = self.abc;
        let last = self.weight();
        let y = c * last;
        match alpha {
            Alpha::Three => {
                let first = self.weight();
                self.cells[cell] += c * first + a * last;
                [(a + b) * first + b * last, y]
            }
            Alpha::Seven => {
                let (third, second, first) = (self.weight(), self.weight(), self.weight());
                self.cells[cell] += c * first + a * second;
                self.cells[cell + 1] += c * second + (a + b) * third;
                self.cells[cell + 2] += c * third + a * last;
                [(a + b) * first + b * (second + last), y]
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};

    use super::*;

    /// The layers of the Poseidon2 suites are recognized, so that they are
    /// not applied as dense matrices; RPO's is dense.
    #[test]
    fn layers_are_structured() {
        fn kinds<S: AirSuite>() -> Vec<&'static str> {
            let layers = Permutation::of::<S>().layers;
            let kind = |layer: &Layer<S::F>| match layer {
                Layer::External => "external",
                Layer::Internal(_) => "internal",
                Layer::Dense(..) => "dense",
            };
            layers.iter().map(kind).collect()
        }
        assert_eq!(kinds::<GlP2>(), ["external", "internal"]);
        assert_eq!(kinds::<KbP2>(), ["external", "internal"]);
        assert_eq!(kinds::<GlRpo>(), ["dense"]);
        assert_eq!(kinds::<KbRpo>(), ["dense"]);
    }
}
