//! The permutation AIR: a column of independent permutations of one suite,
//! a few trace rows per permutation (a Poseidon2 round or a whole RPO round
//! per row), checked against the native permutation `S::permute`. All four suites: gl-p2, kb-p2 (Poseidon2), gl-rpo, kb-rpo
//! (RPO).
//!
//! # Degree and periodic columns
//!
//! The round kind of a row is chosen by a one-hot selector, and the round
//! constants and selectors are **periodic** columns: they repeat every
//! permutation, so the verifier evaluates them itself (Plonky3's
//! `BaseAir::periodic_columns`, one period per permutation) and nothing of
//! them is committed or opened. A periodic column counts as a trace
//! polynomial of degree at most 1 here. Poseidon2 rows have degree 3; RPO
//! rows degree 4, which costs nothing under zero knowledge:
//! Plonky3 sizes the quotient as `log2_ceil(degree + 1 − 1)` chunks there,
//! the same for degree 3 and 4, and the LogUp columns of a statement AIR are
//! packed to degree 4 already.
//!
//! ## Poseidon2 rows: unselected S-box, selected linear transitions
//!
//! - **S-box constraints, unselected:** on *every* row and *every* lane the
//!   S-box of `u = s + c` (state plus the row's periodic constants) is
//!   committed in auxiliary columns, `y = u^α`, of degree 3 (`α = 3`: `y = u³`;
//!   `α = 7`: `x3 = u³`, `y = x3²·u`). They hold on any row whose auxiliary
//!   cells are computed from its state, padding and output rows included.
//! - **Transition constraints, selected and linear:** `sel_k·(next − L_k(z)) = 0`
//!   with `z = y` for a full round and `z = (y₀, u₁, …, u_{W−1})` for a partial
//!   round: degree 2.
//!
//! A partial round uses lane 0 of the S-box columns only; the other lanes are
//! still constrained (to `u_i^α`), never free. `α = 3` needs its `y` column
//! and `α = 7` both `x3` and `y`: `2W` and `3W` main columns.
//!
//! ## RPO
//!
//! An RPO round is a forward half-round `x ↦ (M·x + c_fwd)^α` then an inverse
//! one `y ↦ (M·y + c_inv)^{1/α}` (`rpo.rs`). The AIR never computes
//! `x^{1/α}`: it checks `t^α = M·y + c_inv` for the inverse half-round's
//! output `t`, whose root is unique because `gcd(α, p − 1) = 1`.
//!
//! - **gl-rpo (`α = 7`), one round per row ([`Layout::RpoRound`]).** The
//!   state `x`, `p = u³` and `q = x³` (`3W = 36` columns), `u = M·x +
//!   c_fwd`. `p − u³` and `q − x³` hold on every row (degree 3); on a round
//!   row `sel·(q'²·x' − M·(p²·u) − c_inv) = 0` (degree 4), primes the next
//!   row's: `x'^7 = M·u^7 + c_inv`. Row `r < 7` holds round `r`'s input and
//!   checks it, row 7 the output: 8 rows.
//! - **kb-rpo (`α = 3`), one round per row, round 0 folded
//!   ([`Layout::RpoFolded`]).** The state only (`W = 24` columns). Row `r`
//!   holds the output `s_{r+1}` of round `r`; on rows `r < 7`,
//!   `sel·(s'³ − M·(M·s + c_fwd)³ − c_inv) = 0` (degree 4) checks round
//!   `r + 1`, primes the next row's. Round 0 reads the permutation input,
//!   which is not a column: the host constrains it
//!   ([`PermutationAir::eval_entry`]) from what the input is (the sponge and
//!   Jive AIR: the initial capacity and the absorbed cells, or the previous
//!   output plus the absorbed cells), the standalone AIR from an input block
//!   on row 0. The concluding step `o = M·s_8 + c_fin` is affine: the output
//!   is that expression of the last row ([`PermutationAir::output_expr`]).
//!   8 rounds in 8 rows.
//!
//! **Idle rows** (gl-p2): a periodic column's period must divide the trace
//! height, so a permutation takes a power-of-two number of rows; the rows
//! between the last round and the output row are idle, `sel_idle·(next − s)
//! = 0` (degree 2): the state is carried unchanged to the output row. Their
//! constants are zero; the Poseidon2 S-box cells hold `s^α` there.
//!
//! # Layout
//!
//! | suite  | rows | main columns                     | periodic columns |
//! |--------|-----:|----------------------------------|------------------|
//! | gl-p2  | 32   | `s`, `x3 = u³`, `y = x3²·u` (36) | `c`, full, partial, idle (15) |
//! | kb-p2  | 32   | `s`, `y = u³` (48)               | `c`, full, partial (26) |
//! | gl-rpo | 8    | `x`, `p = u³`, `q = x³` (36)     | `c_fwd`, `c_inv`, round (25) |
//! | kb-rpo | 8    | `s` (24)                         | `c_fwd`, `c_inv`, round, first (50) |
//!
//! Preprocessed columns: none. Rows: permutation `p` occupies rows
//! `p·n .. (p + 1)·n`; then padding permutations up to the next power of two:
//! permutations of the zero state (the periodic constraints hold on every
//! row; a padding permutation is tied to no input).
//!
//! | layout | row 0 state | row `r` constants | output |
//! |--------|-------------|-------------------|--------|
//! | Poseidon2 | `E(x)`, the input after the initial layer | round `r`'s | the state of row `n − 1` |
//! | gl-rpo | `x` | round `r`'s forward and inverse ones | the state of row `n − 1` |
//! | kb-rpo | `s_1`, round 0's output | round `r + 1`'s forward and inverse ones | `M·s_8 + c_fin` on row `n − 1` |
//!
//! Poseidon2's initial external layer `E` is linear, so the AIR stores its
//! image: the permutation input is `x = E⁻¹(row 0 state)`, a fixed linear map
//! ([`PermutationAir::inverse_initial_layer`]).
//!
//! # Boundaries and padding
//!
//! Every row but the output row carries a selector, so the transition out of
//! an output row (into the next, independent permutation) is not
//! constrained, and neither is the wrap-around from the last row to row 0:
//! the height is a multiple of `n`, so the last row is an output row. The
//! output of a permutation is fixed by its input, row by row; a padding
//! permutation is one more permutation, of any input (the trace generator
//! uses the zero state), and is read by nothing.
//!
//! For a hash-mode AIR (`hash.rs`): the output row of permutation `j` sits
//! right above row 0 of permutation `j + 1`, so a carry or an absorption is a
//! forward next-row constraint selected by a preprocessed selector on output
//! rows, through [`PermutationAir::eval_entry`]. That selector must be `0` on
//! the output row of the last permutation of the trace: that row may be the
//! trace's last row, whose "next" row wraps around to row 0.

use std::borrow::Cow;
use std::marker::PhantomData;
use std::ops::Range;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;

use crate::rounds::{AirSuite, RoundKind, apply_round_with, root_exponent};

/// How a suite's permutation is laid out in rows (module documentation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Layout {
    /// One Poseidon2 round per row (gl-p2, kb-p2).
    Poseidon2,
    /// One RPO round per row, the input on row 0 (gl-rpo, `α = 7`).
    RpoRound,
    /// One RPO round per row, round 0 folded into the host's entry
    /// constraint and the concluding step into the output (kb-rpo, `α = 3`).
    RpoFolded,
}

/// The AIR of `num_perms` independent permutations of suite `S`, laid out as
/// in the module documentation.
pub struct PermutationAir<S: AirSuite> {
    /// The number of permutations.
    pub num_perms: usize,
    /// [`Self::periodic_table`], computed once.
    periodic: Vec<Vec<S::F>>,
    _suite: PhantomData<fn() -> S>,
}

impl<S: AirSuite> PermutationAir<S> {
    /// The AIR of `num_perms ≥ 1` permutations. Panics for no permutation, a
    /// suite whose rounds mix the two families or whose initial or concluding
    /// layer does not match its layout, or an S-box exponent other than 3
    /// and 7.
    pub fn new(num_perms: usize) -> Self {
        assert!(num_perms > 0, "at least one permutation");
        let layout = Self::layout();
        let rpo = layout != Layout::Poseidon2;
        let (kinds, initial) = if rpo {
            ([RoundKind::RpoForward, RoundKind::RpoInverse], None)
        } else {
            ([RoundKind::Full, RoundKind::Partial], Some(RoundKind::Full))
        };
        assert!(
            S::ROUND_KINDS.iter().all(|k| kinds.contains(k)),
            "{}: rounds of both families",
            S::NAME
        );
        assert_eq!(S::INITIAL_LAYER, initial, "{}: initial layer", S::NAME);
        if rpo {
            let n = S::ROUND_KINDS.len();
            assert!(
                n.is_multiple_of(2)
                    && (0..n).all(|r| {
                        S::ROUND_KINDS[r] == [RoundKind::RpoForward, RoundKind::RpoInverse][r % 2]
                    }),
                "{}: RPO rounds are forward/inverse pairs",
                S::NAME
            );
        }
        match layout {
            Layout::RpoFolded => {
                assert!(
                    Self::rpo_rounds().is_power_of_two(),
                    "{}: the folded layout takes a power of two of rounds",
                    S::NAME
                );
                assert_eq!(
                    S::concluding_constants().is_some(),
                    S::concluding_inverse().is_some(),
                    "{}: the concluding step and its inverse",
                    S::NAME
                );
            }
            Layout::Poseidon2 | Layout::RpoRound => assert!(
                S::concluding_constants().is_none(),
                "{}: no concluding step in this layout",
                S::NAME
            ),
        }
        Self {
            num_perms,
            periodic: Self::periodic_table(),
            _suite: PhantomData,
        }
    }

    /// The suite's layout: Poseidon2, or RPO by its S-box exponent (`α = 7`
    /// one round per row, `α = 3` folded). Panics for another exponent.
    pub fn layout() -> Layout {
        match (S::ROUND_KINDS[0], S::ALPHA) {
            (RoundKind::Full | RoundKind::Partial, 3 | 7) => Layout::Poseidon2,
            (RoundKind::RpoForward | RoundKind::RpoInverse, 7) => Layout::RpoRound,
            (RoundKind::RpoForward | RoundKind::RpoInverse, 3) => Layout::RpoFolded,
            (_, alpha) => panic!("{}: no layout for x^{alpha}", S::NAME),
        }
    }

    /// Whether the permutation input is not a column (kb-rpo): round 0 is
    /// the host's entry constraint ([`Self::eval_entry`]).
    pub fn folded() -> bool {
        Self::layout() == Layout::RpoFolded
    }

    /// RPO rounds (forward and inverse half-rounds): `ROUND_KINDS.len() / 2`.
    fn rpo_rounds() -> usize {
        S::ROUND_KINDS.len() / 2
    }

    /// The rows a permutation needs: one per round and the output row;
    /// folded, one per round, the last one the output row.
    fn needed_rows() -> usize {
        match Self::layout() {
            Layout::Poseidon2 => S::ROUND_KINDS.len() + 1,
            Layout::RpoRound => Self::rpo_rounds() + 1,
            Layout::RpoFolded => Self::rpo_rounds(),
        }
    }

    /// The rows checking a round (their transition into the next row).
    pub fn round_rows() -> Range<usize> {
        match Self::layout() {
            Layout::Poseidon2 => 0..S::ROUND_KINDS.len(),
            Layout::RpoRound => 0..Self::rpo_rounds(),
            Layout::RpoFolded => 0..Self::rpo_rounds() - 1,
        }
    }

    /// Rows per permutation: the rows it needs up to a power of two with
    /// idle rows, so that a periodic column of one period per permutation
    /// divides every power-of-two height of whole permutations.
    pub fn rows_per_permutation() -> usize {
        Self::needed_rows().next_power_of_two()
    }

    /// The idle rows of a permutation: after the last round, before the
    /// output row, each with an identity transition (the idle selector).
    pub fn idle_rows() -> Range<usize> {
        Self::needed_rows() - 1..Self::rows_per_permutation() - 1
    }

    /// The trace height: the rows of every permutation, padded to a power of
    /// two with permutations of the zero state.
    pub fn height(&self) -> usize {
        (self.num_perms * Self::rows_per_permutation()).next_power_of_two()
    }

    /// Auxiliary columns per lane: Poseidon2 `y` (`α = 3`) or `x3`, `y`
    /// (`α = 7`); gl-rpo `p`, `q`; kb-rpo none.
    pub fn sbox_columns_per_lane() -> usize {
        match (Self::layout(), S::ALPHA) {
            (Layout::Poseidon2, 3) => 1,
            (Layout::Poseidon2, _) => 2,
            (Layout::RpoRound, _) => 2,
            (Layout::RpoFolded, _) => 0,
        }
    }

    /// Main columns: the state and the auxiliary columns.
    pub fn main_width() -> usize {
        S::WIDTH * (1 + Self::sbox_columns_per_lane())
    }

    /// Main columns of the standalone AIR beyond [`Self::main_width`]: the
    /// input block of the folded layout (`W`, the input on a permutation's
    /// row 0, zero on its other rows), none otherwise. A host constrains the
    /// input itself.
    pub fn standalone_input_width() -> usize {
        if Self::folded() { S::WIDTH } else { 0 }
    }

    /// The round kinds of the suite, each with a selector column, in order of
    /// first appearance in `ROUND_KINDS` (Poseidon2: full, partial; RPO:
    /// forward, inverse).
    pub fn selector_kinds() -> Vec<RoundKind> {
        let mut kinds = Vec::new();
        for &kind in S::ROUND_KINDS {
            if !kinds.contains(&kind) {
                kinds.push(kind);
            }
        }
        kinds
    }

    /// Preprocessed columns: none. The round constants and selectors are
    /// periodic ([`Self::periodic_table`]).
    pub fn prep_width() -> usize {
        0
    }

    /// The constants each row carries: Poseidon2 `W`; RPO `2W` (the
    /// forward and inverse constants of the round the row checks).
    pub fn constants_per_row() -> usize {
        match Self::layout() {
            Layout::Poseidon2 => S::WIDTH,
            Layout::RpoRound | Layout::RpoFolded => 2 * S::WIDTH,
        }
    }

    /// Periodic columns: the row constants, then the selectors — Poseidon2
    /// one per round kind and the idle selector (suites with idle rows); RPO
    /// the round selector and (folded) the first-row selector.
    pub fn periodic_width() -> usize {
        Self::constants_per_row()
            + match Self::layout() {
                Layout::Poseidon2 => Self::selector_kinds().len(),
                Layout::RpoRound => 1,
                Layout::RpoFolded => 2,
            }
            + usize::from(!Self::idle_rows().is_empty())
    }

    /// The forward and inverse constants of RPO round `round`.
    fn rpo_round_constants(round: usize) -> Vec<S::F> {
        [
            S::round_constants(2 * round),
            S::round_constants(2 * round + 1),
        ]
        .concat()
    }

    /// The constants `c` of row `row` of a permutation: round `row`'s;
    /// folded, round `row + 1`'s; zero on the rows checking no round.
    fn row_constant(row: usize) -> Vec<S::F> {
        if !Self::round_rows().contains(&row) {
            return vec![S::F::ZERO; Self::constants_per_row()];
        }
        match Self::layout() {
            Layout::Poseidon2 => S::round_constants(row).to_vec(),
            Layout::RpoRound => Self::rpo_round_constants(row),
            Layout::RpoFolded => Self::rpo_round_constants(row + 1),
        }
    }

    /// The constants `c` of every row of a permutation
    /// (`rows_per_permutation()` rows of [`Self::constants_per_row`]): the
    /// periodic constant columns, row by row.
    pub fn row_constants() -> Vec<Vec<S::F>> {
        (0..Self::rows_per_permutation())
            .map(Self::row_constant)
            .collect()
    }

    /// The constraint constants outside the periodic columns: folded
    /// (kb-rpo), the concluding constants `c_fin` (`W`) then round 0's
    /// forward and inverse constants (`2W`); nothing on the other suites.
    pub fn constraint_constants() -> Vec<S::F> {
        if !Self::folded() {
            return Vec::new();
        }
        // The folded layout ends every permutation with the concluding
        // step: a suite without its constants would drop them from the
        // circuit digest silently.
        let mut out = S::concluding_constants()
            .expect("a folded RPO has a concluding step (c_fin)")
            .to_vec();
        out.extend(Self::rpo_round_constants(0));
        out
    }

    /// The periodic columns (module documentation), each one period long:
    /// `rows_per_permutation()` values, one per row of a permutation. The
    /// verifier evaluates them itself; nothing of them is committed.
    pub fn periodic_table() -> Vec<Vec<S::F>> {
        let rpp = Self::rows_per_permutation();
        let constants = Self::row_constants();
        let mut columns: Vec<Vec<S::F>> = (0..Self::constants_per_row())
            .map(|i| constants.iter().map(|c| c[i]).collect())
            .collect();
        let selector = |set: &dyn Fn(usize) -> bool| -> Vec<S::F> {
            (0..rpp).map(|r| S::F::from_bool(set(r))).collect()
        };
        match Self::layout() {
            Layout::Poseidon2 => {
                for kind in Self::selector_kinds() {
                    columns.push(selector(&|r| S::ROUND_KINDS.get(r) == Some(&kind)));
                }
            }
            Layout::RpoRound => columns.push(selector(&|r| Self::round_rows().contains(&r))),
            Layout::RpoFolded => {
                columns.push(selector(&|r| Self::round_rows().contains(&r)));
                columns.push(selector(&|r| r == 0));
            }
        }
        let idle = Self::idle_rows();
        if !idle.is_empty() {
            columns.push(selector(&|r| idle.contains(&r)));
        }
        debug_assert_eq!(columns.len(), Self::periodic_width());
        columns
    }

    /// The trace of the permutations of `inputs`, one per permutation of the
    /// instance, then permutations of the zero state up to the height, with
    /// the standalone input block of the folded layout (the input on each
    /// permutation's row 0). Panics unless `inputs.len() == num_perms` and
    /// every input has `WIDTH` elements.
    pub fn generate_trace(&self, inputs: &[Vec<S::F>]) -> RowMajorMatrix<S::F> {
        assert_eq!(inputs.len(), self.num_perms, "one input per permutation");
        let (pw, rpp) = (Self::main_width(), Self::rows_per_permutation());
        let w = pw + Self::standalone_input_width();
        let mut values = vec![S::F::ZERO; self.height() * w];
        let zero = vec![S::F::ZERO; S::WIDTH];
        let padded = inputs.iter().chain(std::iter::repeat(&zero));
        let mut perm_rows = vec![S::F::ZERO; rpp * pw];
        for (rows, input) in values.chunks_exact_mut(rpp * w).zip(padded) {
            Self::fill_rows(&mut perm_rows, input);
            for (r, row) in rows.chunks_exact_mut(w).enumerate() {
                row[..pw].copy_from_slice(&perm_rows[r * pw..(r + 1) * pw]);
                if r == 0 && Self::folded() {
                    row[pw..].copy_from_slice(input);
                }
            }
        }
        RowMajorMatrix::new(values, w)
    }

    /// Writes the `rows_per_permutation()` rows of the permutation of `input`
    /// into `rows` (row-major, `main_width()` columns).
    pub fn fill_rows(rows: &mut [S::F], input: &[S::F]) {
        Self::fill_rows_from_states(rows, &Self::row_states(input));
    }

    /// The state of each of the `rows_per_permutation()` rows of the
    /// permutation of `input` (row 0: [`Self::entry`]). Panics unless
    /// `input.len() == WIDTH`.
    pub fn row_states(input: &[S::F]) -> Vec<Vec<S::F>> {
        Self::row_states_with(input, &Self::row_constants())
    }

    /// [`Self::row_states`] computed with the row constants `constants` (as
    /// [`Self::row_constants`]) in place of the suite's: the states of a
    /// prover holding other constants (tests: the AIR's constants are its
    /// periodic columns, not the prover's). kb-rpo's round 0 takes the
    /// suite's constants.
    pub fn row_states_with(input: &[S::F], constants: &[Vec<S::F>]) -> Vec<Vec<S::F>> {
        assert_eq!(input.len(), S::WIDTH, "input length must equal WIDTH");
        assert_eq!(
            constants.len(),
            Self::rows_per_permutation(),
            "constants of every row"
        );
        let mut state = Self::entry(input);
        let mut states = vec![state.clone()];
        for (row, c) in constants.iter().enumerate().take(constants.len() - 1) {
            Self::next_state_with(row, &mut state, c);
            states.push(state.clone());
        }
        states
    }

    /// The state of row 0 of the permutation of `input`: Poseidon2 `E(x)`,
    /// gl-rpo `x`, kb-rpo round 0 of `x`. Panics unless
    /// `input.len() == WIDTH`.
    pub fn entry(input: &[S::F]) -> Vec<S::F> {
        assert_eq!(input.len(), S::WIDTH, "input length must equal WIDTH");
        let mut state = input.to_vec();
        match Self::layout() {
            Layout::Poseidon2 => {
                if let Some(kind) = S::INITIAL_LAYER {
                    S::linear_layer(kind, &mut state);
                }
            }
            Layout::RpoRound => {}
            Layout::RpoFolded => Self::rpo_round(&mut state, &Self::rpo_round_constants(0)),
        }
        state
    }

    /// One RPO round with the forward and inverse constants `c` (`2W`).
    fn rpo_round(state: &mut [S::F], c: &[S::F]) {
        let w = S::WIDTH;
        apply_round_with::<S>(RoundKind::RpoForward, &c[..w], state);
        apply_round_with::<S>(RoundKind::RpoInverse, &c[w..], state);
    }

    /// The state of row `row + 1` of a permutation from that of row `row`:
    /// the round the row checks, or the identity of an idle row. Panics for
    /// the output row and beyond, or unless `state.len() == WIDTH`.
    pub fn next_state(row: usize, state: &mut [S::F]) {
        Self::next_state_with(row, state, &Self::row_constant(row));
    }

    /// [`Self::next_state`] with the constants `c` of row `row`.
    fn next_state_with(row: usize, state: &mut [S::F], c: &[S::F]) {
        if Self::round_rows().contains(&row) {
            match Self::layout() {
                Layout::Poseidon2 => apply_round_with::<S>(S::ROUND_KINDS[row], c, state),
                Layout::RpoRound | Layout::RpoFolded => Self::rpo_round(state, c),
            }
        } else {
            assert!(
                Self::idle_rows().contains(&row),
                "{}: no transition out of row {row}",
                S::NAME
            );
        }
    }

    /// Writes the rows of one permutation whose row states are `states`
    /// (`rows_per_permutation()` of them, `WIDTH` each) into `rows`, with
    /// every auxiliary cell computed from the states, whatever they are. With
    /// [`Self::row_states`] this is [`Self::fill_rows`]; with tampered states
    /// it builds a trace that breaks only the transitions the tampering
    /// breaks (tests).
    pub fn fill_rows_from_states(rows: &mut [S::F], states: &[Vec<S::F>]) {
        Self::fill_rows_with(rows, states, &Self::row_constants());
    }

    /// [`Self::fill_rows_from_states`] with the auxiliary cells computed from
    /// the row constants `constants` in place of the suite's (tests, with
    /// [`Self::row_states_with`]).
    pub fn fill_rows_with(rows: &mut [S::F], states: &[Vec<S::F>], constants: &[Vec<S::F>]) {
        let (w, rpp) = (S::WIDTH, Self::rows_per_permutation());
        assert_eq!(states.len(), rpp, "one state per row");
        assert_eq!(constants.len(), rpp, "constants of every row");
        assert!(states.iter().all(|s| s.len() == w), "states of WIDTH");
        assert_eq!(rows.len(), rpp * Self::main_width());
        for (r, row) in rows.chunks_exact_mut(Self::main_width()).enumerate() {
            let (state, aux) = row.split_at_mut(w);
            state.copy_from_slice(&states[r]);
            let c = &constants[r];
            match Self::layout() {
                Layout::Poseidon2 => {
                    let u: Vec<S::F> = states[r].iter().zip(c).map(|(&s, &c)| s + c).collect();
                    Self::write_lanes(aux, &u, |u| match S::ALPHA {
                        3 => vec![u.cube()],
                        _ => vec![u.cube(), u.cube().square() * u],
                    });
                }
                Layout::RpoRound => {
                    // p = (M·x + c_fwd)³, q = x³.
                    let mut u = states[r].clone();
                    S::linear_layer(RoundKind::RpoForward, &mut u);
                    u.iter_mut().zip(&c[..w]).for_each(|(u, &c)| *u += c);
                    for i in 0..w {
                        aux[i] = u[i].cube();
                        aux[w + i] = states[r][i].cube();
                    }
                }
                Layout::RpoFolded => {}
            }
        }
    }

    /// Writes `cells(v_i)` of each lane `i` into the auxiliary blocks: cell
    /// `j` of lane `i` at `aux[j·W + i]`.
    fn write_lanes(aux: &mut [S::F], v: &[S::F], cells: impl Fn(S::F) -> Vec<S::F>) {
        for (i, &v) in v.iter().enumerate() {
            for (j, cell) in cells(v).into_iter().enumerate() {
                aux[j * S::WIDTH + i] = cell;
            }
        }
    }

    /// The main columns the constraints read on the next row: the state;
    /// gl-rpo also `q` (the round check reads `q'`).
    pub fn next_row_columns() -> Vec<usize> {
        let w = S::WIDTH;
        match Self::layout() {
            Layout::RpoRound => (0..w).chain(2 * w..3 * w).collect(),
            Layout::Poseidon2 | Layout::RpoFolded => (0..w).collect(),
        }
    }

    /// The permutation output from the state of its output row: the state
    /// itself, or kb-rpo's concluding step `M·s + c_fin`.
    pub fn output(last: &[S::F]) -> Vec<S::F> {
        Self::output_expr(last)
    }

    /// The output of permutation `perm`: [`Self::output`] of its output row.
    pub fn outputs(trace: &RowMajorMatrix<S::F>, perm: usize) -> Vec<S::F> {
        let row = (perm + 1) * Self::rows_per_permutation() - 1;
        Self::output(&trace.row_slice(row).expect("output row in the trace")[..S::WIDTH])
    }

    /// The input of permutation `perm`, from its first row: Poseidon2
    /// through [`Self::inverse_initial_layer`], gl-rpo the state itself,
    /// kb-rpo round 0 inverted (`x = M⁻¹·((M⁻¹·(s³ − c_inv))^{1/3} − c_fwd)`).
    pub fn inputs(trace: &RowMajorMatrix<S::F>, perm: usize) -> Vec<S::F> {
        let row = perm * Self::rows_per_permutation();
        let state = trace.row_slice(row).expect("first row in the trace")[..S::WIDTH].to_vec();
        Self::input_of_entry(&state)
    }

    /// The input whose row-0 state ([`Self::entry`]) is `state`.
    pub fn input_of_entry(state: &[S::F]) -> Vec<S::F> {
        match Self::layout() {
            Layout::Poseidon2 => {
                let m = Self::inverse_initial_layer().expect("Poseidon2 has an initial layer");
                m.iter()
                    .map(|row| row.iter().zip(state).map(|(&a, &s)| a * s).sum())
                    .collect()
            }
            Layout::RpoRound => state.to_vec(),
            Layout::RpoFolded => {
                let w = S::WIDTH;
                let m_inv = S::concluding_inverse().expect("the folded layout has M⁻¹");
                let apply = |v: &[S::F]| -> Vec<S::F> {
                    m_inv
                        .chunks_exact(w)
                        .map(|row| row.iter().zip(v).map(|(&m, &x)| m * x).sum())
                        .collect()
                };
                let c = Self::rpo_round_constants(0);
                let root = root_exponent::<S>();
                let t: Vec<S::F> = state
                    .iter()
                    .zip(&c[w..])
                    .map(|(&s, &c)| s.exp_u64(S::ALPHA) - c)
                    .collect();
                let u: Vec<S::F> = apply(&t)
                    .iter()
                    .zip(&c[..w])
                    .map(|(&y, &c)| y.exp_u64(root) - c)
                    .collect();
                apply(&u)
            }
        }
    }

    /// The matrix (row-major, `W × W`) of the inverse of the suite's initial
    /// layer: `x = M · (row 0 state)`. `None` if the suite has none (RPO).
    /// Computed on each call; keep it.
    pub fn inverse_initial_layer() -> Option<Vec<Vec<S::F>>> {
        let kind = S::INITIAL_LAYER?;
        let w = S::WIDTH;
        // Column j of the layer's matrix is the image of the unit vector e_j.
        let mut matrix = vec![vec![S::F::ZERO; w]; w];
        for j in 0..w {
            let mut e = vec![S::F::ZERO; w];
            e[j] = S::F::ONE;
            S::linear_layer(kind, &mut e);
            for (row, v) in matrix.iter_mut().zip(e) {
                row[j] = v;
            }
        }
        Some(invert(matrix))
    }

    /// The permutation output as an expression of the output row's state
    /// (`state`, `W` values): the state itself, or kb-rpo's `M·s + c_fin`
    /// (degree 1).
    pub fn output_expr<E: PrimeCharacteristicRing + From<S::F> + Clone>(state: &[E]) -> Vec<E> {
        let mut out: Vec<E> = state.to_vec();
        if Self::folded()
            && let Some(c_fin) = S::concluding_constants()
        {
            S::linear_layer(RoundKind::RpoForward, &mut out);
            out.iter_mut()
                .zip(c_fin)
                .for_each(|(x, &c)| *x += E::from(c));
        }
        out
    }

    /// The entry constraint of a permutation, selected by `selector`: its
    /// row-0 state `state` is that of the input `input` (`W` expressions,
    /// degree 1). Poseidon2 `state = E(input)`, gl-rpo `state = input`
    /// (degree 2); kb-rpo round 0, `state³ = M·(M·input + c_fwd)³ + c_inv`
    /// (degree 4). The host's: the sponge and Jive AIR's initial and
    /// absorbing inputs, the standalone AIR's input block.
    pub fn eval_entry<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        selector: AB::Expr,
        input: Vec<AB::Expr>,
        state: &[AB::Expr],
    ) {
        assert_eq!(input.len(), S::WIDTH, "input lanes");
        assert_eq!(state.len(), S::WIDTH, "state lanes");
        let mut when = builder.when(selector);
        match Self::layout() {
            Layout::Poseidon2 => {
                let mut x = input;
                if let Some(kind) = S::INITIAL_LAYER {
                    S::linear_layer(kind, &mut x);
                }
                for (s, x) in state.iter().zip(x) {
                    when.assert_eq(s.clone(), x);
                }
            }
            Layout::RpoRound => {
                for (s, x) in state.iter().zip(input) {
                    when.assert_eq(s.clone(), x);
                }
            }
            Layout::RpoFolded => {
                let c: Vec<AB::Expr> = Self::rpo_round_constants(0)
                    .into_iter()
                    .map(AB::Expr::from)
                    .collect();
                let (c_fwd, c_inv) = c.split_at(S::WIDTH);
                let target = Self::round_image(input, c_fwd, c_inv);
                for (s, t) in state.iter().zip(target) {
                    when.assert_eq(s.cube(), t);
                }
            }
        }
    }

    /// `M·(M·x + c_fwd)³ + c_inv`, the cube of an RPO round's output
    /// (`α = 3`; degree 3 in `x`).
    fn round_image<E: PrimeCharacteristicRing + From<S::F> + Clone>(
        x: Vec<E>,
        c_fwd: &[E],
        c_inv: &[E],
    ) -> Vec<E> {
        let mut u = x;
        S::linear_layer(RoundKind::RpoForward, &mut u);
        let mut v: Vec<E> = u
            .into_iter()
            .zip(c_fwd)
            .map(|(u, c)| (u + c.clone()).cube())
            .collect();
        S::linear_layer(RoundKind::RpoForward, &mut v);
        v.into_iter()
            .zip(c_inv)
            .map(|(v, c)| v + c.clone())
            .collect()
    }

    /// The constraints of one row against the next (module documentation):
    /// `local` and `next` are the `main_width()` permutation columns of the
    /// two rows, `periodic` the `periodic_width()` periodic values of the
    /// current row ([`Self::periodic_table`] order). For reuse by AIRs that
    /// embed permutation rows; the entry constraint is the host's
    /// ([`Self::eval_entry`]).
    pub fn eval_rows<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        periodic: &[AB::PeriodicVar],
    ) {
        // A shorter slice would silently drop constraints.
        assert_eq!(local.len(), Self::main_width(), "permutation columns");
        assert_eq!(next.len(), Self::main_width(), "permutation columns");
        assert_eq!(periodic.len(), Self::periodic_width(), "periodic columns");
        let periodic: Vec<AB::Expr> = periodic.iter().map(|&p| p.into()).collect();
        let (c, selectors) = periodic.split_at(Self::constants_per_row());
        match Self::layout() {
            Layout::Poseidon2 => Self::eval_poseidon2(builder, local, next, c, selectors),
            Layout::RpoRound => Self::eval_rpo_round(builder, local, next, c, &selectors[0]),
            Layout::RpoFolded => Self::eval_rpo_folded(builder, local, next, c, &selectors[0]),
        }
        // Idle rows: the identity transition (degree 2).
        if !Self::idle_rows().is_empty() {
            let idle = selectors.last().expect("the idle selector").clone();
            let mut when = builder.when(idle);
            for (&n, &s) in next[..S::WIDTH].iter().zip(&local[..S::WIDTH]) {
                when.assert_eq(n, s);
            }
        }
    }

    /// Poseidon2 rows: unselected S-box of `u = s + c`, selected linear
    /// transitions.
    fn eval_poseidon2<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        c: &[AB::Expr],
        selectors: &[AB::Expr],
    ) {
        let w = S::WIDTH;
        let (state, sbox) = local.split_at(w);

        // S-box of u = s + c on every lane, unselected (degree 3).
        let u: Vec<AB::Expr> = state.iter().zip(c).map(|(&s, c)| c.clone() + s).collect();
        let y: Vec<AB::Expr> = match S::ALPHA {
            3 => {
                for (&y, u) in sbox[..w].iter().zip(&u) {
                    builder.assert_eq(y, u.cube());
                }
                sbox[..w].iter().map(|&y| y.into()).collect()
            }
            _ => {
                let (x3, y) = sbox.split_at(w);
                for ((&x3, &y), u) in x3.iter().zip(y).zip(&u) {
                    builder.assert_eq(x3, u.cube());
                    builder.assert_eq(y, x3.into().square() * u.clone());
                }
                y.iter().map(|&y| y.into()).collect()
            }
        };

        // Selected linear transitions (degree 2).
        for (&kind, selector) in Self::selector_kinds().iter().zip(selectors) {
            let mut image: Vec<AB::Expr> = match kind {
                RoundKind::Full => y.clone(),
                RoundKind::Partial => std::iter::once(y[0].clone())
                    .chain(u[1..].iter().cloned())
                    .collect(),
                RoundKind::RpoForward | RoundKind::RpoInverse => {
                    unreachable!("PermutationAir::new rejects mixed suites")
                }
            };
            S::linear_layer(kind, &mut image);
            let mut when = builder.when(selector.clone());
            for (&n, image) in next[..w].iter().zip(image) {
                when.assert_eq(n, image);
            }
        }
    }

    /// gl-rpo rows: `p = u³`, `q = x³` on every row (degree 3), and on a
    /// round row `q'²·x' = M·(p²·u) + c_inv` (degree 4), primes the next
    /// row's: `x'^7 = M·u^7 + c_inv`.
    fn eval_rpo_round<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        c: &[AB::Expr],
        round: &AB::Expr,
    ) {
        let w = S::WIDTH;
        let (c_fwd, c_inv) = c.split_at(w);
        let state = &local[..w];
        let (p, q) = (&local[w..2 * w], &local[2 * w..3 * w]);
        let (next_state, next_q) = (&next[..w], &next[2 * w..3 * w]);

        // u = M·x + c_fwd (degree 1).
        let mut u: Vec<AB::Expr> = state.iter().map(|&s| s.into()).collect();
        S::linear_layer(RoundKind::RpoForward, &mut u);
        for (u, c) in u.iter_mut().zip(c_fwd) {
            *u += c.clone();
        }
        for i in 0..w {
            builder.assert_eq(p[i], u[i].cube());
            builder.assert_eq(q[i], state[i].into().cube());
        }
        // u^7 = p²·u (degree 3), then M·u^7 + c_inv.
        let mut v: Vec<AB::Expr> = p
            .iter()
            .zip(&u)
            .map(|(&p, u)| p.into().square() * u.clone())
            .collect();
        S::linear_layer(RoundKind::RpoForward, &mut v);
        let mut when = builder.when(round.clone());
        for i in 0..w {
            let target = v[i].clone() + c_inv[i].clone();
            when.assert_eq(next_q[i].into().square() * next_state[i], target);
        }
    }

    /// kb-rpo rows: on a round row `s'³ = M·(M·s + c_fwd)³ + c_inv`
    /// (degree 4).
    fn eval_rpo_folded<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        c: &[AB::Expr],
        round: &AB::Expr,
    ) {
        let w = S::WIDTH;
        let (c_fwd, c_inv) = c.split_at(w);
        let x: Vec<AB::Expr> = local[..w].iter().map(|&s| s.into()).collect();
        let target = Self::round_image(x, c_fwd, c_inv);
        let mut when = builder.when(round.clone());
        for (&n, t) in next[..w].iter().zip(target) {
            when.assert_eq(n.into().cube(), t);
        }
    }
}

impl<S: AirSuite> BaseAir<S::F> for PermutationAir<S> {
    fn width(&self) -> usize {
        Self::main_width() + Self::standalone_input_width()
    }

    /// No constraint reads a preprocessed column (there is none).
    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }

    fn num_periodic_columns(&self) -> usize {
        Self::periodic_width()
    }

    fn periodic_columns(&self) -> Cow<'_, [Vec<S::F>]> {
        Cow::Borrowed(&self.periodic)
    }
}

impl<S: AirSuite, AB: AirBuilder<F = S::F>> Air<AB> for PermutationAir<S> {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let periodic = builder.periodic_values().to_vec();
        let (local, next) = (main.current_slice(), main.next_slice());
        let pw = Self::main_width();
        // A trace of another width is refused, not sliced.
        assert_eq!(
            local.len(),
            pw + Self::standalone_input_width(),
            "permutation columns"
        );
        Self::eval_rows(builder, &local[..pw], &next[..pw], &periodic);
        if Self::folded() {
            // The standalone input: round 0 of the input block on row 0
            // (the first-row selector, the folded layout's last periodic
            // column).
            let first: AB::Expr = periodic[Self::periodic_width() - 1].into();
            let input: Vec<AB::Expr> = local[pw..].iter().map(|&x| x.into()).collect();
            let state: Vec<AB::Expr> = local[..S::WIDTH].iter().map(|&x| x.into()).collect();
            // Off row 0 the input block is zero (degree 2): no free cell.
            for x in &input {
                builder
                    .when(AB::Expr::ONE - first.clone())
                    .assert_zero(x.clone());
            }
            Self::eval_entry(builder, first, input, &state);
        }
    }
}

/// The inverse of an invertible square matrix (Gauss–Jordan). Panics if the
/// matrix is singular.
pub(crate) fn invert<F: Field>(mut a: Vec<Vec<F>>) -> Vec<Vec<F>> {
    let n = a.len();
    let mut inv: Vec<Vec<F>> = (0..n)
        .map(|i| (0..n).map(|j| F::from_bool(i == j)).collect())
        .collect();
    for col in 0..n {
        let pivot = (col..n)
            .find(|&r| !a[r][col].is_zero())
            .expect("initial layer must be invertible");
        a.swap(col, pivot);
        inv.swap(col, pivot);
        let scale = a[col][col].inverse();
        a[col].iter_mut().for_each(|x| *x *= scale);
        inv[col].iter_mut().for_each(|x| *x *= scale);
        for r in 0..n {
            if r != col && !a[r][col].is_zero() {
                let factor = a[r][col];
                let (pa, pi) = (a[col].clone(), inv[col].clone());
                a[r].iter_mut()
                    .zip(&pa)
                    .for_each(|(x, &p)| *x -= factor * p);
                inv[r]
                    .iter_mut()
                    .zip(&pi)
                    .for_each(|(x, &p)| *x -= factor * p);
            }
        }
    }
    inv
}
