//! Round descriptions of the four statement permutations of the hash suites
//! (spec §1.1; a mixed suite's are its statement suite's), the unit of the
//! round-per-row permutation AIR, and a reference permutation that runs them
//! round by round.
//!
//! # The permutation, round by round
//!
//! ```text
//! s ← initial layer        Poseidon2 only: the external linear layer E
//!                          (Plonky3's `permute_state_initial` starts with it)
//! for i in 0..ROUND_KINDS.len():
//!     s ← round(ROUND_KINDS[i], c_i = round_constants(i), s)
//! s ← M·s + c_final        kb-rpo only: the concluding linear step
//! ```
//!
//! with `σ(x) = x^α` on every lane and the rounds
//!
//! | kind         | round                   | constants      |
//! |--------------|-------------------------|----------------|
//! | `Full`       | `s ← E(σ(s + c))`       | every lane     |
//! | `Partial`    | `s ← I(σ₀(s + c))`      | lane 0 only    |
//! | `RpoForward` | `s ← σ(M·s + c)`        | every lane     |
//! | `RpoInverse` | `s ← σ⁻¹(M·s + c)`      | every lane     |
//!
//! `E`, `I` are Poseidon2's external and internal linear layers (Plonky3's
//! `GenericPoseidon2LinearLayers*`, the layers its native permutations
//! apply); `σ₀` is `σ` on lane 0 and the identity elsewhere; `M` is the RPO
//! MDS matrix and `σ⁻¹(x) = x^{1/α}`, the unique `y` with `y^α = x` since
//! `gcd(α, p − 1) = 1`.
//!
//! # Granularity: one round per AIR row
//!
//! A Poseidon2 round (`R_F + R_P` of them) and an RPO half-round (`2·rounds`)
//! is each one linear map and one S-box layer, so each is one transition
//! `next = round(local)` of the AIR (`permutation.rs`: its columns, its
//! degree-3 decomposition of `σ` and where the S-box columns are needed).
//! Poseidon2 adds constants and applies the S-box before its linear layer
//! (Plonky3's order); RPO's half-round applies the MDS and the constants
//! before its S-box, as `rpo.rs` and Plonky3's `rpo` module write it
//! (`MDS, +ARK, x^α` then `MDS, +ARK, x^{1/α}`). Kept in that order, a
//! gl-rpo permutation (no concluding step) ends exactly on its last
//! half-round, and the inverse half-round's output is its own root: the AIR
//! can constrain `next^α = M·local + c` rather than compute `x^{1/α}`. The
//! two linear steps outside the rounds — Poseidon2's initial `E` and kb-rpo's
//! concluding `M·s + c` — are affine in the state, so they cost no S-box:
//! the AIR stores `E(x)` in a permutation's first row (`permutation.rs`) and
//! can constrain the concluding step as one more linear transition.

use std::sync::OnceLock;

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::poseidon1::GOLDILOCKS_S_BOX_DEGREE;
use p3_goldilocks::{
    GOLDILOCKS_POSEIDON2_HALF_FULL_ROUNDS, GOLDILOCKS_POSEIDON2_PARTIAL_ROUNDS_12,
    GOLDILOCKS_POSEIDON2_RC_12_EXTERNAL_FINAL, GOLDILOCKS_POSEIDON2_RC_12_EXTERNAL_INITIAL,
    GOLDILOCKS_POSEIDON2_RC_12_INTERNAL, GenericPoseidon2LinearLayersGoldilocks, Goldilocks,
};
use p3_koala_bear::{
    GenericPoseidon2LinearLayersKoalaBear, KOALABEAR_POSEIDON2_HALF_FULL_ROUNDS,
    KOALABEAR_POSEIDON2_PARTIAL_ROUNDS_24, KOALABEAR_POSEIDON2_RC_24_EXTERNAL_FINAL,
    KOALABEAR_POSEIDON2_RC_24_EXTERNAL_INITIAL, KOALABEAR_POSEIDON2_RC_24_INTERNAL,
    KOALABEAR_S_BOX_DEGREE, KoalaBear, MdsMatrixKoalaBear,
};
use p3_poseidon2::GenericPoseidon2LinearLayers;
// p3-rescue is deprecated upstream (planned for removal); RPO is a required
// family of the design, so the deprecation is allowed where RPO is named.
#[allow(deprecated)]
use p3_rescue::{
    MdsMatrixRpoGoldilocks, RPO_GOLDILOCKS_ALPHA, RPO_GOLDILOCKS_NUM_ROUNDS, RPO_KB_ALPHA,
};
use p3_symmetric::Permutation;
use pq_primitives::{
    GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, KbRpoPermutation, Suite, gl_rpo_round_constants,
};

/// The kind of one round: what one row of the permutation AIR computes. See
/// the module documentation for the round each kind applies.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RoundKind {
    /// Poseidon2 full round: `s ← E(σ(s + c))`.
    Full,
    /// Poseidon2 partial round: `s ← I(σ₀(s + c))`, `c` zero but on lane 0.
    Partial,
    /// RPO forward half-round: `s ← σ(M·s + c)`.
    RpoForward,
    /// RPO inverse half-round: `s ← σ⁻¹(M·s + c)`.
    RpoInverse,
}

/// A suite's permutation as a sequence of rounds (module documentation), read
/// from the same constant tables and linear layers as the native permutation
/// `S::permute`. Implemented for the six suites (a mixed suite's is its
/// statement suite's).
pub trait AirSuite: Suite {
    /// The S-box exponent `α`: 7 on Goldilocks, 3 on KoalaBear.
    const ALPHA: u64;
    /// The kind of each round, in order.
    const ROUND_KINDS: &'static [RoundKind];
    /// The linear layer applied to the input before round 0, if any:
    /// `Some(Full)` (Poseidon2's initial external layer) or `None` (RPO).
    const INITIAL_LAYER: Option<RoundKind>;

    /// The `WIDTH` constants `c` of round `round` (zero but on lane 0 for a
    /// partial round), from a table built once per suite. Panics unless
    /// `round < ROUND_KINDS.len()`.
    fn round_constants(round: usize) -> &'static [Self::F];

    /// The constants of the concluding linear step `s ← M·s + c` after the
    /// last round: `Some(c)` for kb-rpo, `None` for the other suites.
    fn concluding_constants() -> Option<&'static [Self::F]>;

    /// The inverse of the RPO linear layer `M`, row-major (`WIDTH × WIDTH`),
    /// for a suite with a concluding step: the folded layout of the
    /// permutation AIR reads a permutation's input back from its row 0,
    /// round 0's output (`PermutationAir::inputs`, tests and tooling; no
    /// constraint uses it). `None` for the suites without a concluding step.
    fn concluding_inverse() -> Option<&'static [Self::F]> {
        None
    }

    /// The linear layer of rounds of kind `kind` (`E`, `I` or `M`), on any ring
    /// with a map from the field: the field itself, the challenge extension and
    /// the AIR's symbolic expressions. Panics if `kind` is not a kind of this
    /// suite or unless `state.len() == WIDTH`.
    fn linear_layer<R: PrimeCharacteristicRing + From<Self::F>>(kind: RoundKind, state: &mut [R]);
}

/// Applies round `round` of `S` to `state`: the field-level reference of one
/// AIR row. Panics unless `round < ROUND_KINDS.len()` and
/// `state.len() == WIDTH`.
pub fn apply_round<S: AirSuite>(round: usize, state: &mut [S::F]) {
    apply_round_with::<S>(S::ROUND_KINDS[round], S::round_constants(round), state);
}

/// A round of kind `kind` with the constants `c` (`WIDTH` of them) in place
/// of the suite's: [`apply_round`], and the test hook of a prover holding
/// other constants (`PermutationAir::row_states_with`). Panics unless
/// `state.len() == WIDTH`.
pub(crate) fn apply_round_with<S: AirSuite>(kind: RoundKind, c: &[S::F], state: &mut [S::F]) {
    assert_eq!(state.len(), S::WIDTH, "state length must equal WIDTH");
    let add_constants = |s: &mut [S::F]| s.iter_mut().zip(c).for_each(|(x, c)| *x += *c);
    match kind {
        RoundKind::Full => {
            add_constants(state);
            state.iter_mut().for_each(|x| *x = x.exp_u64(S::ALPHA));
            S::linear_layer(kind, state);
        }
        RoundKind::Partial => {
            add_constants(state);
            state[0] = state[0].exp_u64(S::ALPHA);
            S::linear_layer(kind, state);
        }
        RoundKind::RpoForward => {
            S::linear_layer(kind, state);
            add_constants(state);
            state.iter_mut().for_each(|x| *x = x.exp_u64(S::ALPHA));
        }
        RoundKind::RpoInverse => {
            S::linear_layer(kind, state);
            add_constants(state);
            // Evaluated once per suite, at compile time.
            let root = const { inverse_exponent(S::ALPHA, S::F::ORDER_U64 - 1) };
            state.iter_mut().for_each(|x| *x = x.exp_u64(root));
        }
    }
}

/// The permutation of `S`, round by round: initial layer, every round, then
/// the concluding step. Equal to `S::permute` (tested for every suite).
/// Panics unless `state.len() == WIDTH`.
pub fn permute_by_rounds<S: AirSuite>(state: &mut [S::F]) {
    assert_eq!(state.len(), S::WIDTH, "state length must equal WIDTH");
    if let Some(kind) = S::INITIAL_LAYER {
        S::linear_layer(kind, state);
    }
    for round in 0..S::ROUND_KINDS.len() {
        apply_round::<S>(round, state);
    }
    if let Some(c) = S::concluding_constants() {
        S::linear_layer(RoundKind::RpoForward, state);
        state.iter_mut().zip(c).for_each(|(x, c)| *x += *c);
    }
}

/// `e` with `α·e ≡ 1 (mod n)`, so that `(x^α)^e = x` on a field of order
/// `n + 1`. Panics unless `gcd(α, n) = 1`.
///
/// `const` so that `apply_round` evaluates it once per suite, at compile time
/// (the casts are lossless: `u64` into `i128`, and back from `[0, n)`).
pub(crate) const fn inverse_exponent(alpha: u64, n: u64) -> u64 {
    // Extended Euclid on (n, alpha), tracking the coefficient of alpha.
    let (mut r0, mut r1) = (n as i128, alpha as i128);
    let (mut t0, mut t1) = (0i128, 1i128);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (t0, t1) = (t1, t0 - q * t1);
    }
    assert!(r0 == 1, "alpha must be invertible modulo p - 1");
    t0.rem_euclid(n as i128) as u64
}

/// Poseidon2 round kinds: `half_full` full, then partial, then `half_full`
/// full rounds.
const fn poseidon2_kinds<const N: usize>(half_full: usize) -> [RoundKind; N] {
    let mut kinds = [RoundKind::Partial; N];
    let mut i = 0;
    while i < half_full {
        kinds[i] = RoundKind::Full;
        kinds[N - 1 - i] = RoundKind::Full;
        i += 1;
    }
    kinds
}

/// RPO round kinds: `N / 2` rounds of a forward then an inverse half-round.
const fn rpo_kinds<const N: usize>() -> [RoundKind; N] {
    let mut kinds = [RoundKind::RpoForward; N];
    let mut i = 1;
    while i < N {
        kinds[i] = RoundKind::RpoInverse;
        i += 2;
    }
    kinds
}

/// The constants of every Poseidon2 round, `W` per round in round order,
/// from Plonky3's three tables (a partial round's are zero but on lane 0).
fn poseidon2_constants<F: Field, const W: usize>(
    initial: &[[F; W]],
    internal: &[F],
    terminal: &[[F; W]],
) -> Vec<F> {
    let partial = internal.iter().flat_map(|&c0| {
        let mut c = [F::ZERO; W];
        c[0] = c0;
        c
    });
    initial
        .iter()
        .flatten()
        .copied()
        .chain(partial)
        .chain(terminal.iter().flatten().copied())
        .collect()
}

/// Constants `[round·W, (round + 1)·W)` of a flat table of `W` per round.
fn round_slice<F>(table: &[F], width: usize, round: usize) -> &[F] {
    &table[round * width..(round + 1) * width]
}

fn as_array<R, const W: usize>(state: &mut [R]) -> &mut [R; W] {
    state
        .try_into()
        .expect("linear_layer: state length must equal WIDTH")
}

/// The matrix of a linear map of `F^W`, column `j` being the image of the
/// unit vector `e_j`: read from the native MDS, not copied.
fn matrix_of<F: Field, const W: usize>(apply: impl Fn(&mut [F; W])) -> Vec<[F; W]> {
    let mut rows = vec![[F::ZERO; W]; W];
    for j in 0..W {
        let mut e = [F::ZERO; W];
        e[j] = F::ONE;
        apply(&mut e);
        for (row, &v) in rows.iter_mut().zip(&e) {
            row[j] = v;
        }
    }
    rows
}

/// `state ← matrix · state` over any ring with a map from `F`.
fn apply_matrix<F: Field, R: PrimeCharacteristicRing + From<F>, const W: usize>(
    matrix: &[[F; W]],
    state: &mut [R],
) {
    let state = as_array::<R, W>(state);
    let out: Vec<R> = matrix
        .iter()
        .map(|row| {
            row.iter()
                .zip(state.iter())
                .map(|(&m, s)| R::from(m) * s.dup())
                .sum()
        })
        .collect();
    for (s, o) in state.iter_mut().zip(out) {
        *s = o;
    }
}

fn wrong_kind(suite: &str, kind: RoundKind) -> ! {
    panic!("{suite} has no {kind:?} rounds")
}

const GL_P2_ROUNDS: usize =
    2 * GOLDILOCKS_POSEIDON2_HALF_FULL_ROUNDS + GOLDILOCKS_POSEIDON2_PARTIAL_ROUNDS_12;
const KB_P2_ROUNDS: usize =
    2 * KOALABEAR_POSEIDON2_HALF_FULL_ROUNDS + KOALABEAR_POSEIDON2_PARTIAL_ROUNDS_24;
#[allow(deprecated)] // p3-rescue
const GL_RPO_ROUNDS: usize = 2 * RPO_GOLDILOCKS_NUM_ROUNDS;
const KB_RPO_ROUNDS: usize = 2 * KbRpoPermutation::ROUNDS;

impl AirSuite for GlP2 {
    const ALPHA: u64 = GOLDILOCKS_S_BOX_DEGREE;
    const ROUND_KINDS: &'static [RoundKind] =
        &poseidon2_kinds::<GL_P2_ROUNDS>(GOLDILOCKS_POSEIDON2_HALF_FULL_ROUNDS);
    const INITIAL_LAYER: Option<RoundKind> = Some(RoundKind::Full);

    fn round_constants(round: usize) -> &'static [Goldilocks] {
        static TABLE: OnceLock<Vec<Goldilocks>> = OnceLock::new();
        assert!(round < GL_P2_ROUNDS, "gl-p2 has {GL_P2_ROUNDS} rounds");
        let table = TABLE.get_or_init(|| {
            poseidon2_constants(
                &GOLDILOCKS_POSEIDON2_RC_12_EXTERNAL_INITIAL,
                &GOLDILOCKS_POSEIDON2_RC_12_INTERNAL,
                &GOLDILOCKS_POSEIDON2_RC_12_EXTERNAL_FINAL,
            )
        });
        round_slice(table, Self::WIDTH, round)
    }

    fn concluding_constants() -> Option<&'static [Goldilocks]> {
        None
    }

    fn linear_layer<R: PrimeCharacteristicRing + From<Goldilocks>>(
        kind: RoundKind,
        state: &mut [R],
    ) {
        type L = GenericPoseidon2LinearLayersGoldilocks;
        match kind {
            RoundKind::Full => L::external_linear_layer(as_array::<R, 12>(state)),
            RoundKind::Partial => L::internal_linear_layer(as_array::<R, 12>(state)),
            _ => wrong_kind(Self::NAME, kind),
        }
    }
}

impl AirSuite for KbP2 {
    const ALPHA: u64 = KOALABEAR_S_BOX_DEGREE;
    const ROUND_KINDS: &'static [RoundKind] =
        &poseidon2_kinds::<KB_P2_ROUNDS>(KOALABEAR_POSEIDON2_HALF_FULL_ROUNDS);
    const INITIAL_LAYER: Option<RoundKind> = Some(RoundKind::Full);

    fn round_constants(round: usize) -> &'static [KoalaBear] {
        static TABLE: OnceLock<Vec<KoalaBear>> = OnceLock::new();
        assert!(round < KB_P2_ROUNDS, "kb-p2 has {KB_P2_ROUNDS} rounds");
        let table = TABLE.get_or_init(|| {
            poseidon2_constants(
                &KOALABEAR_POSEIDON2_RC_24_EXTERNAL_INITIAL,
                &KOALABEAR_POSEIDON2_RC_24_INTERNAL,
                &KOALABEAR_POSEIDON2_RC_24_EXTERNAL_FINAL,
            )
        });
        round_slice(table, Self::WIDTH, round)
    }

    fn concluding_constants() -> Option<&'static [KoalaBear]> {
        None
    }

    fn linear_layer<R: PrimeCharacteristicRing + From<KoalaBear>>(
        kind: RoundKind,
        state: &mut [R],
    ) {
        type L = GenericPoseidon2LinearLayersKoalaBear;
        match kind {
            RoundKind::Full => {
                <L as GenericPoseidon2LinearLayers<24>>::external_linear_layer(as_array(state));
            }
            RoundKind::Partial => {
                <L as GenericPoseidon2LinearLayers<24>>::internal_linear_layer(as_array(state));
            }
            _ => wrong_kind(Self::NAME, kind),
        }
    }
}

#[allow(deprecated)] // p3-rescue
impl AirSuite for GlRpo {
    const ALPHA: u64 = RPO_GOLDILOCKS_ALPHA;
    const ROUND_KINDS: &'static [RoundKind] = &rpo_kinds::<GL_RPO_ROUNDS>();
    const INITIAL_LAYER: Option<RoundKind> = None;

    fn round_constants(round: usize) -> &'static [Goldilocks] {
        static ARK: OnceLock<Vec<Goldilocks>> = OnceLock::new();
        assert!(
            round < GL_RPO_ROUNDS,
            "gl-rpo has {GL_RPO_ROUNDS} half-rounds"
        );
        round_slice(ARK.get_or_init(gl_rpo_round_constants), Self::WIDTH, round)
    }

    fn concluding_constants() -> Option<&'static [Goldilocks]> {
        None
    }

    fn linear_layer<R: PrimeCharacteristicRing + From<Goldilocks>>(
        kind: RoundKind,
        state: &mut [R],
    ) {
        static MDS: OnceLock<Vec<[Goldilocks; 12]>> = OnceLock::new();
        match kind {
            RoundKind::RpoForward | RoundKind::RpoInverse => apply_matrix(
                MDS.get_or_init(|| matrix_of(|s| MdsMatrixRpoGoldilocks.permute_mut(s))),
                state,
            ),
            _ => wrong_kind(Self::NAME, kind),
        }
    }
}

#[allow(deprecated)] // p3-rescue
impl AirSuite for KbRpo {
    const ALPHA: u64 = RPO_KB_ALPHA;
    const ROUND_KINDS: &'static [RoundKind] = &rpo_kinds::<KB_RPO_ROUNDS>();
    const INITIAL_LAYER: Option<RoundKind> = None;

    fn round_constants(round: usize) -> &'static [KoalaBear] {
        assert!(
            round < KB_RPO_ROUNDS,
            "kb-rpo has {KB_RPO_ROUNDS} half-rounds"
        );
        round_slice(kb_rpo().round_constants(), Self::WIDTH, round)
    }

    fn concluding_inverse() -> Option<&'static [KoalaBear]> {
        static INVERSE: OnceLock<Vec<KoalaBear>> = OnceLock::new();
        Some(INVERSE.get_or_init(|| {
            let m =
                matrix_of(|s: &mut [KoalaBear; 24]| MdsMatrixKoalaBear::default().permute_mut(s));
            crate::permutation::invert(m.iter().map(|r| r.to_vec()).collect())
                .into_iter()
                .flatten()
                .collect()
        }))
    }

    fn concluding_constants() -> Option<&'static [KoalaBear]> {
        // The table's last `W` constants, after the `2·ROUNDS` half-rounds'.
        Some(round_slice(
            kb_rpo().round_constants(),
            Self::WIDTH,
            KB_RPO_ROUNDS,
        ))
    }

    fn linear_layer<R: PrimeCharacteristicRing + From<KoalaBear>>(
        kind: RoundKind,
        state: &mut [R],
    ) {
        static MDS: OnceLock<Vec<[KoalaBear; 24]>> = OnceLock::new();
        match kind {
            RoundKind::RpoForward | RoundKind::RpoInverse => apply_matrix(
                MDS.get_or_init(|| matrix_of(|s| MdsMatrixKoalaBear::default().permute_mut(s))),
                state,
            ),
            _ => wrong_kind(Self::NAME, kind),
        }
    }
}

/// The AIR of a mixed suite is its statement suite's (`Suite::STATEMENT_NAME`):
/// the same permutation, so the same rounds, constants and linear layers.
macro_rules! statement_air {
    ($mixed:ty => $parent:ty) => {
        impl AirSuite for $mixed {
            const ALPHA: u64 = <$parent as AirSuite>::ALPHA;
            const ROUND_KINDS: &'static [RoundKind] = <$parent as AirSuite>::ROUND_KINDS;
            const INITIAL_LAYER: Option<RoundKind> = <$parent as AirSuite>::INITIAL_LAYER;

            fn round_constants(round: usize) -> &'static [Self::F] {
                <$parent as AirSuite>::round_constants(round)
            }

            fn concluding_constants() -> Option<&'static [Self::F]> {
                <$parent as AirSuite>::concluding_constants()
            }

            fn concluding_inverse() -> Option<&'static [Self::F]> {
                <$parent as AirSuite>::concluding_inverse()
            }

            fn linear_layer<R: PrimeCharacteristicRing + From<Self::F>>(
                kind: RoundKind,
                state: &mut [R],
            ) {
                <$parent as AirSuite>::linear_layer(kind, state);
            }
        }
    };
}

statement_air!(GlRpoP2 => GlRpo);
statement_air!(KbRpoP2 => KbRpo);

/// The native kb-rpo permutation, for its round constants (it holds the
/// `(2·8 + 1)·24` of them, the concluding step's last).
fn kb_rpo() -> &'static KbRpoPermutation {
    static PERM: OnceLock<KbRpoPermutation> = OnceLock::new();
    PERM.get_or_init(KbRpoPermutation::new)
}

#[cfg(test)]
mod tests {
    use super::inverse_exponent;

    #[test]
    fn inverse_exponent_inverts() {
        let gl = 0xffff_ffff_0000_0000; // p - 1 = 2^64 - 2^32
        let e = inverse_exponent(7, gl);
        assert_eq!((u128::from(e) * 7) % u128::from(gl), 1);
        let kb = 0x7f00_0000; // p - 1 = 2^31 - 2^24
        let e = inverse_exponent(3, kb);
        assert_eq!((u128::from(e) * 3) % u128::from(kb), 1);
    }

    #[test]
    #[should_panic(expected = "invertible")]
    fn inverse_exponent_rejects_a_common_factor() {
        inverse_exponent(3, 0xffff_ffff_0000_0000);
    }
}
