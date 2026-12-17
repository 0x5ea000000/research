//! Tests of the round descriptions: the round-by-round reference equals the
//! native permutation of every suite, and the description has the shape the
//! global constraints fix (round counts, S-box exponent, constant lanes).

use p3_field::extension::{CubicTrinomialExtensionField, QuinticTrinomialExtensionField};
use p3_field::{ExtensionField, PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, RoundKind, permute_by_rounds};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0xa1e5)
}

fn random_state<S: AirSuite>(rng: &mut SmallRng) -> Vec<S::F> {
    (0..S::WIDTH)
        .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
        .collect()
}

fn by_rounds_equals_native<S: AirSuite>() {
    let mut rng = rng();
    for _ in 0..100 {
        let x = random_state::<S>(&mut rng);
        let mut native = x.clone();
        S::permute(&mut native);
        let mut by_rounds = x;
        permute_by_rounds::<S>(&mut by_rounds);
        assert_eq!(by_rounds, native, "{}", S::NAME);
    }
    // Also on the all-zero state, where the round constants alone drive it.
    let mut native = vec![S::F::ZERO; S::WIDTH];
    let mut by_rounds = native.clone();
    S::permute(&mut native);
    permute_by_rounds::<S>(&mut by_rounds);
    assert_eq!(by_rounds, native, "{} on zero", S::NAME);
}

#[test]
fn by_rounds_equals_native_gl_p2() {
    by_rounds_equals_native::<GlP2>();
}

#[test]
fn by_rounds_equals_native_gl_rpo() {
    by_rounds_equals_native::<GlRpo>();
}

#[test]
fn by_rounds_equals_native_kb_p2() {
    by_rounds_equals_native::<KbP2>();
}

#[test]
fn by_rounds_equals_native_kb_rpo() {
    by_rounds_equals_native::<KbRpo>();
}

/// A mixed suite's rounds are its statement permutation's (RPO).
#[test]
fn by_rounds_equals_native_mixed() {
    by_rounds_equals_native::<GlRpoP2>();
    by_rounds_equals_native::<KbRpoP2>();
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// `x ↦ x^α` is a permutation of the field iff `gcd(α, p − 1) = 1`; RPO's
/// inverse S-box `y` with `y^α = x` is then unique.
#[test]
fn alpha_is_coprime_to_p_minus_one() {
    fn check<S: AirSuite>(alpha: u64) {
        assert_eq!(S::ALPHA, alpha, "{}", S::NAME);
        assert_eq!(gcd(S::ALPHA, S::F::ORDER_U64 - 1), 1, "{}", S::NAME);
    }
    check::<GlP2>(7);
    check::<GlRpo>(7);
    check::<KbP2>(3);
    check::<KbRpo>(3);
}

fn count(kinds: &[RoundKind], kind: RoundKind) -> usize {
    kinds.iter().filter(|&&k| k == kind).count()
}

/// Poseidon2: `R_F/2` full, `R_P` partial, `R_F/2` full, in that order.
fn poseidon2_shape<S: AirSuite>(r_f: usize, r_p: usize) {
    let kinds = S::ROUND_KINDS;
    assert_eq!(kinds.len(), r_f + r_p, "{}", S::NAME);
    assert!(kinds[..r_f / 2].iter().all(|&k| k == RoundKind::Full));
    assert!(
        kinds[r_f / 2..r_f / 2 + r_p]
            .iter()
            .all(|&k| k == RoundKind::Partial)
    );
    assert!(kinds[r_f / 2 + r_p..].iter().all(|&k| k == RoundKind::Full));
    assert_eq!(S::INITIAL_LAYER, Some(RoundKind::Full), "{}", S::NAME);
    assert_eq!(S::concluding_constants(), None, "{}", S::NAME);
}

/// RPO: `rounds` times a forward then an inverse half-round.
fn rpo_shape<S: AirSuite>(rounds: usize, concluding_step: bool) {
    let kinds = S::ROUND_KINDS;
    assert_eq!(kinds.len(), 2 * rounds, "{}", S::NAME);
    for pair in kinds.chunks(2) {
        assert_eq!(pair, [RoundKind::RpoForward, RoundKind::RpoInverse]);
    }
    assert_eq!(count(kinds, RoundKind::Full), 0);
    assert_eq!(S::INITIAL_LAYER, None, "{}", S::NAME);
    let cls = S::concluding_constants();
    assert_eq!(cls.is_some(), concluding_step, "{}", S::NAME);
    if let Some(c) = cls {
        assert_eq!(c.len(), S::WIDTH);
    }
}

#[test]
fn round_shapes_match_the_suites() {
    poseidon2_shape::<GlP2>(8, 22);
    poseidon2_shape::<KbP2>(8, 23);
    // gl-rpo is Plonky3's RpoGoldilocks (eprint 2022/1577): no concluding step.
    rpo_shape::<GlRpo>(7, false);
    // kb-rpo: 8 rounds and the concluding linear step (spec §1.1).
    rpo_shape::<KbRpo>(8, true);
}

/// Every round has `W` constants; a partial round only on lane 0.
fn round_constants_have_width<S: AirSuite>() {
    for (round, &kind) in S::ROUND_KINDS.iter().enumerate() {
        let c = S::round_constants(round);
        assert_eq!(c.len(), S::WIDTH, "{} round {round}", S::NAME);
        if kind == RoundKind::Partial {
            assert!(
                c[1..].iter().all(|x| *x == S::F::ZERO),
                "{} round {round}",
                S::NAME
            );
        } else {
            // Full and RPO rounds add a constant to every lane; none of the
            // tables has a zero (a zero would hint at a mis-read table). A
            // heuristic only: a table may legitimately hold a zero, and a
            // mis-read table need not; the equality with the native
            // permutation above is the real check.
            assert!(
                c.iter().all(|x| *x != S::F::ZERO),
                "{} round {round}",
                S::NAME
            );
        }
    }
}

#[test]
fn round_constants_have_width_all_suites() {
    round_constants_have_width::<GlP2>();
    round_constants_have_width::<GlRpo>();
    round_constants_have_width::<KbP2>();
    round_constants_have_width::<KbRpo>();
}

/// The linear layers run on any ring with a map from the base field (the AIR
/// evaluates them on expressions and on the challenge extension): over the
/// challenge extension they are linear, `L(x + β·y) = L(x) + β·L(y)`, and on
/// base-field inputs they agree with the base-field layer.
fn linear_layers_are_linear_over<S, EF>()
where
    S: AirSuite,
    EF: ExtensionField<S::F>,
{
    let mut rng = rng();
    // A challenge outside the base field: every basis coefficient non-zero.
    let beta = EF::from_basis_coefficients_fn(|i| S::F::from_usize(i + 2));
    assert!(EF::DIMENSION > 1);
    let kinds = [
        RoundKind::Full,
        RoundKind::Partial,
        RoundKind::RpoForward,
        RoundKind::RpoInverse,
    ];
    for kind in kinds {
        let rounds_of_kind = count(S::ROUND_KINDS, kind);
        let initial = S::INITIAL_LAYER == Some(kind);
        if rounds_of_kind == 0 && !initial {
            continue;
        }
        let x = random_state::<S>(&mut rng);
        let y = random_state::<S>(&mut rng);

        let mut lx = x.clone();
        S::linear_layer(kind, &mut lx);
        let mut ly = y.clone();
        S::linear_layer(kind, &mut ly);

        let mut lx_ext: Vec<EF> = x.iter().map(|&v| EF::from(v)).collect();
        S::linear_layer(kind, &mut lx_ext);
        assert_eq!(lx_ext, lx.iter().map(|&v| EF::from(v)).collect::<Vec<_>>());

        let mut combo: Vec<EF> = x
            .iter()
            .zip(&y)
            .map(|(&a, &b)| EF::from(a) + beta * EF::from(b))
            .collect();
        S::linear_layer(kind, &mut combo);
        let expected: Vec<EF> = lx
            .iter()
            .zip(&ly)
            .map(|(&a, &b)| EF::from(a) + beta * EF::from(b))
            .collect();
        assert_eq!(combo, expected, "{} {kind:?}", S::NAME);
    }
}

#[test]
fn linear_layers_are_linear_over_the_challenge_extensions() {
    type Gl3 = CubicTrinomialExtensionField<p3_goldilocks::Goldilocks>;
    type Kb5 = QuinticTrinomialExtensionField<p3_koala_bear::KoalaBear>;
    linear_layers_are_linear_over::<GlP2, Gl3>();
    linear_layers_are_linear_over::<GlRpo, Gl3>();
    linear_layers_are_linear_over::<KbP2, Kb5>();
    linear_layers_are_linear_over::<KbRpo, Kb5>();
}
