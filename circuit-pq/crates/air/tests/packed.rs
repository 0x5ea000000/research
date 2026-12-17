//! The suite permutation on packed values (`SuitePermutation`, the
//! permutation of the proof hash):
//!
//! - `packed_equals_scalar`: on every packing this build has (width 1, the
//!   field's own packing, and generic arrays, which take the lane-by-lane
//!   path), every lane of the result is the native proof permutation of
//!   that lane; `Suite::permute_packed` likewise against `Suite::permute`;
//!   on the six suites;
//! - `packing_width_matches_target`: the field's packing is the SIMD one of
//!   the target features (`pq_air::costs::target_packing_widths`): AVX2 /
//!   AVX-512 with `RUSTFLAGS="-C target-cpu=native"` on x86_64, width 1
//!   there without it; NEON on aarch64, a baseline feature (2 / 4 lanes in
//!   the default build);
//! - `proof_bytes_unchanged`: a fixed proof of each suite's cost-table
//!   configuration (non-ZK, deterministic) has the bytes it had before the
//!   packed permutations, whichever packing the build uses.

use p3_field::{Field, PackedValue, PrimeCharacteristicRing, PrimeField64};
use p3_symmetric::Permutation;
use p3_uni_stark::{prove_with_preprocessed, verify_with_preprocessed};
use pq_air::PermutationAir;
use pq_air::config::{ProofHashSuite, SuitePermutation};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

type Packing<S> = <<S as Suite>::F as Field>::Packing;

fn random<S: Suite>(rng: &mut SmallRng) -> S::F {
    S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64)
}

/// `SuitePermutation<S>` on `P`: lane `k` of the output is `S::proof_permute` of
/// lane `k` of the input, on random states and on the all-zero state.
fn check_packing<S: Suite, P: PackedValue<Value = S::F>, const W: usize>(seed: u64) {
    let mut rng = SmallRng::seed_from_u64(seed);
    let perm = SuitePermutation::<S>::new();
    for run in 0..8 {
        let lanes: Vec<[S::F; W]> = (0..P::WIDTH)
            .map(|_| {
                if run == 0 {
                    [S::F::ZERO; W]
                } else {
                    core::array::from_fn(|_| random::<S>(&mut rng))
                }
            })
            .collect();
        let x: [P; W] = core::array::from_fn(|i| P::from_fn(|k| lanes[k][i]));
        let y = perm.permute(x);
        for (k, lane) in lanes.iter().enumerate() {
            let mut native = lane.to_vec();
            S::proof_permute(&mut native);
            let got: Vec<S::F> = y.iter().map(|p| p.as_slice()[k]).collect();
            assert_eq!(got, native, "{} width {} lane {k}", S::NAME, P::WIDTH);
        }
    }
}

/// `Suite::permute_packed` against `S::permute`, lane by lane.
fn check_permute_packed<S: Suite, const W: usize>() {
    let mut rng = SmallRng::seed_from_u64(9);
    let lanes: Vec<[S::F; W]> = (0..Packing::<S>::WIDTH)
        .map(|_| core::array::from_fn(|_| random::<S>(&mut rng)))
        .collect();
    let mut x: [Packing<S>; W] = core::array::from_fn(|i| Packing::<S>::from_fn(|k| lanes[k][i]));
    S::permute_packed(&mut x);
    for (k, lane) in lanes.iter().enumerate() {
        let mut native = lane.to_vec();
        S::permute(&mut native);
        let got: Vec<S::F> = x.iter().map(|p| p.as_slice()[k]).collect();
        assert_eq!(got, native, "{} lane {k}", S::NAME);
    }
}

fn check_suite<S: Suite, const W: usize>() {
    assert_eq!(W, S::WIDTH);
    eprintln!("{}: field packing width {}", S::NAME, Packing::<S>::WIDTH);
    check_packing::<S, S::F, W>(1);
    check_packing::<S, Packing<S>, W>(2);
    check_packing::<S, [S::F; 2], W>(3);
    check_packing::<S, [S::F; 3], W>(4);
    check_permute_packed::<S, W>();
}

#[test]
fn packed_equals_scalar() {
    check_suite::<GlP2, 12>();
    check_suite::<GlRpo, 12>();
    check_suite::<KbP2, 24>();
    check_suite::<KbRpo, 24>();
    check_suite::<GlRpoP2, 12>();
    check_suite::<KbRpoP2, 24>();
}

#[test]
fn packing_width_matches_target() {
    let (gl, kb) = pq_air::costs::target_packing_widths();
    for (name, width, expected) in [
        (GlP2::NAME, Packing::<GlP2>::WIDTH, gl),
        (GlRpo::NAME, Packing::<GlRpo>::WIDTH, gl),
        (KbP2::NAME, Packing::<KbP2>::WIDTH, kb),
        (KbRpo::NAME, Packing::<KbRpo>::WIDTH, kb),
    ] {
        assert_eq!(width, expected, "{name}");
    }
}

/// FNV-1a, 64 bits: a fingerprint of the proof bytes that does not depend
/// on the Rust release (unlike `DefaultHasher`).
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The proof of 8 fixed permutations under the suite's cost-table
/// configuration: its length and fingerprint. A macro: the configuration
/// types are concrete per suite.
macro_rules! fixed_proof {
    ($suite:ty) => {{
        type S = $suite;
        let n = 8;
        let air = PermutationAir::<S>::new(n);
        let config = <S as ProofHashSuite>::proof_config();
        let inputs: Vec<Vec<<S as Suite>::F>> = (0..n)
            .map(|p| {
                (0..S::WIDTH)
                    .map(|i| <S as Suite>::F::from_usize(p * S::WIDTH + i + 1))
                    .collect()
            })
            .collect();
        let trace = air.generate_trace(&inputs);
        let proof = prove_with_preprocessed(&config, &air, trace, &[], None).expect("prover");
        verify_with_preprocessed(&config, &air, &proof, &[], None).expect("verifier");
        let bytes = postcard::to_allocvec(&proof).expect("proof serialization");
        (bytes.len(), fnv1a(&bytes))
    }};
}

#[test]
fn proof_bytes_unchanged() {
    let got = [
        (GlP2::NAME, fixed_proof!(GlP2)),
        (GlRpo::NAME, fixed_proof!(GlRpo)),
        (KbP2::NAME, fixed_proof!(KbP2)),
        (KbRpo::NAME, fixed_proof!(KbRpo)),
    ];
    // Measured on the lane-by-lane permutation before the packed paths, in
    // a build without and a build with `-C target-cpu=native` (same bytes).
    let expected: [(&str, usize, u64); 4] = [
        ("gl-p2", 48607, 0x64a9_78d0_5999_8ef4),
        // gl-rpo re-pinned with one round per row (8 rows per permutation;
        // 45 021 bytes with one half-round per row).
        ("gl-rpo", 35800, 0x41b9_8f0f_2496_2d30),
        ("kb-p2", 46999, 0xf7b0_ad78_d772_54e4),
        // kb-rpo re-pinned with its folded layout (8 rows per permutation;
        // 37 301 bytes with the paired layout).
        ("kb-rpo", 31596, 0x638d_e347_0798_5518),
    ];
    // On a mismatch, the message lists every value as `expected` takes it
    // (for a deliberate re-pin); a passing run prints nothing.
    let lines: String = got
        .iter()
        .map(|(name, (len, fp))| format!("(\"{name}\", {len}, {fp:#018x}),\n"))
        .collect();
    for ((name, (len, fingerprint)), (e_name, e_len, e_fp)) in got.iter().zip(expected) {
        assert_eq!(*name, e_name);
        assert_eq!((*len, *fingerprint), (e_len, e_fp), "{name}; got:\n{lines}");
    }
}
