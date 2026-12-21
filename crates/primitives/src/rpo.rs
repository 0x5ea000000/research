//! The `kb-rpo` permutation (spec §1.1): Rescue-Prime Optimized over KoalaBear,
//! width 24, with 8 rounds.
//!
//! Same structure, MDS matrix and S-box as Plonky3's `RpoKoalaBear` (the RPO-M31
//! layout of eprint 2024/1635 with the concluding linear step and `α = 3`), but
//! with 8 rounds, the Rescue-Prime formula's count (Plonky3 uses 7), and round
//! constants derived from the RPO seed of this instance.
//!
//! Also the round constants of `gl-rpo` ([`gl_rpo_round_constants`]), which
//! Plonky3's `RpoGoldilocks` keeps private, derived the same way, and
//! [`CirculantRpo`]: both RPO permutations over any algebra of their field
//! (packed fields included), which Plonky3's scalar-only RPO lacks.

use p3_field::{Algebra, InjectiveMonomial, PermutationMonomial, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::{KoalaBear, MdsMatrixKoalaBear};
// p3-rescue is deprecated upstream, see `suite.rs`.
#[allow(deprecated)]
use p3_rescue::{
    RPO_GOLDILOCKS_ALPHA, RPO_GOLDILOCKS_CAPACITY, RPO_GOLDILOCKS_NUM_ROUNDS,
    RPO_GOLDILOCKS_SECURITY_LEVEL, RPO_GOLDILOCKS_WIDTH,
};
use p3_symmetric::{CryptographicPermutation, Permutation};
use shake::Shake256;
use shake::digest::{ExtendableOutput, Update, XofReader};

/// RPO round constants: the SHAKE-256 output of `seed` read in chunks of
/// `⌈log2 p / 8⌉ + 1` bytes, each a little-endian integer reduced mod `p`
/// (eprint 2022/1577 §2.2); `count` of them.
fn shake_constants<F: PrimeField64>(seed: &str, count: usize) -> Vec<F> {
    let p = F::ORDER_U64;
    let bytes_per_constant = (64 - p.leading_zeros() as usize).div_ceil(8) + 1;
    // A chunk is read into a u128: at most 16 bytes. `p < 2^64` gives at most
    // 8 + 1 = 9.
    debug_assert!(bytes_per_constant <= 16, "a constant must fit in a u128");
    let mut xof = Shake256::default();
    xof.update(seed.as_bytes());
    let mut bytes = vec![0u8; count * bytes_per_constant];
    xof.finalize_xof().read(&mut bytes);
    bytes
        .chunks(bytes_per_constant)
        .map(|c| {
            let v = c
                .iter()
                .rev()
                .fold(0u128, |acc, &b| (acc << 8) | u128::from(b));
            let reduced = u64::try_from(v % u128::from(p)).expect("reduced below p < 2^64");
            F::from_u64(reduced)
        })
        .collect()
}

/// The round constants of `gl-rpo`: those of Plonky3's
/// `RpoGoldilocks::from_standard_constants` (private there), derived the same
/// way: seed `"RPO(p,12,4,128)"`, 9 bytes per constant, `2·7·12` constants
/// (7 rounds, no concluding step). Round `r` adds `[2r·12, (2r+1)·12)` after its
/// first MDS and `[(2r+1)·12, (2r+2)·12)` after its second.
#[allow(deprecated)] // p3-rescue
pub fn gl_rpo_round_constants() -> Vec<Goldilocks> {
    let seed = format!(
        "RPO({},{},{},{})",
        Goldilocks::ORDER_U64,
        RPO_GOLDILOCKS_WIDTH,
        RPO_GOLDILOCKS_CAPACITY,
        RPO_GOLDILOCKS_SECURITY_LEVEL,
    );
    shake_constants(&seed, 2 * RPO_GOLDILOCKS_NUM_ROUNDS * RPO_GOLDILOCKS_WIDTH)
}

const WIDTH: usize = 24;

/// RPO over KoalaBear, width 24, 8 rounds, concluding linear step.
///
/// Round `r < ROUNDS`: `MDS, + ARK[2r], x^3, MDS, + ARK[2r+1], x^{1/3}`; then
/// `MDS, + ARK[2·ROUNDS]`. `ARK` is the SHAKE-256 output of [`Self::SEED`] read
/// in chunks of 5 bytes (`⌈log2 p / 8⌉ + 1`), each a little-endian integer
/// reduced mod `p`: `(2·ROUNDS + 1)·24` constants.
#[derive(Clone, Debug)]
pub struct KbRpoPermutation {
    mds: MdsMatrixKoalaBear,
    round_constants: Vec<KoalaBear>,
}

impl KbRpoPermutation {
    /// Number of rounds.
    pub const ROUNDS: usize = 8;
    /// Seed of the round constants: the `"RPO(p,m,c,λ)"` form of eprint
    /// 2022/1577 with `p` the KoalaBear prime, `m = 24`, `c = 9`, `λ = 128`.
    pub const SEED: &'static str = "RPO(2130706433,24,9,128)";

    /// Derives the round constants.
    pub fn new() -> Self {
        Self::with_params(Self::SEED, Self::ROUNDS)
    }

    /// The same construction with another seed and round count (tests).
    fn with_params(seed: &str, rounds: usize) -> Self {
        Self {
            mds: MdsMatrixKoalaBear::default(),
            round_constants: shake_constants(seed, (2 * rounds + 1) * WIDTH),
        }
    }

    /// The round constants `ARK`, `(2·ROUNDS + 1)·24` of them, in the order the
    /// permutation adds them (read-only; the AIR reads them from here).
    pub fn round_constants(&self) -> &[KoalaBear] {
        &self.round_constants
    }

    /// The number of rounds the held constants define.
    pub fn rounds(&self) -> usize {
        (self.round_constants.len() - WIDTH) / (2 * WIDTH)
    }

    fn linear(&self, state: &mut [KoalaBear; WIDTH], step: usize) {
        self.mds.permute_mut(state);
        let rc = &self.round_constants[step * WIDTH..(step + 1) * WIDTH];
        for (s, c) in state.iter_mut().zip(rc) {
            *s += *c;
        }
    }
}

impl Default for KbRpoPermutation {
    fn default() -> Self {
        Self::new()
    }
}

impl Permutation<[KoalaBear; WIDTH]> for KbRpoPermutation {
    fn permute_mut(&self, state: &mut [KoalaBear; WIDTH]) {
        for round in 0..self.rounds() {
            self.linear(state, 2 * round);
            state
                .iter_mut()
                .for_each(|s| *s = InjectiveMonomial::<3>::injective_exp_n(s));
            self.linear(state, 2 * round + 1);
            state
                .iter_mut()
                .for_each(|s| *s = PermutationMonomial::<3>::injective_exp_root_n(s));
        }
        self.linear(state, 2 * self.rounds());
    }
}

impl CryptographicPermutation<[KoalaBear; WIDTH]> for KbRpoPermutation {}

/// First row of the circulant MDS matrix of `gl-rpo` (eprint 2022/1577,
/// Plonky3's `MdsMatrixRpoGoldilocks`, which applies it in the frequency
/// domain).
/// Not on the suite's path: [`CirculantRpo::gl_rpo`] and the tests only.
pub const GL_RPO_MDS_FIRST_ROW: [u64; 12] = [7, 23, 8, 26, 13, 10, 9, 7, 6, 22, 21, 8];

/// First row of the circulant MDS matrix of `kb-rpo`: Plonky3's
/// `MdsMatrixKoalaBear` at width 24 (`MATRIX_CIRC_MDS_24`).
pub const KB_RPO_MDS_FIRST_ROW: [u64; 24] = [
    0x2D0AAAAB, 0x64850517, 0x17F5551D, 0x04ECBEB5, 0x6D91A8D5, 0x60703026, 0x18D6F3CA, 0x729601A7,
    0x77CDA9E2, 0x3C0F5038, 0x26D52A61, 0x0360405D, 0x68FC71C8, 0x2495A71D, 0x5D57AFC2, 0x1689DD98,
    0x3C2C3DBE, 0x0C23DC41, 0x0524C7F2, 0x6BE4DF69, 0x0A6E572C, 0x5C7790FA, 0x17E118F6, 0x0878A07F,
];

/// `a^{-1} mod m`, if `gcd(a, m) = 1` (`m ≥ 2`). With `a = α` and
/// `m = p − 1`, the exponent of the inverse S-box: `x^{1/α} = x^e`.
///
/// `const`, so that a suite's exponent is computed at compile time (the casts
/// are lossless: `u64` into `i128`, and back from `[0, m)`).
pub const fn inverse_mod(a: u64, m: u64) -> Option<u64> {
    // Extended Euclid on (m, a), tracking the coefficient of a.
    let (mut r0, mut r1) = (m as i128, (a % m) as i128);
    let (mut t0, mut t1) = (0i128, 1i128);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (t0, t1) = (t1, t0 - q * t1);
    }
    if r0 == 1 {
        Some(t0.rem_euclid(m as i128) as u64)
    } else {
        None
    }
}

/// An RPO permutation over any algebra `A` of `F` (a packed field, lane by
/// lane, or `F` itself): round `r < rounds` is
/// `MDS, + ARK[2r], x^α, MDS, + ARK[2r+1], x^{1/α}`, then, with a concluding
/// step, `MDS, + ARK[2·rounds]`.
/// The MDS matrix is the circulant one of its first row (row `i` is the first
/// row rotated right by `i`), applied as `W` dot products with the field's
/// constants. `x^α` is Plonky3's `InjectiveMonomial`; `x^{1/α}` is `x^e` with
/// `e = α^{-1} mod (p − 1)`, by square-and-multiply over the whole state in
/// lockstep (`W` independent chains, which a packed field's multiplier
/// overlaps: faster than Plonky3's per-element addition chains there).
///
/// [`Self::gl_rpo`] is `gl-rpo` and [`Self::kb_rpo`] is `kb-rpo`: equal to
/// the native permutations (tests), which keep their faster scalar MDS.
/// Only [`Self::kb_rpo`] is a suite's packed path; `gl-rpo` packs lane by
/// lane (`suite`: on AVX2 the circulant form lost), so [`Self::gl_rpo`]
/// and [`GL_RPO_MDS_FIRST_ROW`] serve the equality tests only, kept for a
/// wider packing (AVX-512, NEON) to measure.
#[derive(Clone, Debug)]
pub struct CirculantRpo<F, const W: usize, const ALPHA: u64> {
    /// Row `i` of the MDS matrix.
    mds: [[F; W]; W],
    /// `ARK`, one state's worth per linear step.
    ark: Vec<[F; W]>,
    rounds: usize,
    /// `e = α^{-1} mod (p − 1)`: `x^{1/α} = x^e`.
    root: u64,
}

impl<F: PrimeField64, const W: usize, const ALPHA: u64> CirculantRpo<F, W, ALPHA> {
    /// The permutation of `rounds` rounds with the circulant MDS matrix of
    /// `first_row` and the round constants `ark`: `2·rounds·W` of them, or
    /// `(2·rounds + 1)·W` with the concluding step. Panics on another count.
    pub fn new(first_row: &[u64; W], ark: &[F], rounds: usize) -> Self {
        assert!(
            ark.len() == 2 * rounds * W || ark.len() == (2 * rounds + 1) * W,
            "RPO: {} round constants for {rounds} rounds of width {W}",
            ark.len()
        );
        let row = first_row.map(F::from_u64);
        let root = inverse_mod(ALPHA, F::ORDER_U64 - 1)
            .unwrap_or_else(|| panic!("RPO: x^{ALPHA} is not a permutation of F_p"));
        Self {
            mds: core::array::from_fn(|i| core::array::from_fn(|j| row[(W + j - i) % W])),
            ark: ark
                .chunks_exact(W)
                .map(|c| c.try_into().expect("chunks of W"))
                .collect(),
            rounds,
            root,
        }
    }

    /// `state ← state^{1/α}`, element-wise.
    #[inline]
    fn inverse_sbox<A: Algebra<F> + Copy>(&self, state: &mut [A; W]) {
        let base = *state;
        for bit in (0..63 - self.root.leading_zeros()).rev() {
            state.iter_mut().for_each(|s| *s = s.square());
            if (self.root >> bit) & 1 == 1 {
                for (s, b) in state.iter_mut().zip(&base) {
                    *s *= *b;
                }
            }
        }
    }

    /// `state ← MDS · state + ARK[step]`.
    #[inline]
    fn linear<A: Algebra<F> + Copy>(&self, state: &mut [A; W], step: usize) {
        let x = *state;
        for ((s, row), c) in state.iter_mut().zip(&self.mds).zip(&self.ark[step]) {
            *s = A::mixed_dot_product(&x, row) + *c;
        }
    }
}

#[allow(deprecated)] // p3-rescue
impl CirculantRpo<Goldilocks, 12, RPO_GOLDILOCKS_ALPHA> {
    /// `gl-rpo`: 7 rounds, `α = 7`, no concluding step. Not the suite's
    /// packed path (lane by lane): the equality tests only.
    pub fn gl_rpo() -> Self {
        Self::new(
            &GL_RPO_MDS_FIRST_ROW,
            &gl_rpo_round_constants(),
            RPO_GOLDILOCKS_NUM_ROUNDS,
        )
    }
}

impl CirculantRpo<KoalaBear, WIDTH, 3> {
    /// `kb-rpo`: [`KbRpoPermutation`]'s rounds and constants, `α = 3`.
    pub fn kb_rpo() -> Self {
        let native = KbRpoPermutation::new();
        Self::new(
            &KB_RPO_MDS_FIRST_ROW,
            native.round_constants(),
            native.rounds(),
        )
    }
}

impl<F, A, const W: usize, const ALPHA: u64> Permutation<[A; W]> for CirculantRpo<F, W, ALPHA>
where
    F: PrimeField64,
    A: Algebra<F> + InjectiveMonomial<ALPHA> + Copy,
{
    fn permute_mut(&self, state: &mut [A; W]) {
        for round in 0..self.rounds {
            self.linear(state, 2 * round);
            state.iter_mut().for_each(|s| *s = s.injective_exp_n());
            self.linear(state, 2 * round + 1);
            self.inverse_sbox(state);
        }
        if self.ark.len() > 2 * self.rounds {
            self.linear(state, 2 * self.rounds);
        }
    }
}

impl<F, A, const W: usize, const ALPHA: u64> CryptographicPermutation<[A; W]>
    for CirculantRpo<F, W, ALPHA>
where
    F: PrimeField64,
    A: Algebra<F> + InjectiveMonomial<ALPHA> + Copy,
{
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use p3_koala_bear::KoalaBear;
    #[allow(deprecated)] // p3-rescue
    use p3_rescue::RpoKoalaBear;
    use p3_symmetric::Permutation;

    use super::{
        CirculantRpo, GL_RPO_MDS_FIRST_ROW, KB_RPO_MDS_FIRST_ROW, KbRpoPermutation, WIDTH,
        gl_rpo_round_constants,
    };

    /// With Plonky3's seed and 7 rounds the construction is Plonky3's
    /// `RpoKoalaBear`: only the round count and the seed differ in `kb-rpo`.
    #[test]
    #[allow(deprecated)] // p3-rescue
    fn upstream_parameters_give_upstream_permutation() {
        let ours = KbRpoPermutation::with_params("RPO-KB:p=2130706433,m=24,c=8,n=7", 7);
        assert_eq!(ours.rounds(), 7);
        let upstream = RpoKoalaBear::from_standard_constants();
        let mut x: [KoalaBear; WIDTH] = core::array::from_fn(KoalaBear::from_usize);
        for _ in 0..8 {
            let y = upstream.permute(x);
            assert_eq!(ours.permute(x), y);
            x = y;
        }
    }

    /// `gl_rpo_round_constants` are those of Plonky3's `RpoGoldilocks`: the
    /// round they describe, with its MDS and S-box, is `RpoGoldilocks`.
    #[test]
    #[allow(deprecated)] // p3-rescue
    fn gl_rpo_round_constants_give_upstream_permutation() {
        use p3_field::{InjectiveMonomial, PermutationMonomial};
        use p3_goldilocks::Goldilocks;
        use p3_rescue::{MdsMatrixRpoGoldilocks, RpoGoldilocks};

        let rc = gl_rpo_round_constants();
        assert_eq!(rc.len(), 2 * 7 * 12);
        let upstream = RpoGoldilocks::from_standard_constants();
        let linear = |s: &mut [Goldilocks; 12], step: usize| {
            MdsMatrixRpoGoldilocks.permute_mut(s);
            for (x, c) in s.iter_mut().zip(&rc[step * 12..(step + 1) * 12]) {
                *x += *c;
            }
        };
        let mut x: [Goldilocks; 12] = core::array::from_fn(Goldilocks::from_usize);
        for _ in 0..4 {
            let mut ours = x;
            for round in 0..7 {
                linear(&mut ours, 2 * round);
                ours.iter_mut()
                    .for_each(|s| *s = InjectiveMonomial::<7>::injective_exp_n(s));
                linear(&mut ours, 2 * round + 1);
                ours.iter_mut()
                    .for_each(|s| *s = PermutationMonomial::<7>::injective_exp_root_n(s));
            }
            let y = upstream.permute(x);
            assert_eq!(ours, y);
            x = y;
        }
    }

    /// Plonky3's MDS matrix applied to the unit vectors: column `j` of the
    /// matrix, which is circulant with the given first row.
    fn assert_circulant<F, M, const W: usize>(mds: &M, first_row: &[u64; W])
    where
        F: p3_field::PrimeField64,
        M: Permutation<[F; W]>,
    {
        for j in 0..W {
            let mut e = [F::ZERO; W];
            e[j] = F::ONE;
            let column = mds.permute(e);
            for (i, c) in column.iter().enumerate() {
                assert_eq!(*c, F::from_u64(first_row[(W + j - i) % W]), "M[{i}][{j}]");
            }
        }
    }

    #[test]
    #[allow(deprecated)] // p3-rescue
    fn mds_first_rows_are_plonky3s() {
        assert_circulant(&p3_rescue::MdsMatrixRpoGoldilocks, &GL_RPO_MDS_FIRST_ROW);
        assert_circulant::<KoalaBear, _, WIDTH>(
            &p3_koala_bear::MdsMatrixKoalaBear::default(),
            &KB_RPO_MDS_FIRST_ROW,
        );
    }

    /// The inverse S-box exponents are those of Plonky3's root addition
    /// chains (`exp_10540996611094048183`, `exp_1420470955`), and `x^α`
    /// has no inverse when `α` divides `p − 1`.
    #[test]
    fn root_exponents() {
        use super::inverse_mod;
        assert_eq!(CirculantRpo::gl_rpo().root, 10540996611094048183);
        assert_eq!(CirculantRpo::kb_rpo().root, 1420470955);
        assert_eq!(inverse_mod(3, 10), Some(7));
        assert_eq!(inverse_mod(3, 12), None);
        // The orders of the two multiplicative groups.
        let gl = 0xffff_ffff_0000_0000; // p − 1 = 2^64 − 2^32
        let kb = 0x7f00_0000; // p − 1 = 2^31 − 2^24
        for (alpha, n) in [(7, gl), (3, kb)] {
            let e = inverse_mod(alpha, n).expect("invertible");
            assert_eq!((u128::from(e) * u128::from(alpha)) % u128::from(n), 1);
        }
        assert_eq!(inverse_mod(3, gl), None);
    }

    /// Successive states from a fixed start, each the permutation of the last.
    fn chain<F: p3_field::PrimeField64, const W: usize>(
        p: &impl Permutation<[F; W]>,
        n: usize,
    ) -> Vec<[F; W]> {
        let mut x: [F; W] = core::array::from_fn(|i| F::from_usize(7 * i + 3));
        (0..n)
            .map(|_| {
                x = p.permute(x);
                x
            })
            .collect()
    }

    /// On scalars, `CirculantRpo` is the native permutation of each RPO suite.
    #[test]
    #[allow(deprecated)] // p3-rescue
    fn circulant_rpo_is_native() {
        use p3_goldilocks::Goldilocks;
        use p3_rescue::RpoGoldilocks;

        let gl: Vec<[Goldilocks; 12]> = chain(&CirculantRpo::gl_rpo(), 8);
        assert_eq!(gl, chain(&RpoGoldilocks::from_standard_constants(), 8));
        let kb: Vec<[KoalaBear; WIDTH]> = chain(&CirculantRpo::kb_rpo(), 8);
        assert_eq!(kb, chain(&KbRpoPermutation::new(), 8));
    }

    /// On the build's packed field (width 1 without SIMD target features),
    /// every lane is the scalar permutation of that lane.
    #[test]
    fn circulant_rpo_packed_equals_scalar() {
        use p3_field::{InjectiveMonomial, PackedValue, PrimeField64};
        use p3_goldilocks::Goldilocks;

        fn check<F, const W: usize, const ALPHA: u64>(p: &CirculantRpo<F, W, ALPHA>)
        where
            F: PrimeField64 + InjectiveMonomial<ALPHA>,
            F::Packing: InjectiveMonomial<ALPHA>,
        {
            let lanes = <F::Packing as PackedValue>::WIDTH;
            let x: [F::Packing; W] = core::array::from_fn(|i| {
                F::Packing::from_fn(|k| F::from_u64((1 << 40) * i as u64 + 977 * k as u64 + 5))
            });
            let y = p.permute(x);
            for k in 0..lanes {
                let lane: [F; W] = core::array::from_fn(|i| x[i].as_slice()[k]);
                let out: [F; W] = core::array::from_fn(|i| y[i].as_slice()[k]);
                assert_eq!(out, p.permute(lane), "lane {k} of {lanes}");
            }
        }
        check::<Goldilocks, 12, 7>(&CirculantRpo::gl_rpo());
        check::<KoalaBear, WIDTH, 3>(&CirculantRpo::kb_rpo());
    }
}
