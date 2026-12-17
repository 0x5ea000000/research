//! The random generators of prover A (spec §1.5, *RNG hedge* and *Bulk
//! randomness*): the `PROOF_RNG_V1` hedge sponge read as a stream, and the
//! two bulk-randomness generators an attempt's forks switch to once keyed
//! from it ([`BulkRng`]), all behind one type ([`ProofRng`]).

use core::convert::Infallible;
use core::fmt;

use chacha20::ChaCha12Rng;
use p3_field::{Field, PackedValue, PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{Dst, Suite, bytes_to_elems, dst_tag, proof_rng_ctr_block};
use rand::{Rng, SeedableRng, TryCryptoRng, TryRng};

/// The bulk-randomness generator of a proof attempt's forks (spec §1.5,
/// *Bulk randomness*): every salt, the randomizer polynomial and the
/// hiding PCS's ChaCha12 keys are drawn from it. Each fork is keyed once
/// from its own hedge stream; the generator is a prover-side choice that
/// no verifier reads (not in the O6 binding, not in the proof).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BulkRng {
    /// `PROOF_RNG_CTR_V1`: the Poseidon2 permutation of the suite's field
    /// and width in counter mode, keyed by the fork's hedge digest (the
    /// first `D` stream elements); a block of `W − 1 − D` field elements per
    /// permutation.
    CounterPoseidon2,
    /// ChaCha12 (`ChaCha12Rng`, nonce 0), keyed by 32 bytes of the fork's
    /// hedge stream (`ChaCha12Rng::from_rng` of the hedge generator).
    ChaCha12,
}

impl BulkRng {
    /// Both generators.
    pub const ALL: [Self; 2] = [Self::CounterPoseidon2, Self::ChaCha12];

    /// The short name: `ctr-p2` or `chacha12`.
    pub const fn name(self) -> &'static str {
        match self {
            Self::CounterPoseidon2 => "ctr-p2",
            Self::ChaCha12 => "chacha12",
        }
    }

    /// The generator of [`Self::name`] `name`.
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|b| b.name() == name)
    }

    /// The default generator of suite `S` (spec §1.5): ChaCha12 in every
    /// suite (faster than counter mode on `gl-p2`, `gl-rpo` and `kb-p2`,
    /// within the noise on `kb-rpo`, and already assumed by the hiding PCS).
    pub fn default_for<S: Suite>() -> Self {
        Self::ChaCha12
    }
}

/// Blocks of the first batch of a bulk stream, and of the largest.
const FIRST_BATCH: usize = 1 << 10;
const MAX_BATCH: usize = 1 << 16;
/// ChaCha blocks (16 words each) per generation task.
const CHACHA_TASK: usize = 256;
/// Packed permutations per counter-mode generation task.
const CTR_TASK: usize = 8;

/// A generator of spec §1.5, read through `rand`'s interface.
///
/// **Hedge generator** ([`Self::hedge`], [`Self::attempt_root`],
/// [`SeedableRng::from_seed`]): the hedge stream of an input, so that every
/// field element Plonky3 samples from it is the next stream element.
///
/// - The hedge sponge: capacity `[len, tag(PROOF_RNG_V1)]`, the input over
///   lanes `D..W − 1` in zero-filled blocks of `R − 1`, lane `W − 1` set to
///   `1` before every permutation.
/// - The stream: lanes `D, …, W − 2` after the last absorbing permutation,
///   then, once used up, lane `W − 1` set to `1` and `P` applied to the rest
///   of the state as it is (a squeeze), and lanes `D, …, W − 2` again.
/// - Goldilocks: `next_u64` is `[u]` for the next stream element `u`,
///   `next_u32` its low 32 bits. KoalaBear: `next_u32` is
///   `2 · [u · 2^32 mod p]` (Plonky3 reads `next_u32 >> 1` as a Montgomery
///   form, i.e. `u`), `next_u64` two such words, the first in the low half.
///   `fill_bytes` writes successive words (`next_u64`, resp. `next_u32`) in
///   little-endian order, truncating the last.
/// - [`SeedableRng::from_seed`] with 32 bytes `s` is the hedge stream of
///   `bytes_to_elems(s)`; `from_rng(g)` seeds with 32 bytes of `g`.
///
/// Output equal to `pq_primitives::proof_rng_stream`.
///
/// **Bulk generator** ([`Self::bulk_from_seed`], [`Self::bulk_from_rng`]):
/// the hedge stream of `bytes_to_elems(s)` keys a [`BulkRng`], then serves
/// its stream, generated ahead in batches spread over rayon's pool (packed
/// Poseidon2 in counter mode), bit for bit the scalar reference's stream
/// whatever the thread count.
///
/// - [`BulkRng::CounterPoseidon2`]: the key is the first `D` hedge-stream
///   elements; the stream is `pq_primitives::proof_rng_ctr_stream` from
///   block 0, read element by element exactly as a hedge stream is
///   (`next_u64`, `next_u32`, `fill_bytes` as above).
/// - [`BulkRng::ChaCha12`]: the key is the first 32 bytes of the hedge
///   generator's `fill_bytes`; every call (`next_u32`, `next_u64`,
///   `fill_bytes`) returns what `ChaCha12Rng::from_seed(key)` returns.
///
/// Not `Clone`: a copy would repeat the stream. Its `Debug` shows no state.
pub struct ProofRng<S: Suite> {
    src: Source<S::F>,
    /// `2^{-32} mod p`, the factor of [`from_monty`] (KoalaBear), computed
    /// once per generator.
    monty_inv: S::F,
}

enum Source<F> {
    Hedge {
        state: Vec<F>,
        /// The next lane to read, in `D..W − 1`; `W − 1` once used up.
        next: usize,
    },
    Counter {
        key: Vec<F>,
        /// The generator words (Goldilocks `[u]`, KoalaBear
        /// `2 · [u · 2^32 mod p]`) of the stream elements generated.
        buf: Buffer<u64>,
    },
    ChaCha {
        key: [u8; 32],
        /// The keystream words generated.
        buf: Buffer<u32>,
    },
}

/// The generated part of a bulk stream.
struct Buffer<T> {
    words: Vec<T>,
    /// The next word to read.
    pos: usize,
    /// The first block of the next batch.
    next_block: u64,
    /// The blocks of the next batch.
    batch: usize,
}

impl<T> Buffer<T> {
    fn new() -> Self {
        Self {
            words: Vec::new(),
            pos: 0,
            next_block: 0,
            batch: FIRST_BATCH,
        }
    }

    /// The next word, after `generate(first block, blocks, words)` refilled
    /// the buffer with the next batch if it was used up.
    fn next(&mut self, generate: impl FnOnce(u64, usize, &mut Vec<T>)) -> T
    where
        T: Copy,
    {
        if self.pos == self.words.len() {
            generate(self.next_block, self.batch, &mut self.words);
            self.pos = 0;
            self.next_block += self.batch as u64;
            self.batch = (2 * self.batch).min(MAX_BATCH);
        }
        let w = self.words[self.pos];
        self.pos += 1;
        w
    }
}

impl<S: Suite> fmt::Debug for ProofRng<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mode = self.bulk().map_or("hedge", BulkRng::name);
        f.debug_struct("ProofRng")
            .field("suite", &S::NAME)
            .field("mode", &mode)
            .finish_non_exhaustive()
    }
}

impl<S: Suite> ProofRng<S> {
    /// Whether the field is Goldilocks (`p > 2^32`); KoalaBear otherwise.
    const WIDE: bool = S::F::ORDER_U64 > u32::MAX as u64;

    /// The hedge stream of `input`.
    pub fn hedge(input: &[S::F]) -> Self {
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let len = input.len() as u64;
        assert!(len < S::F::ORDER_U64, "RNG hedge: input length below p");
        let mut state = vec![S::F::ZERO; w];
        state[0] = S::F::from_u64(len);
        state[1..d].copy_from_slice(&dst_tag::<S>(Dst::ProofRngV1));
        if input.is_empty() {
            state[w - 1] = S::F::ONE;
            S::proof_permute(&mut state);
        }
        for block in input.chunks(w - d - 1) {
            state[d..w - 1].fill(S::F::ZERO);
            state[d..d + block.len()].copy_from_slice(block);
            state[w - 1] = S::F::ONE;
            S::proof_permute(&mut state);
        }
        Self {
            src: Source::Hedge { state, next: d },
            monty_inv: monty_inv::<S::F>(),
        }
    }

    /// The root generator of attempt `attempt` of a proof (spec §1.5): the
    /// hedge stream of
    /// `binding ‖ [attempt] ‖ publics ‖ witness ‖ bytes_to_elems(entropy)`.
    pub fn attempt_root(
        binding: &[S::F],
        attempt: u64,
        publics: &[S::F],
        witness: &[S::F],
        entropy: &[u8; 32],
    ) -> Self {
        let entropy = bytes_to_elems::<S::F>(entropy);
        let mut input =
            Vec::with_capacity(binding.len() + 1 + publics.len() + witness.len() + entropy.len());
        input.extend_from_slice(binding);
        input.push(S::F::from_u64(attempt));
        input.extend_from_slice(publics);
        input.extend_from_slice(witness);
        input.extend_from_slice(&entropy);
        Self::hedge(&input)
    }

    /// The bulk generator `bulk` of seed `seed` (spec §1.5, *Bulk
    /// randomness*): keyed by the hedge stream of `bytes_to_elems(seed)`,
    /// which serves nothing else.
    pub fn bulk_from_seed(seed: [u8; 32], bulk: BulkRng) -> Self {
        let mut hedge = Self::from_seed(seed);
        let src = match bulk {
            BulkRng::CounterPoseidon2 => Source::Counter {
                key: (0..S::DIGEST_LEN).map(|_| hedge.next_element()).collect(),
                buf: Buffer::new(),
            },
            BulkRng::ChaCha12 => {
                let mut key = [0u8; 32];
                hedge.fill_bytes(&mut key);
                Source::ChaCha {
                    key,
                    buf: Buffer::new(),
                }
            }
        };
        Self {
            src,
            monty_inv: monty_inv::<S::F>(),
        }
    }

    /// The bulk generator `bulk` forked from `parent`: seeded with 32 bytes
    /// of `parent.fill_bytes`, as `SeedableRng::from_rng` seeds a hedge
    /// generator.
    pub fn bulk_from_rng<R: Rng + ?Sized>(parent: &mut R, bulk: BulkRng) -> Self {
        let mut seed = [0u8; 32];
        parent.fill_bytes(&mut seed);
        Self::bulk_from_seed(seed, bulk)
    }

    /// The bulk generator this is; `None` for a hedge generator.
    pub fn bulk(&self) -> Option<BulkRng> {
        match self.src {
            Source::Hedge { .. } => None,
            Source::Counter { .. } => Some(BulkRng::CounterPoseidon2),
            Source::ChaCha { .. } => Some(BulkRng::ChaCha12),
        }
    }

    /// The next field element Plonky3 samples from this generator: the next
    /// stream element of a hedge or counter-mode generator; for ChaCha12,
    /// Plonky3's rejection sampling of the keystream (Goldilocks: the next
    /// `next_u64` below `p`; KoalaBear: the next `next_u32 >> 1` below `p`,
    /// read as a Montgomery form).
    pub fn next_element(&mut self) -> S::F {
        let inv = self.monty_inv;
        match &mut self.src {
            Source::Hedge { state, next } => {
                let w = S::WIDTH;
                if *next == w - 1 {
                    state[w - 1] = S::F::ONE;
                    S::proof_permute(state);
                    *next = S::DIGEST_LEN;
                }
                let u = state[*next];
                *next += 1;
                u
            }
            Source::Counter { key, buf } => element_of_words(false, inv, || {
                buf.next(|first, n, out| ctr_words::<S>(key, first, n, out))
            }),
            Source::ChaCha { key, buf } => element_of_words(true, inv, || {
                u64::from(buf.next(|first, n, out| chacha_words(key, first, n, out)))
            }),
        }
    }

    /// Fills `out` with the next field elements, in order: the same as
    /// [`Self::next_element`] once per element, read from the generated
    /// stream in one loop.
    pub fn fill_elements(&mut self, out: &mut [S::F]) {
        let inv = self.monty_inv;
        match &mut self.src {
            Source::Hedge { .. } => {
                for x in out.iter_mut() {
                    *x = self.next_element();
                }
            }
            Source::Counter { key, buf } => {
                for x in out.iter_mut() {
                    *x = element_of_words(false, inv, || {
                        buf.next(|first, n, out| ctr_words::<S>(key, first, n, out))
                    });
                }
            }
            Source::ChaCha { key, buf } => {
                for x in out.iter_mut() {
                    *x = element_of_words(true, inv, || {
                        u64::from(buf.next(|first, n, out| chacha_words(key, first, n, out)))
                    });
                }
            }
        }
    }

    /// The generator word of the next element of a hedge or counter-mode
    /// stream (Goldilocks `[u]`, KoalaBear `2 · [u · 2^32 mod p]`), or the
    /// next ChaCha12 keystream word.
    fn word(&mut self) -> u64 {
        match &mut self.src {
            Source::Hedge { .. } => element_word(self.next_element()),
            Source::Counter { key, buf } => {
                buf.next(|first, n, out| ctr_words::<S>(key, first, n, out))
            }
            Source::ChaCha { key, buf } => {
                u64::from(buf.next(|first, n, out| chacha_words(key, first, n, out)))
            }
        }
    }
}

/// The next element of a counter-mode or ChaCha12 stream from its
/// generator words (`word()` returns the next one), the one conversion of
/// [`ProofRng::next_element`] and [`ProofRng::fill_elements`]. Counter mode
/// (`chacha = false`): one word per element, Goldilocks `[w]`, KoalaBear
/// the Montgomery form `w >> 1`. ChaCha12: Plonky3's rejection sampling,
/// Goldilocks `next_u64` (two keystream words, the first low) below `p`,
/// KoalaBear `next_u32 >> 1` below `p` read as a Montgomery form. `inv` is
/// [`monty_inv`] (unused on Goldilocks).
#[inline(always)]
fn element_of_words<F: PrimeField64>(chacha: bool, inv: F, mut word: impl FnMut() -> u64) -> F {
    let p = F::ORDER_U64;
    let wide = p > u64::from(u32::MAX);
    if !chacha {
        let w = word();
        return if wide {
            F::from_u64(w)
        } else {
            from_monty::<F>(w >> 1, inv)
        };
    }
    loop {
        if wide {
            let lo = word();
            let v = lo | (word() << 32);
            if v < p {
                return F::from_u64(v);
            }
        } else {
            let v = word() >> 1;
            if v < p {
                return from_monty::<F>(v, inv);
            }
        }
    }
}

/// The generator word of `u`: Goldilocks `[u]`, KoalaBear
/// `2 · [u · 2^32 mod p]`.
fn element_word<F: PrimeField64>(u: F) -> u64 {
    let p = F::ORDER_U64;
    let u = u.as_canonical_u64();
    if p > u64::from(u32::MAX) {
        u
    } else {
        // `p < 2^31`: the product is below `2^63`, the word below `2^32`.
        ((u << 32) % p) << 1
    }
}

/// `2^{-32} mod p` (KoalaBear's Montgomery factor; on Goldilocks unused).
fn monty_inv<F: PrimeField64>() -> F {
    F::from_u64((1u64 << 32) % F::ORDER_U64).inverse()
}

/// The KoalaBear element of Montgomery form `m < p`: `m · 2^{-32}`, with
/// `inv` = [`monty_inv`].
fn from_monty<F: PrimeField64>(m: u64, inv: F) -> F {
    F::from_u64(m) * inv
}

/// Runs `f(i, piece)` on the `i`-th `chunk`-long piece of `out`: spread over
/// rayon's pool, or serially when called from a rayon worker (Plonky3 draws
/// under its generator's lock, which a task stolen by a waiting worker must
/// never wait for) or without the `parallel` feature. The output is the
/// same either way.
fn for_each_chunk<T: Send>(out: &mut [T], chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    #[cfg(feature = "parallel")]
    if rayon::current_thread_index().is_none() {
        use rayon::prelude::*;
        out.par_chunks_mut(chunk)
            .enumerate()
            .for_each(|(i, c)| f(i, c));
        return;
    }
    out.chunks_mut(chunk).enumerate().for_each(|(i, c)| f(i, c));
}

/// The generator words of blocks `first .. first + n` of the counter-mode
/// stream keyed by `key`, into `out` (`n · (W − 1 − D)` words): block `i`
/// is `P2(x)[D..W − 1]` with
/// `x = [i] ‖ tag(PROOF_RNG_CTR_V1) ‖ key ‖ 0^{W − 2D − 1} ‖ [1]`, the
/// permutations packed (`Suite::poseidon2_permute_packed`).
fn ctr_words<S: Suite>(key: &[S::F], first: u64, n: usize, out: &mut Vec<u64>) {
    type Pk<S> = <<S as Suite>::F as Field>::Packing;
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    let rate = proof_rng_ctr_block::<S>();
    let lanes = Pk::<S>::WIDTH;
    // The last packed permutation may run past block `first + n − 1`, by
    // fewer than `lanes` blocks (discarded).
    assert!(
        first.saturating_add((n + lanes) as u64) <= S::F::ORDER_U64,
        "counter-mode block index below p"
    );
    let tag = dst_tag::<S>(Dst::ProofRngCtrV1);
    out.clear();
    out.resize(n * rate, 0);
    // Blocks per task.
    let task = CTR_TASK * lanes;
    for_each_chunk(out, task * rate, |t, chunk| {
        let mut state = vec![Pk::<S>::ZERO; w];
        let blocks = chunk.len() / rate;
        for sub in (0..blocks).step_by(lanes) {
            let b0 = first + (t * task + sub) as u64;
            state[0] = Pk::<S>::from_fn(|l| S::F::from_u64(b0 + l as u64));
            for (lane, &x) in state[1..d].iter_mut().zip(&tag) {
                *lane = x.into();
            }
            for (lane, &x) in state[d..2 * d].iter_mut().zip(key) {
                *lane = x.into();
            }
            state[2 * d..w - 1].fill(Pk::<S>::ZERO);
            state[w - 1] = Pk::<S>::ONE;
            S::poseidon2_permute_packed(&mut state);
            for l in 0..lanes.min(blocks - sub) {
                let o = (sub + l) * rate;
                for (r, x) in state[d..w - 1].iter().enumerate() {
                    chunk[o + r] = element_word(x.as_slice()[l]);
                }
            }
        }
    });
}

/// The keystream words of ChaCha12 keyed by `key` (nonce 0), blocks
/// `first .. first + n` (16 words each), into `out`; each task seeks to its
/// first block.
fn chacha_words(key: &[u8; 32], first: u64, n: usize, out: &mut Vec<u32>) {
    const BLOCK_WORDS: usize = 16;
    out.clear();
    out.resize(n * BLOCK_WORDS, 0);
    for_each_chunk(out, CHACHA_TASK * BLOCK_WORDS, |t, chunk| {
        let mut rng = ChaCha12Rng::from_seed(*key);
        rng.set_block_pos(first + (t * CHACHA_TASK) as u64);
        for w in chunk {
            *w = rng.next_u32();
        }
    });
}

impl<S: Suite> TryRng for ProofRng<S> {
    type Error = Infallible;

    /// Goldilocks hedge and counter mode: the low 32 bits of `[u]`;
    /// KoalaBear: the word; ChaCha12: the next keystream word.
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.word() as u32)
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(if Self::WIDE && self.bulk() != Some(BulkRng::ChaCha12) {
            self.word()
        } else {
            let lo = self.word();
            lo | (self.word() << 32)
        })
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        if Self::WIDE && self.bulk() != Some(BulkRng::ChaCha12) {
            for chunk in dst.chunks_mut(8) {
                let word = self.try_next_u64()?.to_le_bytes();
                chunk.copy_from_slice(&word[..chunk.len()]);
            }
        } else {
            for chunk in dst.chunks_mut(4) {
                let word = self.try_next_u32()?.to_le_bytes();
                chunk.copy_from_slice(&word[..chunk.len()]);
            }
        }
        Ok(())
    }
}

impl<S: Suite> TryCryptoRng for ProofRng<S> {}

impl<S: Suite> SeedableRng for ProofRng<S> {
    type Seed = [u8; 32];

    /// The hedge stream of `bytes_to_elems(seed)`.
    fn from_seed(seed: [u8; 32]) -> Self {
        Self::hedge(&bytes_to_elems::<S::F>(&seed))
    }
}

/// 32 bytes of operating-system entropy (the `e` of an attempt's root).
pub fn os_entropy() -> Result<[u8; 32], String> {
    let mut e = [0u8; 32];
    rand::rngs::SysRng
        .try_fill_bytes(&mut e)
        .map_err(|err| format!("operating-system entropy: {err}"))?;
    Ok(e)
}
