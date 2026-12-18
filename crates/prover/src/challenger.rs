//! The Fiat–Shamir transcript of spec §1.5 as a Plonky3 challenger
//! ([`ProofChallenger`]).

use core::marker::PhantomData;
use std::collections::VecDeque;

use p3_challenger::{CanObserve, CanSample, CanSampleBits, FieldChallenger, GrindingChallenger};
use p3_field::{BasedVectorSpace, Field, PackedValue, PrimeCharacteristicRing, PrimeField64};
use p3_maybe_rayon::search::find_map_first;
use p3_symmetric::{CryptographicPermutation, Hash, MerkleCap};
use pq_air::config::SuitePermutation;
use pq_primitives::{Dst, Suite, dst_tag};

use crate::proof_hash::check_shape;

/// The duplex transcript of spec §1.5: the state starts as capacity
/// `[0, tag(PROOF_TRANSCRIPT_V1)]` and a zero rate; observations are queued
/// and, `R − 1` at a time or before a sample, written over lanes `D..D + m`
/// with lanes `D + m..W − 1` zeroed; lane `W − 1` is set to `1` before every
/// permutation; samples are read from lanes `D, …, W − 2` in order.
///
/// - An extension element is observed and sampled as its coefficients in
///   Plonky3's basis order (`k` base samples, no rejection); a digest as its
///   `D` elements; a Merkle cap as its digests in order.
/// - `sample_bits(b)`: the low `b` bits of one base sample (`2^b < p`, and
///   `b ≤ 24` on KoalaBear).
/// - Proof of work of `g ≥ 1` bits: observe the witness, then `g` sampled
///   bits must be zero; [`GrindingChallenger::grind`] returns the smallest
///   such witness. At `g = 0` nothing is observed or sampled, `grind`
///   returns `0` and `check_witness` accepts only `0` (Plonky3's default
///   accepts any witness there).
///
/// Built by [`ProofChallenger::new`] with the transcript binding of spec
/// §2.6 O6 already observed. Output equal to
/// `pq_primitives::ProofTranscript`.
///
/// `F` is the suite's field (the default); it is a parameter of the type so
/// that the observation impls of `F`, `[F; N]`, digests and caps are
/// visibly disjoint.
pub struct ProofChallenger<
    S: Suite,
    const W: usize,
    const D: usize,
    P = SuitePermutation<S>,
    F = <S as Suite>::F,
> {
    perm: P,
    state: [F; W],
    input: Vec<F>,
    output: VecDeque<F>,
    _suite: PhantomData<fn() -> S>,
}

impl<S: Suite<F = F>, F: Copy, const W: usize, const D: usize, P: Clone> Clone
    for ProofChallenger<S, W, D, P, F>
{
    fn clone(&self) -> Self {
        Self {
            perm: self.perm.clone(),
            state: self.state,
            input: self.input.clone(),
            output: self.output.clone(),
            _suite: PhantomData,
        }
    }
}

impl<S: Suite<F = F>, F: core::fmt::Debug, const W: usize, const D: usize, P> core::fmt::Debug
    for ProofChallenger<S, W, D, P, F>
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ProofChallenger")
            .field("suite", &S::NAME)
            .field("state", &self.state)
            .field("input", &self.input)
            .field("output", &self.output)
            .finish()
    }
}

impl<S: Suite, const W: usize, const D: usize> ProofChallenger<S, W, D> {
    /// The transcript with the suite's proof permutation, `binding` observed
    /// (spec §2.6 O6, items 1–5).
    pub fn new(binding: &[S::F]) -> Self {
        Self::with_permutation(SuitePermutation::new(), binding)
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, P>
    ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>,
{
    /// The transcript with permutation `perm`, `binding` observed.
    pub fn with_permutation(perm: P, binding: &[F]) -> Self {
        const { check_shape::<S, W, D>() };
        let mut state = [F::ZERO; W];
        state[1..D].copy_from_slice(&dst_tag::<S>(Dst::ProofTranscriptV1));
        let mut challenger = Self {
            perm,
            state,
            input: Vec::with_capacity(Self::RATE),
            output: VecDeque::with_capacity(Self::RATE),
            _suite: PhantomData,
        };
        for &x in binding {
            challenger.observe(x);
        }
        challenger
    }

    /// The duplex step: the queued input (if any) over the rate, lane
    /// `W − 1` set to `1`, permute, the output queue refilled.
    fn duplex(&mut self) {
        if !self.input.is_empty() {
            self.state[D..W - 1].fill(F::ZERO);
            self.state[D..D + self.input.len()].copy_from_slice(&self.input);
            self.input.clear();
        }
        self.state[W - 1] = F::ONE;
        self.perm.permute_mut(&mut self.state);
        self.output.clear();
        self.output.extend(&self.state[D..W - 1]);
    }

    /// One base sample.
    fn sample_base(&mut self) -> F {
        if !self.input.is_empty() || self.output.is_empty() {
            self.duplex();
        }
        self.output
            .pop_front()
            .expect("the output queue is full after a duplex")
    }
}

impl<S: Suite, const W: usize, const D: usize, P, F> ProofChallenger<S, W, D, P, F> {
    /// Permutation width.
    pub const WIDTH: usize = W;
    /// Capacity: lanes `0..D`.
    pub const CAPACITY: usize = D;
    /// Elements per duplex (absorbed or squeezed): `R − 1 = W − D − 1`.
    pub const RATE: usize = W - D - 1;
    /// The lane set to `1` before every permutation: `W − 1`.
    pub const RESERVED_LANE: usize = W - 1;
}

/// The largest bit sample on KoalaBear, a query index's or a proof of
/// work's: `p = 127·2^24 + 1`, so the low `b ≤ 24` bits of a uniform element
/// are uniform up to `1/p`, and more are not (spec §1.5).
pub(crate) const KB_MAX_INDEX_BITS: usize = 24;

/// The bit mask of a `bits`-bit sample, after the checks of spec §1.5
/// (`2^bits < p`; on KoalaBear at most [`KB_MAX_INDEX_BITS`]).
fn bit_mask<F: PrimeField64>(bits: usize) -> u64 {
    assert!(
        F::ORDER_U64 > u32::MAX as u64 || bits <= KB_MAX_INDEX_BITS,
        "sample_bits: {bits} bits on KoalaBear: at most {KB_MAX_INDEX_BITS}"
    );
    assert!(
        bits < u64::BITS as usize && bits < usize::BITS as usize && (1u64 << bits) < F::ORDER_U64,
        "sample_bits: 2^{bits} must be below p"
    );
    (1u64 << bits) - 1
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, P> CanObserve<F>
    for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>,
{
    fn observe(&mut self, value: F) {
        self.output.clear();
        self.input.push(value);
        if self.input.len() == Self::RATE {
            self.duplex();
        }
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, const N: usize, P>
    CanObserve<[F; N]> for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>,
{
    fn observe(&mut self, values: [F; N]) {
        for x in values {
            self.observe(x);
        }
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, const N: usize, P>
    CanObserve<Hash<F, F, N>> for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>,
{
    fn observe(&mut self, digest: Hash<F, F, N>) {
        for x in digest {
            self.observe(x);
        }
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, const N: usize, P>
    CanObserve<&MerkleCap<F, [F; N]>> for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>,
{
    fn observe(&mut self, cap: &MerkleCap<F, [F; N]>) {
        for digest in cap.roots() {
            for &x in digest {
                self.observe(x);
            }
        }
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, const N: usize, P>
    CanObserve<MerkleCap<F, [F; N]>> for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>,
{
    fn observe(&mut self, cap: MerkleCap<F, [F; N]>) {
        self.observe(&cap);
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, EF, P> CanSample<EF>
    for ProofChallenger<S, W, D, P, F>
where
    EF: BasedVectorSpace<F>,
    P: CryptographicPermutation<[F; W]>,
{
    fn sample(&mut self) -> EF {
        EF::from_basis_coefficients_fn(|_| self.sample_base())
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, P> CanSampleBits<usize>
    for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>,
{
    fn sample_bits(&mut self, bits: usize) -> usize {
        let mask = bit_mask::<F>(bits);
        (self.sample_base().as_canonical_u64() & mask) as usize
    }
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, P> FieldChallenger<F>
    for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]> + Sync,
{
}

impl<S: Suite<F = F>, F: PrimeField64, const W: usize, const D: usize, P> GrindingChallenger
    for ProofChallenger<S, W, D, P, F>
where
    P: CryptographicPermutation<[F; W]>
        + CryptographicPermutation<[<F as Field>::Packing; W]>
        + Sync,
{
    type Witness = F;

    /// The smallest witness passing [`Self::check_witness`] at `bits`, with
    /// the transcript advanced past its check; `0`, touching nothing, at
    /// `bits = 0`. The candidates are tried a packed vector at a time: after
    /// observing `w`, the next sample is lane `D` of `P` applied to the
    /// capacity, the queued input then `w` over the rate (the rest zero) and
    /// `1` in lane `W − 1`, whether the observation fills the queue or the
    /// sample duplexes it.
    fn grind(&mut self, bits: usize) -> F {
        if bits == 0 {
            return F::ZERO;
        }
        let mask = bit_mask::<F>(bits);
        type Pk<F> = <F as Field>::Packing;
        let lanes = Pk::<F>::WIDTH;
        let order = F::ORDER_U64;
        let slot = D + self.input.len();
        debug_assert!(slot < W - 1);
        let base: [Pk<F>; W] = core::array::from_fn(|i| {
            if i < D {
                Pk::<F>::from(self.state[i])
            } else if i < slot {
                Pk::<F>::from(self.input[i - D])
            } else if i == W - 1 {
                Pk::<F>::ONE
            } else {
                Pk::<F>::ZERO
            }
        });
        let perm = &self.perm;
        let witness = find_map_first(
            0..order.div_ceil(lanes as u64),
            || (),
            |(), batch| {
                let first = batch * lanes as u64;
                // Past the field, repeat the last element (it never wins
                // before the true smallest witness).
                let candidates =
                    Pk::<F>::from_fn(|k| F::from_u64((first + k as u64).min(order - 1)));
                let mut state = base;
                state[slot] = candidates;
                perm.permute_mut(&mut state);
                state[D]
                    .as_slice()
                    .iter()
                    .zip(candidates.as_slice())
                    .find(|(s, _)| s.as_canonical_u64() & mask == 0)
                    .map(|(_, &w)| w)
            },
        )
        .expect("a proof-of-work witness exists");
        assert!(
            self.check_witness(bits, witness),
            "the ground witness passes its check"
        );
        witness
    }

    /// Spec §1.5: at `bits = 0` nothing is observed or sampled and only `0`
    /// passes; otherwise observe `witness`, then `bits` sampled bits must be
    /// zero.
    fn check_witness(&mut self, bits: usize, witness: F) -> bool {
        if bits == 0 {
            return witness == F::ZERO;
        }
        self.observe(witness);
        self.sample_bits(bits) == 0
    }
}
