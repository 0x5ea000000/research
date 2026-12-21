//! Proof-system hashing of spec §1.5, native reference: the Merkle-leaf
//! sponge, the Merkle-node compression and the Fiat–Shamir transcript
//! (duplex) of the proof system, kept apart from the statement hashing of
//! §1.2–§1.4.
//!
//! State layout as in §1.2: `state[0..D]` is the capacity, `state[D..W]` the
//! rate. Every proof-sponge permutation has lane `W − 1` set to the reserved
//! constant `1`, so a block carries `R − 1` data elements in lanes
//! `D..W − 1`; a node permutes `l ‖ r ‖ 1 ‖ 0^{W−2D−1}`. `P` is the suite's
//! proof permutation ([`Suite::proof_permute`]).
//!
//! The RNG hedge stream ([`proof_rng_stream`]) is the reference of the
//! prover's random generators, the counter-mode stream
//! ([`proof_rng_ctr_stream`]) the reference of its counter-mode bulk
//! randomness.
//!
//! The prover's Plonky3 types (crate `pq-prover`) must give the same outputs.

use std::collections::VecDeque;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};

use crate::suite::{Digest, Dst, Suite};

/// Prover B's protocol string of the FRI candidate (spec §12.2, protocol
/// element `1`), absorbed between items 2 and 3 of the binding as
/// `[|b|] ‖ bytes_to_elems(b)`, `|b|` its byte length.
pub const PROVER_B_FRI: &str = "logos-pq/prover-b/fri/v1";
/// Prover B's protocol string of the STIR candidate (spec §12.2, §12.8,
/// protocol element `2`).
pub const PROVER_B_STIR: &str = "logos-pq/prover-b/stir/v1";
/// Prover B's protocol string of the WHIR candidate (spec §12.2, protocol
/// element `3`, reserved).
pub const PROVER_B_WHIR: &str = "logos-pq/prover-b/whir/v1";
/// Prover B's protocol strings, entry `i` that of protocol element `i + 1`
/// (spec §12.2). None has a byte length of 13, the element count that
/// starts prover A's item 3.
pub const PROVER_B_PROTOCOLS: [&str; 3] = [PROVER_B_FRI, PROVER_B_STIR, PROVER_B_WHIR];

/// Prover A2's protocol string (spec §13.2), absorbed between items 2 and 3
/// of the binding as `[|b|] ‖ bytes_to_elems(b)`, `|b| = 21`: the element
/// after item 2 is `13` in prover A, `24` or `25` in prover B and `21` in A2.
pub const PROVER_A2_PROTOCOL: &str = "logos-pq/prover-a2/v1";

/// Prover C's protocol string (spec §14.2), absorbed between items 2 and 3 of
/// the binding as `[|b|] ‖ bytes_to_elems(b)`, `|b| = 20`: the element after
/// item 2 is `13` in prover A, `24` or `25` in prover B, `21` in prover A2
/// and `20` in C.
pub const PROVER_C_PROTOCOL: &str = "logos-pq/prover-c/v1";

/// Elements of data per proof-sponge block: `R − 1 = W − D − 1` (7 on
/// Goldilocks, 14 on KoalaBear).
pub const fn proof_rate<S: Suite>() -> usize {
    S::WIDTH - S::DIGEST_LEN - 1
}

/// The Merkle-leaf hash of §1.5: capacity `[len, tag(PROOF_LEAF_V1)]`, input
/// written over lanes `D..W − 1` in zero-filled blocks of `R − 1`, lane
/// `W − 1` set to `1` before each permutation (one permutation for the
/// empty input); the digest is `state[D..2D]`.
pub fn proof_leaf_hash<S: Suite>(input: &[S::F]) -> Digest<S::F> {
    let state = proof_sponge::<S>(Dst::ProofLeafV1, input);
    Digest(state[S::DIGEST_LEN..2 * S::DIGEST_LEN].to_vec())
}

/// The state of a proof sponge of `dst` (a proof tag) after absorbing
/// `input` (§1.5, *Leaf and RNG-hedge sponges*).
fn proof_sponge<S: Suite>(dst: Dst, input: &[S::F]) -> Vec<S::F> {
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    let len = input.len() as u64;
    assert!(len < S::F::ORDER_U64, "proof sponge: input length below p");
    let mut state = vec![S::F::ZERO; w];
    state[0] = S::F::from_u64(len);
    state[1..d].copy_from_slice(&crate::dst_tag::<S>(dst));
    if input.is_empty() {
        state[w - 1] = S::F::ONE;
        S::proof_permute(&mut state);
    }
    for block in input.chunks(proof_rate::<S>()) {
        state[d..w - 1].fill(S::F::ZERO);
        state[d..d + block.len()].copy_from_slice(block);
        state[w - 1] = S::F::ONE;
        S::proof_permute(&mut state);
    }
    state
}

/// The first `n` elements of the RNG hedge stream of §1.5 over `input`
/// (*RNG hedge*): the hedge sponge (capacity `[len, tag(PROOF_RNG_V1)]`,
/// blocks as a leaf's), then lanes `D..W − 1` in order, and, once they are
/// used up, lane `W − 1` set to `1` and `P` applied to the rest of the state
/// as it is (a squeeze), lanes `D..W − 1` again.
pub fn proof_rng_stream<S: Suite>(input: &[S::F], n: usize) -> Vec<S::F> {
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    let mut state = proof_sponge::<S>(Dst::ProofRngV1, input);
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        if !out.is_empty() {
            state[w - 1] = S::F::ONE;
            S::proof_permute(&mut state);
        }
        out.extend(state[d..w - 1].iter().take(n - out.len()));
    }
    out
}

/// Elements of a block of the counter-mode bulk stream: `W − 1 − D` (7 on
/// Goldilocks, 14 on KoalaBear), the output lanes `D..W − 1`.
pub const fn proof_rng_ctr_block<S: Suite>() -> usize {
    S::WIDTH - 1 - S::DIGEST_LEN
}

/// Blocks `first, first + 1, …, first + n − 1` of the counter-mode bulk
/// stream of §1.5 (`PROOF_RNG_CTR_V1`) keyed by `key` (`D` elements),
/// concatenated: block `i` is `P2(x)[D..W − 1]` with
/// `x = [i] ‖ tag(PROOF_RNG_CTR_V1) ‖ key ‖ 0^{W − 2D − 1} ‖ [1]`, `P2` the
/// Poseidon2 permutation of the suite's field and width
/// ([`Suite::poseidon2_permute`], in every suite). Panics unless `key` has
/// `D` elements and every block index is below `p`.
pub fn proof_rng_ctr_stream<S: Suite>(key: &[S::F], first: u64, n: usize) -> Vec<S::F> {
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    assert_eq!(key.len(), d, "counter-mode key: D elements");
    assert!(
        first.saturating_add(n as u64) <= S::F::ORDER_U64,
        "counter-mode block index below p"
    );
    let tag = crate::dst_tag::<S>(Dst::ProofRngCtrV1);
    let mut out = Vec::with_capacity(n * proof_rng_ctr_block::<S>());
    for i in first..first + n as u64 {
        let mut x = vec![S::F::ZERO; w];
        x[0] = S::F::from_u64(i);
        x[1..d].copy_from_slice(&tag);
        x[d..2 * d].copy_from_slice(key);
        x[w - 1] = S::F::ONE;
        S::poseidon2_permute(&mut x);
        out.extend_from_slice(&x[d..w - 1]);
    }
    out
}

/// The Merkle-node compression of §1.5: Jive_2 (§1.4) on
/// `x = l ‖ r ‖ 1 ‖ 0^{W−2D−1}`, output `i < D` is
/// `(x + P(x))[i] + (x + P(x))[D + i]`. Panics unless both digests have `D`
/// elements.
pub fn proof_compress<S: Suite>(l: &Digest<S::F>, r: &Digest<S::F>) -> Digest<S::F> {
    let d = S::DIGEST_LEN;
    assert!(
        l.0.len() == d && r.0.len() == d,
        "proof_compress: digests must have DIGEST_LEN elements"
    );
    let mut x = vec![S::F::ZERO; S::WIDTH];
    x[..d].copy_from_slice(&l.0);
    x[d..2 * d].copy_from_slice(&r.0);
    x[2 * d] = S::F::ONE;
    let mut y = x.clone();
    S::proof_permute(&mut y);
    Digest((0..d).map(|i| x[i] + y[i] + x[d + i] + y[d + i]).collect())
}

/// The Fiat–Shamir transcript of §1.5 (*Transcript (duplex)*): capacity
/// `[0, tag(PROOF_TRANSCRIPT_V1)]`, observations queued and written over the
/// rate (lanes `D..D + m`, the rest of `D..W − 1` zeroed), lane `W − 1` set
/// to `1` before each permutation, samples read from lanes `D..W − 1` in
/// order.
#[derive(Clone, Debug)]
pub struct ProofTranscript<S: Suite> {
    state: Vec<S::F>,
    input: Vec<S::F>,
    output: VecDeque<S::F>,
}

impl<S: Suite> ProofTranscript<S> {
    /// A transcript that has observed `binding` (spec §2.6 O6, items 1–5).
    pub fn new(binding: &[S::F]) -> Self {
        let mut state = vec![S::F::ZERO; S::WIDTH];
        state[1..S::DIGEST_LEN].copy_from_slice(&crate::dst_tag::<S>(Dst::ProofTranscriptV1));
        let mut t = Self {
            state,
            input: Vec::new(),
            output: VecDeque::new(),
        };
        for &x in binding {
            t.observe(x);
        }
        t
    }

    /// The duplex step: write the queued input (if any) over the rate, set
    /// lane `W − 1` to `1`, permute, refill the output queue.
    fn duplex(&mut self) {
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        if !self.input.is_empty() {
            self.state[d..w - 1].fill(S::F::ZERO);
            self.state[d..d + self.input.len()].copy_from_slice(&self.input);
            self.input.clear();
        }
        self.state[w - 1] = S::F::ONE;
        S::proof_permute(&mut self.state);
        self.output.clear();
        self.output.extend(&self.state[d..w - 1]);
    }

    /// Observes one base element.
    pub fn observe(&mut self, x: S::F) {
        self.output.clear();
        self.input.push(x);
        if self.input.len() == proof_rate::<S>() {
            self.duplex();
        }
    }

    /// Observes an element of an extension (its coefficients in Plonky3's
    /// basis order).
    pub fn observe_ext<EF: BasedVectorSpace<S::F>>(&mut self, x: &EF) {
        for &c in x.as_basis_coefficients_slice() {
            self.observe(c);
        }
    }

    /// Samples one base element.
    pub fn sample(&mut self) -> S::F {
        if !self.input.is_empty() || self.output.is_empty() {
            self.duplex();
        }
        self.output.pop_front().expect("output after a duplex")
    }

    /// Samples an extension element: one base sample per coefficient.
    pub fn sample_ext<EF: BasedVectorSpace<S::F>>(&mut self) -> EF {
        EF::from_basis_coefficients_fn(|_| self.sample())
    }

    /// Samples `bits` bits: the low bits of one base sample.
    ///
    /// # Panics
    ///
    /// If `2^bits ≥ p`, and on KoalaBear if `bits > 24` (`p = 127·2^24 + 1`:
    /// more low bits of a uniform element are not uniform up to `1/p`, spec
    /// §1.5).
    pub fn sample_bits(&mut self, bits: usize) -> usize {
        assert!(
            S::F::ORDER_U64 > u32::MAX as u64 || bits <= 24,
            "sample_bits: {bits} bits on KoalaBear: at most 24"
        );
        assert!(bits < usize::BITS as usize && (1u64 << bits) < S::F::ORDER_U64);
        (self.sample().as_canonical_u64() & ((1u64 << bits) - 1)) as usize
    }

    /// The proof-of-work check of `bits` bits on `witness`: at `bits = 0`
    /// nothing is observed or sampled and only `0` passes; otherwise observe
    /// `witness`, then `bits` sampled bits must be zero.
    pub fn check_witness(&mut self, bits: usize, witness: S::F) -> bool {
        if bits == 0 {
            return witness == S::F::ZERO;
        }
        self.observe(witness);
        self.sample_bits(bits) == 0
    }

    /// What the proof-of-work check of a witness `w` computes (`bits ≥ 1`):
    /// the state it permutes, the queued input written over the rate (the
    /// rest of lanes `D..W − 1` zero) and lane `W − 1` set to `1`, and the
    /// lane `w` takes, `D + |queued input|`. The check passes iff lane `D`
    /// of the permuted state, with `w` in that lane, has its low `bits`
    /// bits zero: observing `w` fills at most the rate, and the sample that
    /// follows reads the first output of one permutation either way. A
    /// grinding search builds the state once and permutes candidates
    /// (packed, in parallel) with no transcript of its own.
    pub fn pow_state(&self) -> (Vec<S::F>, usize) {
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let mut state = self.state.clone();
        state[d..w - 1].fill(S::F::ZERO);
        state[d..d + self.input.len()].copy_from_slice(&self.input);
        state[w - 1] = S::F::ONE;
        (state, d + self.input.len())
    }

    /// The smallest passing proof-of-work witness of `bits` bits (`0` at
    /// `bits = 0`), with the transcript advanced past its check.
    pub fn grind(&mut self, bits: usize) -> S::F {
        let witness = (0..S::F::ORDER_U64)
            .map(S::F::from_u64)
            .find(|&w| self.clone().check_witness(bits, w))
            .expect("a proof-of-work witness exists");
        assert!(self.check_witness(bits, witness));
        witness
    }
}
