//! Tests of prover A's proof hash and transcript (spec §1.5) on the six
//! suites (on the mixed ones, Poseidon2's).
//!
//! - The Plonky3 types match the native reference of `pq-primitives`:
//!   leaves (`leaf_matches_native`), nodes (`node_matches_native`), packed
//!   and scalar alike (the packed tests at the target's packing width,
//!   above 1 with SIMD target features), and the transcript on random
//!   sequences of observations, samples and proofs of work
//!   (`transcript_matches_native`).
//! - An instrumented permutation records every permutation input: lane
//!   `W − 1` is `1` before every proof-sponge permutation (absorbs,
//!   squeezes and proofs of work each checked), lane `2D` is `1`
//!   and lanes `2D + 1..W` zero in every node, the leaf capacity is
//!   `[len, tag(PROOF_LEAF_V1)]` and the transcript's
//!   `[0, tag(PROOF_TRANSCRIPT_V1)]`; a proof of work of `0` bits touches
//!   nothing and accepts only the witness `0`.
//! - `config_matches_design`: width, digest, capacity, rate
//!   `R − 1` and the reserved and zero lanes per suite, at the type level.
//! - With real proofs (release builds only), under a non-ZK and a hiding
//!   configuration built from these types:
//!   - `disjoint_from_statement_inputs`: no permutation input of the proof
//!     hash, on proofs of ZKTransfer, PoL and PoQ, has the shape of a
//!     statement input (S1, S2, J of §1.5);
//!   - `prover_verifier_transcripts_equal`: the recorded
//!     challenger operations of a prove and of its verify are identical,
//!     with proof of work at every site, one of them at `0` bits;
//!   - `nonzero_witness_rejected_at_zero_bits`: a proof whose out-of-domain
//!     or lookup proof-of-work witness (`0` bits) is `1` is rejected;
//!   - `nonzero_fri_witness_rejected_at_zero_bits`: likewise the FRI batch,
//!     commit (each round) and query witnesses.

use std::any::TypeId;
use std::fmt::Debug;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use p3_batch_stark::Val;
use p3_challenger::{CanObserve, CanSample, CanSampleBits, FieldChallenger, GrindingChallenger};
use p3_commit::{ExtensionMmcs, Mmcs, Pcs};
use p3_dft::Radix2DitParallel;
use p3_field::{BasedVectorSpace, Field, PackedValue, PrimeCharacteristicRing, PrimeField64};
use p3_fri::{FriParameters, FriProof, HidingFriPcs, TwoAdicFriPcs};
use p3_merkle_tree::{MerkleTreeHidingMmcs, MerkleTreeMmcs};
use p3_symmetric::{
    CryptographicHasher, CryptographicPermutation, MerkleCap, Permutation,
    PseudoCompressionFunction,
};
use p3_uni_stark::{StarkConfig, StarkGenericConfig};
use pq_air::AirSuite;
use pq_air::config::{GlChallenge, KbChallenge, SuitePermutation};
use pq_circuit::statements::pol::PreparedPol;
use pq_circuit::statements::poq::PreparedPoq;
use pq_circuit::statements::transfer::PreparedTransfer;
use pq_circuit::{Circuit, CircuitBuilder, CircuitConfig, Proof, Wire};
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, MerklePath, ProofTranscript, Suite,
    dst_tag, path_root, proof_compress, proof_leaf_hash,
};
use pq_prover::{ProofChallenger, ProofCompression, ProofHashTypes, ProofLeafHasher};
use pq_statements::vectors::read_vectors;
use rand::rngs::{SmallRng, StdRng};
use rand::{RngExt, SeedableRng};

// ---------------------------------------------------------------------------
// Instrumentation

/// Receives every permutation input (one call per packed lane).
type Sink<F> = Arc<dyn Fn(&[F]) + Send + Sync>;

/// The suite permutation, with every input passed to a sink first.
struct Recorder<S: Suite> {
    sink: Sink<S::F>,
}

impl<S: Suite> Clone for Recorder<S> {
    fn clone(&self) -> Self {
        Self {
            sink: self.sink.clone(),
        }
    }
}

impl<S: Suite, PV: PackedValue<Value = S::F>, const W: usize> Permutation<[PV; W]> for Recorder<S> {
    fn permute_mut(&self, state: &mut [PV; W]) {
        for lane in 0..PV::WIDTH {
            let x: Vec<S::F> = state.iter().map(|p| p.as_slice()[lane]).collect();
            (self.sink)(&x);
        }
        SuitePermutation::<S>::new().permute_mut(state);
    }
}

impl<S: Suite, PV: PackedValue<Value = S::F>, const W: usize> CryptographicPermutation<[PV; W]>
    for Recorder<S>
{
}

/// The permutation inputs a recorder stored.
type Inputs<F> = Arc<Mutex<Vec<Vec<F>>>>;

/// A recorder that stores every input, and the store.
fn recorder<S: Suite>() -> (Recorder<S>, Inputs<S::F>) {
    let log = Arc::new(Mutex::new(Vec::new()));
    let sink_log = log.clone();
    let sink: Sink<S::F> = Arc::new(move |x: &[S::F]| sink_log.lock().unwrap().push(x.to_vec()));
    (Recorder { sink }, log)
}

fn take<T>(log: &Mutex<Vec<T>>) -> Vec<T> {
    std::mem::take(&mut *log.lock().unwrap())
}

fn random_elems<S: Suite>(rng: &mut SmallRng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
        .collect()
}

type Packed<S> = <<S as Suite>::F as Field>::Packing;

/// The width of the field's packing for this target's vector features
/// (`pq_air::costs::target_packing_width`): the packed tests below run at
/// that width.
fn target_packing_width<S: Suite>() -> usize {
    pq_air::costs::target_packing_width::<S::F>()
}

/// `R − 1`.
const fn rate(w: usize, d: usize) -> usize {
    w - d - 1
}

// ---------------------------------------------------------------------------
// Against the native reference

fn leaf_matches_native<S: Suite, const W: usize, const D: usize>() {
    let mut rng = SmallRng::seed_from_u64(1);
    let hasher = ProofLeafHasher::<S, W, D>::new();
    let r = rate(W, D);
    for n in [0, 1, r - 1, r, r + 1, 2 * r, 5 * r + 3] {
        let x = random_elems::<S>(&mut rng, n);
        let got: [S::F; D] = hasher.hash_slice(&x);
        assert_eq!(got.to_vec(), proof_leaf_hash::<S>(&x).0, "len {n}");
        // The iterator path collects the same input.
        let got_iter: [S::F; D] = hasher.hash_iter(x.iter().copied());
        assert_eq!(got_iter, got);
    }
}

fn leaf_packed_matches_scalar<S: Suite, const W: usize, const D: usize>() {
    let mut rng = SmallRng::seed_from_u64(2);
    let hasher = ProofLeafHasher::<S, W, D>::new();
    let lanes = Packed::<S>::WIDTH;
    assert_eq!(lanes, target_packing_width::<S>(), "{}", S::NAME);
    eprintln!("{}: leaf packed at width {lanes}", S::NAME);
    for n in [0, 1, rate(W, D) + 2, 3 * rate(W, D)] {
        let rows: Vec<Vec<S::F>> = (0..lanes).map(|_| random_elems::<S>(&mut rng, n)).collect();
        let packed: Vec<Packed<S>> = (0..n)
            .map(|i| Packed::<S>::from_fn(|lane| rows[lane][i]))
            .collect();
        let out: [Packed<S>; D] = hasher.hash_slice(&packed);
        for (lane, row) in rows.iter().enumerate() {
            let scalar: [S::F; D] = hasher.hash_slice(row);
            let got: Vec<S::F> = out.iter().map(|p| p.as_slice()[lane]).collect();
            assert_eq!(got, scalar.to_vec(), "len {n}, lane {lane}");
        }
    }
}

fn node_matches_native<S: Suite, const W: usize, const D: usize>() {
    let mut rng = SmallRng::seed_from_u64(3);
    let c = ProofCompression::<S, W, D>::new();
    for _ in 0..8 {
        let l: [S::F; D] = random_elems::<S>(&mut rng, D).try_into().unwrap();
        let r: [S::F; D] = random_elems::<S>(&mut rng, D).try_into().unwrap();
        let got = c.compress([l, r]);
        let native = proof_compress::<S>(&Digest(l.to_vec()), &Digest(r.to_vec()));
        assert_eq!(got.to_vec(), native.0);
    }
}

fn node_packed_matches_scalar<S: Suite, const W: usize, const D: usize>() {
    let mut rng = SmallRng::seed_from_u64(4);
    let c = ProofCompression::<S, W, D>::new();
    let lanes = Packed::<S>::WIDTH;
    assert_eq!(lanes, target_packing_width::<S>(), "{}", S::NAME);
    eprintln!("{}: node packed at width {lanes}", S::NAME);
    let ls: Vec<Vec<S::F>> = (0..lanes).map(|_| random_elems::<S>(&mut rng, D)).collect();
    let rs: Vec<Vec<S::F>> = (0..lanes).map(|_| random_elems::<S>(&mut rng, D)).collect();
    let pl: [Packed<S>; D] = core::array::from_fn(|i| Packed::<S>::from_fn(|k| ls[k][i]));
    let pr: [Packed<S>; D] = core::array::from_fn(|i| Packed::<S>::from_fn(|k| rs[k][i]));
    let out = c.compress([pl, pr]);
    for k in 0..lanes {
        let scalar = c.compress([
            ls[k].clone().try_into().unwrap(),
            rs[k].clone().try_into().unwrap(),
        ]);
        let got: Vec<S::F> = out.iter().map(|p| p.as_slice()[k]).collect();
        assert_eq!(got, scalar.to_vec(), "lane {k}");
    }
}

/// Random sequences of observations (base, extension, Merkle caps),
/// samples (base, extension, bits) and proofs of work (grind and check,
/// `0` bits included): every output equal to the native transcript's.
fn transcript_matches_native<S: Suite, EF, const W: usize, const D: usize>()
where
    EF: BasedVectorSpace<S::F> + PartialEq + Debug + Copy,
{
    let mut rng = SmallRng::seed_from_u64(5);
    for run in 0..16 {
        let n = rng.random_range(0..3 * W);
        let binding = random_elems::<S>(&mut rng, n);
        let mut ch = ProofChallenger::<S, W, D>::new(&binding);
        let mut native = ProofTranscript::<S>::new(&binding);
        for step in 0..60 {
            let ctx = format!("run {run}, step {step}");
            match rng.random_range(0..8) {
                0 => {
                    let x = random_elems::<S>(&mut rng, 1)[0];
                    ch.observe(x);
                    native.observe(x);
                }
                1 => {
                    let a: S::F = ch.sample();
                    assert_eq!(a, native.sample(), "{ctx}");
                }
                2 => {
                    let a: EF = ch.sample_algebra_element();
                    assert_eq!(a, native.sample_ext::<EF>(), "{ctx}");
                }
                3 => {
                    let bits = rng.random_range(0..=20);
                    assert_eq!(ch.sample_bits(bits), native.sample_bits(bits), "{ctx}");
                }
                4 => {
                    let bits = rng.random_range(0..=6);
                    assert_eq!(ch.grind(bits), native.grind(bits), "{ctx}");
                }
                5 => {
                    let bits = rng.random_range(0..=3);
                    let w = S::F::from_u64(rng.random_range(0..4));
                    assert_eq!(
                        ch.check_witness(bits, w),
                        native.check_witness(bits, w),
                        "{ctx}"
                    );
                }
                6 => {
                    let roots: Vec<[S::F; D]> = (0..rng.random_range(1..=2))
                        .map(|_| random_elems::<S>(&mut rng, D).try_into().unwrap())
                        .collect();
                    for root in &roots {
                        for &x in root {
                            native.observe(x);
                        }
                    }
                    ch.observe(MerkleCap::<S::F, [S::F; D]>::new(roots));
                }
                _ => {
                    let x: EF =
                        EF::from_basis_coefficients_fn(|_| random_elems::<S>(&mut rng, 1)[0]);
                    ch.observe_algebra_element(x);
                    native.observe_ext(&x);
                }
            }
        }
        let a: S::F = ch.sample();
        assert_eq!(a, native.sample(), "run {run}, end");
    }
}

// ---------------------------------------------------------------------------
// Instrumented

/// Every recorded input has `1` in lane `W − 1`; there is at least one.
fn assert_lane_w_minus_1<F: PrimeCharacteristicRing + PartialEq + Debug>(
    inputs: &[Vec<F>],
    w: usize,
    what: &str,
) {
    assert!(!inputs.is_empty(), "{what}: no permutation recorded");
    for x in inputs {
        assert_eq!(x.len(), w, "{what}");
        assert_eq!(x[w - 1], F::ONE, "{what}: {x:?}");
    }
}

/// Lane `W − 1` is `1` before every permutation of the proof sponges, each
/// kind of permutation checked on its own: leaf absorptions (scalar and
/// packed), transcript absorptions (a full queue), squeezes (samples past
/// the output queue, the rate left as the last output), and proofs of work
/// (the packed search of `grind`, then `check_witness`).
fn lane_w_minus_1_is_one_before_every_permutation<S: Suite, const W: usize, const D: usize>() {
    let mut rng = SmallRng::seed_from_u64(6);
    let (rec, log) = recorder::<S>();
    let r = rate(W, D);

    let hasher = ProofLeafHasher::<S, W, D, _>::with_permutation(rec.clone());
    for n in 0..3 * r + 2 {
        let x = random_elems::<S>(&mut rng, n);
        let _: [S::F; D] = hasher.hash_slice(&x);
        let packed: Vec<Packed<S>> = x.iter().map(|&e| Packed::<S>::from(e)).collect();
        let _: [Packed<S>; D] = hasher.hash_slice(&packed);
    }
    assert_lane_w_minus_1(&take(&log), W, "leaf");

    let mut ch = ProofChallenger::<S, W, D, _>::with_permutation(rec, &[]);
    for x in random_elems::<S>(&mut rng, 3 * r) {
        ch.observe(x);
    }
    let absorbs = take(&log);
    assert_eq!(absorbs.len(), 3, "a duplex per full queue");
    assert_lane_w_minus_1(&absorbs, W, "absorb");

    // The input queue is empty and the output queue full (the last absorb):
    // the first `r` samples read it, the next `2r + 1` squeeze three times.
    for _ in 0..3 * r + 1 {
        let _: S::F = ch.sample();
    }
    let squeezes = take(&log);
    assert_eq!(squeezes.len(), 3, "squeezes");
    assert_lane_w_minus_1(&squeezes, W, "squeeze");

    for bits in [1, 4, 7] {
        ch.observe(S::F::from_u64(bits as u64));
        let _ = take(&log);
        let w = ch.clone().grind(bits);
        let search = take(&log);
        assert!(
            search.len() >= Packed::<S>::WIDTH,
            "grind {bits}: a packed batch at least"
        );
        assert_lane_w_minus_1(&search, W, "grind");
        assert!(ch.check_witness(bits, w));
        assert_lane_w_minus_1(&take(&log), W, "check_witness");
    }
}

fn node_lane_2d_is_one<S: Suite, const W: usize, const D: usize>() {
    let mut rng = SmallRng::seed_from_u64(7);
    let (rec, log) = recorder::<S>();
    let c = ProofCompression::<S, W, D, _>::with_permutation(rec);
    for _ in 0..4 {
        let l = random_elems::<S>(&mut rng, D);
        let r = random_elems::<S>(&mut rng, D);
        let _ = c.compress([l.clone().try_into().unwrap(), r.clone().try_into().unwrap()]);
        let pl: [Packed<S>; D] = core::array::from_fn(|i| Packed::<S>::from(l[i]));
        let pr: [Packed<S>; D] = core::array::from_fn(|i| Packed::<S>::from(r[i]));
        let _ = c.compress([pl, pr]);
        let inputs = take(&log);
        assert_eq!(inputs.len(), 1 + Packed::<S>::WIDTH);
        for x in inputs {
            assert_eq!(x[..D], l[..]);
            assert_eq!(x[D..2 * D], r[..]);
            assert_eq!(x[2 * D], S::F::ONE);
            assert!(x[2 * D + 1..].iter().all(|v| *v == S::F::ZERO), "{x:?}");
        }
    }
}

/// Every leaf permutation input: capacity `[len, tag(PROOF_LEAF_V1)]` on the
/// first block, the data on lanes `D..W − 1` (zero-filled), one
/// permutation per block of `R − 1` (one for the empty input).
fn leaf_capacity_tag<S: Suite, const W: usize, const D: usize>() {
    let mut rng = SmallRng::seed_from_u64(8);
    let (rec, log) = recorder::<S>();
    let hasher = ProofLeafHasher::<S, W, D, _>::with_permutation(rec);
    let tag = dst_tag::<S>(Dst::ProofLeafV1);
    let r = rate(W, D);
    for n in [0, 1, r, r + 1, 3 * r] {
        let x = random_elems::<S>(&mut rng, n);
        let _: [S::F; D] = hasher.hash_slice(&x);
        let inputs = take(&log);
        assert_eq!(inputs.len(), n.div_ceil(r).max(1), "len {n}");
        assert_eq!(inputs[0][0], S::F::from_usize(n));
        assert_eq!(inputs[0][1..D], tag[..]);
        for (b, input) in inputs.iter().enumerate() {
            for lane in 0..r {
                let expected = x.get(b * r + lane).copied().unwrap_or(S::F::ZERO);
                assert_eq!(input[D + lane], expected, "len {n}, block {b}, lane {lane}");
            }
        }
    }
}

/// The transcript's first permutation input: capacity
/// `[0, tag(PROOF_TRANSCRIPT_V1)]`, the binding over the rate.
fn transcript_capacity_tag<S: Suite, const W: usize, const D: usize>() {
    let (rec, log) = recorder::<S>();
    let tag = dst_tag::<S>(Dst::ProofTranscriptV1);
    for binding in [vec![], vec![S::F::TWO; 3]] {
        let mut ch = ProofChallenger::<S, W, D, _>::with_permutation(rec.clone(), &binding);
        let _: S::F = ch.sample();
        let inputs = take(&log);
        assert_eq!(inputs.len(), 1);
        let x = &inputs[0];
        assert_eq!(x[0], S::F::ZERO);
        assert_eq!(x[1..D], tag[..]);
        assert_eq!(x[D..D + binding.len()], binding[..]);
        assert!(x[D + binding.len()..W - 1].iter().all(|v| *v == S::F::ZERO));
    }
}

/// A bit sample (a query index, a proof of work) has at most 24 bits on
/// KoalaBear, where more low bits of an element are not uniform up to `1/p`;
/// on Goldilocks any `b` with `2^b < p` is allowed.
#[test]
fn koalabear_bit_samples_are_capped() {
    let kb = |bits: usize| {
        std::panic::catch_unwind(|| ProofChallenger::<KbP2, 24, 9>::new(&[]).sample_bits(bits))
            .map_err(|e| *e.downcast::<String>().expect("a message"))
    };
    assert!(kb(24).is_ok());
    let message = kb(25).expect_err("25 bits");
    assert!(
        message.contains("25 bits on KoalaBear: at most 24"),
        "{message}"
    );
    ProofChallenger::<GlP2, 12, 4>::new(&[]).sample_bits(57);
}

/// `g = 0`: `grind` returns `0` with no permutation and no change of state,
/// and `check_witness` accepts only `0`, absorbing nothing.
fn pow_zero_bits<S: Suite, const W: usize, const D: usize>() {
    let (rec, log) = recorder::<S>();
    let ch = ProofChallenger::<S, W, D, _>::with_permutation(rec, &[S::F::ONE, S::F::TWO]);
    let mut a = ch.clone();
    assert_eq!(a.grind(0), S::F::ZERO);
    assert!(a.clone().check_witness(0, S::F::ZERO));
    assert!(!a.clone().check_witness(0, S::F::ONE));
    assert!(!a.clone().check_witness(0, S::F::NEG_ONE));
    assert!(take(&log).is_empty());
    let mut b = ch.clone();
    assert!(b.check_witness(0, S::F::ZERO));
    let (x, y): (S::F, S::F) = (a.sample(), ch.clone().sample());
    assert_eq!(x, y);
    let z: S::F = b.sample();
    assert_eq!(z, y);
}

// ---------------------------------------------------------------------------
// Type level: the design's sizes

struct Design {
    width: usize,
    digest: usize,
    rate: usize,
    zero_lanes: usize,
}

const GL: Design = Design {
    width: 12,
    digest: 4,
    rate: 7,
    zero_lanes: 3,
};
const KB: Design = Design {
    width: 24,
    digest: 9,
    rate: 14,
    zero_lanes: 5,
};

fn config_matches_design<S: ProofHashTypes, const W: usize, const D: usize>(design: Design) {
    assert_eq!(
        TypeId::of::<S::LeafHasher>(),
        TypeId::of::<ProofLeafHasher<S, W, D, SuitePermutation<S>>>()
    );
    assert_eq!(
        TypeId::of::<S::Compression>(),
        TypeId::of::<ProofCompression<S, W, D, SuitePermutation<S>>>()
    );
    assert_eq!(
        TypeId::of::<S::Challenger>(),
        TypeId::of::<ProofChallenger<S, W, D, SuitePermutation<S>>>()
    );
    assert_eq!((W, D), (S::WIDTH, S::DIGEST_LEN));

    type H<S, const W: usize, const D: usize> = ProofLeafHasher<S, W, D>;
    assert_eq!(H::<S, W, D>::WIDTH, design.width);
    assert_eq!(H::<S, W, D>::DIGEST, design.digest);
    assert_eq!(H::<S, W, D>::CAPACITY, design.digest);
    assert_eq!(H::<S, W, D>::RATE, design.rate);
    assert_eq!(H::<S, W, D>::RESERVED_LANE, design.width - 1);

    type C<S, const W: usize, const D: usize> = ProofCompression<S, W, D>;
    assert_eq!(C::<S, W, D>::WIDTH, design.width);
    assert_eq!(C::<S, W, D>::DIGEST, design.digest);
    assert_eq!(C::<S, W, D>::RESERVED_LANE, 2 * design.digest);
    assert_eq!(C::<S, W, D>::ZERO_LANES, design.zero_lanes);

    type T<S, const W: usize, const D: usize> = ProofChallenger<S, W, D>;
    assert_eq!(T::<S, W, D>::WIDTH, design.width);
    assert_eq!(T::<S, W, D>::CAPACITY, design.digest);
    assert_eq!(T::<S, W, D>::RATE, design.rate);
    assert_eq!(T::<S, W, D>::RESERVED_LANE, design.width - 1);

    // The constructors of the suite build these types.
    let _: S::LeafHasher = S::leaf_hasher();
    let _: S::Compression = S::compression();
    let _: S::Challenger = S::challenger(&[]);
}

// ---------------------------------------------------------------------------
// Proofs (release builds only)

/// Proof of work at the five sites, `[lookup, ood, batch, commit, query]`.
type PowBits = [usize; 5];

/// Every site but the out-of-domain one grinds; it is at `0` bits.
const POW_A: PowBits = [2, 0, 1, 1, 8];
/// The out-of-domain site grinds; the others are at `0` bits.
const POW_B: PowBits = [0, 3, 0, 0, 0];

fn fri_params<M>(mmcs: M, pow: PowBits) -> FriParameters<M> {
    FriParameters {
        log_blowup: 3,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: 12,
        batch_proof_of_work_bits: pow[2],
        commit_proof_of_work_bits: pow[3],
        query_proof_of_work_bits: pow[4],
        mmcs,
    }
}

/// One challenger operation, as Plonky3 calls it.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Op<F> {
    Observe(F),
    ObserveCap(Vec<Vec<F>>),
    /// A sample: its base coefficients.
    Sample(Vec<F>),
    SampleBits(usize, usize),
    /// A proof of work: bits, witness, accepted.
    Pow(usize, F, bool),
}

/// A challenger that logs every operation to a shared record.
#[derive(Clone)]
struct Logged<F, C> {
    inner: C,
    log: Arc<Mutex<Vec<Op<F>>>>,
}

impl<F, C> Logged<F, C> {
    fn push(&self, op: Op<F>) {
        self.log.lock().unwrap().push(op);
    }
}

impl<F: Copy, C: CanObserve<F>> CanObserve<F> for Logged<F, C> {
    fn observe(&mut self, value: F) {
        self.push(Op::Observe(value));
        self.inner.observe(value);
    }
}

impl<F: Copy, C, const N: usize> CanObserve<MerkleCap<F, [F; N]>> for Logged<F, C>
where
    C: CanObserve<MerkleCap<F, [F; N]>>,
{
    fn observe(&mut self, cap: MerkleCap<F, [F; N]>) {
        self.push(Op::ObserveCap(
            cap.roots().iter().map(|d| d.to_vec()).collect(),
        ));
        self.inner.observe(cap);
    }
}

impl<F: Field, EF: BasedVectorSpace<F>, C: CanSample<EF>> CanSample<EF> for Logged<F, C> {
    fn sample(&mut self) -> EF {
        let x = self.inner.sample();
        self.push(Op::Sample(x.as_basis_coefficients_slice().to_vec()));
        x
    }
}

impl<F, C: CanSampleBits<usize>> CanSampleBits<usize> for Logged<F, C> {
    fn sample_bits(&mut self, bits: usize) -> usize {
        let x = self.inner.sample_bits(bits);
        self.push(Op::SampleBits(bits, x));
        x
    }
}

impl<F: Field, C: FieldChallenger<F>> FieldChallenger<F> for Logged<F, C> where Logged<F, C>: Sync {}

impl<F: Field, C: GrindingChallenger<Witness = F> + CanObserve<F>> GrindingChallenger
    for Logged<F, C>
{
    type Witness = F;

    fn grind(&mut self, bits: usize) -> F {
        let w = self.inner.grind(bits);
        self.push(Op::Pow(bits, w, true));
        w
    }

    fn check_witness(&mut self, bits: usize, witness: F) -> bool {
        let ok = self.inner.check_witness(bits, witness);
        self.push(Op::Pow(bits, witness, ok));
        ok
    }
}

/// The smoke circuit: `leaf = hash(KDF, sk)`, a 2-level Merkle path from
/// it, its root the public values (preprocessed columns, the wire bus,
/// periodic columns, ports). Returns the circuit, publics and witness.
fn hash_path<S: AirSuite>() -> (Circuit<S>, Vec<S::F>, Vec<S::F>) {
    const DEPTH: usize = 2;
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let root_pub = b.public(d);
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let siblings: Vec<Vec<Wire>> = (0..DEPTH)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..DEPTH).map(|_| b.witness()).collect();
    b.assert_bool(bits[0]);
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    for (&p, &r) in root_pub.iter().zip(&root.digest) {
        b.assert_eq(p, r);
    }
    let circuit = b.build();

    let elems = |from: u64, n: u64| (from..from + n).map(S::F::from_u64).collect::<Vec<_>>();
    let sk_values = elems(11, S::SECRET_LEN as u64);
    let path = MerklePath {
        nodes: (0..DEPTH as u64)
            .map(|i| Digest(elems(100 * (i + 1), d as u64)))
            .collect(),
        selectors: vec![true, false],
    };
    let publics = path_root::<S>(&S::hash(Dst::Kdf, &sk_values), &path).0;
    let mut witness = sk_values;
    for node in &path.nodes {
        witness.extend_from_slice(&node.0);
    }
    witness.extend(path.selectors.iter().map(|&bit| S::F::from_bool(bit)));
    (circuit, publics, witness)
}

/// Prove and verify the smoke circuit under `config` (whose challenger logs
/// to `log`): the prover's and the verifier's operation records are equal,
/// and every proof of work of the record was accepted.
fn transcripts_equal<S: AirSuite, SC: CircuitConfig<S>>(
    config: &SC,
    log: &Mutex<Vec<Op<S::F>>>,
    pow: PowBits,
) {
    let (circuit, publics, witness) = hash_path::<S>();
    let data = circuit.setup(config).expect("setup");
    take(log);
    let proof = circuit
        .prove_with(config, &data, &publics, &witness)
        .expect("prove");
    let prover = take(log);
    circuit
        .verify_with(config, &data.common, &publics, &proof)
        .expect("verify");
    let verifier = take(log);
    assert!(!prover.is_empty());
    assert_eq!(prover.len(), verifier.len(), "operation counts");
    for (i, (p, v)) in prover.iter().zip(&verifier).enumerate() {
        assert_eq!(p, v, "operation {i}");
    }
    let pows: Vec<(usize, S::F)> = prover
        .iter()
        .filter_map(|op| match *op {
            Op::Pow(bits, w, ok) => {
                assert!(ok);
                Some((bits, w))
            }
            _ => None,
        })
        .collect();
    // Plonky3 runs the lookup and out-of-domain steps at every difficulty
    // (the smoke circuit has lookups), the FRI batch, commit and query steps
    // only at a positive one.
    assert!(pows.len() >= 2, "{pows:?}");
    for &(bits, w) in &pows {
        if bits == 0 {
            assert_eq!(w, S::F::ZERO);
        }
    }
    for bits in pow.into_iter().filter(|&b| b > 0) {
        assert!(
            pows.iter().any(|&(b, _)| b == bits),
            "{bits} bits: {pows:?}"
        );
    }
}

/// Proofs of the smoke circuit carrying a witness of `1` at a `0`-bit site
/// carried in the proof: rejected (spec §1.5, `g = 0`). Under `pow` with
/// the out-of-domain site at `0` bits the out-of-domain witness is changed,
/// with the lookup site at `0` bits the lookup witness. Plonky3's batch
/// verifier pins both to `0` itself (`batch-stark/src/transcript.rs`,
/// `ood_phase`, `lookup_phase`); `pow_zero_bits` tests the challenger's own
/// rule, which also covers any other caller of `check_witness`.
fn nonzero_witness_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC, pow: PowBits) {
    let (circuit, publics, witness) = hash_path::<S>();
    let data = circuit.setup(config).expect("setup");
    let mut proof = circuit
        .prove_with(config, &data, &publics, &witness)
        .expect("prove");
    circuit
        .verify_with(config, &data.common, &publics, &proof)
        .expect("honest proof verifies");
    let mut tampered = 0;
    if pow[1] == 0 {
        assert_eq!(proof.ood_pow_witness, Val::<SC>::ZERO);
        proof.ood_pow_witness = Val::<SC>::ONE;
        assert!(
            circuit
                .verify_with(config, &data.common, &publics, &proof)
                .is_err()
        );
        proof.ood_pow_witness = Val::<SC>::ZERO;
        tampered += 1;
    }
    if pow[0] == 0 {
        assert_eq!(proof.lookup_pow_witness, Some(Val::<SC>::ZERO));
        proof.lookup_pow_witness = Some(Val::<SC>::ONE);
        assert!(
            circuit
                .verify_with(config, &data.common, &publics, &proof)
                .is_err()
        );
        proof.lookup_pow_witness = Some(Val::<SC>::ZERO);
        tampered += 1;
    }
    assert_eq!(tampered, 1);
}

/// The proof-of-work witnesses of a FRI proof, `(batch, commit, query)`:
/// the PCS proof itself (`TwoAdicFriPcs`) or its second item (`HidingFriPcs`).
trait FriPow<F> {
    fn fri_pow(&mut self) -> (&mut F, &mut Vec<F>, &mut F);
}

impl<EF: Field, M: Mmcs<EF>, F, I> FriPow<F> for FriProof<EF, M, F, I> {
    fn fri_pow(&mut self) -> (&mut F, &mut Vec<F>, &mut F) {
        (
            &mut self.batch_pow_witness,
            &mut self.commit_pow_witnesses,
            &mut self.query_pow_witness,
        )
    }
}

impl<O, F, T: FriPow<F>> FriPow<F> for (O, T) {
    fn fri_pow(&mut self) -> (&mut F, &mut Vec<F>, &mut F) {
        self.1.fri_pow()
    }
}

type PcsProofOf<SC> = <<SC as StarkGenericConfig>::Pcs as Pcs<
    <SC as StarkGenericConfig>::Challenge,
    <SC as StarkGenericConfig>::Challenger,
>>::Proof;

/// Proofs of the smoke circuit with the FRI batch, commit and query proofs
/// of work at `0` bits (`pow`): each of these witnesses, set to `1` (every
/// commit round in turn), makes the proof fail; Plonky3's FRI verifier pins
/// them itself (`fri/src/verifier.rs`, `check_canonical_pow_witnesses`), as
/// spec §1.5 requires.
fn nonzero_fri_witness_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC, pow: PowBits)
where
    PcsProofOf<SC>: FriPow<Val<SC>>,
{
    assert_eq!(pow[2..], [0, 0, 0]);
    let (circuit, publics, witness) = hash_path::<S>();
    let data = circuit.setup(config).expect("setup");
    let mut proof = circuit
        .prove_with(config, &data, &publics, &witness)
        .expect("prove");
    circuit
        .verify_with(config, &data.common, &publics, &proof)
        .expect("honest proof verifies");
    let zero = Val::<SC>::ZERO;
    let one = Val::<SC>::ONE;
    let rounds = {
        let (batch, commit, query) = proof.opening_proof.fri_pow();
        assert_eq!((*batch, *query), (zero, zero));
        assert!(!commit.is_empty() && commit.iter().all(|w| *w == zero));
        commit.len()
    };
    let rejected = |proof: &Proof<SC>, what: &str| {
        assert!(
            circuit
                .verify_with(config, &data.common, &publics, proof)
                .is_err(),
            "{what} witness 1 accepted"
        );
    };
    *proof.opening_proof.fri_pow().0 = one;
    rejected(&proof, "batch");
    *proof.opening_proof.fri_pow().0 = zero;
    for round in 0..rounds {
        proof.opening_proof.fri_pow().1[round] = one;
        rejected(&proof, &format!("commit round {round}"));
        proof.opening_proof.fri_pow().1[round] = zero;
    }
    *proof.opening_proof.fri_pow().2 = one;
    rejected(&proof, "query");
    *proof.opening_proof.fri_pow().2 = zero;
    circuit
        .verify_with(config, &data.common, &publics, &proof)
        .expect("restored proof verifies");
}

/// Counts permutation inputs of the shape of a statement input: S1 (the
/// capacity lanes `1..D` a statement or the wallet tag), S2 (capacity
/// zero), J (lanes `2D..W` zero).
struct Shapes<F> {
    tags: Vec<Vec<F>>,
    total: AtomicU64,
    statement_like: AtomicU64,
}

impl<F: PrimeField64> Shapes<F> {
    fn new<S: Suite<F = F>>() -> Self {
        let statement_tags = Dst::ALL
            .into_iter()
            .filter(|d| {
                !matches!(
                    d,
                    Dst::ProofLeafV1
                        | Dst::ProofTranscriptV1
                        | Dst::ProofRngV1
                        | Dst::ProofRngCtrV1
                )
            })
            .map(dst_tag::<S>)
            .collect::<Vec<_>>();
        assert_eq!(statement_tags.len(), 14);
        Self {
            tags: statement_tags,
            total: AtomicU64::new(0),
            statement_like: AtomicU64::new(0),
        }
    }

    fn is_statement_input(&self, x: &[F], d: usize) -> bool {
        let s1 = self.tags.iter().any(|t| x[1..d] == t[..]);
        let s2 = x[..d].iter().all(|v| *v == F::ZERO);
        let j = x[2 * d..].iter().all(|v| *v == F::ZERO);
        s1 || s2 || j
    }

    fn record(&self, x: &[F], d: usize) {
        self.total.fetch_add(1, Ordering::Relaxed);
        if self.is_statement_input(x, d) {
            self.statement_like.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// The classifier recognises the statement inputs themselves.
fn shapes_recognise_statement_inputs<S: Suite>(shapes: &Shapes<S::F>) {
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    let mut s1 = vec![S::F::ONE; w];
    s1[0] = S::F::from_u64(5);
    s1[1..d].copy_from_slice(&dst_tag::<S>(Dst::NoteCmV1));
    let mut s2 = vec![S::F::ONE; w];
    s2[..d].fill(S::F::ZERO);
    let mut j = vec![S::F::ONE; w];
    j[2 * d..].fill(S::F::ZERO);
    for x in [s1, s2, j] {
        assert!(shapes.is_statement_input(&x, d));
    }
    let mut leaf = vec![S::F::ONE; w];
    leaf[1..d].copy_from_slice(&dst_tag::<S>(Dst::ProofLeafV1));
    assert!(!shapes.is_statement_input(&leaf, d));
}

fn vectors_dir<S: Suite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

/// Proofs of ZKTransfer, PoL and PoQ (the three roles) under `config`,
/// each verified.
fn prove_statements<S: AirSuite, SC: CircuitConfig<S> + Clone>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let t = PreparedTransfer::<S, SC>::new(config.clone()).expect("transfer setup");
    let (proof, outputs) = t
        .prove(&v.transfer.public, &v.transfer.witness)
        .expect("transfer prove");
    t.verify(&v.transfer.public, &outputs, &proof)
        .expect("transfer verify");
    let p = PreparedPol::<S, SC>::new(config.clone()).expect("pol setup");
    let (proof, outputs) = p.prove(&v.pol.public, &v.pol.witness).expect("pol prove");
    p.verify(&v.pol.public, &outputs, &proof)
        .expect("pol verify");
    let q = PreparedPoq::<S, SC>::new(config.clone()).expect("poq setup");
    for case in &v.poq {
        let (proof, key) = q.prove(&case.public, &case.witness).expect("poq prove");
        q.verify(&case.public, &key, &proof).expect("poq verify");
    }
}

/// The configurations of one suite, from the types under test with the
/// recording permutation: non-ZK (`TwoAdicFriPcs`) and hiding
/// (`HidingFriPcs`, fixed seeds: tests only).
macro_rules! suite_tests {
    ($m:ident, $suite:ty, $ef:ty, $w:literal, $d:literal, $salt:literal, $design:expr) => {
        mod $m {
            use super::*;

            type S = $suite;
            type F = <S as Suite>::F;
            type EF = $ef;
            type Hasher = ProofLeafHasher<S, $w, $d, Recorder<S>>;
            type Compress = ProofCompression<S, $w, $d, Recorder<S>>;
            type Challenger = Logged<F, ProofChallenger<S, $w, $d, Recorder<S>>>;
            type ValMmcs = MerkleTreeMmcs<F, F, Hasher, Compress, 2, $d>;
            type Pcs =
                TwoAdicFriPcs<F, Radix2DitParallel<F>, ValMmcs, ExtensionMmcs<F, EF, ValMmcs>>;
            type Config = StarkConfig<Pcs, EF, Challenger>;
            type HMmcs = MerkleTreeHidingMmcs<F, F, Hasher, Compress, StdRng, 2, $d, $salt>;
            type ZkPcs =
                HidingFriPcs<F, Radix2DitParallel<F>, HMmcs, ExtensionMmcs<F, EF, HMmcs>, StdRng>;
            type ZkConfig = StarkConfig<ZkPcs, EF, Challenger>;

            fn challenger(rec: &Recorder<S>) -> (Challenger, Arc<Mutex<Vec<Op<F>>>>) {
                let log = Arc::new(Mutex::new(Vec::new()));
                let binding = [F::from_u64(7), F::from_u64(8), F::from_u64(9)];
                let inner =
                    ProofChallenger::<S, $w, $d, _>::with_permutation(rec.clone(), &binding);
                (
                    Logged {
                        inner,
                        log: log.clone(),
                    },
                    log,
                )
            }

            fn config(rec: &Recorder<S>, pow: PowBits) -> (Config, Arc<Mutex<Vec<Op<F>>>>) {
                let mmcs = ValMmcs::new(
                    Hasher::with_permutation(rec.clone()),
                    Compress::with_permutation(rec.clone()),
                    0,
                );
                let fri = fri_params(ExtensionMmcs::new(mmcs.clone()), pow);
                let pcs = Pcs::new(Radix2DitParallel::default(), mmcs, fri);
                let (ch, log) = challenger(rec);
                let config = Config::new(pcs, ch)
                    .with_lookup_proof_of_work_bits(pow[0])
                    .with_ood_proof_of_work_bits(pow[1]);
                (config, log)
            }

            fn zk_config(rec: &Recorder<S>, pow: PowBits) -> (ZkConfig, Arc<Mutex<Vec<Op<F>>>>) {
                let mmcs = HMmcs::new(
                    Hasher::with_permutation(rec.clone()),
                    Compress::with_permutation(rec.clone()),
                    0,
                    StdRng::seed_from_u64(1),
                );
                let fri = fri_params(ExtensionMmcs::new(mmcs.clone()), pow);
                let pcs = ZkPcs::new::<EF>(
                    Radix2DitParallel::default(),
                    mmcs,
                    fri,
                    <EF as BasedVectorSpace<F>>::DIMENSION,
                    StdRng::seed_from_u64(2),
                );
                let (ch, log) = challenger(rec);
                let config = ZkConfig::new(pcs, ch)
                    .with_lookup_proof_of_work_bits(pow[0])
                    .with_ood_proof_of_work_bits(pow[1]);
                (config, log)
            }

            /// A recorder that only counts inputs and their shapes.
            fn shape_recorder() -> (Recorder<S>, Arc<Shapes<F>>) {
                let shapes = Arc::new(Shapes::new::<S>());
                let sink_shapes = shapes.clone();
                let sink: Sink<F> = Arc::new(move |x: &[F]| sink_shapes.record(x, $d));
                (Recorder { sink }, shapes)
            }

            /// A recorder that discards its inputs.
            fn plain() -> Recorder<S> {
                Recorder {
                    sink: Arc::new(|_: &[F]| {}),
                }
            }

            #[test]
            fn leaf_matches_native() {
                super::leaf_matches_native::<S, $w, $d>();
            }
            #[test]
            fn leaf_packed_matches_scalar() {
                super::leaf_packed_matches_scalar::<S, $w, $d>();
            }
            #[test]
            fn node_matches_native() {
                super::node_matches_native::<S, $w, $d>();
            }
            #[test]
            fn node_packed_matches_scalar() {
                super::node_packed_matches_scalar::<S, $w, $d>();
            }
            #[test]
            fn transcript_matches_native() {
                super::transcript_matches_native::<S, EF, $w, $d>();
            }
            #[test]
            fn lane_w_minus_1_is_one_before_every_permutation() {
                super::lane_w_minus_1_is_one_before_every_permutation::<S, $w, $d>();
            }
            #[test]
            fn node_lane_2d_is_one() {
                super::node_lane_2d_is_one::<S, $w, $d>();
            }
            #[test]
            fn leaf_capacity_tag() {
                super::leaf_capacity_tag::<S, $w, $d>();
            }
            #[test]
            fn transcript_capacity_tag() {
                super::transcript_capacity_tag::<S, $w, $d>();
            }
            #[test]
            fn pow_zero_bits() {
                super::pow_zero_bits::<S, $w, $d>();
            }
            #[test]
            fn config_matches_design() {
                super::config_matches_design::<S, $w, $d>($design);
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn disjoint_from_statement_inputs() {
                let (rec, shapes) = shape_recorder();
                shapes_recognise_statement_inputs::<S>(&shapes);
                prove_statements::<S, Config>(&config(&rec, POW_A).0);
                prove_statements::<S, ZkConfig>(&zk_config(&rec, POW_A).0);
                let total = shapes.total.load(Ordering::Relaxed);
                assert!(total > 10_000, "{total} permutations recorded");
                assert_eq!(shapes.statement_like.load(Ordering::Relaxed), 0);
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prover_verifier_transcripts_equal() {
                for pow in [POW_A, POW_B] {
                    let (config, log) = config(&plain(), pow);
                    transcripts_equal::<S, Config>(&config, &log, pow);
                    let (config, log) = zk_config(&plain(), pow);
                    transcripts_equal::<S, ZkConfig>(&config, &log, pow);
                }
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn nonzero_fri_witness_rejected_at_zero_bits() {
                nonzero_fri_witness_rejected::<S, Config>(&config(&plain(), POW_B).0, POW_B);
                nonzero_fri_witness_rejected::<S, ZkConfig>(&zk_config(&plain(), POW_B).0, POW_B);
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn nonzero_witness_rejected_at_zero_bits() {
                for pow in [POW_A, POW_B] {
                    nonzero_witness_rejected::<S, Config>(&config(&plain(), pow).0, pow);
                    nonzero_witness_rejected::<S, ZkConfig>(&zk_config(&plain(), pow).0, pow);
                }
            }
        }
    };
}

suite_tests!(gl_p2, GlP2, GlChallenge, 12, 4, 3, GL);
suite_tests!(gl_rpo, GlRpo, GlChallenge, 12, 4, 3, GL);
suite_tests!(kb_p2, KbP2, KbChallenge, 24, 9, 5, KB);
suite_tests!(kb_rpo, KbRpo, KbChallenge, 24, 9, 5, KB);
suite_tests!(gl_rpo_p2, GlRpoP2, GlChallenge, 12, 4, 3, GL);
suite_tests!(kb_rpo_p2, KbRpoP2, KbChallenge, 24, 9, 5, KB);
