//! B's Fiat–Shamir transcript: the duplex of spec §1.5 (the reference
//! `ProofTranscript` of `pq-primitives`), with B's query-index cap, a
//! deterministic parallel grinding search and, with the feature `log`, an
//! operation log.
//!
//! - Observations and samples are §1.5's: an extension element as its
//!   coefficients in `BasedVectorSpace` order, a digest as its `D` elements.
//! - A query index of `log_n` bits is the low `log_n` bits of one base
//!   sample; on KoalaBear `log_n ≤ 24` ([`KB_MAX_INDEX_BITS`]: above 24
//!   bits the low bits are not uniform).
//! - Proof of work of `g ≥ 1` bits: the witness is observed, then `g` bits
//!   are sampled and must be zero. At `g = 0` nothing is observed or
//!   sampled and only the witness `0` passes. [`Transcript::grind`] returns
//!   the smallest valid witness in canonical order, whatever the thread
//!   count.
//! - With the feature `program`, `Transcript::programmed` builds a
//!   transcript whose samples are given in advance instead of drawn from the
//!   duplex, for the zero-knowledge simulators of the tests: the honest
//!   prover and the verifier never build one.

use p3_field::{BasedVectorSpace, Field, PackedValue, PrimeCharacteristicRing, PrimeField64};
use p3_koala_bear::KoalaBear;
use pq_primitives::{Digest, ProofTranscript, Suite};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// The largest query-index bit count on KoalaBear: `p = 127 ·
/// 2^24 + 1`, so the low `b ≤ 24` bits of a uniform element are uniform up
/// to `1/p`.
pub const KB_MAX_INDEX_BITS: usize = 24;

/// The grinding search's runs: each round of the search gives every thread
/// one run of this many consecutive candidates, in index order, and the
/// search stops after the first round holding a valid witness (its
/// smallest), so it scans at most one round beyond the witness.
const RUN: u64 = 1024;

/// One transcript operation, values as canonical integers (feature `log`).
/// An extension element is logged as its coefficients, one operation each.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    /// A base element observed (the binding's included).
    Observe(u64),
    /// A base element sampled.
    Sample(u64),
    /// A query index of `log_n` bits sampled.
    SampleIndex { log_n: usize, index: usize },
    /// A proof-of-work check of `bits` bits on `witness`, and its result
    /// (the prover's [`Transcript::grind`] logs the check of its witness).
    Pow {
        bits: usize,
        witness: u64,
        valid: bool,
    },
}

/// B's transcript (module documentation): the §1.5 duplex, started from the
/// binding of spec §12.2.
#[derive(Clone, Debug)]
pub struct Transcript<S: Suite> {
    inner: ProofTranscript<S>,
    #[cfg(feature = "log")]
    log: Vec<Op>,
    /// The samples given in advance, oldest first (feature `program`).
    #[cfg(feature = "program")]
    program: Option<std::collections::VecDeque<S::F>>,
}

impl<S: Suite> Transcript<S> {
    /// A transcript that has observed `binding` (spec §12.2,
    /// [`crate::binding()`]).
    pub fn new(binding: &[S::F]) -> Self {
        let mut t = Self {
            inner: ProofTranscript::new(&[]),
            #[cfg(feature = "log")]
            log: Vec::new(),
            #[cfg(feature = "program")]
            program: None,
        };
        t.observe_slice(binding);
        t
    }

    /// A transcript of the binding `binding` whose base samples are
    /// `challenges`, in order, instead of the duplex's (feature `program`):
    /// the honest-verifier randomness of a zero-knowledge simulator, which
    /// the tests give to the simulator, to the prover and to the verifier
    /// alike. Observations go on as usual, and a sample past the end of
    /// `challenges` panics.
    ///
    /// Proof-of-work sites of `g ≥ 1` bits take their `g` bits from
    /// `challenges` too, so a programmed transcript suits sites of zero
    /// bits, where nothing is sampled and the witness is `0`.
    #[cfg(feature = "program")]
    pub fn programmed(binding: &[S::F], challenges: Vec<S::F>) -> Self {
        let mut t = Self::new(binding);
        t.program = Some(challenges.into());
        t
    }

    /// Appends `op()` to the log (feature `log`; nothing otherwise).
    #[inline(always)]
    fn record(&mut self, op: impl FnOnce() -> Op) {
        #[cfg(feature = "log")]
        self.log.push(op());
        #[cfg(not(feature = "log"))]
        let _ = op;
    }

    /// Observes one base element.
    pub fn observe(&mut self, x: S::F) {
        self.record(|| Op::Observe(x.as_canonical_u64()));
        self.inner.observe(x);
    }

    /// Observes base elements, in order.
    pub fn observe_slice(&mut self, xs: &[S::F]) {
        for &x in xs {
            self.observe(x);
        }
    }

    /// Observes an extension element: its coefficients in
    /// `BasedVectorSpace` order.
    pub fn observe_ext<EF: BasedVectorSpace<S::F>>(&mut self, x: &EF) {
        self.observe_slice(x.as_basis_coefficients_slice());
    }

    /// Observes a digest: its `D` elements.
    pub fn observe_digest(&mut self, d: &Digest<S::F>) {
        self.observe_slice(&d.0);
    }

    /// Samples one base element, or takes the next programmed one.
    ///
    /// # Panics
    ///
    /// On a programmed transcript (`Transcript::programmed`) past the last
    /// challenge given.
    pub fn sample(&mut self) -> S::F {
        #[cfg(feature = "program")]
        if let Some(program) = self.program.as_mut() {
            let x = program.pop_front().expect("a programmed challenge");
            self.record(|| Op::Sample(x.as_canonical_u64()));
            return x;
        }
        let x = self.inner.sample();
        self.record(|| Op::Sample(x.as_canonical_u64()));
        x
    }

    /// Samples an extension element: one base sample per coefficient.
    pub fn sample_ext<EF: BasedVectorSpace<S::F>>(&mut self) -> EF {
        EF::from_basis_coefficients_fn(|_| self.sample())
    }

    /// Samples a query index below `2^log_n`: the low `log_n` bits of one
    /// base sample.
    ///
    /// # Panics
    ///
    /// On KoalaBear if `log_n > 24` ([`KB_MAX_INDEX_BITS`]), and whenever
    /// `2^log_n ≥ p`.
    pub fn sample_index(&mut self, log_n: usize) -> usize {
        if S::F::ORDER_U64 == KoalaBear::ORDER_U64 {
            assert!(
                log_n <= KB_MAX_INDEX_BITS,
                "query index of {log_n} bits on KoalaBear: at most {KB_MAX_INDEX_BITS}"
            );
        }
        #[cfg(feature = "program")]
        if let Some(program) = self.program.as_mut() {
            assert!(log_n < usize::BITS as usize && (1u64 << log_n) < S::F::ORDER_U64);
            let x = program.pop_front().expect("a programmed challenge");
            let index = (x.as_canonical_u64() & ((1u64 << log_n) - 1)) as usize;
            self.record(|| Op::SampleIndex { log_n, index });
            return index;
        }
        let index = self.inner.sample_bits(log_n);
        self.record(|| Op::SampleIndex { log_n, index });
        index
    }

    /// The proof-of-work check of `bits` bits on `witness` (the verifier's
    /// side): at `bits = 0` nothing is observed or sampled and only `0`
    /// passes; otherwise `witness` is observed, then `bits` sampled bits must
    /// be zero.
    pub fn check_pow(&mut self, bits: usize, witness: S::F) -> bool {
        let valid = self.inner.check_witness(bits, witness);
        self.record(|| Op::Pow {
            bits,
            witness: witness.as_canonical_u64(),
            valid,
        });
        valid
    }

    /// The smallest valid proof-of-work witness of `bits` bits in canonical
    /// order (`0` at `bits = 0`), with the transcript advanced past its
    /// check. The search runs in parallel rounds (feature `parallel`) and
    /// returns the same witness on any number of threads.
    ///
    /// # Panics
    ///
    /// If `2^bits ≥ p`, and on KoalaBear if `bits > 24`.
    pub fn grind(&mut self, bits: usize) -> S::F {
        nested_phase!(Grinding);
        let witness = if bits == 0 {
            S::F::ZERO
        } else {
            self.search(bits)
        };
        assert!(self.check_pow(bits, witness), "a valid witness");
        witness
    }

    /// The smallest `w` in `0..p` that passes the check of `bits ≥ 1` bits,
    /// scanned round by round: each round is one run of [`RUN`] candidates
    /// per thread (one run without the `parallel` feature), each run
    /// scanned in order, and the round's first passing candidate in index
    /// order is the result. The check's state is built once
    /// (`ProofTranscript::pow_state`); the candidates are permuted a packed
    /// vector at a time, `F::Packing::WIDTH` per permutation. The witness
    /// does not depend on the number of threads.
    fn search(&self, bits: usize) -> S::F {
        type Pk<S> = <<S as Suite>::F as Field>::Packing;
        let p = S::F::ORDER_U64;
        let lanes = Pk::<S>::WIDTH as u64;
        let d = S::DIGEST_LEN;
        let mask = (1u64 << bits) - 1;
        let (base, lane) = self.inner.pow_state();
        let base: Vec<Pk<S>> = base.into_iter().map(Pk::<S>::from).collect();
        // The first passing candidate of `from .. from + RUN` (below p).
        let first_in = |from: u64| -> Option<u64> {
            let mut state = base.clone();
            (0..RUN.div_ceil(lanes)).find_map(|v| {
                let first = from + v * lanes;
                state.clone_from(&base);
                state[lane] = Pk::<S>::from_fn(|l| S::F::from_u64((first + l as u64) % p));
                S::proof_permute_packed(&mut state);
                state[d]
                    .as_slice()
                    .iter()
                    .enumerate()
                    .map(|(l, x)| (first + l as u64, x))
                    .find(|&(w, x)| w < p && w < from + RUN && x.as_canonical_u64() & mask == 0)
                    .map(|(w, _)| w)
            })
        };
        #[cfg(feature = "parallel")]
        let runs = rayon::current_num_threads().max(1) as u64;
        #[cfg(not(feature = "parallel"))]
        let runs = 1u64;
        let mut start = 0u64;
        while start < p {
            #[cfg(feature = "parallel")]
            let found = (0..runs)
                .into_par_iter()
                .find_map_first(|r| first_in(start + r * RUN));
            #[cfg(not(feature = "parallel"))]
            let found = first_in(start);
            if let Some(w) = found {
                return S::F::from_u64(w);
            }
            start += runs * RUN;
        }
        panic!("no proof-of-work witness of {bits} bits")
    }

    /// The operations so far, in order (feature `log`).
    #[cfg(feature = "log")]
    pub fn log(&self) -> &[Op] {
        &self.log
    }
}
