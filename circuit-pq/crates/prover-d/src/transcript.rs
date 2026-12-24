//! D's binding and its Fiat–Shamir transcript: one BLAKE3 hasher in
//! `derive_key` mode over the stream of absorbed messages and squeeze
//! markers.
//!
//! The stream is `0x00 ‖ len (8 bytes LE) ‖ bytes` per absorbed message and
//! `0x01` per squeeze, so it parses one way; a squeeze reads the XOF of the
//! stream so far, marker included. The duplex of prover C (spec §1.5) has no
//! counterpart here: BLAKE3 is the only hash.
//!
//! **Binding.** Before any prover message the transcript absorbs, each as one
//! message: the statement identifier, the suite ([`SUITE`]), the protocol
//! string ([`PROTOCOL`]), the configuration list
//! ([`crate::config::DParams::config_list`], 8 bytes LE each), the constraint
//! system's digest, the byte inputs, and the public values, one byte per bit.
//! The verifier builds all of it from the statement, the parameters and its
//! inputs, never from the proof. The same items seed the attempt's randomness
//! ([`crate::rng`]).

use rayon::prelude::*;

use crate::config::{DConfig, MAX_DRAWS};
use crate::field::{EF, from_bytes, to_bytes};
use crate::stage::OutOfDraws;

/// The suite: bits, with BLAKE3 as every hash.
pub const SUITE: &str = "bin-blake3";
/// The protocol string.
pub const PROTOCOL: &str = "logos-pq/prover-d/v1";
/// The hasher's `derive_key` context.
const CONTEXT: &str = "logos prover-d v1 transcript";
/// The nonces that [`Transcript::grind`] tries at once.
const GRIND_BATCH: u64 = 1 << 12;

impl DConfig {
    /// The binding's items, in the order the transcript absorbs them.
    pub(crate) fn binding(&self, publics: &[bool], byte_inputs: &[u8]) -> Vec<Vec<u8>> {
        let list = self.params.config_list();
        vec![
            self.statement.as_bytes().to_vec(),
            self.suite.as_bytes().to_vec(),
            self.protocol.as_bytes().to_vec(),
            list.iter().flat_map(|x| x.to_le_bytes()).collect(),
            self.digest.to_vec(),
            byte_inputs.to_vec(),
            publics.iter().map(|&b| u8::from(b)).collect(),
        ]
    }
}

/// The transcript after the binding `binding`.
pub(crate) fn start(binding: &[Vec<u8>]) -> Transcript {
    let mut transcript = Transcript::new(CONTEXT);
    binding.iter().for_each(|item| transcript.absorb(item));
    transcript
}

/// The transcript.
#[derive(Clone)]
pub struct Transcript {
    hasher: blake3::Hasher,
}

impl Transcript {
    /// A transcript under the `derive_key` context `context`.
    pub fn new(context: &str) -> Self {
        Self {
            hasher: blake3::Hasher::new_derive_key(context),
        }
    }

    /// Absorbs one message.
    pub fn absorb(&mut self, bytes: &[u8]) {
        self.hasher.update(&[0]);
        self.hasher.update(&(bytes.len() as u64).to_le_bytes());
        self.hasher.update(bytes);
    }

    /// Absorbs `xs` as one message.
    pub fn absorb_ef(&mut self, xs: &[EF]) {
        let bytes: Vec<u8> = xs.iter().flat_map(|&x| to_bytes(x)).collect();
        self.absorb(&bytes);
    }

    fn squeeze(&mut self, out: &mut [u8]) {
        self.hasher.update(&[1]);
        self.hasher.finalize_xof().fill(out);
    }

    /// A uniform element of `EF`.
    pub fn sample(&mut self) -> EF {
        let mut bytes = [0u8; 24];
        self.squeeze(&mut bytes);
        from_bytes(&bytes)
    }

    /// `n` uniform elements of `EF`, one squeeze each.
    pub fn sample_vec(&mut self, n: usize) -> Vec<EF> {
        (0..n).map(|_| self.sample()).collect()
    }

    /// The first challenge that `accept` takes, of at most [`MAX_DRAWS`].
    ///
    /// # Errors
    ///
    /// [`OutOfDraws`] when it takes none.
    pub fn sample_where(&mut self, accept: impl Fn(EF) -> bool) -> Result<EF, OutOfDraws> {
        (0..MAX_DRAWS)
            .map(|_| self.sample())
            .find(|&x| accept(x))
            .ok_or(OutOfDraws)
    }

    /// `n` uniform indices below `2^bits` (`bits < 64`), one squeeze.
    pub fn sample_indices(&mut self, n: usize, bits: usize) -> Vec<usize> {
        let mut bytes = vec![0u8; 8 * n];
        self.squeeze(&mut bytes);
        let mask = (1u64 << bits) - 1;
        bytes
            .chunks_exact(8)
            .map(|c| (u64::from_le_bytes(c.try_into().expect("8 bytes")) & mask) as usize)
            .collect()
    }

    /// Proof of work before a challenge: the least nonce that
    /// [`Self::check_pow`] accepts, absorbed as it does.
    ///
    /// # Panics
    ///
    /// If no nonce below `2^64` passes.
    pub fn grind(&mut self, bits: usize) -> u64 {
        let nonce = (0u64..)
            .step_by(GRIND_BATCH as usize)
            .find_map(|from| {
                let batch = (from..from + GRIND_BATCH).into_par_iter();
                batch.find_first(|&nonce| self.clone().check_pow(bits, nonce))
            })
            .expect("a nonce below 2^64");
        self.check_pow(bits, nonce);
        nonce
    }

    /// Absorbs `nonce`, squeezes 32 bytes and checks that their first `bits`
    /// bits (byte 0 first, most significant bit first) are zero. Over a
    /// uniform output that holds with probability exactly `2^-bits`, so a
    /// site of `g` bits is credited exactly `g`.
    pub fn check_pow(&mut self, bits: usize, nonce: u64) -> bool {
        self.absorb(&nonce.to_le_bytes());
        let mut bytes = [0u8; 32];
        self.squeeze(&mut bytes);
        let head = u128::from_be_bytes(bytes[..16].try_into().expect("16 bytes"));
        bits <= 128 && head.leading_zeros() as usize >= bits
    }
}
