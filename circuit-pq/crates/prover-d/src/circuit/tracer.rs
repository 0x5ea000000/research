//! The tracer statement: "I know a 64-byte block `m` with `BLAKE3(m) = h`",
//! i.e. one BLAKE3 compression of `m` under the IV, counter 0, block length
//! 64 and flags CHUNK_START | CHUNK_END | ROOT, whose first 256 output bits
//! are the public `h`. A 32-byte `msg` is bound by the transcript only.

use crate::circuit::blake3::{CHUNK_END, CHUNK_START, IV, ROOT, compress};
use crate::circuit::instance::Instance;
use crate::circuit::r1cs::{R1cs, bytes_bits, constant};
use crate::config::{DConfig, DParams, Refusal};
use crate::prove::ProveError;
use crate::verify::VerifyError;

/// The statement identifier the transcript binds.
pub const STATEMENT: &str = "logos prover-d tracer: blake3 64-byte preimage";

/// The circuit, with `block` as witness and `hash` as the 256 public bits.
/// Its shape does not depend on the values.
pub fn circuit(hash: &[u8; 32], block: &[u8; 64]) -> R1cs {
    let mut cs = R1cs::new(true);
    let m = cs.alloc_bits(bytes_bits(block));
    let cv: Vec<_> = (0..256)
        .map(|i| constant((IV[i / 32] >> (i % 32)) & 1 == 1))
        .collect();
    let out = compress(&mut cs, &cv, &m, 0, 64, CHUNK_START | CHUNK_END | ROOT);
    let h = cs.input_bits(bytes_bits(hash));
    cs.assert_eq_bits(&out[..256], &h);
    cs
}

/// The prepared statement.
pub struct Tracer {
    /// The configuration.
    pub config: DConfig,
}

/// The byte inputs' length: a message the proof binds, as PoL's `msg`.
pub const MSG_LEN: usize = 32;

impl Tracer {
    /// The tracer at a named parameter set ([`crate::config::named_sets`]).
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn new(params: DParams) -> Result<Tracer, Refusal> {
        Ok(Tracer {
            config: DConfig::new(STATEMENT, Self::instance(), params, MSG_LEN)?,
        })
    }

    /// At any well-formed configuration, with no security claim
    /// (feature `test-config`).
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn new_unchecked(params: DParams) -> Result<Tracer, Refusal> {
        Ok(Tracer {
            config: DConfig::new_unchecked(STATEMENT, Self::instance(), params, MSG_LEN)?,
        })
    }

    /// The instance, whose shape does not depend on the values.
    pub fn instance() -> Instance {
        Instance::from_r1cs(&circuit(&[0; 32], &[0; 64])).0
    }

    /// The public values and the witness of `block` under `hash`.
    pub fn assignment(hash: &[u8; 32], block: &[u8; 64]) -> (Vec<bool>, Vec<bool>) {
        let (_, publics, witness) = Instance::from_r1cs(&circuit(hash, block));
        (publics, witness)
    }

    /// A proof of the statement, with operating-system entropy.
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    pub fn prove(
        &self,
        hash: &[u8; 32],
        block: &[u8; 64],
        msg: &[u8; MSG_LEN],
    ) -> Result<Vec<u8>, ProveError> {
        let (publics, witness) = Self::assignment(hash, block);
        self.config.prove(&publics, &witness, msg)
    }

    /// Checks a proof of the statement.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`].
    pub fn verify(
        &self,
        hash: &[u8; 32],
        msg: &[u8; MSG_LEN],
        proof: &[u8],
    ) -> Result<(), VerifyError> {
        self.config.verify(&bytes_bits(hash), msg, proof)
    }
}
