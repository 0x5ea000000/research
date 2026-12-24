//! D's verifier: it decodes the whole proof, replays the transcript through
//! the reduction and ring switching, and checks the stages on the claim they
//! give ([`iopp::verify`]). A proof cannot make it panic.
//!
//! The reduction reads the constraint system's matrices at one point; in
//! block form ([`crate::circuit::blocks`]) that costs one pass over each
//! repeated block, not over every non-zero.

use core::fmt;

use crate::config::DConfig;
use crate::encode::DecodeError;
use crate::iopp;
use crate::outer;
use crate::proof::DProof;
use crate::stage::OutOfDraws;
use crate::transcript;

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The public values do not have the statement's count.
    Publics {
        /// The statement's count.
        expected: usize,
        /// The count given.
        got: usize,
    },
    /// The byte inputs do not have the statement's length.
    ByteInputs {
        /// The statement's length.
        expected: usize,
        /// The length given.
        got: usize,
    },
    /// The bytes are not a proof's encoding.
    Decode(DecodeError),
    /// The reduction's last outer challenge needs a ninth draw.
    OutOfDraws,
    /// The stages or the base case reject. A false message of the reduction
    /// or of ring switching is rejected here: their checks only define the
    /// claim the stages prove.
    Stages(iopp::VerifyError),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Publics { expected, got } => {
                write!(f, "{got} public values, the statement has {expected}")
            }
            Self::ByteInputs { expected, got } => {
                write!(
                    f,
                    "{got} bytes of byte inputs, the statement has {expected}"
                )
            }
            Self::Decode(e) => write!(f, "decoding: {e}"),
            Self::OutOfDraws => write!(f, "reduction: {OutOfDraws}"),
            Self::Stages(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl DConfig {
    /// Checks `proof` against the public values `publics` and the byte inputs
    /// `byte_inputs`.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`].
    pub fn verify(
        &self,
        publics: &[bool],
        byte_inputs: &[u8],
        proof: &[u8],
    ) -> Result<(), VerifyError> {
        let (expected, got) = (self.num_public, publics.len());
        if expected != got {
            return Err(VerifyError::Publics { expected, got });
        }
        let (expected, got) = (self.byte_len, byte_inputs.len());
        if expected != got {
            return Err(VerifyError::ByteInputs { expected, got });
        }
        let proof = DProof::from_bytes(&self.dims, proof).map_err(VerifyError::Decode)?;
        let mut transcript = transcript::start(&self.binding(publics, byte_inputs));
        transcript.absorb(&proof.root);
        let outcome = outer::verify(&*self.matrices, &proof.reduction, &mut transcript)
            .map_err(|OutOfDraws| VerifyError::OutOfDraws)?;
        transcript.absorb_ef(&proof.columns);
        let claim = self.first_claim(publics, &outcome, &proof.columns, &mut transcript);
        iopp::verify(&self.dims, &proof.root, claim, &proof.iopp, &mut transcript)
            .map_err(VerifyError::Stages)
    }
}
