//! C's verifier (spec §14.6): it decodes the whole proof, replays the
//! transcript through the reduction, which reads the whole constraint
//! system, and checks the stages on the claim it gives ([`iopp::verify`]).
//! A proof cannot make it panic.

use core::fmt;

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_prover::ByteInputsError;
use pq_prover_b::encode::DecodeError;
use pq_prover_b::field::BExt;

use crate::config::{CConfig, MAX_DRAWS};
use crate::hooks::Hooks;
use crate::iopp;
use crate::outer::{self, Rejected, Statement};
use crate::proof::CProof;

/// Why a proof was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The public values do not have the circuit's count.
    Publics {
        /// The circuit's count.
        expected: usize,
        /// The count given.
        got: usize,
    },
    /// The byte inputs are not the statement's (count or lengths).
    ByteInputs(ByteInputsError),
    /// The bytes are not a proof's encoding (spec §14.4).
    Decode(DecodeError),
    /// A proof-of-work witness of the reduction fails at the named site
    /// (`pow_zero` or `pow_batch`).
    Pow(&'static str),
    /// The reduction's last challenge needs a ninth draw.
    OutOfDraws,
    /// The stages or the base case reject. A false message of the reduction
    /// is rejected here: its checks only define the claim they prove.
    Stages(iopp::VerifyError),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Publics { expected, got } => {
                write!(f, "{got} public values, the circuit has {expected}")
            }
            Self::ByteInputs(e) => write!(f, "byte inputs: {e:?}"),
            Self::Decode(e) => write!(f, "decoding: {e}"),
            Self::Pow(site) => write!(f, "reduction: proof of work at {site}"),
            Self::OutOfDraws => {
                write!(f, "reduction: the last challenge refused {MAX_DRAWS} times")
            }
            Self::Stages(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<Rejected> for VerifyError {
    fn from(e: Rejected) -> Self {
        match e {
            Rejected::Pow(site) => Self::Pow(site),
            Rejected::OutOfDraws => Self::OutOfDraws,
        }
    }
}

impl<S, EF> CConfig<S, EF>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    /// Verifies `proof` for the public values `publics` and the byte inputs
    /// `byte_inputs`.
    ///
    /// For a statement, `publics` must come from its encoder
    /// ([`pq_circuit::statements::encoding`]: `pol_public_values`,
    /// `transfer_public_values`, `poq_public_values`), and `byte_inputs` must
    /// be the byte inputs of the same instance; this function does not
    /// compare the two arguments. The configuration is fixed in advance,
    /// never taken from a proof or chosen by the prover (spec §14.6,
    /// *Security level*).
    ///
    /// # Errors
    ///
    /// A [`VerifyError`] for a rejected proof; never a panic.
    pub fn verify(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
    ) -> Result<(), VerifyError> {
        self.verify_hooked(publics, byte_inputs, proof, &mut Hooks::none())
    }

    /// [`Self::verify`] with the first draws of the reduction's last
    /// challenge replaced by `draws` (0 for `false`, 1 for `true`), which no
    /// transcript can be made to yield (feature `test-config`).
    ///
    /// # Errors
    ///
    /// As [`Self::verify`].
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn verify_with_last_draws(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
        draws: &[bool],
    ) -> Result<(), VerifyError> {
        let faults = crate::hooks::Faults {
            last_challenge: vec![(0, draws.to_vec())],
            ..Default::default()
        };
        let mut unused = Vec::new();
        let mut hooks = Hooks::new(&faults, &mut unused);
        self.verify_hooked(publics, byte_inputs, proof, &mut hooks)
    }

    /// [`Self::verify`] with the challenges `challenges` in place of the
    /// duplex's samples (feature `test-config`): the honest verifier's
    /// randomness that a zero-knowledge test gave to the prover
    /// ([`Self::prove_programmed`]) or to the simulator
    /// ([`Self::simulate`]). Every check is [`Self::verify`]'s; only the
    /// challenges come from elsewhere.
    ///
    /// # Errors
    ///
    /// As [`Self::verify`].
    ///
    /// # Panics
    ///
    /// If the challenges run out (a proof of the configuration's lengths
    /// draws a fixed number of them).
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn verify_programmed(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
        challenges: &[S::F],
    ) -> Result<(), VerifyError> {
        let faults = crate::hooks::Faults::default();
        let mut unused = Vec::new();
        let mut hooks = crate::hooks::Hooks::new(&faults, &mut unused).with_program(challenges);
        self.verify_hooked(publics, byte_inputs, proof, &mut hooks)
    }

    fn verify_hooked(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<(), VerifyError> {
        let dims = &self.dims;
        let expected = self.r1cs.num_public();
        if publics.len() != expected {
            return Err(VerifyError::Publics {
                expected,
                got: publics.len(),
            });
        }
        let binding = self.binding(byte_inputs).map_err(VerifyError::ByteInputs)?;
        let proof = CProof::<S, EF>::from_bytes(dims, proof).map_err(VerifyError::Decode)?;

        let mut transcript = hooks.transcript::<S>(&binding, publics);
        proof.cap.iter().for_each(|d| transcript.observe_digest(d));
        let statement = Statement {
            r1cs: &self.r1cs,
            publics,
        };
        let claim = outer::verify(dims, &statement, &proof.reduction, &mut transcript, hooks)?;
        iopp::verify(dims, &proof.cap, claim, &proof.iopp, &mut transcript)
            .map_err(VerifyError::Stages)
    }
}
