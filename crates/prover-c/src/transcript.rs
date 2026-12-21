//! C's binding (spec §14.2) and the start of its transcript, the duplex of
//! §1.5 (prover B's [`Transcript`]).

use pq_primitives::{Digest, PROVER_C_PROTOCOL, Suite};
use pq_prover::{ByteInputsError, StatementId, binding_elems};
use pq_prover_b::Transcript;

/// C's binding: the layout of §2.6 O6 ([`binding_elems`]) with the protocol
/// string `PROVER_C_PROTOCOL`, the configuration list `config`
/// ([`crate::CParams::config_list`]) and C's circuit digest.
///
/// # Errors
///
/// Byte inputs of another count or length than the statement's, checked
/// before anything is built.
///
/// # Panics
///
/// If `digest` is not `D` elements or a configuration value is not below `p`
/// (neither comes from a verifier's input: `CConfig::new` refuses such a
/// configuration).
pub fn binding<S: Suite>(
    statement: &StatementId,
    config: &[usize],
    digest: &Digest<S::F>,
    byte_inputs: &[&[u8]],
) -> Result<Vec<S::F>, ByteInputsError> {
    binding_elems::<S>(
        statement,
        Some(PROVER_C_PROTOCOL),
        config,
        digest,
        byte_inputs,
    )
}

/// The transcript that has absorbed the binding, then the public values.
pub(crate) fn start<S: Suite>(binding: &[S::F], publics: &[S::F]) -> Transcript<S> {
    let mut transcript = Transcript::new(binding);
    transcript.observe_slice(publics);
    transcript
}

/// [`start`] with `challenges` served in place of every sample (feature
/// `test-config`): the honest-verifier randomness that a test gives to the
/// prover, to the simulator and to the verifier alike.
#[cfg(feature = "test-config")]
pub(crate) fn programmed<S: Suite>(
    binding: &[S::F],
    publics: &[S::F],
    challenges: &[S::F],
) -> Transcript<S> {
    let mut transcript = Transcript::programmed(binding, challenges.to_vec());
    transcript.observe_slice(publics);
    transcript
}
