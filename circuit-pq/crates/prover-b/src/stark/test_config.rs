//! Test entry points (feature `test-config`): fixed entropy, forced
//! restarts, proving a given trace, the verifier's transcript, the decoded
//! proof's parts and the IOPP's inputs.

use p3_field::TwoAdicField;
use p3_matrix::Matrix;
use pq_air::AirSuite;
use pq_circuit::{Circuit, Trace};
use pq_primitives::Suite;
use pq_prover::StatementId;

use super::{BParams, Held, Hooks, Parts, Prepared, ProveError, Proved, VerifyError};
use crate::ConfigError;
use crate::Transcript;
use crate::encode::DecodeError;
use crate::field::BExt;
use crate::iopp::Iopp;
use crate::transcript::Op;

/// The IOPP's inputs in the released attempt (spec §12.6, step 13): the
/// DEEP codeword `f` on `K` (stored order), the transcript as the IOPP
/// receives it, and the seed of the IOPP's generator (fork 5, which nothing
/// before the IOPP draws from).
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct IoppInputs<S: Suite, EF> {
    pub codeword: Vec<EF>,
    pub transcript: Transcript<S>,
    pub salt_seed: [u8; 32],
}

impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// [`Self::new`] for a circuit shared with the caller (a case of the
    /// circuit's mutation inventory holds its circuit so).
    ///
    /// # Errors
    ///
    /// A [`ConfigError`] for a refused configuration.
    #[doc(hidden)]
    pub fn new_shared(
        id: StatementId,
        circuit: std::sync::Arc<dyn AsRef<Circuit<S>> + Send + Sync>,
        params: BParams,
        iopp: I::Params,
    ) -> Result<Self, ConfigError> {
        Self::new_held(id, Held::Shared(circuit), params, iopp)
    }

    /// [`Self::prove`] with the entropy `entropy` on every attempt.
    #[doc(hidden)]
    pub fn prove_with_entropy(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
    ) -> Result<Vec<u8>, ProveError> {
        self.prove_with_hooks(publics, witness, byte_inputs, entropy, &Hooks::default())
            .map(|(proof, _)| proof)
    }

    /// [`Self::prove_with_entropy`] with forced restarts ([`Hooks`]),
    /// returning what the prover did ([`Record`]).
    #[doc(hidden)]
    pub fn prove_with_hooks(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
        hooks: &Hooks,
    ) -> Result<Proved<S, EF>, ProveError> {
        self.prove_witness(publics, witness, byte_inputs, &mut |_| Ok(entropy), hooks)
    }

    /// [`Self::prove_counted`] with the entropy `entropy` and forced
    /// restarts ([`Hooks`]), on the same path.
    #[doc(hidden)]
    pub fn prove_counted_with_hooks(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
        hooks: &Hooks,
    ) -> Result<(Vec<u8>, usize), ProveError> {
        self.prove_witness(publics, witness, byte_inputs, &mut |_| Ok(entropy), hooks)
            .map(|(proof, record)| (proof, record.attempts))
    }

    /// A proof of the given main trace (a mutated one, for the A/B
    /// cross-check), without the prover's own check of the quotient: what
    /// it emits for a trace that does not satisfy the AIR, the verifier
    /// rejects. The hedge's witness is the trace's cells.
    #[doc(hidden)]
    pub fn prove_trace(
        &self,
        publics: &[S::F],
        trace: &Trace<S::F>,
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
    ) -> Result<Vec<u8>, ProveError> {
        if publics.len() != self.circuit().num_public() {
            return Err(ProveError::Publics {
                expected: self.circuit().num_public(),
                got: publics.len(),
            });
        }
        assert_eq!(trace.main.width, self.program.main_width(), "trace width");
        assert_eq!(trace.main.height(), self.dims.n(), "trace height");
        self.prove_inner(
            publics,
            &trace.main.values,
            trace,
            byte_inputs,
            &mut |_| Ok(entropy),
            &Hooks::default(),
            false,
        )
        .map(|(proof, _)| proof)
    }

    /// [`Self::verify`], with the verifier's transcript operations (feature
    /// `log`; empty otherwise).
    #[doc(hidden)]
    pub fn verify_logged(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
    ) -> (Result<(), VerifyError>, Vec<Op>) {
        let mut log = Vec::new();
        let r = self.verify_with_log(publics, byte_inputs, proof, &mut log);
        (r, log)
    }

    /// The parts of a proof's encoding.
    #[doc(hidden)]
    pub fn parts(&self, proof: &[u8]) -> Result<Parts<S, EF, I::Proof>, DecodeError> {
        let p = self.decode(proof)?;
        let mut caps = vec![p.round1_cap];
        caps.extend(p.aux_cap);
        caps.push(p.quotient_cap);
        let start = self.program.prep().width;
        let main_at_zeta = p.values[start..start + self.program.main_width()].to_vec();
        Ok(Parts {
            caps,
            zeta_values: p.values,
            main_at_zeta,
            prep: p.prep_open,
            round1: p.round1_open,
            aux: p.aux_open,
            quotient: p.quotient_open,
            iopp: p.iopp,
        })
    }
}
