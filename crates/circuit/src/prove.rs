//! Proving and verifying a circuit with Plonky3's batch STARK, as a **single
//! instance** (one AIR, one LogUp terminal that must be zero: per-AIR
//! terminals published in clear would fingerprint the private limbs),
//! and the non-ZK configurations.
//!
//! The verifier key — the preprocessed commitment, the degree, the AIR and
//! its packed lookups — is derived from the circuit alone (its AIR and
//! height) and the configuration, by prover and verifier alike, never from
//! a proof or a witness. Under a hiding Merkle tree
//! (`MerkleTreeHidingMmcs`) the preprocessed commitment carries salts drawn
//! from the configuration's generator: prover A's zero-knowledge
//! configuration (`pq_prover::ZkConfig`) draws them from a public stream of
//! the statement and suite (public salts), so that its key configuration derives the
//! same key on every [`Circuit::setup`] and [`Circuit::verify`] rebuilds it.
//!
//! # Configurations
//!
//! - [`suite_config`]: the suite's proof permutation as the proof hash
//!   (`pq_air::config::ProofHashSuite`), non-ZK.
//! - [`test_config`] (feature `test-config`): the Keccak test configuration
//!   of `pq_air::config`, non-ZK; tests only (Keccak is not a permitted
//!   proof hash).
//!
//! Both use the baseline FRI parameters of `pq_air::config` (`ρ = 1/8`, 38
//! queries, 16 bits of query grinding). Preliminary: no security level is
//! claimed. The zero-knowledge configuration is prover A's (`pq-prover`).
//!
//! # Transcript binding
//!
//! These configurations are the **unbound** non-ZK baseline: their
//! transcript starts from Plonky3's own seed, without the binding of spec
//! §2.6 O6 (statement ID, suite, configuration, circuit digest, byte inputs
//! at their fixed length). The binding is prover A's, the product path
//! (`pq_prover::ZkConfig`, which builds every challenger with it); the
//! baseline stays unbound so that its proofs, pinned byte for byte by
//! `tests/proof_bytes.rs`, and its benchmark rows stay comparable across
//! plans. In particular a byte input reaches these proofs only through its
//! public-value elements, which do not encode its length.

use core::fmt::Debug;

use p3_air::symbolic::SymbolicExpressionExt;
use p3_batch_stark::{
    BatchProof, Challenge, CommonData, Domain, PcsError, ProverData, StarkGenericConfig,
    StarkInstance, Val, prove_batch, verify_batch,
};
use p3_challenger::GrindingChallenger;
use p3_commit::Pcs;
use p3_field::{Algebra, BasedVectorSpace};
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::PcsProverError;
use pq_air::AirSuite;
use pq_air::config::ProofHashSuite;

use crate::Circuit;
use crate::air::StatementAir;
use crate::trace::{CheckError, Trace, WitnessError};

/// A proof of a circuit: Plonky3's batch proof of one instance.
pub type Proof<SC> = BatchProof<SC>;

/// Why no proof was produced.
#[derive(Debug)]
pub enum ProveError {
    /// The public or witness vector does not fit the circuit.
    Witness(WitnessError),
    /// The trace does not satisfy the circuit.
    Unsatisfied(CheckError),
    /// Plonky3's prover failed.
    Backend(String),
    /// The configuration is refused for this circuit (prover A's, before
    /// anything is committed).
    Configuration(String),
}

/// Why a proof was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The public vector's length is not the circuit's public count.
    PublicLength { expected: usize, got: usize },
    /// The proof is not of one instance of this circuit's height.
    Shape,
    /// The proof has the degree of the other mode: a zero-knowledge proof
    /// (degree bits `log2 h + 1`) under a non-ZK configuration, or a non-ZK
    /// proof (`log2 h`) under a zero-knowledge one. Its key is not the
    /// verifier's.
    ZkMismatch {
        /// Whether the verifier's configuration is zero-knowledge.
        verifier_zk: bool,
    },
    /// The byte inputs (`msg`, `k_part_*`) are not of the statement's fixed
    /// lengths, or not as many as it has: rejected before the transcript
    /// absorbs anything (spec §2.6 O6 item 5; prover A's binding).
    ByteInputs {
        /// The statement's byte lengths, in order.
        expected: Vec<usize>,
        /// The lengths given.
        got: Vec<usize>,
    },
    /// The verifier's configuration is refused for this circuit (prover
    /// A's, before the proof is read).
    Configuration(String),
    /// Plonky3's verifier rejected the proof.
    Rejected(String),
}

/// The configuration of `S` hashing with its proof permutation: non-ZK.
pub fn suite_config<S: ProofHashSuite>() -> S::Config {
    S::proof_config()
}

/// Seals the methods of [`CircuitConfig`]: they take a [`sealed::Token`],
/// which only this crate can construct, so a caller outside it cannot use
/// this trait to call Plonky3's prover or verifier and skip [`Circuit`]'s
/// checks (the proof shape before the verifier, so that malformed input is an `Err`). It does not
/// stop a caller from passing [`Circuit::air`] to Plonky3's
/// `prove_batch` / `verify_batch` directly: that path is Plonky3's own, with
/// its own checks, and outside this crate's verification API.
mod sealed {
    /// The token of [`super::CircuitConfig`]'s methods; constructed in this
    /// crate only.
    #[derive(Clone, Copy, Debug)]
    pub struct Token(pub(super) ());
}

use sealed::Token;

/// The configurations a circuit of suite `S` is proven and verified under:
/// every Plonky3 configuration over `S`'s field that the batch prover and
/// verifier accept. Implemented for all of them (blanket implementation, the
/// one place the backend's bounds are written); its methods are the
/// backend calls of [`Circuit`]'s proving API, sealed (a token only this
/// crate constructs): through this crate, callers go through [`Circuit`],
/// which checks the proof's shape before Plonky3's verifier runs.
pub trait CircuitConfig<S: AirSuite>: StarkGenericConfig + Sync + Sized {
    /// Plonky3's prover data of `air` at `degree_bits`.
    #[doc(hidden)]
    fn setup_air(
        &self,
        token: Token,
        air: &StatementAir<S>,
        degree_bits: usize,
    ) -> Result<ProverData<Self>, String>;

    /// Plonky3's batch proof of one instance.
    #[doc(hidden)]
    fn prove_air(
        &self,
        token: Token,
        air: &StatementAir<S>,
        trace: &RowMajorMatrix<S::F>,
        publics: &[S::F],
        data: &ProverData<Self>,
    ) -> Result<Proof<Self>, String>;

    /// Plonky3's batch verifier on one instance.
    #[doc(hidden)]
    fn verify_air(
        &self,
        token: Token,
        air: &StatementAir<S>,
        proof: &Proof<Self>,
        publics: &[S::F],
        key: &CommonData<Self>,
    ) -> Result<(), String>;
}

impl<S, SC> CircuitConfig<S> for SC
where
    S: AirSuite<F = Val<SC>>,
    SC: StarkGenericConfig + Sync,
    SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
    Challenge<SC>: BasedVectorSpace<Val<SC>>,
    Domain<SC>: Send + Sync,
    SC::Pcs: Sync,
    PcsProverError<SC>: Send + Debug,
    PcsError<SC>: Debug,
    SC::Challenger: GrindingChallenger<Witness = Val<SC>>,
    <SC::Pcs as Pcs<SC::Challenge, SC::Challenger>>::ProverData: Sync,
    <SC::Pcs as Pcs<SC::Challenge, SC::Challenger>>::Commitment: Sync,
{
    fn setup_air(
        &self,
        _: Token,
        air: &StatementAir<S>,
        degree_bits: usize,
    ) -> Result<ProverData<Self>, String> {
        ProverData::from_airs_and_degrees(self, core::slice::from_ref(air), &[degree_bits])
            .map_err(|e| format!("{e:?}"))
    }

    fn prove_air(
        &self,
        _: Token,
        air: &StatementAir<S>,
        trace: &RowMajorMatrix<S::F>,
        publics: &[S::F],
        data: &ProverData<Self>,
    ) -> Result<Proof<Self>, String> {
        let instance = StarkInstance {
            air,
            trace,
            public_values: publics.to_vec(),
        };
        prove_batch(self, &[instance], data).map_err(|e| format!("{e:?}"))
    }

    fn verify_air(
        &self,
        _: Token,
        air: &StatementAir<S>,
        proof: &Proof<Self>,
        publics: &[S::F],
        key: &CommonData<Self>,
    ) -> Result<(), String> {
        verify_batch(
            self,
            core::slice::from_ref(air),
            proof,
            &[publics.to_vec()],
            key,
        )
        .map_err(|e| format!("{e:?}"))
    }
}

impl<S: AirSuite> Circuit<S> {
    /// `log2` of the trace domain under `config` (`+1` for ZK).
    fn degree_bits<SC: StarkGenericConfig>(&self, config: &SC) -> usize {
        self.height().trailing_zeros() as usize + config.is_zk()
    }

    /// The prover data of this circuit under `config`; its `common` part is
    /// the verifier key (preprocessed commitment and packed lookups). Derived
    /// from the AIR and its height alone: with a non-hiding configuration
    /// every call gives the same key, so [`Self::prove`] and [`Self::verify`]
    /// derive their own. With a hiding Merkle tree the preprocessed
    /// commitment's salts come from `config`'s generator: the same key on
    /// every call only for a fresh configuration of a public generator
    /// (`pq_prover::ZkConfig::setup_key` and `ZkConfig::verify` build one).
    pub fn setup<SC: CircuitConfig<S>>(&self, config: &SC) -> Result<ProverData<SC>, ProveError> {
        config
            .setup_air(Token(()), self.air(), self.degree_bits(config))
            .map_err(ProveError::Backend)
    }

    /// A proof that `publics` are the public values of a witness of this
    /// circuit: the trace of `publics` and `witness`, checked
    /// ([`Self::check`]), then proven with a fresh [`Self::setup`].
    ///
    /// Any [`CircuitConfig`] is accepted, a hand-built hiding configuration
    /// included: such a proof has none of prover A's transcript binding,
    /// replay-and-retry loop or fresh per-attempt randomness. Zero-knowledge
    /// proofs go through `pq_prover::ZkConfig`.
    pub fn prove<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        publics: &[S::F],
        witness: &[S::F],
    ) -> Result<Proof<SC>, ProveError> {
        let data = self.setup(config)?;
        self.prove_with(config, &data, publics, witness)
    }

    /// [`Self::prove`] with the prover data of [`Self::setup`].
    pub fn prove_with<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        data: &ProverData<SC>,
        publics: &[S::F],
        witness: &[S::F],
    ) -> Result<Proof<SC>, ProveError> {
        let trace = self.trace(publics, witness).map_err(ProveError::Witness)?;
        self.check(&trace, publics)
            .map_err(ProveError::Unsatisfied)?;
        self.prove_trace(config, data, publics, &trace)
    }

    /// A proof of `trace` with `publics`, unchecked: Plonky3's debug build
    /// panics on an unsatisfied trace, its release build returns a proof that
    /// does not verify. For negative tests; [`Self::prove`] otherwise.
    pub fn prove_trace<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        data: &ProverData<SC>,
        publics: &[S::F],
        trace: &Trace<S::F>,
    ) -> Result<Proof<SC>, ProveError> {
        config
            .prove_air(Token(()), self.air(), &trace.main, publics, data)
            .map_err(ProveError::Backend)
    }

    /// Verifies `proof` against this circuit and `publics`, with a verifier
    /// key derived afresh ([`Self::setup`]). Malformed input — a public
    /// vector of another length, a proof of another circuit or height — is
    /// an `Err`, never a panic.
    pub fn verify<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        self.check_proof_shape(config, publics, proof)?;
        let key = match self.setup(config) {
            Ok(data) => data.common,
            Err(e) => return Err(VerifyError::Rejected(format!("{e:?}"))),
        };
        self.verify_shaped(config, &key, publics, proof)
    }

    /// [`Self::verify`] with the verifier key `key` (the `common` part of
    /// this circuit's [`Self::setup`] under `config`).
    pub fn verify_with<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        key: &CommonData<SC>,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        self.check_proof_shape(config, publics, proof)?;
        self.verify_shaped(config, key, publics, proof)
    }

    /// Plonky3's verifier, on a proof whose shape was checked.
    fn verify_shaped<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        key: &CommonData<SC>,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        config
            .verify_air(Token(()), self.air(), proof, publics, key)
            .map_err(VerifyError::Rejected)
    }

    /// The checks before Plonky3's verifier: the public count, and one
    /// instance of this circuit's degree in the configuration's mode (the
    /// other mode's degree is [`VerifyError::ZkMismatch`]).
    fn check_proof_shape<SC: StarkGenericConfig>(
        &self,
        config: &SC,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        let expected = self.program.n_public;
        if publics.len() != expected {
            return Err(VerifyError::PublicLength {
                expected,
                got: publics.len(),
            });
        }
        let degree_bits = self.degree_bits(config);
        if proof.degree_bits != [degree_bits] {
            let verifier_zk = config.is_zk() == 1;
            let other_mode = if verifier_zk {
                degree_bits - 1
            } else {
                degree_bits + 1
            };
            if proof.degree_bits == [other_mode] {
                return Err(VerifyError::ZkMismatch { verifier_zk });
            }
            return Err(VerifyError::Shape);
        }
        Ok(())
    }
}

/// A circuit with its prover data under one configuration, computed once
/// ([`Circuit::setup`]) and reused by every proof and verification: the
/// circuit build and the preprocessed commitment are paid once, not per
/// proof. The verifier key is the `common` part of that data, derived from
/// the circuit and the configuration alone: a fresh
/// [`Circuit::setup`] gives the same key. Meant for non-ZK configurations:
/// every proof reuses the one configuration (a hiding one would draw the
/// randomness of all its proofs from one generator); prover A's
/// zero-knowledge proofs go through `pq_prover::ZkConfig`, which builds a
/// fresh configuration per proof.
pub struct Prepared<S: AirSuite, SC: CircuitConfig<S>> {
    circuit: Circuit<S>,
    config: SC,
    data: ProverData<SC>,
}

impl<S: AirSuite, SC: CircuitConfig<S>> Prepared<S, SC> {
    /// `circuit` under `config`, with its prover data. As
    /// [`Circuit::prove`], any configuration is accepted; zero-knowledge
    /// proofs go through `pq_prover::ZkConfig` (`pq_prover::statements`).
    pub fn new(circuit: Circuit<S>, config: SC) -> Result<Self, ProveError> {
        let data = circuit.setup(&config)?;
        Ok(Self {
            circuit,
            config,
            data,
        })
    }

    /// The circuit.
    pub fn circuit(&self) -> &Circuit<S> {
        &self.circuit
    }

    /// The configuration.
    pub fn config(&self) -> &SC {
        &self.config
    }

    /// The verifier key: the preprocessed commitment and the packed lookups.
    pub fn key(&self) -> &CommonData<SC> {
        &self.data.common
    }

    /// The prover data ([`Circuit::setup`]): the verifier key and the
    /// preprocessed trace's commitment data.
    pub fn data(&self) -> &ProverData<SC> {
        &self.data
    }

    /// [`Circuit::prove_with`] with the prepared data.
    pub fn prove(&self, publics: &[S::F], witness: &[S::F]) -> Result<Proof<SC>, ProveError> {
        self.circuit
            .prove_with(&self.config, &self.data, publics, witness)
    }

    /// [`Circuit::verify_with`] with the prepared key.
    pub fn verify(&self, publics: &[S::F], proof: &Proof<SC>) -> Result<(), VerifyError> {
        self.circuit
            .verify_with(&self.config, &self.data.common, publics, proof)
    }
}

#[cfg(feature = "test-config")]
pub use test_configs::{TestConfigSuite, test_config};

/// The test configurations (feature `test-config`).
#[cfg(feature = "test-config")]
mod test_configs {
    use pq_air::AirSuite;
    use pq_air::config::{GlConfig, KbConfig, test_config_gl, test_config_kb};
    use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};

    /// A suite with a Keccak test configuration.
    pub trait TestConfigSuite: AirSuite {
        /// [`GlConfig`] or [`KbConfig`].
        type TestConfig;
        /// The configuration.
        fn test_config() -> Self::TestConfig;
    }

    /// The Keccak test configuration of `S` (`pq_air::config`): non-ZK,
    /// tests only.
    pub fn test_config<S: TestConfigSuite>() -> S::TestConfig {
        S::test_config()
    }

    macro_rules! configs {
        ($($suite:ty, $test:expr, $test_ty:ty;)*) => {$(
            impl TestConfigSuite for $suite {
                type TestConfig = $test_ty;
                fn test_config() -> Self::TestConfig {
                    $test
                }
            }
        )*};
    }

    configs! {
        GlP2, test_config_gl(), GlConfig;
        GlRpo, test_config_gl(), GlConfig;
        KbP2, test_config_kb(), KbConfig;
        KbRpo, test_config_kb(), KbConfig;
        GlRpoP2, test_config_gl(), GlConfig;
        KbRpoP2, test_config_kb(), KbConfig;
    }
}
