//! Prover A's zero-knowledge proofs of the three statements, with the
//! transcript binding of spec §2.6 O6: [`ZkTransfer`], [`ZkPol`],
//! [`ZkPoq`], each a statement circuit, its [`StatementId`] and its verifier
//! key under one [`ZkConfig`], built once ([`ZkPrepared`]).
//!
//! The statement fixes the circuit, the ID and the byte inputs together:
//! `msg` (ZKTransfer, PoL), `k_part_one` then `k_part_two` (PoQ), taken from
//! the public inputs at their fixed length. The public values, the witness
//! and the instance checks are those of `pq_circuit::statements`, whose own
//! `Prepared*` types are the unbound non-ZK baseline.

use p3_batch_stark::StarkGenericConfig;
use p3_commit::HidingMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::{ExtensionField, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::statements::encoding::{
    pol_public_values, pol_witness, poq_public_values, poq_witness, transfer_witness,
};
use pq_circuit::statements::pol::{PolProveError, PolVerifyError, pol_circuit, pol_instance};
use pq_circuit::statements::poq::{PoqProveError, PoqVerifyError, poq_circuit, poq_instance};
use pq_circuit::statements::transfer::{
    TransferProveError, TransferVerifyError, transfer_circuit, transfer_instance,
    transfer_verifier_publics,
};
use pq_circuit::{Circuit, CircuitConfig, ProveError, VerifyError};
use pq_primitives::Digest;
use pq_statements::pol::{PolOutputs, PolPublic, PolWitness};
use pq_statements::poq::{PoqPublic, PoqWitness};
use pq_statements::transfer::{TransferOutputs, TransferPublic, TransferShape, TransferWitness};

use crate::binding::{StatementId, circuit_digest};
use crate::retry::{self, Challenges, ReplayConfig};
use crate::rng::{BulkRng, os_entropy};
use crate::zk::{
    ZkConfig, ZkFriMmcs, ZkKey, ZkMmcs, ZkParams, ZkProof, ZkProveError, ZkStarkConfig,
};

/// A statement circuit under one [`ZkConfig`] of its [`StatementId`], with
/// its verifier key set up once ([`ZkConfig::setup_key`]) and its circuit
/// digest ([`circuit_digest`]) computed once: repeated proofs and
/// verifications pay no circuit build, no preprocessed commitment and no
/// digest.
pub struct ZkPrepared<S: AirSuite, EF, const W: usize, const D: usize, const SALT: usize>
where
    ZkStarkConfig<S, EF, W, D, SALT>: StarkGenericConfig,
{
    config: ZkConfig<S, EF, W, D, SALT>,
    circuit: Circuit<S>,
    key: ZkKey<S, EF, W, D, SALT>,
    digest: Digest<S::F>,
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkPrepared<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    Radix2DitParallel<S::F>: Default,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    /// `circuit` under the configuration of `statement` with `params`, its
    /// key set up ([`ZkConfig::setup_key`]'s errors).
    pub fn new(
        statement: StatementId,
        circuit: Circuit<S>,
        params: ZkParams,
    ) -> Result<Self, ProveError> {
        let config = ZkConfig::new(statement, params);
        let key = config.setup_key(&circuit)?;
        let digest = circuit_digest(&circuit);
        Ok(Self {
            config,
            circuit,
            key,
            digest,
        })
    }

    /// The configuration.
    pub fn config(&self) -> &ZkConfig<S, EF, W, D, SALT> {
        &self.config
    }

    /// This prepared circuit proving with the bulk generator `bulk`
    /// ([`ZkConfig::with_bulk_rng`]; the key does not depend on it).
    pub fn with_bulk_rng(mut self, bulk: BulkRng) -> Self {
        self.config = self.config.with_bulk_rng(bulk);
        self
    }

    /// The circuit.
    pub fn circuit(&self) -> &Circuit<S> {
        &self.circuit
    }

    /// The prover data; its `common` part is the verifier key.
    pub fn key(&self) -> &ZkKey<S, EF, W, D, SALT> {
        &self.key
    }

    /// The circuit digest the transcript binds ([`circuit_digest`]).
    pub fn digest(&self) -> &Digest<S::F> {
        &self.digest
    }

    /// [`ZkConfig::prove_with`] with the prepared circuit, key and digest.
    ///
    /// Without the trace check (the release default,
    /// [`ZkConfig::with_trace_check`]), a witness the circuit does not accept
    /// still yields a returned proof, which verification rejects: validate
    /// the witness first, as [`ZkTransfer`], [`ZkPol`] and [`ZkPoq`] do.
    pub fn prove(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<ZkProof<S, EF, W, D, SALT>, ZkProveError> {
        let binding = self
            .config
            .binding_of_digest(&self.digest, byte_inputs)
            .map_err(ZkProveError::ByteInputs)?;
        retry::prove_bound(
            &self.config,
            &self.circuit,
            &self.key,
            publics,
            witness,
            &binding,
            os_entropy,
            Challenges::is_good,
            |_| {},
        )
        .map(|(proof, _)| proof)
    }

    /// [`ZkConfig::verify_with`] with the prepared circuit, key and digest.
    pub fn verify(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), VerifyError> {
        let binding = self.config.binding_of_digest(&self.digest, byte_inputs)?;
        self.config
            .verify_bound(&self.circuit, &self.key.common, publics, &binding, proof)
    }
}

/// Defines a statement's wrapper around [`ZkPrepared`].
macro_rules! zk_statement {
    (
        $(#[$doc:meta])*
        $name:ident, $id:expr, $circuit:ident
    ) => {
        $(#[$doc])*
        pub struct $name<S: AirSuite, EF, const W: usize, const D: usize, const SALT: usize>(
            ZkPrepared<S, EF, W, D, SALT>,
        )
        where
            ZkStarkConfig<S, EF, W, D, SALT>: StarkGenericConfig;

        impl<S, EF, const W: usize, const D: usize, const SALT: usize> $name<S, EF, W, D, SALT>
        where
            S: AirSuite<F: TwoAdicField>,
            EF: ExtensionField<S::F>,
            Radix2DitParallel<S::F>: Default,
            ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
            ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
            ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
        {
            /// The statement's circuit under its ID and `params`, its key
            /// set up. The parameters are the caller's: only
            /// [`Self::minimum`]'s are checked to reach 128 bits.
            pub fn new(params: ZkParams) -> Result<Self, ProveError> {
                ZkPrepared::new($id, $circuit::<S>(), params).map(Self)
            }

            /// [`Self::new`] with the named minimum of the field and
            /// extension ([`ZkParams::minimum`]).
            pub fn minimum() -> Result<Self, ProveError> {
                Self::new(ZkParams::minimum::<S::F>(EF::DIMENSION))
            }

            /// The prepared circuit.
            pub fn prepared(&self) -> &ZkPrepared<S, EF, W, D, SALT> {
                &self.0
            }

            /// This statement proving with the bulk generator `bulk`
            /// ([`ZkConfig::with_bulk_rng`]).
            pub fn with_bulk_rng(self, bulk: BulkRng) -> Self {
                Self(self.0.with_bulk_rng(bulk))
            }
        }
    };
}

zk_statement!(
    /// ZKTransfer (spec §6) in zero knowledge, `msg` bound by the
    /// transcript.
    ZkTransfer,
    StatementId::ZK_TRANSFER,
    transfer_circuit
);
zk_statement!(
    /// PoL (spec §7) in zero knowledge, `msg` bound by the transcript.
    ZkPol,
    StatementId::POL,
    pol_circuit
);
zk_statement!(
    /// PoQ (spec §8) in zero knowledge, `k_part_one` and `k_part_two`
    /// bound by the transcript. One circuit serves every role.
    ZkPoq,
    StatementId::POQ,
    poq_circuit
);

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkTransfer<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    Radix2DitParallel<S::F>: Default,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    /// A zero-knowledge proof of ZKTransfer for `public` and `witness`, with
    /// its outputs (`check_transfer`'s), `msg` bound. A public of other slot
    /// counts than the prepared circuit's `(4, 8)` is an `Err`.
    ///
    /// # Panics
    ///
    /// On a witness of another shape than the public's (`check_transfer`:
    /// other slot counts, paths of other than `DEPTH` levels, digests or
    /// secrets of other lengths; spec §6.2: it is not a witness of the
    /// statement).
    #[allow(clippy::type_complexity)]
    pub fn prove(
        &self,
        public: &TransferPublic<S::F>,
        witness: &TransferWitness<S::F>,
    ) -> Result<(ZkProof<S, EF, W, D, SALT>, TransferOutputs<S::F>), TransferProveError<ZkProveError>>
    {
        let (publics, outputs) = transfer_instance::<S, _>(public, witness)?;
        let proof = self
            .0
            .prove(&publics, &transfer_witness::<S>(witness), &[&public.msg])
            .map_err(TransferProveError::Prove)?;
        Ok((proof, outputs))
    }

    /// Verifies a ZKTransfer proof of `public` with the outputs `outputs`,
    /// `msg` bound, against the prepared circuit (the spec's `(4, 8)`
    /// slots: `public` and `outputs` of other slot counts are an `Err`).
    /// Malformed input is an `Err`, never a panic.
    pub fn verify(
        &self,
        public: &TransferPublic<S::F>,
        outputs: &TransferOutputs<S::F>,
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), TransferVerifyError> {
        let publics = transfer_verifier_publics::<S>(TransferShape::DEFAULT, public, outputs)?;
        self.0
            .verify(&publics, &[&public.msg], proof)
            .map_err(TransferVerifyError::Verify)
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkPol<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    Radix2DitParallel<S::F>: Default,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    /// A zero-knowledge proof of PoL for `public` and `witness`, with its
    /// outputs (`check_pol`'s), `msg` bound.
    #[allow(clippy::type_complexity)]
    pub fn prove(
        &self,
        public: &PolPublic<S::F>,
        witness: &PolWitness<S::F>,
    ) -> Result<(ZkProof<S, EF, W, D, SALT>, PolOutputs<S::F>), PolProveError<ZkProveError>> {
        let (publics, outputs) = pol_instance::<S, _>(public, witness)?;
        let proof = self
            .0
            .prove(&publics, &pol_witness::<S>(witness), &[&public.msg])
            .map_err(PolProveError::Prove)?;
        Ok((proof, outputs))
    }

    /// Verifies a PoL proof of `public` with the outputs `outputs`, `msg`
    /// bound. Malformed input is an `Err`, never a panic.
    pub fn verify(
        &self,
        public: &PolPublic<S::F>,
        outputs: &PolOutputs<S::F>,
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), PolVerifyError> {
        let publics = pol_public_values::<S>(public, outputs).map_err(PolVerifyError::Malformed)?;
        self.0
            .verify(&publics, &[&public.msg], proof)
            .map_err(PolVerifyError::Verify)
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkPoq<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    Radix2DitParallel<S::F>: Default,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    /// A zero-knowledge proof of PoQ for `public` and `witness`, with its
    /// output `key_nullifier` (`check_poq`'s), `k_part_one` and
    /// `k_part_two` bound.
    #[allow(clippy::type_complexity)]
    pub fn prove(
        &self,
        public: &PoqPublic<S::F>,
        witness: &PoqWitness<S::F>,
    ) -> Result<(ZkProof<S, EF, W, D, SALT>, Digest<S::F>), PoqProveError<ZkProveError>> {
        let (publics, key_nullifier) = poq_instance::<S, _>(public, witness)?;
        let proof = self
            .0
            .prove(
                &publics,
                &poq_witness::<S>(witness),
                &[&public.k_part_one, &public.k_part_two],
            )
            .map_err(PoqProveError::Prove)?;
        Ok((proof, key_nullifier))
    }

    /// Verifies a PoQ proof of `public` with the output `key_nullifier`,
    /// `k_part_one` and `k_part_two` bound. Malformed input is an `Err`,
    /// never a panic.
    pub fn verify(
        &self,
        public: &PoqPublic<S::F>,
        key_nullifier: &Digest<S::F>,
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), PoqVerifyError> {
        let publics =
            poq_public_values::<S>(public, key_nullifier).map_err(PoqVerifyError::Malformed)?;
        self.0
            .verify(&publics, &[&public.k_part_one, &public.k_part_two], proof)
            .map_err(PoqVerifyError::Verify)
    }
}
