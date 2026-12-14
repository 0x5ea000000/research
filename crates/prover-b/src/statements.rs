//! Prover B's zero-knowledge proofs of the three statements, with the
//! binding of spec §12.2: [`BTransfer`], [`BPol`], [`BPoq`], each a
//! statement circuit, its [`StatementId`] and its configuration, prepared
//! once ([`Prepared`]), with FRI (§12.7) as the default IOPP. With `I =`
//! [`Stir`](crate::Stir) the same wrappers prove with STIR (§12.8):
//! `BTransfer<S, EF, Stir>`, `BPol<S, EF, Stir>`, `BPoq<S, EF, Stir>`, with
//! [`StirParams`](crate::StirParams) as the IOPP's parameters, and with `I =`
//! [`Whir`](crate::Whir) with WHIR (§12.9), with
//! [`WhirParams`](crate::WhirParams).
//!
//! As prover A's wrappers do, the statement fixes the circuit, the ID and the
//! byte inputs together: `msg` (ZKTransfer, PoL), `k_part_one` then
//! `k_part_two` (PoQ), taken from the public inputs at their fixed length.
//! The public values, the witness and the instance checks are those of
//! `pq_circuit`'s statements; the proof is B's (a byte string, §12.4).

use core::convert::Infallible;
use core::fmt;

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_circuit::statements::encoding::{
    PublicEncodingError, check_transfer_shape, pol_public_values, pol_witness, poq_public_values,
    poq_witness, transfer_public_values, transfer_witness,
};
use pq_circuit::statements::pol::{PolProveError, pol_circuit, pol_instance};
use pq_circuit::statements::poq::{PoqProveError, poq_circuit, poq_instance};
use pq_circuit::statements::transfer::{TransferProveError, transfer_circuit, transfer_instance};
use pq_primitives::Digest;
use pq_prover::{BulkRng, StatementId};
use pq_statements::pol::{PolOutputs, PolPublic, PolViolation, PolWitness};
use pq_statements::poq::{PoqPublic, PoqViolation, PoqWitness};
use pq_statements::transfer::{
    TransferOutputs, TransferPublic, TransferShape, TransferViolation, TransferWitness,
};

use crate::ConfigError;
use crate::field::BExt;
use crate::iopp::Iopp;
use crate::iopp::fri::Fri;
use crate::stark::{BParams, Prepared, ProveError, VerifyError};

/// Why a statement's prover returns no proof; `V` is the statement's
/// violation (`check_transfer`'s, `check_pol`'s, `check_poq`'s).
#[derive(Debug)]
pub enum StatementProveError<V> {
    /// A public input has no encoding, or (ZKTransfer) slot counts other
    /// than the circuit's.
    Malformed(PublicEncodingError),
    /// The instance violates the statement.
    Statement(V),
    /// B's prover failed.
    Prove(ProveError),
}

impl<V: fmt::Debug> fmt::Display for StatementProveError<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed(e) => write!(f, "malformed public input: {e:?}"),
            Self::Statement(v) => write!(f, "the instance violates the statement: {v:?}"),
            Self::Prove(e) => write!(f, "{e}"),
        }
    }
}

impl<V: fmt::Debug> std::error::Error for StatementProveError<V> {}

/// Why a statement's proof is rejected. Malformed input is an `Err`, never
/// a panic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatementVerifyError {
    /// A public input or output has no encoding, or (ZKTransfer) slot counts
    /// other than the circuit's.
    Malformed(PublicEncodingError),
    /// B's verifier rejects the proof.
    Verify(VerifyError),
}

impl fmt::Display for StatementVerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed(e) => write!(f, "malformed public input: {e:?}"),
            Self::Verify(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for StatementVerifyError {}

/// Defines a statement's wrapper around [`Prepared`].
macro_rules! b_statement {
    (
        $(#[$doc:meta])*
        $name:ident, $id:expr, $circuit:ident
    ) => {
        $(#[$doc])*
        pub struct $name<S: AirSuite, EF: BExt<S::F>, I: Iopp<S, EF> = Fri>(Prepared<S, EF, I>);

        impl<S, EF, I> $name<S, EF, I>
        where
            S: AirSuite,
            S::F: TwoAdicField + Ord,
            EF: BExt<S::F>,
            I: Iopp<S, EF>,
        {
            /// The statement's circuit under its ID, `params` and the IOPP's
            /// `iopp` (configuration checks of spec §12.6, fail closed).
            ///
            /// # Errors
            ///
            /// A [`ConfigError`] for a refused configuration.
            pub fn new(params: BParams, iopp: I::Params) -> Result<Self, ConfigError> {
                Prepared::new($id, $circuit::<S>(), params, iopp).map(Self)
            }

            /// The prepared circuit.
            pub fn prepared(&self) -> &Prepared<S, EF, I> {
                &self.0
            }

            /// This statement proving with the bulk generator `bulk`
            /// ([`Prepared::with_bulk_rng`]).
            pub fn with_bulk_rng(self, bulk: BulkRng) -> Self {
                Self(self.0.with_bulk_rng(bulk))
            }
        }
    };
}

b_statement!(
    /// ZKTransfer (spec §6) in zero knowledge, `msg` bound by the
    /// transcript, the spec's `(4, 8)` slots.
    BTransfer,
    StatementId::ZK_TRANSFER,
    transfer_circuit
);
b_statement!(
    /// PoL (spec §7) in zero knowledge, `msg` bound by the transcript.
    BPol,
    StatementId::POL,
    pol_circuit
);
b_statement!(
    /// PoQ (spec §8) in zero knowledge, `k_part_one` and `k_part_two` bound
    /// by the transcript. One circuit serves every role.
    BPoq,
    StatementId::POQ,
    poq_circuit
);

impl<S, EF, I> BTransfer<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// A zero-knowledge proof of ZKTransfer for `public` and `witness`, with
    /// its outputs (`check_transfer`'s), `msg` bound. A public of other slot
    /// counts than the circuit's `(4, 8)` is an `Err`.
    ///
    /// # Panics
    ///
    /// On a witness of another shape than the public's (`check_transfer`;
    /// spec §6.2: it is not a witness of the statement).
    #[allow(clippy::type_complexity)]
    pub fn prove(
        &self,
        public: &TransferPublic<S::F>,
        witness: &TransferWitness<S::F>,
    ) -> Result<(Vec<u8>, TransferOutputs<S::F>), StatementProveError<TransferViolation>> {
        let (publics, outputs) =
            transfer_instance::<S, Infallible>(public, witness).map_err(|e| match e {
                TransferProveError::Malformed(m) => StatementProveError::Malformed(m),
                TransferProveError::Statement(v) => StatementProveError::Statement(v),
            })?;
        let proof = self
            .0
            .prove(&publics, &transfer_witness::<S>(witness), &[&public.msg])
            .map_err(StatementProveError::Prove)?;
        Ok((proof, outputs))
    }

    /// Verifies a ZKTransfer proof of `public` with the outputs `outputs`,
    /// `msg` bound; `public` and `outputs` of other slot counts than the
    /// circuit's are an `Err`.
    ///
    /// # Errors
    ///
    /// A [`StatementVerifyError`]; never a panic.
    pub fn verify(
        &self,
        public: &TransferPublic<S::F>,
        outputs: &TransferOutputs<S::F>,
        proof: &[u8],
    ) -> Result<(), StatementVerifyError> {
        check_transfer_shape(TransferShape::DEFAULT, public, outputs)
            .map_err(StatementVerifyError::Malformed)?;
        let publics = transfer_public_values::<S>(public, outputs)
            .map_err(StatementVerifyError::Malformed)?;
        self.0
            .verify(&publics, &[&public.msg], proof)
            .map_err(StatementVerifyError::Verify)
    }
}

impl<S, EF, I> BPol<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// A zero-knowledge proof of PoL for `public` and `witness`, with its
    /// outputs (`check_pol`'s), `msg` bound.
    #[allow(clippy::type_complexity)]
    pub fn prove(
        &self,
        public: &PolPublic<S::F>,
        witness: &PolWitness<S::F>,
    ) -> Result<(Vec<u8>, PolOutputs<S::F>), StatementProveError<PolViolation>> {
        let (publics, outputs) =
            pol_instance::<S, Infallible>(public, witness).map_err(|e| match e {
                PolProveError::Malformed(m) => StatementProveError::Malformed(m),
                PolProveError::Statement(v) => StatementProveError::Statement(v),
            })?;
        let proof = self
            .0
            .prove(&publics, &pol_witness::<S>(witness), &[&public.msg])
            .map_err(StatementProveError::Prove)?;
        Ok((proof, outputs))
    }

    /// Verifies a PoL proof of `public` with the outputs `outputs`, `msg`
    /// bound.
    ///
    /// # Errors
    ///
    /// A [`StatementVerifyError`]; never a panic.
    pub fn verify(
        &self,
        public: &PolPublic<S::F>,
        outputs: &PolOutputs<S::F>,
        proof: &[u8],
    ) -> Result<(), StatementVerifyError> {
        let publics =
            pol_public_values::<S>(public, outputs).map_err(StatementVerifyError::Malformed)?;
        self.0
            .verify(&publics, &[&public.msg], proof)
            .map_err(StatementVerifyError::Verify)
    }
}

impl<S, EF, I> BPoq<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// A zero-knowledge proof of PoQ for `public` and `witness`, with its
    /// output `key_nullifier` (`check_poq`'s), `k_part_one` and
    /// `k_part_two` bound.
    #[allow(clippy::type_complexity)]
    pub fn prove(
        &self,
        public: &PoqPublic<S::F>,
        witness: &PoqWitness<S::F>,
    ) -> Result<(Vec<u8>, Digest<S::F>), StatementProveError<PoqViolation>> {
        let (publics, key_nullifier) =
            poq_instance::<S, Infallible>(public, witness).map_err(|e| match e {
                PoqProveError::Malformed(m) => StatementProveError::Malformed(m),
                PoqProveError::Statement(v) => StatementProveError::Statement(v),
            })?;
        let proof = self
            .0
            .prove(
                &publics,
                &poq_witness::<S>(witness),
                &[&public.k_part_one, &public.k_part_two],
            )
            .map_err(StatementProveError::Prove)?;
        Ok((proof, key_nullifier))
    }

    /// Verifies a PoQ proof of `public` with the output `key_nullifier`,
    /// `k_part_one` and `k_part_two` bound.
    ///
    /// # Errors
    ///
    /// A [`StatementVerifyError`]; never a panic.
    pub fn verify(
        &self,
        public: &PoqPublic<S::F>,
        key_nullifier: &Digest<S::F>,
        proof: &[u8],
    ) -> Result<(), StatementVerifyError> {
        let publics = poq_public_values::<S>(public, key_nullifier)
            .map_err(StatementVerifyError::Malformed)?;
        self.0
            .verify(&publics, &[&public.k_part_one, &public.k_part_two], proof)
            .map_err(StatementVerifyError::Verify)
    }
}
