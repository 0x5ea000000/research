//! A2's verifier (spec §13.6): it decodes the whole proof ([`crate::decode`]),
//! replays the transcript up to the opening with the proof's caps and
//! witnesses, rejects `ζ = 0` and `ζ ∈ H′ ∪ K`, checks the constraints at
//! `ζ` on the opened values, then runs Plonky3's `TwoAdicFriPcs::verify` on
//! the same duplex.
//!
//! A proof cannot make it panic. The decoder fixes every length of the
//! proof to the configuration's (each cap's roots, the rows, salts and
//! values of every query, the FRI rounds, the final polynomial) except the
//! sibling counts, which Plonky3's multi-opening check compares with the
//! count the query indices select; and `ζ` is checked before anything is
//! divided by `Z_H(ζ)` or `ζ − x`. No panic is caught.
//!
//! The verifier does not learn the batching challenge `α`, which
//! `TwoAdicFriPcs::verify` draws inside: an `α` in a proper subfield is the
//! prover's restart (§13.5, for zero knowledge), not a reason to reject.

use core::fmt;

use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{CommitmentOpening, ExtensionMmcsError, MatrixOpening, Mmcs, Pcs, PointOpening};
use p3_field::TwoAdicField;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_fri::verifier::{FriError, PowPhase};
use p3_fri::{BatchMultiOpening, CommitPhaseMultiStep, FriProof};
use p3_merkle_tree::{MerkleTreeError, PrunedMerklePaths};
use pq_air::AirSuite;
use pq_circuit::StatementAir;
use pq_prover::{ByteInputsError, ProofChallenger};
use pq_prover_b::BExt;
use pq_prover_b::encode::DecodeError;

use crate::config::{A2VerifierKey, Cap};
use crate::decode::decode;
use crate::encode::{A2Proof, Digests};
use crate::prove::{MultiProof, OpeningProof};
use crate::{A2Config, A2FriMmcs, A2Mmcs, A2Pcs, A2Stark, quotient, transcript};

/// Why a proof was rejected.
#[derive(Debug)]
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
    /// The key is not this configuration's: it has a preprocessed cap and
    /// the AIR no preprocessed column, or the converse, or its circuit
    /// digest is not a digest of the suite.
    Key,
    /// The bytes are not a proof's encoding (spec §13.4).
    Decode(DecodeError),
    /// The proof-of-work witness of the named site (`lookup`, `ood`,
    /// `batch`, `commit` or `query`) fails its check.
    Pow(&'static str),
    /// `ζ = 0` or `ζ ∈ H′ ∪ K` (spec §13.6, step 9).
    Zeta,
    /// The constraints do not hold at `ζ` on the opened values.
    Constraints,
    /// The rows opened in an input tree do not match its cap.
    InputOpening(MerkleTreeError),
    /// The values opened in an FRI layer's tree do not match its cap.
    LayerOpening(MerkleTreeError),
    /// A query's folds do not end on the final polynomial.
    FinalPoly,
    /// `TwoAdicFriPcs::verify` rejected for another reason.
    Pcs(String),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Publics { expected, got } => {
                write!(f, "{got} public values, the circuit has {expected}")
            }
            Self::ByteInputs(e) => write!(f, "byte inputs: {e:?}"),
            Self::Key => f.write_str("the key is another configuration's"),
            Self::Decode(e) => write!(f, "decoding: {e}"),
            Self::Pow(site) => write!(f, "proof of work at the {site} site"),
            Self::Zeta => f.write_str("the out-of-domain point is 0, in H′ or in K"),
            Self::Constraints => f.write_str("the constraints do not hold at ζ"),
            Self::InputOpening(e) => write!(f, "input opening: {e}"),
            Self::LayerOpening(e) => write!(f, "FRI layer opening: {e}"),
            Self::FinalPoly => f.write_str("a query does not fold to the final polynomial"),
            Self::Pcs(e) => write!(f, "commitment scheme: {e}"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<DecodeError> for VerifyError {
    fn from(e: DecodeError) -> Self {
        Self::Decode(e)
    }
}

/// The rejections of `TwoAdicFriPcs::verify` over A2's trees.
type PcsError = FriError<ExtensionMmcsError<MerkleTreeError>, MerkleTreeError>;

impl From<PcsError> for VerifyError {
    fn from(e: PcsError) -> Self {
        match e {
            FriError::InvalidPowWitness(phase) | FriError::NonCanonicalPowWitness { phase } => {
                Self::Pow(match phase {
                    PowPhase::Batch => "batch",
                    PowPhase::CommitPhase => "commit",
                    PowPhase::Query => "query",
                })
            }
            FriError::InputError(e) => Self::InputOpening(e),
            FriError::CommitPhaseMmcsError(ExtensionMmcsError::Inner(e)) => Self::LayerOpening(e),
            FriError::FinalPolyMismatch => Self::FinalPoly,
            e => Self::Pcs(e.to_string()),
        }
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> A2Config<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
    A2Stark<S, EF, W, D, SALT>: p3_uni_stark::StarkGenericConfig<
            Challenge = EF,
            Challenger = ProofChallenger<S, W, D>,
            Pcs = A2Pcs<S, EF, W, D, SALT>,
        >,
    A2Pcs<S, EF, W, D, SALT>: Pcs<
            EF,
            ProofChallenger<S, W, D>,
            Domain = TwoAdicMultiplicativeCoset<S::F>,
            Commitment = Cap<S::F, D>,
            Proof = OpeningProof<S, EF, W, D, SALT>,
            Error = PcsError,
        >,
    A2Mmcs<S, W, D, SALT>: Mmcs<S::F, Commitment = Cap<S::F, D>, MultiProof = MultiProof<S::F, D>>,
    A2FriMmcs<S, EF, W, D, SALT>:
        Mmcs<EF, Commitment = Cap<S::F, D>, MultiProof = MultiProof<S::F, D>>,
    ProofChallenger<S, W, D>:
        FieldChallenger<S::F> + GrindingChallenger<Witness = S::F> + CanObserve<Cap<S::F, D>>,
    StatementAir<S>: for<'a> p3_air::Air<
            p3_batch_stark::folder::VerifierConstraintFolderWithLookups<
                'a,
                A2Stark<S, EF, W, D, SALT>,
            >,
        >,
{
    /// Verifies `proof` for the public values `publics` and the byte inputs
    /// `byte_inputs`, with the verifier's part `key` of this configuration's
    /// key ([`crate::A2Key::verifier_key`]).
    ///
    /// For a statement, `publics` must come from its encoder
    /// ([`pq_circuit::statements::encoding`]: `pol_public_values`,
    /// `transfer_public_values`, `poq_public_values`), and `byte_inputs` must
    /// be the byte inputs of the same instance. The encoder refuses what has
    /// no encoding (a ZKTransfer `excess_value` of `2^66` or more); this
    /// function takes field elements, and does not compare the two arguments.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`] for a rejected proof; never a panic.
    pub fn verify(
        &self,
        key: &A2VerifierKey<S::F, D>,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
    ) -> Result<(), VerifyError> {
        self.verify_at(key, publics, byte_inputs, proof, |zeta| zeta)
    }

    /// [`Self::verify`] with the out-of-domain point replaced by the bad
    /// point `zeta`, which no transcript can be made to yield (feature
    /// `test-config`).
    ///
    /// # Errors
    ///
    /// As [`Self::verify`].
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn verify_with_bad_zeta(
        &self,
        key: &A2VerifierKey<S::F, D>,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
        zeta: crate::hooks::BadZeta,
    ) -> Result<(), VerifyError> {
        let (log_t, log_lde) = (self.dims.log_degree, self.dims.log_lde);
        self.verify_at(key, publics, byte_inputs, proof, |_| {
            zeta.point::<S::F, EF>(log_t, log_lde)
        })
    }

    /// The verifier, its out-of-domain point passed through `at` (the
    /// identity but for [`Self::verify_with_bad_zeta`]).
    fn verify_at(
        &self,
        key: &A2VerifierKey<S::F, D>,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
        at: impl FnOnce(EF) -> EF,
    ) -> Result<(), VerifyError> {
        let dims = &self.dims;
        let grinding = &self.params.grinding;
        let lookups = &self.lookups[..];
        let expected = self.circuit().num_public();
        if publics.len() != expected {
            return Err(VerifyError::Publics {
                expected,
                got: publics.len(),
            });
        }
        if key.prep_cap.is_some() != (dims.prep_width > 0) || key.digest.0.len() != D {
            return Err(VerifyError::Key);
        }
        let binding = self
            .binding_of(&key.digest, byte_inputs)
            .map_err(VerifyError::ByteInputs)?;
        let proof: A2Proof<S::F, EF, D> = decode::<S, EF, D>(proof, &self.proof_shape())?;

        // The caps, in the order of the openings.
        let main_cap = cap(&proof.main_cap);
        let logup_cap = proof.logup_cap.as_ref().map(cap);
        let quotient_cap = cap(&proof.quotient_cap);

        // 1–3. The binding, the public values, the preprocessed cap, the main
        // cap.
        let mut challenger = ProofChallenger::<S, W, D>::new(&binding);
        for &x in publics {
            challenger.observe(x);
        }
        if let Some(prep) = &key.prep_cap {
            challenger.observe(prep.clone());
        }
        challenger.observe(main_cap.clone());

        // 4–5. Lookup grinding, α_L and β_L, the LogUp cap.
        if !challenger.check_witness(grinding.lookup, proof.lookup_witness) {
            return Err(VerifyError::Pow("lookup"));
        }
        let challenges = if lookups.is_empty() {
            Vec::new()
        } else {
            let alpha: EF = challenger.sample_algebra_element();
            let beta: EF = challenger.sample_algebra_element();
            transcript::lookup_challenges(lookups, alpha, beta)
        };
        if let Some(cap) = &logup_cap {
            challenger.observe(cap.clone());
        }

        // 6–7. The constraint challenge, the quotient cap.
        let alpha_c: EF = challenger.sample_algebra_element();
        challenger.observe(quotient_cap.clone());

        // 8–9. Out-of-domain grinding, then ζ outside {0} ∪ H′ ∪ K.
        if !challenger.check_witness(grinding.ood, proof.ood_witness) {
            return Err(VerifyError::Pow("ood"));
        }
        let zeta = at(challenger.sample_algebra_element());
        if !transcript::zeta_ok::<S::F, EF>(zeta, dims.log_degree, dims.log_lde) {
            return Err(VerifyError::Zeta);
        }

        // The constraints at ζ. The decoder gives one entry of `opened` per
        // opened tree.
        let openings = quotient::Openings::new(
            proof.opened.iter().map(|points| &points[..]),
            key.prep_cap.is_some(),
            logup_cap.is_some(),
        );
        if !quotient::constraints_hold_at::<A2Stark<S, EF, W, D, SALT>, _>(
            self.circuit().air(),
            lookups,
            publics,
            dims.log_h,
            &openings,
            &challenges,
            alpha_c,
            zeta,
            dims.chunks,
            dims.chunk_span,
        ) {
            return Err(VerifyError::Constraints);
        }

        // 10. The opening, with the claims of the proof's values.
        let points = [zeta, zeta * S::F::two_adic_generator(dims.log_h)];
        let claims = key
            .prep_cap
            .iter()
            .cloned()
            .chain([main_cap])
            .chain(logup_cap)
            .chain([quotient_cap])
            .zip(&proof.opened)
            .map(|(commitment, opened)| CommitmentOpening {
                commitment,
                matrices: vec![MatrixOpening {
                    domain: self.h_prime(),
                    points: points
                        .iter()
                        .zip(opened)
                        .map(|(&point, values)| PointOpening {
                            point,
                            values: values.clone(),
                        })
                        .collect(),
                }],
            })
            .collect();
        Pcs::<EF, ProofChallenger<S, W, D>>::verify(
            &self.verifier_pcs(),
            claims,
            &fri_proof::<S, EF, W, D, SALT>(proof),
            &mut challenger,
        )?;
        Ok(())
    }
}

/// A decoded cap, `2^{c'}` digests, as Plonky3's.
fn cap<F: Copy, const D: usize>(roots: &Digests<F, D>) -> Cap<F, D> {
    Cap::new(roots.clone())
}

/// Items 7–12 of a decoded proof (spec §13.4) as Plonky3's opening proof.
fn fri_proof<S, EF, const W: usize, const D: usize, const SALT: usize>(
    proof: A2Proof<S::F, EF, D>,
) -> OpeningProof<S, EF, W, D, SALT>
where
    S: AirSuite,
    EF: BExt<S::F>,
    A2Mmcs<S, W, D, SALT>: Mmcs<S::F, MultiProof = MultiProof<S::F, D>>,
    A2FriMmcs<S, EF, W, D, SALT>:
        Mmcs<EF, Commitment = Cap<S::F, D>, MultiProof = MultiProof<S::F, D>>,
{
    FriProof {
        batch_pow_witness: proof.batch_witness,
        commit_phase_commits: proof.layer_caps.iter().map(cap).collect(),
        commit_pow_witnesses: proof.commit_witnesses,
        input_openings: proof
            .input_openings
            .into_iter()
            .map(|o| BatchMultiOpening {
                opened_values: one_matrix(o.rows),
                opening_proof: multi_proof(o.salts, o.siblings),
            })
            .collect(),
        commit_phase_openings: proof
            .layer_openings
            .into_iter()
            .map(|o| CommitPhaseMultiStep {
                sibling_values: o.values,
                opening_proof: multi_proof(o.salts, o.siblings),
            })
            .collect(),
        final_poly: proof.final_poly,
        query_pow_witness: proof.query_witness,
    }
}

/// Per query, the rows of a tree's one matrix.
fn one_matrix<T>(rows: Vec<Vec<T>>) -> Vec<Vec<Vec<T>>> {
    rows.into_iter().map(|row| vec![row]).collect()
}

fn multi_proof<F, const D: usize>(salts: Vec<Vec<F>>, siblings: Digests<F, D>) -> MultiProof<F, D> {
    (
        one_matrix(salts),
        PrunedMerklePaths {
            sibling_hashes: siblings,
        },
    )
}
