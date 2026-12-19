//! A2's prover (spec §13.5, §13.6): attempts in the protocol order of
//! §13.6, each with six bulk generators forked from its root, restarted
//! (fresh counter, fresh entropy, fresh forks) on a zero LogUp
//! fingerprint, on `ζ = 0` or `ζ ∈ H′ ∪ K`, or on a batching challenge `α`
//! in a proper subfield of `EF`; at most `MAX_ATTEMPTS` attempts, no proof
//! of a rejected attempt released.
//!
//! Each restart is decided by a check before anything that would divide by
//! zero: the fingerprints before the LogUp gadget inverts them, `ζ` before
//! `TwoAdicFriPcs::open` inverts `ζ` and `ζ − x`. No panic is caught. The
//! prover learns `α` by replaying `open`'s transcript on a copy of the
//! duplex taken before the call, as a verifier would: Plonky3's
//! `PcsVerifierTranscript` on the claims of step 10, the batch witness, and
//! `verify_fri` on the FRI proof, run to `finish`.
//!
//! The six generators of an attempt, in fork order (§13.5): the main
//! trace's masks, the LogUp trace's masks, the quotient's masks, the
//! randomizer, the input trees' salts (the input `MerkleTreeHidingMmcs`),
//! FRI's layer salts (the trees under FRI's `ExtensionMmcs`). Each serves
//! its purpose only, and no commitment scheme or PCS is cloned.

use std::borrow::Cow;

use core::fmt;
use core::marker::PhantomData;

use p3_air::BaseAir;
use p3_air::symbolic::SymbolicExpressionExt;
use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{
    CommitmentWithOpeningPoints, ExtensionMmcs, MatrixOpening, OpenedValues, OpeningRequest, Pcs,
    PointOpening,
};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{Algebra, Field, PrimeCharacteristicRing, TwoAdicField};
use p3_fri::verifier::verify_fri;
use p3_fri::{
    BatchMultiOpening, CommitPhaseMultiStep, FriProof, PcsShape, PcsVerifierTranscript,
    TwoAdicFriFolding, TwoAdicFriFoldingForMmcs,
};
use p3_lookup::{InteractionSymbolicBuilder, LogUpGadget, LookupProtocol};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::PrunedMerklePaths;
use pq_air::AirSuite;
use pq_circuit::{StatementAir, WitnessError};
use pq_prover::{ByteInputsError, ProofChallenger, ProofRng, os_entropy};
use pq_prover_b::BExt;
use pq_prover_b::zk::{masks, randomizer};
use pq_security::prover_a2::MAX_ATTEMPTS;
use rand::SeedableRng;

use crate::config::{A2Key, Cap, TreeData};
use crate::encode::{self, A2Proof, InputOpening, LayerOpening};
use crate::hooks::{Draw, Hooks};
#[cfg(feature = "test-config")]
use crate::hooks::{Faults, Traced};
use crate::quotient::{self, OnQuotientDomain};
use crate::{A2Config, A2FriMmcs, A2Mmcs, A2Pcs, A2Stark, transcript};

/// Why no A2 proof was produced.
#[derive(Debug)]
pub enum ProveError {
    /// The byte inputs are not the statement's (count or lengths).
    ByteInputs(ByteInputsError),
    /// The circuit refused the public values or the witness.
    Witness(WitnessError),
    /// The trace does not satisfy the constraints: the quotient has a
    /// coefficient of index `≥ K_q` (spec §13.6).
    Unsatisfied,
    /// The entropy source failed.
    Entropy(String),
    /// Plonky3's commitment scheme refused a commitment or an opening.
    Pcs(String),
    /// The constraints do not hold at `ζ` on the prover's own openings
    /// (spec §13.6, the check before release; a prover bug).
    Constraints,
    /// The openings do not have the calculator's number of batched terms
    /// (spec §13.6; a prover bug).
    BatchedTerms {
        /// The (base column, point) pairs opened.
        opened: usize,
        /// The calculator's count.
        expected: usize,
    },
    /// The replay of `open`'s transcript failed (a prover bug).
    Replay(String),
    /// Every attempt restarted (spec §13.5).
    TooManyRetries {
        /// The attempts made.
        attempts: usize,
    },
}

impl fmt::Display for ProveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ByteInputs(e) => write!(f, "byte inputs: {e:?}"),
            Self::Witness(e) => write!(f, "witness: {e:?}"),
            Self::Unsatisfied => f.write_str("the trace does not satisfy the constraints"),
            Self::Entropy(e) => write!(f, "entropy: {e}"),
            Self::Pcs(e) => write!(f, "commitment scheme: {e}"),
            Self::Constraints => f.write_str("the constraints do not hold at ζ"),
            Self::BatchedTerms { opened, expected } => {
                write!(
                    f,
                    "{opened} batched terms opened, the calculator counts {expected}"
                )
            }
            Self::Replay(e) => write!(f, "replay of the opening: {e}"),
            Self::TooManyRetries { attempts } => {
                write!(f, "{attempts} attempts restarted")
            }
        }
    }
}

impl std::error::Error for ProveError {}

/// Why an attempt restarted (spec §13.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Restart {
    /// A LogUp fingerprint is zero on a row of `H`.
    LogUpZero,
    /// `ζ = 0` or `ζ ∈ H′ ∪ K`.
    Zeta,
    /// The batching challenge `α` lies in a proper subfield of `EF`.
    Alpha,
}

/// A released proof: its encoding and the attempts it took.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proven {
    /// The proof's encoding (spec §13.4).
    pub bytes: Vec<u8>,
    /// The attempts made, the released one included.
    pub attempts: usize,
    /// Why each earlier attempt restarted, in order.
    pub restarts: Vec<Restart>,
}

/// A committed tree: its cap and its prover data.
type Committed<F, const D: usize> = (Cap<F, D>, TreeData<F, D>);

/// The input-tree multi-opening Plonky3 returns: per query the salts of the
/// tree's one matrix, and the pruned siblings.
pub(crate) type MultiProof<F, const D: usize> = (Vec<Vec<Vec<F>>>, PrunedMerklePaths<F, D>);

/// Plonky3's opening proof over A2's trees.
pub type OpeningProof<S, EF, const W: usize, const D: usize, const SALT: usize> = FriProof<
    EF,
    A2FriMmcs<S, EF, W, D, SALT>,
    <S as pq_primitives::Suite>::F,
    Vec<BatchMultiOpening<<S as pq_primitives::Suite>::F, A2Mmcs<S, W, D, SALT>>>,
>;

/// What the LogUp gadget reads besides its challenges (spec §13.6, steps
/// 4–5), on `H`.
struct LookupInputs<'a, F: Clone + Send + Sync> {
    trace: &'a RowMajorMatrix<F>,
    prep: Option<RowMajorMatrix<F>>,
    periodic: Cow<'a, [Vec<F>]>,
    publics: &'a [F],
}

/// The LogUp tree of an attempt: the committed masked trace and its values
/// on the quotient domain.
struct LogUpTree<F: Clone + Send + Sync, const D: usize> {
    committed: Committed<F, D>,
    on_quotient: RowMajorMatrix<F>,
}

/// The challenges the constraints at `ζ` are checked with.
pub(crate) struct AtZeta<'a, F, EF> {
    pub(crate) publics: &'a [F],
    pub(crate) lookup_challenges: &'a [EF],
    pub(crate) alpha_c: EF,
    pub(crate) zeta: EF,
}

/// What `TwoAdicFriPcs::open` returns.
pub(crate) type Opening<S, EF, const W: usize, const D: usize, const SALT: usize> =
    (OpenedValues<EF>, OpeningProof<S, EF, W, D, SALT>);

/// An input tree of an attempt: its cap, its prover data and its points.
pub(crate) struct Opened<'a, F: Clone + Send + Sync, EF, const D: usize> {
    pub(crate) cap: Cap<F, D>,
    pub(crate) data: &'a TreeData<F, D>,
    pub(crate) points: Vec<EF>,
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
            ProverData = TreeData<S::F, D>,
            Proof = OpeningProof<S, EF, W, D, SALT>,
        >,
    A2Mmcs<S, W, D, SALT>: p3_commit::Mmcs<
            S::F,
            Commitment = Cap<S::F, D>,
            ProverData<RowMajorMatrix<S::F>> = TreeData<S::F, D>,
            MultiProof = MultiProof<S::F, D>,
            Error: Sync,
            MultiProof: Sync,
        >,
    A2FriMmcs<S, EF, W, D, SALT>:
        p3_commit::Mmcs<EF, Commitment = Cap<S::F, D>, MultiProof = MultiProof<S::F, D>>,
    ProofChallenger<S, W, D>: FieldChallenger<S::F>
        + GrindingChallenger<Witness = S::F>
        + CanObserve<Cap<S::F, D>>
        + Clone,
    StatementAir<S>: p3_air::Air<InteractionSymbolicBuilder<S::F, EF>>
        + for<'a> p3_air::Air<
            p3_batch_stark::folder::ProverConstraintFolderWithLookups<
                'a,
                A2Stark<S, EF, W, D, SALT>,
            >,
        > + for<'a> p3_air::Air<
            p3_batch_stark::folder::VerifierConstraintFolderWithLookups<
                'a,
                A2Stark<S, EF, W, D, SALT>,
            >,
        >,
    SymbolicExpressionExt<S::F, EF>: Algebra<EF>,
{
    /// A proof that `publics` are the public values of a witness of the
    /// statement, with operating-system entropy: its encoding (spec §13.4).
    ///
    /// For a statement, `publics` must come from its encoder
    /// ([`pq_circuit::statements::encoding`]: `pol_public_values`,
    /// `transfer_public_values`, `poq_public_values`), and `byte_inputs` must
    /// be the byte inputs of the same instance: the proof binds both as
    /// given, and this function does not compare them.
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    pub fn prove(
        &self,
        key: &A2Key<S::F, D>,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<Vec<u8>, ProveError> {
        self.prove_with_entropy(key, publics, witness, byte_inputs, os_entropy)
            .map(|p| p.bytes)
    }

    /// [`Self::prove`] with the entropy `e` of each attempt from `entropy`
    /// (spec §13.5: the attempt root is the hedge stream of `binding ‖ [a]
    /// ‖ public values ‖ witness ‖ bytes_to_elems(e)`), with the attempt
    /// count.
    ///
    /// **Entropy contract.** `entropy` must return fresh, uniformly random
    /// bytes on every call, as `pq_prover::os_entropy` does: the
    /// zero-knowledge claim assumes it. Identical inputs and entropy give
    /// the identical proof.
    ///
    /// # Errors
    ///
    /// A [`ProveError`]; an `Err` of `entropy` is [`ProveError::Entropy`].
    pub fn prove_with_entropy(
        &self,
        key: &A2Key<S::F, D>,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        self.prove_hooked(
            key,
            publics,
            witness,
            byte_inputs,
            entropy,
            &mut Hooks::none(),
        )
    }

    /// A proof of the main trace `trace` (a mutated one, for the
    /// cross-check of the provers) by the cheating prover
    /// [`crate::testing::Cheat::WrongQuotient`]: what it emits for a trace
    /// that does not satisfy the AIR, a verifier rejects. The hedge's witness
    /// is the trace's cells (feature `test-config`).
    ///
    /// # Errors
    ///
    /// As [`Self::prove_with_entropy`].
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn prove_trace(
        &self,
        key: &A2Key<S::F, D>,
        publics: &[S::F],
        trace: &pq_circuit::Trace<S::F>,
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
    ) -> Result<Vec<u8>, ProveError> {
        let faults = Faults {
            cheat: Some(crate::hooks::Cheat::WrongQuotient),
            ..Faults::default()
        };
        let binding = self
            .binding(key, byte_inputs)
            .map_err(ProveError::ByteInputs)?;
        self.prove_main(
            key,
            publics,
            &trace.main.values,
            &trace.main,
            &binding,
            || Ok(entropy),
            &mut Hooks::new(&faults, &mut Vec::new()),
        )
        .map(|p| p.bytes)
    }

    /// [`Self::prove_with_entropy`] with forced restarts `faults` and the
    /// record of every attempt's draws (feature `test-config`).
    ///
    /// # Errors
    ///
    /// As [`Self::prove_with_entropy`].
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn prove_traced(
        &self,
        key: &A2Key<S::F, D>,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
        faults: &Faults,
    ) -> Result<Traced<S::F>, ProveError> {
        let mut draws = Vec::new();
        let mut hooks = Hooks::new(faults, &mut draws);
        let proven = self.prove_hooked(key, publics, witness, byte_inputs, entropy, &mut hooks)?;
        Ok((proven, draws))
    }

    fn prove_hooked(
        &self,
        key: &A2Key<S::F, D>,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<Proven, ProveError> {
        let binding = self
            .binding(key, byte_inputs)
            .map_err(ProveError::ByteInputs)?;
        let trace = self
            .circuit()
            .trace(publics, witness)
            .map_err(ProveError::Witness)?
            .main;
        self.prove_main(key, publics, witness, &trace, &binding, entropy, hooks)
    }

    /// The attempts on the main trace `trace`, their roots hedged on
    /// `witness`.
    #[allow(clippy::too_many_arguments)]
    fn prove_main(
        &self,
        key: &A2Key<S::F, D>,
        publics: &[S::F],
        witness: &[S::F],
        trace: &RowMajorMatrix<S::F>,
        binding: &[S::F],
        mut entropy: impl FnMut() -> Result<[u8; 32], String>,
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<Proven, ProveError> {
        let mut restarts = Vec::new();
        for attempt in 0..MAX_ATTEMPTS {
            let e = entropy().map_err(ProveError::Entropy)?;
            let mut root = ProofRng::attempt_root(binding, attempt as u64, publics, witness, &e);
            hooks.start(attempt);
            match self.attempt(key, trace, publics, binding, &mut root, attempt, hooks)? {
                Ok(proof) => {
                    return Ok(Proven {
                        bytes: encode::encode::<S, EF, D>(&proof),
                        attempts: attempt + 1,
                        restarts,
                    });
                }
                Err(restart) => {
                    hooks.restarted(restart);
                    restarts.push(restart);
                }
            }
        }
        Err(ProveError::TooManyRetries {
            attempts: MAX_ATTEMPTS,
        })
    }

    /// `w + Z_H·r` for each column of `evals` (the trace on `H`, natural
    /// order) and its mask `mask`: the coefficients, `T` rows.
    fn masked(
        &self,
        evals: RowMajorMatrix<S::F>,
        mask: &RowMajorMatrix<S::F>,
    ) -> RowMajorMatrix<S::F> {
        let n = evals.height();
        let mut coeffs = quotient::coefficients(&self.dft, evals);
        let width = coeffs.width();
        coeffs
            .values
            .resize(width << self.dims.log_degree, S::F::ZERO);
        masks::mask_trace(&mut coeffs, n, mask);
        coeffs
    }

    /// `TwoAdicFriPcs::commit` of the matrix whose evaluations on `H′` are
    /// `evals`.
    fn commit(
        &self,
        pcs: &A2Pcs<S, EF, W, D, SALT>,
        evals: RowMajorMatrix<S::F>,
    ) -> Result<Committed<S::F, D>, ProveError> {
        Pcs::<EF, ProofChallenger<S, W, D>>::commit(pcs, [(self.h_prime(), evals)])
            .map_err(|e| ProveError::Pcs(format!("{e:?}")))
    }

    /// One attempt (spec §13.6, steps 2–11): its proof, or why it restarts.
    #[allow(clippy::too_many_arguments)]
    fn attempt(
        &self,
        key: &A2Key<S::F, D>,
        trace: &RowMajorMatrix<S::F>,
        publics: &[S::F],
        binding: &[S::F],
        root: &mut ProofRng<S>,
        attempt: usize,
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<Result<A2Proof<S::F, EF, D>, Restart>, ProveError> {
        let dims = &self.dims;
        let params = &self.params;
        let k = <EF as p3_field::BasedVectorSpace<S::F>>::DIMENSION;
        let t = 1usize << dims.log_degree;
        let air = self.circuit().air();
        let lookups = &self.lookups[..];

        // The six generators, in fork order (§13.5).
        let mut fork = || ProofRng::bulk_from_rng(root, self.bulk);
        let mut main_rng = fork();
        let mut logup_rng = fork();
        let mut quotient_rng = fork();
        let mut randomizer_rng = fork();
        let input_salts = fork();
        let fri_salts = fork();
        let pcs = self.pcs(input_salts, fri_salts);
        let mut challenger = ProofChallenger::<S, W, D>::new(binding);

        // 2. The main tree.
        let main_mask = masks::draw_trace(&mut main_rng, dims.trace_mask, dims.main_width);
        let main_mask = hooks.main_mask(main_mask);
        hooks.record(Draw::Main(&main_mask));
        let main_coeffs = self.masked(trace.clone(), &main_mask);
        let main_q = quotient::on_coset(&self.dft, &main_coeffs, dims.log_quotient_domain);
        let (main_cap, main_data) =
            self.commit(&pcs, quotient::on_subgroup(&self.dft, main_coeffs))?;

        // 3. The public values, the preprocessed cap, the main cap.
        for &x in publics {
            challenger.observe(x);
        }
        if let Some(prep) = &key.prep {
            challenger.observe(prep.cap.clone());
        }
        challenger.observe(main_cap.clone());

        // 4. Lookup grinding, then α_L and β_L.
        let lookup_witness = challenger.grind(params.grinding.lookup);
        let inputs = LookupInputs {
            trace,
            prep: key.prep.as_ref().map(|p| p.trace.clone()),
            periodic: BaseAir::<S::F>::periodic_columns(air),
            publics,
        };
        let challenges =
            self.lookup_challenges(&inputs, &mut challenger, hooks.zero_fingerprint(attempt));

        // 5. The zero-fingerprint check, then the LogUp tree.
        let (logup, logup_q) = if lookups.is_empty() {
            (None, None)
        } else {
            let Some(tree) = self.logup_tree(&pcs, &inputs, &challenges, &mut logup_rng, hooks)?
            else {
                return Ok(Err(Restart::LogUpZero));
            };
            challenger.observe(tree.committed.0.clone());
            (Some(tree.committed), Some(tree.on_quotient))
        };

        // 6. The constraint challenge.
        let alpha_c: EF = challenger.sample_algebra_element();

        // 7. The quotient tree.
        let values = quotient::quotient_on_domain::<A2Stark<S, EF, W, D, SALT>, _>(
            &pcs,
            air,
            publics,
            lookups,
            TwoAdicMultiplicativeCoset::new(S::F::ONE, dims.log_h).expect("H"),
            TwoAdicMultiplicativeCoset::new(S::F::GENERATOR, dims.log_quotient_domain)
                .expect("the quotient domain"),
            &OnQuotientDomain {
                main: &main_q,
                logup: logup_q.as_ref(),
                prep: key.prep.as_ref().map(|p| &p.on_quotient),
            },
            &challenges,
            alpha_c,
        );
        drop((main_q, logup_q));
        let q = quotient::interpolate(&self.dft, values, dims.quotient_coeffs)
            .or_else(|cut| hooks.unsatisfied(cut))?;
        let q_masks = masks::draw_quotient(&mut quotient_rng, dims.chunks, dims.quotient_mask, k);
        hooks.record(Draw::Quotient(&q_masks));
        let r = randomizer::draw(&mut randomizer_rng, t, k);
        hooks.record(Draw::Randomizer(&r));
        let matrix =
            quotient::quotient_matrix(&self.dft, &q, dims.chunk_span, dims.chunks, &q_masks, &r, t);
        let (quotient_cap, quotient_data) = self.commit(&pcs, matrix)?;
        challenger.observe(quotient_cap.clone());

        // 8. Out-of-domain grinding, then ζ.
        let ood_witness = challenger.grind(params.grinding.ood);
        let zeta: EF = challenger.sample_algebra_element();
        let zeta = hooks.zeta(attempt, zeta, dims.log_degree, dims.log_lde);

        // 9. ζ outside {0} ∪ H′ ∪ K.
        if !transcript::zeta_ok::<S::F, EF>(zeta, dims.log_degree, dims.log_lde) {
            return Ok(Err(Restart::Zeta));
        }

        // 10. The opening.
        let trees = self.opened_trees(
            key,
            (&main_cap, &main_data),
            logup.as_ref(),
            (&quotient_cap, &quotient_data),
            zeta,
        );
        #[cfg(feature = "test-config")]
        hooks.committed(|| self.committed_rows(&trees));
        let at = AtZeta {
            publics,
            lookup_challenges: &challenges,
            alpha_c,
            zeta,
        };
        let (opened, fri) = self.open_checked(&pcs, &challenger, &trees, &at, hooks)?;

        // 11. α, from a replay of `open`'s transcript.
        let alpha = hooks.alpha(
            attempt,
            self.recover_alpha(challenger, &trees, &opened, &fri),
        )?;
        if transcript::alpha_in_proper_subfield::<S::F, EF>(alpha) {
            return Ok(Err(Restart::Alpha));
        }

        let proof = A2Proof {
            main_cap: main_cap.roots().to_vec(),
            lookup_witness,
            logup_cap: logup.as_ref().map(|(cap, _)| cap.roots().to_vec()),
            quotient_cap: quotient_cap.roots().to_vec(),
            ood_witness,
            opened: opened
                .into_iter()
                .map(|round| round.into_iter().next().expect("one matrix per tree"))
                .collect(),
            batch_witness: fri.batch_pow_witness,
            layer_caps: fri
                .commit_phase_commits
                .iter()
                .map(|cap| cap.roots().to_vec())
                .collect(),
            commit_witnesses: fri.commit_pow_witnesses.clone(),
            final_poly: fri.final_poly.clone(),
            query_witness: fri.query_pow_witness,
            input_openings: fri.input_openings.iter().map(input_opening).collect(),
            layer_openings: fri
                .commit_phase_openings
                .iter()
                .map(layer_opening)
                .collect(),
        };
        // The batch the calculator's soundness terms count.
        let batched = proof.batched_terms();
        if batched != dims.n_batched {
            return Err(ProveError::BatchedTerms {
                opened: batched,
                expected: dims.n_batched,
            });
        }
        Ok(Ok(proof))
    }

    /// The per-lookup challenges from `α_L` and `β_L`, drawn from
    /// `challenger` (none without bus interactions). With `zero_fingerprint`
    /// (a test's forced restart), `α_L` is shifted so that the first tuple of
    /// the first lookup has a zero fingerprint on row 0.
    fn lookup_challenges(
        &self,
        inputs: &LookupInputs<'_, S::F>,
        challenger: &mut ProofChallenger<S, W, D>,
        zero_fingerprint: bool,
    ) -> Vec<EF> {
        let lookups = &self.lookups[..];
        if lookups.is_empty() {
            return Vec::new();
        }
        let mut alpha: EF = challenger.sample_algebra_element();
        let beta: EF = challenger.sample_algebra_element();
        if zero_fingerprint {
            let challenges = transcript::lookup_challenges(lookups, alpha, beta);
            alpha -= transcript::fingerprint(
                inputs.trace,
                inputs.prep.as_ref(),
                &inputs.periodic,
                inputs.publics,
                lookups,
                &challenges,
                0,
                0,
                0,
            );
        }
        transcript::lookup_challenges(lookups, alpha, beta)
    }

    /// The LogUp tree, its masks drawn from `rng`; `None` if a fingerprint
    /// is zero, before the gadget inverts it and before any mask is drawn.
    fn logup_tree(
        &self,
        pcs: &A2Pcs<S, EF, W, D, SALT>,
        inputs: &LookupInputs<'_, S::F>,
        challenges: &[EF],
        rng: &mut ProofRng<S>,
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<Option<LogUpTree<S::F, D>>, ProveError> {
        let dims = &self.dims;
        let lookups = &self.lookups[..];
        if transcript::has_zero_fingerprint(
            inputs.trace,
            inputs.prep.as_ref(),
            &inputs.periodic,
            inputs.publics,
            lookups,
            challenges,
        ) {
            return Ok(None);
        }
        let (perm, _) = LogUpGadget::new().generate_permutation::<S::F, EF>(
            inputs.trace,
            &inputs.prep,
            &inputs.periodic,
            inputs.publics,
            lookups,
            challenges,
        );
        let mask = masks::draw_trace(rng, dims.trace_mask, dims.logup_width);
        hooks.record(Draw::LogUp(&mask));
        let coeffs = self.masked(perm.flatten_to_base(), &mask);
        let on_quotient = quotient::on_coset(&self.dft, &coeffs, dims.log_quotient_domain);
        let committed = self.commit(pcs, quotient::on_subgroup(&self.dft, coeffs))?;
        Ok(Some(LogUpTree {
            committed,
            on_quotient,
        }))
    }

    /// The input trees, each with its points, in the order of step 10: the
    /// preprocessed tree (if any), `main`, `logup` (if any), `quotient`.
    fn opened_trees<'a>(
        &self,
        key: &'a A2Key<S::F, D>,
        main: (&Cap<S::F, D>, &'a TreeData<S::F, D>),
        logup: Option<&'a Committed<S::F, D>>,
        quotient: (&Cap<S::F, D>, &'a TreeData<S::F, D>),
        zeta: EF,
    ) -> Vec<Opened<'a, S::F, EF, D>> {
        let points = [zeta, zeta * S::F::two_adic_generator(self.dims.log_h)];
        let tree = |(cap, data): (&Cap<S::F, D>, &'a TreeData<S::F, D>), n: usize| Opened {
            cap: cap.clone(),
            data,
            points: points[..n].to_vec(),
        };
        let prep = key.prep.as_ref();
        prep.map(|p| tree((&p.cap, &p.data), self.dims.prep_points))
            .into_iter()
            .chain([tree(main, 2)])
            .chain(logup.map(|(cap, data)| tree((cap, data), 2)))
            .chain([tree(quotient, 1)])
            .collect()
    }

    /// The opening of `trees` on a copy of the duplex `challenger`, once the
    /// verifier's constraint check holds on its values at `ζ` (a prover bug
    /// fails it).
    fn open_checked(
        &self,
        pcs: &A2Pcs<S, EF, W, D, SALT>,
        challenger: &ProofChallenger<S, W, D>,
        trees: &[Opened<'_, S::F, EF, D>],
        at: &AtZeta<'_, S::F, EF>,
        hooks: &Hooks<'_, S::F>,
    ) -> Result<Opening<S, EF, W, D, SALT>, ProveError> {
        let dims = &self.dims;
        let requests = trees
            .iter()
            .map(|tree| OpeningRequest {
                prover_data: tree.data,
                points: vec![tree.points.clone()],
            })
            .collect();
        let (opened, fri) =
            Pcs::<EF, ProofChallenger<S, W, D>>::open(pcs, requests, &mut challenger.clone())
                .map_err(|e| ProveError::Pcs(format!("{e:?}")))?;
        let openings = quotient::Openings::new(
            opened.iter().map(|round| &round[0][..]),
            dims.prep_width > 0,
            dims.logup_width > 0,
        );
        let holds = quotient::constraints_hold_at::<A2Stark<S, EF, W, D, SALT>, _>(
            self.circuit().air(),
            &self.lookups,
            at.publics,
            dims.log_h,
            &openings,
            at.lookup_challenges,
            at.alpha_c,
            at.zeta,
            dims.chunks,
            dims.chunk_span,
        );
        if !holds && !hooks.wrong_quotient() {
            return Err(ProveError::Constraints);
        }
        #[cfg(feature = "test-config")]
        if hooks.false_opening() {
            return self.false_opening(pcs, challenger.clone(), trees, &openings, at);
        }
        Ok((opened, fri))
    }

    /// The batching challenge `α` of an `open` that started on the duplex
    /// `challenger` (spec §13.5): the verifier's replay of its transcript on
    /// the claims of `trees` and `opened`, with the proof `fri`, run to
    /// `finish`.
    fn recover_alpha(
        &self,
        mut challenger: ProofChallenger<S, W, D>,
        trees: &[Opened<'_, S::F, EF, D>],
        opened: &OpenedValues<EF>,
        fri: &OpeningProof<S, EF, W, D, SALT>,
    ) -> Result<EF, ProveError> {
        let claims: Vec<CommitmentWithOpeningPoints<EF, Cap<S::F, D>, _>> = trees
            .iter()
            .zip(opened)
            .map(|(tree, round)| p3_commit::CommitmentOpening {
                commitment: tree.cap.clone(),
                matrices: vec![MatrixOpening {
                    domain: self.h_prime(),
                    points: tree
                        .points
                        .iter()
                        .zip(&round[0])
                        .map(|(&point, values)| PointOpening {
                            point,
                            values: values.clone(),
                        })
                        .collect(),
                }],
            })
            .collect();
        // The verifier's trees: their generators are never drawn.
        let mut root = self.key_root();
        let input_mmcs = self.mmcs(ProofRng::from_rng(&mut root));
        let fri_params = self.fri_params(ExtensionMmcs::<S::F, EF, _>::new(
            self.mmcs(ProofRng::from_rng(&mut root)),
        ));
        let mut replay = PcsVerifierTranscript::<_, S::F, EF>::new(
            &mut challenger,
            PcsShape::from_claims(&fri_params, &claims),
        );
        replay
            .claimed_openings(&claims)
            .expect("the prover's own claims have the counts they describe");
        let alpha = replay
            .batch_phase(Some(fri.batch_pow_witness))
            .expect("the prover's own batch witness passes its grinding check");
        let folding: TwoAdicFriFoldingForMmcs<S::F, A2Mmcs<S, W, D, SALT>> =
            TwoAdicFriFolding(PhantomData);
        let checked = replay
            .delegate(|c| verify_fri(&folding, &fri_params, fri, c, &claims, &input_mmcs, alpha));
        replay.finish();
        checked.map_err(|e| ProveError::Replay(format!("{e:?}")))?;
        Ok(alpha)
    }
}

/// An input tree's multi-opening as §13.4 encodes it.
fn input_opening<F: Clone + Send + Sync, M, const D: usize>(
    opening: &BatchMultiOpening<F, M>,
) -> InputOpening<F, D>
where
    M: p3_commit::Mmcs<F, MultiProof = MultiProof<F, D>>,
{
    let (salts, pruned) = &opening.opening_proof;
    InputOpening {
        rows: opening
            .opened_values
            .iter()
            .map(|rows| rows[0].clone())
            .collect(),
        salts: salts.iter().map(|s| s[0].clone()).collect(),
        siblings: pruned.sibling_hashes.clone(),
    }
}

/// A FRI layer's multi-opening as §13.4 encodes it.
fn layer_opening<F: Clone + Send + Sync, EF: p3_field::Field, M, const D: usize>(
    step: &CommitPhaseMultiStep<EF, M>,
) -> LayerOpening<F, EF, D>
where
    M: p3_commit::Mmcs<EF, MultiProof = MultiProof<F, D>>,
{
    let (salts, pruned) = &step.opening_proof;
    LayerOpening {
        values: step.sibling_values.clone(),
        salts: salts.iter().map(|s| s[0].clone()).collect(),
        siblings: pruned.sibling_hashes.clone(),
    }
}
