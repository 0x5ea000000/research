//! The honest prover's replay-and-retry loop: `α` in a proper subfield,
//! `ζ = 0` and `ζ` in the trace domain or the LDE coset are resampled.
//!
//! Plonky3 draws the FRI batching challenge `α` and the out-of-domain point
//! `ζ` inside its prover, with no check. After each attempt the prover
//! replays the verifier's transcript on its own proof
//! ([`replay`]: Plonky3's public transcript drivers `BatchVerifierTranscript`
//! and `PcsVerifierTranscript`, then the FRI verifier to the end, on the
//! configuration's own challenger) and recovers `α` and `ζ`. It starts a new
//! attempt, with fresh randomness, while `α` lies in a proper subfield of
//! the extension (the randomizer's base columns are then not uniform in
//! the extension) or `ζ` is `0`, in the trace domain `H′` or in the LDE
//! coset (an opening there reveals real rows or panics the prover); at
//! most [`MAX_ATTEMPTS`] attempts. The verifier is unchanged.
//!
//! One more event restarts an attempt: a zero LogUp denominator, whose
//! panic is the LDE coset's ([`LDE_COSET_PANIC`]). It depends on the
//! witness, so the security calculator counts it in the statistical
//! zero-knowledge total (spec §1.5, *Zero-knowledge accounting*).
//!
//! The replay's FRI check passes only with the `α` and `ζ` the proof was
//! made with: a replay that drew other challenges would fail it. It does
//! not check the constraints at `ζ`: with the trace check off
//! ([`ZkConfig::checks_trace`]), a proof of an unsatisfied trace passes the
//! replay and fails verification.

use core::marker::PhantomData;
use std::any::Any;
use std::panic::{self, AssertUnwindSafe};

use p3_air::BaseAir;
use p3_air::symbolic::AirLayout;
use p3_batch_stark::symbolic::get_log_num_quotient_chunks_for_domain;
use p3_batch_stark::verifier::commitments_with_opening_points;
use p3_batch_stark::{
    BatchProof, BatchShape, BatchVerifierTranscript, CommonData, StarkGenericConfig,
};
use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{CommitmentWithOpeningPoints, ExtensionMmcs, Mmcs, OpenedValues, Pcs};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{BasedVectorSpace, ExtensionField, Field, PrimeField64, TwoAdicField};
use p3_fri::verifier::verify_fri;
use p3_fri::{
    BatchMultiOpening, FriParameters, FriProof, PcsShape, PcsVerifierTranscript, TwoAdicFriFolding,
    TwoAdicFriFoldingForMmcs,
};
use p3_lookup::logup::LogUpGadget;
use pq_air::AirSuite;
use pq_circuit::{Circuit, CircuitConfig, Proof, ProveError};
use rand::SeedableRng;

use crate::ProofChallenger;
use crate::binding::Binding;
use crate::rng::ProofRng;
use crate::zk::{ZkConfig, ZkFriMmcs, ZkKey, ZkMmcs, ZkProof, ZkProveError, ZkStarkConfig};

/// The most attempts of one proof.
pub const MAX_ATTEMPTS: usize = 8;

/// The challenges of a proof that the retry loop checks, with the domains
/// they are checked against.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Challenges<F, EF> {
    /// The FRI batching challenge.
    pub alpha: EF,
    /// The out-of-domain point.
    pub zeta: EF,
    /// `log2 |H′|`: the trace domain after the zero-knowledge extension
    /// (the proof's degree bits).
    pub log_trace_domain: usize,
    /// `log2` of the LDE coset's size: `log2 |H′|` plus `log2` of the blowup.
    pub log_lde_domain: usize,
    /// The LDE coset's shift (Plonky3: the field's generator).
    pub lde_shift: F,
}

impl<F: TwoAdicField + PrimeField64, EF: ExtensionField<F>> Challenges<F, EF> {
    /// `α` lies in a proper subfield of the extension: fixed by the
    /// Frobenius `x ↦ x^{p^{k/q}}` for some prime `q` dividing `k`.
    pub fn alpha_in_proper_subfield(&self) -> bool {
        let k = EF::DIMENSION;
        (2..=k)
            .filter(|&q| k % q == 0 && (2..q).all(|r| q % r != 0))
            .any(|q| {
                let frobenius = (0..k / q).fold(self.alpha, |x, _| x.exp_u64(F::ORDER_U64));
                frobenius == self.alpha
            })
    }

    /// `ζ ∈ H′`: `ζ^{|H′|} = 1` (it contains the trace domain `H` the
    /// verifier rejects).
    pub fn zeta_in_trace_domain(&self) -> bool {
        self.zeta.exp_power_of_2(self.log_trace_domain) == EF::ONE
    }

    /// `ζ` in the LDE coset `g·K`: `ζ^{|K|} = g^{|K|}` (Plonky3's prover
    /// panics there, its verifier fails only if a query hits `ζ`). It
    /// contains every smaller LDE coset of the proof.
    pub fn zeta_in_lde_coset(&self) -> bool {
        self.zeta.exp_power_of_2(self.log_lde_domain)
            == EF::from(self.lde_shift.exp_power_of_2(self.log_lde_domain))
    }

    /// `ζ = 0`: Plonky3's opening divides by `ζ`, so its prover panics
    /// ([`ZERO_POINT_PANIC`]).
    pub fn zeta_is_zero(&self) -> bool {
        self.zeta.is_zero()
    }

    /// None of the four: the proof may be released.
    pub fn is_good(&self) -> bool {
        !self.alpha_in_proper_subfield()
            && !self.zeta_is_zero()
            && !self.zeta_in_trace_domain()
            && !self.zeta_in_lde_coset()
    }
}

/// The message of Plonky3's prover panic when `ζ` lies in the LDE coset:
/// `Field::inverse` of `ζ − x = 0` in `compute_inverse_denominators`
/// (`fri/src/two_adic_pcs.rs`). The inversion of the LogUp denominators
/// raises it too, when the lookup challenge equals the combination of one of
/// the trace's tuples.
pub const LDE_COSET_PANIC: &str = "Tried to invert zero";

/// The message of Plonky3's prover panic when `ζ = 0`
/// (`compute_adjusted_weights`, `matrix/src/interpolation.rs`, called by the
/// opening of `fri/src/two_adic_pcs.rs`).
pub const ZERO_POINT_PANIC: &str =
    "the adjusted form divides by the evaluation point, so zero is not representable";

/// The message of a panic payload (`&str` or `String`; another payload has
/// none).
fn panic_message(payload: &(dyn Any + Send)) -> Option<&str> {
    payload
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
}

/// A zero-knowledge proof of `circuit` (`publics`, `witness`, the byte
/// inputs `byte_inputs`) and its attempt count: the binding built
/// ([`ZkConfig::binding`]; byte inputs not the statement's are
/// [`ZkProveError::ByteInputs`]) and the trace built, and checked once if
/// [`ZkConfig::checks_trace`], then, for attempt `a = 0, 1, …`, a fresh
/// configuration whose bulk generators ([`ZkConfig::bulk_rng`]) fork from
/// the root of `binding ‖ [a] ‖ publics ‖ witness ‖ entropy()`, its
/// transcript bound by `binding`, proves it; the proof is
/// replayed ([`replay`]) and returned if its challenges are good
/// ([`Challenges::is_good`], always required) and `accept` takes them:
/// `accept` can only add conditions, never release a proof with `α` in a
/// proper subfield, `ζ = 0` or `ζ` in the trace domain or the LDE coset.
/// Plonky3's prover panics [`LDE_COSET_PANIC`] (`ζ` in the LDE coset) and
/// [`ZERO_POINT_PANIC`] (`ζ = 0`) are
/// caught and count as a rejected attempt; any other panic is returned at
/// once as [`ZkProveError::Panic`] with its message. After [`MAX_ATTEMPTS`]
/// rejected attempts, [`ZkProveError::TooManyRetries`] — or
/// [`ZkProveError::Panic`] with the last message if every attempt hit
/// one of those panics: the payload of [`LDE_COSET_PANIC`] does not say which
/// inversion failed, and such a `ζ` on every attempt is negligible, so this
/// is an inversion of zero elsewhere, deterministic (a prover bug), not bad
/// luck.
///
/// [`ZkConfig::prove_with`] passes operating-system entropy and
/// [`Challenges::is_good`]; tests and the benchmark inject their own.
///
/// **Entropy contract.** `entropy` must return fresh, uniformly random
/// bytes on every call (one call per attempt), as [`crate::os_entropy`]
/// does: the zero-knowledge claim assumes it. With constant or repeated
/// entropy the hedge still keeps the randomness of two different
/// statements, configurations, witnesses or attempts apart, but identical
/// inputs give the identical proof, so two proofs of the same witness are
/// linkable. An `Err` from `entropy` is returned as
/// [`ZkProveError::Entropy`], never replaced by a fallback.
#[allow(clippy::too_many_arguments)]
pub fn prove_until_good<S, EF, const W: usize, const D: usize, const SALT: usize>(
    config: &ZkConfig<S, EF, W, D, SALT>,
    circuit: &Circuit<S>,
    key: &ZkKey<S, EF, W, D, SALT>,
    publics: &[S::F],
    witness: &[S::F],
    byte_inputs: &[&[u8]],
    entropy: impl FnMut() -> Result<[u8; 32], String>,
    accept: impl FnMut(&Challenges<S::F, EF>) -> bool,
) -> Result<(ZkProof<S, EF, W, D, SALT>, usize), ZkProveError>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    prove_until_good_with_hook(
        config,
        circuit,
        key,
        publics,
        witness,
        byte_inputs,
        entropy,
        accept,
        |_| {},
    )
}

/// [`prove_until_good`] with `before_prove(a)` called at the start of
/// attempt `a`'s proving, inside the caught region: tests make it panic to
/// stand for a panic of Plonky3's prover.
#[doc(hidden)]
#[allow(clippy::too_many_arguments)]
pub fn prove_until_good_with_hook<S, EF, const W: usize, const D: usize, const SALT: usize>(
    config: &ZkConfig<S, EF, W, D, SALT>,
    circuit: &Circuit<S>,
    key: &ZkKey<S, EF, W, D, SALT>,
    publics: &[S::F],
    witness: &[S::F],
    byte_inputs: &[&[u8]],
    entropy: impl FnMut() -> Result<[u8; 32], String>,
    accept: impl FnMut(&Challenges<S::F, EF>) -> bool,
    before_prove: impl FnMut(usize),
) -> Result<(ZkProof<S, EF, W, D, SALT>, usize), ZkProveError>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    let binding = config
        .binding(circuit, byte_inputs)
        .map_err(ZkProveError::ByteInputs)?;
    prove_bound(
        config,
        circuit,
        key,
        publics,
        witness,
        &binding,
        entropy,
        accept,
        before_prove,
    )
}

/// [`prove_until_good_with_hook`] with the binding built
/// ([`ZkConfig::binding`], or from a circuit digest computed once).
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_bound<S, EF, const W: usize, const D: usize, const SALT: usize>(
    config: &ZkConfig<S, EF, W, D, SALT>,
    circuit: &Circuit<S>,
    key: &ZkKey<S, EF, W, D, SALT>,
    publics: &[S::F],
    witness: &[S::F],
    binding: &Binding<S::F>,
    mut entropy: impl FnMut() -> Result<[u8; 32], String>,
    mut accept: impl FnMut(&Challenges<S::F, EF>) -> bool,
    mut before_prove: impl FnMut(usize),
) -> Result<(ZkProof<S, EF, W, D, SALT>, usize), ZkProveError>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    let trace = circuit
        .trace(publics, witness)
        .map_err(|e| ZkProveError::Prove(ProveError::Witness(e)))?;
    if config.checks_trace() {
        circuit
            .check(&trace, publics)
            .map_err(|e| ZkProveError::Prove(ProveError::Unsatisfied(e)))?;
    }
    let mut zeta_panics = 0;
    let mut last_panic = String::new();
    for attempt in 0..MAX_ATTEMPTS {
        let e = entropy().map_err(ZkProveError::Entropy)?;
        let mut root =
            ProofRng::attempt_root(binding.elems(), attempt as u64, publics, witness, &e);
        let attempt_config =
            ZkStarkConfig::<S, EF, W, D, SALT>::attempt(Sealed(()), config, &mut root, binding);
        // The root serves the two forks only.
        drop(root);
        let proven = panic::catch_unwind(AssertUnwindSafe(|| {
            before_prove(attempt);
            circuit.prove_trace(&attempt_config, key, publics, &trace)
        }));
        let proof = match proven {
            Ok(Ok(proof)) => proof,
            Ok(Err(e)) => return Err(ZkProveError::Prove(e)),
            Err(payload) => match panic_message(&*payload) {
                Some(msg @ (LDE_COSET_PANIC | ZERO_POINT_PANIC)) => {
                    zeta_panics += 1;
                    last_panic = msg.to_string();
                    continue;
                }
                Some(msg) => return Err(ZkProveError::Panic(msg.to_string())),
                None => return Err(ZkProveError::Panic("a non-string panic payload".into())),
            },
        };
        let challenges = ZkStarkConfig::<S, EF, W, D, SALT>::replay_proof(
            config,
            circuit,
            &key.common,
            publics,
            binding,
            &proof,
        )
        .map_err(ZkProveError::Replay)?;
        if released(&challenges, &mut accept) {
            return Ok((proof, attempt + 1));
        }
    }
    if zeta_panics == MAX_ATTEMPTS {
        return Err(ZkProveError::Panic(last_panic));
    }
    Err(ZkProveError::TooManyRetries {
        attempts: MAX_ATTEMPTS,
    })
}

/// Whether a proof with `challenges` may be released: good challenges
/// ([`Challenges::is_good`]) that `accept` also takes (asked only then).
fn released<F, EF>(
    challenges: &Challenges<F, EF>,
    accept: &mut impl FnMut(&Challenges<F, EF>) -> bool,
) -> bool
where
    F: TwoAdicField + PrimeField64,
    EF: ExtensionField<F>,
{
    challenges.is_good() && accept(challenges)
}

/// The challenges `α` and `ζ` of `proof`, as the verifier draws them with
/// the verifier key `key`: the verifier's transcript replayed with the
/// configuration's challenger, bound to `circuit` and `byte_inputs`
/// ([`ZkConfig::binding`]), the opening argument checked to the end. `Err`
/// if the byte inputs are not the statement's, the proof is malformed or
/// its opening argument fails.
pub fn replay<S, EF, const W: usize, const D: usize, const SALT: usize>(
    config: &ZkConfig<S, EF, W, D, SALT>,
    circuit: &Circuit<S>,
    key: &CommonData<ZkStarkConfig<S, EF, W, D, SALT>>,
    publics: &[S::F],
    byte_inputs: &[&[u8]],
    proof: &ZkProof<S, EF, W, D, SALT>,
) -> Result<Challenges<S::F, EF>, String>
where
    S: AirSuite,
    EF: BasedVectorSpace<S::F>,
    ZkStarkConfig<S, EF, W, D, SALT>: ReplayConfig<S, EF, W, D, SALT>,
{
    let binding = config
        .binding(circuit, byte_inputs)
        .map_err(|e| format!("byte inputs: {e:?}"))?;
    ZkStarkConfig::<S, EF, W, D, SALT>::replay_proof(config, circuit, key, publics, &binding, proof)
}

/// The token of [`ReplayConfig::attempt`]; constructed in this crate only,
/// so that the retry loop's own attempt constructor is not part of the
/// public API. It does not make a hand-built proving configuration
/// impossible: [`ZkStarkConfig`], `ZkMmcs::new`, `HidingFriPcs::new`,
/// [`ProofRng`]'s constructors and [`ProofChallenger::new`] are public, and
/// `Circuit::prove`, `Circuit::prove_with` and `Prepared::new` accept such a
/// configuration. A proof made that way skips the O6 binding, the
/// replay-and-retry loop and the fresh entropy (a configuration from a
/// public root hides nothing); only [`ZkConfig`]'s proving paths are prover
/// A.
#[doc(hidden)]
#[derive(Clone, Copy, Debug)]
pub struct Sealed(());

/// The Plonky3 bounds of the retry loop, on the configuration type
/// (implemented for every [`ZkStarkConfig`] whose types allow it, every
/// suite with its extensions included): the attempt's
/// configuration and the replay.
pub trait ReplayConfig<S: AirSuite, EF, const W: usize, const D: usize, const SALT: usize>:
    StarkGenericConfig + Sized
{
    /// The configuration of an attempt, its generators forked from `root`,
    /// its transcript bound by `binding`. Sealed: only this crate calls it
    /// ([`Sealed`]).
    #[doc(hidden)]
    fn attempt(
        token: Sealed,
        config: &ZkConfig<S, EF, W, D, SALT>,
        root: &mut ProofRng<S>,
        binding: &Binding<S::F>,
    ) -> Self;

    /// [`replay`], with the proof's binding.
    #[doc(hidden)]
    fn replay_proof(
        config: &ZkConfig<S, EF, W, D, SALT>,
        circuit: &Circuit<S>,
        key: &CommonData<Self>,
        publics: &[S::F],
        binding: &Binding<S::F>,
        proof: &Proof<Self>,
    ) -> Result<Challenges<S::F, EF>, String>;
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ReplayConfig<S, EF, W, D, SALT>
    for ZkStarkConfig<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F> + TwoAdicField,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S>
        + StarkGenericConfig<
            Challenge = EF,
            Challenger = ProofChallenger<S, W, D>,
            Pcs = crate::zk::ZkPcs<S, EF, W, D, SALT>,
        >,
    crate::zk::ZkPcs<S, EF, W, D, SALT>: Pcs<
            EF,
            ProofChallenger<S, W, D>,
            Domain = TwoAdicMultiplicativeCoset<S::F>,
            Commitment = <ZkMmcs<S, W, D, SALT> as Mmcs<S::F>>::Commitment,
            Proof = HidingPcsProof<S::F, EF, ZkMmcs<S, W, D, SALT>, ZkFriMmcs<S, EF, W, D, SALT>>,
        >,
    ZkMmcs<S, W, D, SALT>:
        Mmcs<S::F, Error: Sync, MultiProof: Sync> + p3_commit::HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: Mmcs<EF> + p3_commit::HidingMmcs<EF>,
    ProofChallenger<S, W, D>: FieldChallenger<S::F>
        + GrindingChallenger<Witness = S::F>
        + CanObserve<<ZkMmcs<S, W, D, SALT> as Mmcs<S::F>>::Commitment>
        + CanObserve<<ZkFriMmcs<S, EF, W, D, SALT> as Mmcs<EF>>::Commitment>,
    StatementAirOf<S>: p3_air::Air<p3_lookup::InteractionSymbolicBuilder<S::F, EF>>,
    p3_air::symbolic::SymbolicExpressionExt<S::F, EF>: p3_field::Algebra<EF>,
{
    fn attempt(
        _: Sealed,
        config: &ZkConfig<S, EF, W, D, SALT>,
        root: &mut ProofRng<S>,
        binding: &Binding<S::F>,
    ) -> Self {
        config.attempt_stark_config(root, config.challenger(binding))
    }

    fn replay_proof(
        config: &ZkConfig<S, EF, W, D, SALT>,
        circuit: &Circuit<S>,
        key: &CommonData<Self>,
        publics: &[S::F],
        binding: &Binding<S::F>,
        proof: &Proof<Self>,
    ) -> Result<Challenges<S::F, EF>, String> {
        let BatchProof {
            commitments,
            opened_values,
            opening_proof,
            lookup_terminals,
            degree_bits,
            lookup_pow_witness,
            ood_pow_witness,
        } = proof;
        let air = circuit.air();
        let log_h = circuit.height().trailing_zeros() as usize;
        if degree_bits[..] != [log_h + 1] {
            return Err(format!(
                "degree bits {degree_bits:?}: one ZK instance of 2^{log_h} rows"
            ));
        }
        if opened_values.instances.len() != 1
            || lookup_terminals.len() != 1
            || key.lookups.len() != 1
            || publics.len() != BaseAir::<S::F>::num_public_values(air)
        {
            return Err("not one instance of this circuit".into());
        }
        let preprocessed_width = key
            .preprocessed
            .as_ref()
            .and_then(|g| g.instances.first()?.as_ref().map(|m| m.width))
            .unwrap_or(0);

        // The verifier's configuration (its generators are never drawn).
        let sc = config.key_config(config.challenger(binding));
        let params = config.params();
        let layout = AirLayout {
            preprocessed_width,
            main_width: BaseAir::<S::F>::width(air),
            num_public_values: BaseAir::<S::F>::num_public_values(air),
            num_periodic_columns: BaseAir::<S::F>::num_periodic_columns(air),
            ..Default::default()
        };
        let trace_domain = <crate::zk::ZkPcs<S, EF, W, D, SALT> as Pcs<
            EF,
            ProofChallenger<S, W, D>,
        >>::natural_domain_for_degree(sc.pcs(), circuit.height());
        let log_chunks = get_log_num_quotient_chunks_for_domain::<S::F, EF, _, _>(
            air,
            layout,
            trace_domain,
            &key.lookups[0],
            1,
            &LogUpGadget::new(),
        );

        let shape = BatchShape {
            trace_widths: vec![layout.main_width],
            public_value_counts: vec![layout.num_public_values],
            preprocessed_widths: vec![preprocessed_width],
            has_preprocessed_commitment: key.preprocessed.is_some(),
            num_lookup_instances: usize::from(!key.lookups[0].is_empty()),
            lookup_pow_bits: params.lookup_pow_bits,
            has_randomization_commitment: true,
            ood_pow_bits: params.ood_pow_bits,
        };
        let mut challenger = config.challenger(binding);
        let mut transcript = BatchVerifierTranscript::<
            _,
            S::F,
            EF,
            <ZkMmcs<S, W, D, SALT> as Mmcs<S::F>>::Commitment,
        >::new(&mut challenger, shape);
        transcript.instance_bindings(degree_bits);
        transcript.main_phase(commitments.main.clone(), &[publics]);
        transcript.preprocessed_phase(key.preprocessed.as_ref().map(|g| g.commitment.clone()));
        transcript
            .lookup_phase(&key.lookups, &LogUpGadget::new(), *lookup_pow_witness)
            .map_err(|e| format!("lookup phase: {e:?}"))?;
        let terminals: Vec<EF> = lookup_terminals.iter().flatten().map(|t| t.0).collect();
        transcript.permutation_phase(commitments.permutation.clone(), &terminals);
        transcript.quotient_phase(
            commitments.quotient_chunks.clone(),
            commitments.random.clone(),
        );
        let zeta = transcript
            .ood_phase(*ood_pow_witness)
            .map_err(|e| format!("out-of-domain phase: {e:?}"))?;

        let opening = commitments_with_opening_points(
            &sc,
            core::slice::from_ref(air),
            zeta,
            commitments,
            opened_values,
            key,
            degree_bits,
            &[preprocessed_width],
            &[log_chunks],
        );
        let (rounds, _, preprocessed_round) = match opening {
            Ok(opening) => opening,
            Err(e) => {
                transcript.abort();
                return Err(format!("opening argument: {e:?}"));
            }
        };
        let mmcs = config.mmcs(ProofRng::from_rng(&mut config.key_root()));
        let fri = config.fri_params(ExtensionMmcs::new(mmcs.clone()));
        let alpha = transcript.delegate(|challenger| {
            pcs_alpha(
                &mmcs,
                &fri,
                params.num_random_codewords,
                rounds,
                opening_proof,
                challenger,
                preprocessed_round,
            )
        });
        transcript.finish();
        Ok(Challenges {
            alpha: alpha?,
            zeta,
            log_trace_domain: log_h + 1,
            log_lde_domain: log_h + 1 + params.log_blowup,
            lde_shift: S::F::GENERATOR,
        })
    }
}

/// The statement AIR of suite `S`.
type StatementAirOf<S> = pq_circuit::StatementAir<S>;

/// The hiding PCS's proof: the random codewords' openings, then the FRI
/// proof.
type HidingPcsProof<F, EF, InputMmcs, FriMmcs> = (
    OpenedValues<EF>,
    FriProof<EF, FriMmcs, F, Vec<BatchMultiOpening<F, InputMmcs>>>,
);

/// The hiding PCS's verifier (`HidingFriPcs::verify_with_preprocessing`,
/// then `TwoAdicFriPcs::verify`) on `rounds`, returning its batching
/// challenge `α` once the FRI check passes: the random codewords' openings
/// merged into the claims (none for the preprocessed round), the claims
/// observed, the batching grind and `α`, then the FRI verifier.
fn pcs_alpha<F, EF, InputMmcs, FriMmcs, C>(
    input_mmcs: &InputMmcs,
    fri: &FriParameters<FriMmcs>,
    num_random_codewords: usize,
    mut rounds: Vec<
        CommitmentWithOpeningPoints<EF, InputMmcs::Commitment, TwoAdicMultiplicativeCoset<F>>,
    >,
    proof: &HidingPcsProof<F, EF, InputMmcs, FriMmcs>,
    challenger: &mut C,
    preprocessed_round: Option<usize>,
) -> Result<EF, String>
where
    F: TwoAdicField + PrimeField64,
    EF: ExtensionField<F>,
    InputMmcs: Mmcs<F, Error: Sync, MultiProof: Sync>,
    FriMmcs: Mmcs<EF>,
    C: FieldChallenger<F> + GrindingChallenger<Witness = F> + CanObserve<FriMmcs::Commitment>,
{
    let (random_openings, inner) = proof;
    if random_openings.len() != rounds.len() {
        return Err("random openings: round count".into());
    }
    for (r, (round, random_round)) in rounds.iter_mut().zip(random_openings).enumerate() {
        if random_round.len() != round.matrices.len() {
            return Err(format!("random openings: round {r}, matrix count"));
        }
        let expected = if preprocessed_round == Some(r) {
            0
        } else {
            num_random_codewords
        };
        for (matrix, random_matrix) in round.matrices.iter_mut().zip(random_round) {
            if random_matrix.len() != matrix.points.len() {
                return Err(format!("random openings: round {r}, point count"));
            }
            for (point, random_point) in matrix.points.iter_mut().zip(random_matrix) {
                if random_point.len() != expected {
                    return Err(format!("random openings: round {r}, value count"));
                }
                point.values.extend(random_point);
            }
        }
    }
    let mut transcript =
        PcsVerifierTranscript::<C, F, EF>::new(challenger, PcsShape::from_claims(fri, &rounds));
    transcript
        .claimed_openings(&rounds)
        .map_err(|e| format!("claimed openings: {e:?}"))?;
    let alpha = transcript
        .batch_phase(Some(inner.batch_pow_witness))
        .map_err(|e| format!("batching phase: {e:?}"))?;
    let folding: TwoAdicFriFoldingForMmcs<F, InputMmcs> = TwoAdicFriFolding(PhantomData);
    let checked = transcript.delegate(|challenger| {
        verify_fri(&folding, fri, inner, challenger, &rounds, input_mmcs, alpha)
    });
    transcript.finish();
    checked.map_err(|e| format!("FRI: {e:?}"))?;
    Ok(alpha)
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use p3_field::extension::CubicTrinomialExtensionField;
    use p3_goldilocks::Goldilocks;

    use super::*;

    type EF = CubicTrinomialExtensionField<Goldilocks>;

    /// An `accept` that takes everything cannot release a proof whose `α`
    /// lies in the base field (a proper subfield), nor one whose `ζ` lies
    /// in the trace domain; good challenges are released.
    #[test]
    fn accept_only_adds_conditions() {
        let good = Challenges {
            alpha: EF::from_basis_coefficients_fn(|i| Goldilocks::from_u64(3 + i as u64)),
            zeta: EF::from_basis_coefficients_fn(|i| Goldilocks::from_u64(7 + 2 * i as u64)),
            log_trace_domain: 4,
            log_lde_domain: 6,
            lde_shift: Goldilocks::GENERATOR,
        };
        assert!(good.is_good());
        let mut anything = |_: &Challenges<Goldilocks, EF>| true;
        assert!(released(&good, &mut anything));
        let mut nothing = |_: &Challenges<Goldilocks, EF>| false;
        assert!(!released(&good, &mut nothing));
        let alpha_in_base = Challenges {
            alpha: EF::from(Goldilocks::from_u64(5)),
            ..good
        };
        assert!(alpha_in_base.alpha_in_proper_subfield());
        assert!(!released(&alpha_in_base, &mut anything));
        let zeta_in_domain = Challenges {
            zeta: EF::ONE,
            ..good
        };
        assert!(zeta_in_domain.zeta_in_trace_domain());
        assert!(!released(&zeta_in_domain, &mut anything));
    }
}
