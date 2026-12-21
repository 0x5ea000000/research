//! C's prover (spec §14.5, §14.6): attempts in the protocol order of §14.6,
//! each with its own `2n + 2` generators, restarted when a resampling runs
//! out; at most [`MAX_ATTEMPTS`] attempts, no proof of a rejected attempt
//! released.
//!
//! What an attempt draws or commits lives in `CConfig::attempt` alone: a
//! restart has the variables and the products of the constraint system from
//! before it, nothing else.

use core::fmt;

#[cfg(feature = "test-config")]
use p3_field::ExtensionField;
use p3_field::{Algebra, Field, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::WitnessError;
use pq_prover::{ByteInputsError, ProofRng, os_entropy};
use pq_prover_b::field::BExt;

#[cfg(feature = "test-config")]
use crate::cheat::Cheat;
use crate::config::{CConfig, MAX_ATTEMPTS};
use crate::hooks::Hooks;
#[cfg(feature = "test-config")]
use crate::hooks::{Faults, Traced};
use crate::iopp::{self, FirstOracle, StageRandomness};
use crate::outer::{self, Masks, Statement, interleave};
use crate::proof::CProof;
use crate::rng::Forks;
use crate::stage::OutOfDraws;

/// Why no proof was produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The byte inputs are not the statement's (count or lengths).
    ByteInputs(ByteInputsError),
    /// The circuit refused the public values or the witness.
    Witness(WitnessError),
    /// The witness does not satisfy the constraint system under the public
    /// values: the first violated row.
    Unsatisfied {
        /// The row.
        row: usize,
    },
    /// The entropy source failed.
    Entropy(String),
    /// Every attempt restarted (spec §14.6, *Restarts*).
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
            Self::Unsatisfied { row } => {
                write!(f, "the witness does not satisfy constraint {row}")
            }
            Self::Entropy(e) => write!(f, "entropy: {e}"),
            Self::TooManyRetries { attempts } => write!(f, "{attempts} attempts restarted"),
        }
    }
}

impl std::error::Error for ProveError {}

/// Why an attempt restarted (spec §14.6, *Restarts*).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Restart {
    /// Every draw of the reduction's last challenge was 0 or 1.
    LastChallenge,
    /// Every draw of a code switch's `β_i` was zero.
    PadForm,
}

/// A released proof: its encoding and the attempts it took.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proven {
    /// The proof's encoding (spec §14.4).
    pub bytes: Vec<u8>,
    /// The attempts made, the released one included.
    pub attempts: usize,
    /// Why each earlier attempt restarted, in order.
    pub restarts: Vec<Restart>,
}

/// What every attempt proves: the main block of the first oracle's message
/// and the interleaved tables of `Az`, `Bz`, `Cz`, over `F` but for the
/// cheating prover of the tests. Secret, so without `Debug`.
struct Assigned<F, T = F> {
    main: Vec<F>,
    products: [Vec<T>; 3],
}

impl<S, EF> CConfig<S, EF>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    /// A proof that `publics` are the public values of a witness of the
    /// statement, with operating-system entropy: its encoding (spec §14.4).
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
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<Vec<u8>, ProveError> {
        self.prove_with_entropy(publics, witness, byte_inputs, os_entropy)
            .map(|p| p.bytes)
    }

    /// [`Self::prove`] with the entropy `e` of each attempt from `entropy`
    /// (spec §14.5: the attempt root is the hedge stream of `binding ‖ [a] ‖
    /// public values ‖ witness ‖ bytes_to_elems(e)`), with the attempt count.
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
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        self.prove_hooked(publics, witness, byte_inputs, entropy, &mut Hooks::none())
    }

    /// [`Self::prove_with_entropy`] with the forced restarts and draws
    /// `faults` and the record of every attempt's draws (feature
    /// `test-config`).
    ///
    /// # Errors
    ///
    /// As [`Self::prove_with_entropy`].
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn prove_traced(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
        faults: &Faults,
    ) -> Result<Traced<S::F>, ProveError> {
        let mut draws = Vec::new();
        let mut hooks = Hooks::new(faults, &mut draws);
        let proven = self.prove_hooked(publics, witness, byte_inputs, entropy, &mut hooks)?;
        Ok((proven, draws))
    }

    /// [`Self::prove_with_entropy`] with the challenges `challenges` in place
    /// of the duplex's samples and the faults `faults`, which may set one
    /// class of the attempt's randomness to zero (feature `test-config`).
    ///
    /// The challenges are the honest verifier's randomness of a
    /// zero-knowledge test, which gives the same ones to the simulator
    /// ([`Self::simulate`]) and to [`Self::verify_programmed`]. Proof of work
    /// is drawn from the challenges too, so the configuration must grind
    /// nowhere.
    ///
    /// # Errors
    ///
    /// As [`Self::prove_with_entropy`].
    ///
    /// # Panics
    ///
    /// If a grinding site has bits, or the challenges run out.
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn prove_programmed(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
        challenges: &[S::F],
        faults: &Faults,
    ) -> Result<Proven, ProveError> {
        assert_eq!(
            self.dims.pow,
            crate::config::PowSites::default(),
            "a programmed transcript grinds nowhere"
        );
        let mut draws = Vec::new();
        let mut hooks = Hooks::new(faults, &mut draws).with_program(challenges);
        self.prove_hooked(publics, witness, byte_inputs, entropy, &mut hooks)
    }

    /// A proof for the values `variables` of the constraint system's
    /// variables, **which it does not check**, with the change `cheat` of one
    /// message (feature `test-config`). Over an extension `T` of the base
    /// field the first oracle holds the variables' first coordinates, while
    /// the reduction and the first stage run on the variables themselves.
    ///
    /// # Errors
    ///
    /// As [`Self::prove_with_entropy`], but for the satisfaction of the
    /// system.
    ///
    /// # Panics
    ///
    /// On another number of public values or variables, and for a change that
    /// does not apply ([`Cheat`]). Over an extension it also panics on
    /// variables that violate a constraint, the claim it then checks on the
    /// lifted rows failing: only over the base field are they unchecked.
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn prove_unchecked<T>(
        &self,
        publics: &[S::F],
        variables: &[T],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
        cheat: Option<Cheat>,
    ) -> Result<Proven, ProveError>
    where
        T: ExtensionField<S::F>,
        EF: Algebra<T>,
    {
        assert_eq!(publics.len(), self.r1cs.num_public(), "public values");
        assert_eq!(variables.len(), self.r1cs.num_witness(), "variables");
        let binding = self.binding(byte_inputs).map_err(ProveError::ByteInputs)?;
        let half = 1 << self.dims.log_witness;
        let mut z = T::zero_vec(2 * half);
        z[0] = T::ONE;
        for (z, &x) in z[1..].iter_mut().zip(publics) {
            *z = x.into();
        }
        z[half..half + variables.len()].copy_from_slice(variables);
        let coordinates = |x: &T| x.as_basis_coefficients_slice().to_vec();
        let main: Vec<S::F> = z[half..].iter().map(|x| coordinates(x)[0]).collect();
        let faults = Faults {
            cheat,
            ..Faults::default()
        };
        let mut unused = Vec::new();
        let mut hooks = Hooks::new(&faults, &mut unused);
        if T::DIMENSION > 1 {
            hooks.extension_main = Some(z[half..].iter().flat_map(coordinates).collect());
        }
        let assigned = Assigned {
            products: self.r1cs.products(&z).map(|t| interleave(&t)),
            main,
        };
        let witness = &assigned.main;
        self.attempts(&assigned, publics, witness, &binding, entropy, &mut hooks)
    }

    fn prove_hooked(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<Proven, ProveError> {
        let binding = self.binding(byte_inputs).map_err(ProveError::ByteInputs)?;
        let assigned = self.assign(publics, witness)?;
        self.attempts(&assigned, publics, witness, &binding, entropy, hooks)
    }

    /// Attempts until one is released.
    fn attempts<T>(
        &self,
        assigned: &Assigned<S::F, T>,
        publics: &[S::F],
        witness: &[S::F],
        binding: &[S::F],
        mut entropy: impl FnMut() -> Result<[u8; 32], String>,
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<Proven, ProveError>
    where
        T: Field,
        EF: Algebra<T>,
    {
        let mut restarts = Vec::new();
        for attempt in 0..MAX_ATTEMPTS {
            let e = entropy().map_err(ProveError::Entropy)?;
            let root = ProofRng::attempt_root(binding, attempt as u64, publics, witness, &e);
            hooks.start(attempt);
            match self.attempt(assigned, publics, binding, root, hooks) {
                Ok(proof) => {
                    return Ok(Proven {
                        bytes: proof.to_bytes(),
                        attempts: attempt + 1,
                        restarts,
                    });
                }
                Err(restart) => restarts.push(restart),
            }
        }
        Err(ProveError::TooManyRetries {
            attempts: MAX_ATTEMPTS,
        })
    }

    /// The variables for `publics` and `witness`, checked against every row.
    /// The check is `R1cs::check`'s, made here on the products that the
    /// reduction needs, so that they are computed once.
    fn assign(&self, publics: &[S::F], witness: &[S::F]) -> Result<Assigned<S::F>, ProveError> {
        let r1cs = &self.r1cs;
        let main = r1cs
            .assign(publics, witness, &[])
            .map_err(ProveError::Witness)?;
        let mut z = r1cs.z(publics, &main);
        let [a, b, c] = r1cs.products(&z);
        let mut rows = a.iter().zip(&b).zip(&c);
        if let Some(row) = rows.position(|((&a, &b), &c)| a * b != c) {
            return Err(ProveError::Unsatisfied { row });
        }
        Ok(Assigned {
            main: z.split_off(z.len() / 2),
            products: [a, b, c].map(|t| interleave(&t)),
        })
    }

    /// One attempt, from its own `root`: it draws all its randomness and
    /// commits its own first oracle, and drops both on a restart.
    fn attempt<T>(
        &self,
        assigned: &Assigned<S::F, T>,
        publics: &[S::F],
        binding: &[S::F],
        mut root: ProofRng<S>,
        hooks: &mut Hooks<'_, S::F>,
    ) -> Result<CProof<S, EF>, Restart>
    where
        T: Field,
        EF: Algebra<T>,
    {
        let dims = &self.dims;
        let mut forks = Forks::new(&mut root, self.bulk, dims.stages.len());
        let mut masks = Masks::<EF>::draw(&mut forks.reduction, dims.log_witness);
        hooks.reduction_masks(&mut masks);
        let head = &dims.stages[0];
        let aux = masks.aux_block(head.row.aux << head.log_fold);
        let mut randomness = StageRandomness::first(dims, &mut forks);
        hooks.stage_randomness(&mut randomness);
        let first = FirstOracle::<S, EF>::commit_hooked(
            dims,
            assigned.main.clone(),
            aux,
            randomness,
            &mut forks,
            hooks,
        );
        hooks.committed(&first);

        let cap = first.cap().clone();
        let mut transcript = hooks.transcript::<S>(binding, publics);
        cap.iter().for_each(|d| transcript.observe_digest(d));
        let statement = Statement {
            r1cs: &self.r1cs,
            publics,
        };
        let (reduction, claim) = outer::prove(
            dims,
            &statement,
            &assigned.products,
            &masks,
            &mut transcript,
            hooks,
        )
        .map_err(|OutOfDraws| Restart::LastChallenge)?;
        let iopp = iopp::prove_hooked(dims, first, claim, &mut transcript, &mut forks, hooks);
        hooks.record_pads();
        let iopp = iopp.map_err(|OutOfDraws| Restart::PadForm)?;
        let proof = CProof {
            cap,
            reduction,
            iopp,
        };
        if hooks.abandons(&proof) {
            return Err(Restart::PadForm);
        }
        Ok(proof)
    }
}
