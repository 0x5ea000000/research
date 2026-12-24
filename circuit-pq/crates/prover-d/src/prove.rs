//! D's prover: attempts in the protocol order below, each with its own `2n +
//! 2` generators ([`crate::rng`]), restarted when a resampling runs out or
//! the ring-switching mask does not hide; at most [`MAX_ATTEMPTS`] attempts,
//! no proof of a rejected attempt released.
//!
//! **Order.** The binding ([`crate::transcript`]) and the root of oracle 1
//! (the packed witness, the ring-switching mask, the reduction's masks); the
//! reduction (`outer`); ring switching's `ŝ`, then `ρ_rs` and `λ`
//! ([`crate::ring_switch`]); the stages ([`crate::iopp`]).
//!
//! **Restarts** depend on public challenges only. What an attempt draws or
//! commits lives in `DConfig::attempt` alone.

use core::fmt;

use crate::circuit::instance::{assignment, first_violation};
use crate::config::{DConfig, MAX_ATTEMPTS};
use crate::field::K;
use crate::iopp;
use crate::outer::{self, Masks};
use crate::proof::DProof;
use crate::ring_switch::{self, MASK};
use crate::rng::{self, Forks, os_entropy};
use crate::stage::OutOfDraws;
use crate::transcript;

/// Why no proof was produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The public values, the witness or the byte inputs do not have the
    /// statement's length.
    Shape,
    /// The witness does not satisfy the constraint system under the public
    /// values: the first violated row.
    Unsatisfied {
        /// The row.
        row: usize,
    },
    /// The entropy source failed.
    Entropy(String),
    /// Every attempt restarted.
    TooManyRetries {
        /// The attempts made.
        attempts: usize,
    },
}

impl fmt::Display for ProveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape => write!(f, "an input does not have the statement's length"),
            Self::Unsatisfied { row } => {
                write!(f, "the witness does not satisfy constraint {row}")
            }
            Self::Entropy(e) => write!(f, "entropy: {e}"),
            Self::TooManyRetries { attempts } => write!(f, "{attempts} attempts restarted"),
        }
    }
}

impl std::error::Error for ProveError {}

/// Why an attempt restarted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Restart {
    /// Every draw of the reduction's last outer challenge was 0 or 1.
    LastChallenge,
    /// The ring-switching mask does not span `EF` at the reduction's point
    /// ([`ring_switch::mask_spans`]).
    MaskSpan,
    /// Every draw of a code switch's `z_i` was in `K`, or of its `β_i` zero.
    CodeSwitch,
}

/// A released proof: its encoding and the attempts it took.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proven {
    /// The proof's encoding ([`DProof::to_bytes`]).
    pub bytes: Vec<u8>,
    /// The attempts made, the released one included.
    pub attempts: usize,
    /// Why each earlier attempt restarted, in order.
    pub restarts: Vec<Restart>,
}

/// What every attempt proves. Secret, so without `Debug`.
struct Assigned<'a> {
    publics: &'a [bool],
    witness: &'a [bool],
    /// `z` as the reduction reads it, and the same as the first oracle
    /// commits it: one vector but for the cheating provers of the tests.
    z: &'a [bool],
    committed: &'a [bool],
    /// `Az, Bz, Cz`.
    products: &'a [Vec<bool>; 3],
}

impl DConfig {
    /// A proof that `publics` are the public values of a witness of the
    /// statement, with operating-system entropy: its encoding. `byte_inputs`
    /// are bound by the transcript alone.
    ///
    /// # Errors
    ///
    /// A [`ProveError`].
    pub fn prove(
        &self,
        publics: &[bool],
        witness: &[bool],
        byte_inputs: &[u8],
    ) -> Result<Vec<u8>, ProveError> {
        self.prove_with_entropy(publics, witness, byte_inputs, os_entropy)
            .map(|p| p.bytes)
    }

    /// [`Self::prove`] with the entropy of each attempt from `entropy`, with
    /// the attempt count.
    ///
    /// **Entropy contract.** `entropy` must return fresh, uniformly random
    /// bytes on every call, as [`os_entropy`] does: the zero-knowledge claim
    /// assumes it. Identical inputs and entropy give the identical proof.
    ///
    /// # Errors
    ///
    /// A [`ProveError`]; an `Err` of `entropy` is [`ProveError::Entropy`].
    pub fn prove_with_entropy(
        &self,
        publics: &[bool],
        witness: &[bool],
        byte_inputs: &[u8],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        let z = self.assign(publics, witness, byte_inputs)?;
        let products = self.matrices.products(&z);
        if let Some(row) = first_violation(&products) {
            return Err(ProveError::Unsatisfied { row });
        }
        self.attempts(publics, witness, &z, &products, byte_inputs, entropy)
    }

    /// [`Self::prove_with_entropy`] on a witness **which it does not check**,
    /// as a cheating prover would (feature `test-config`).
    ///
    /// # Errors
    ///
    /// As [`Self::prove_with_entropy`], but for the satisfaction of the
    /// system.
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn prove_unchecked(
        &self,
        publics: &[bool],
        witness: &[bool],
        byte_inputs: &[u8],
        entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        let z = self.assign(publics, witness, byte_inputs)?;
        let products = self.matrices.products(&z);
        self.attempts(publics, witness, &z, &products, byte_inputs, entropy)
    }

    /// `z` for `publics` and `witness`, once every input has its length.
    fn assign(
        &self,
        publics: &[bool],
        witness: &[bool],
        byte_inputs: &[u8],
    ) -> Result<Vec<bool>, ProveError> {
        if publics.len() != self.num_public
            || witness.len() != self.num_witness
            || byte_inputs.len() != self.byte_len
        {
            return Err(ProveError::Shape);
        }
        Ok(assignment(self.dims.shape.log_half, publics, witness))
    }

    /// Attempts until one is released.
    fn attempts(
        &self,
        publics: &[bool],
        witness: &[bool],
        z: &[bool],
        products: &[Vec<bool>; 3],
        byte_inputs: &[u8],
        mut entropy: impl FnMut() -> Result<[u8; 32], String>,
    ) -> Result<Proven, ProveError> {
        let binding = self.binding(publics, byte_inputs);
        let assigned = Assigned {
            publics,
            witness,
            z,
            products,
            committed: z,
        };
        let mut restarts = Vec::new();
        for attempt in 0..MAX_ATTEMPTS {
            let e = entropy().map_err(ProveError::Entropy)?;
            match self.attempt(&assigned, &binding, attempt as u64, &e) {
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

    /// One attempt: it draws all its randomness and commits its own first
    /// oracle, and drops both on a restart. It checks nothing.
    fn attempt(
        &self,
        assigned: &Assigned<'_>,
        binding: &[Vec<u8>],
        attempt: u64,
        entropy: &[u8; 32],
    ) -> Result<DProof, Restart> {
        let (dims, publics) = (&self.dims, assigned.publics);
        let stages = dims.stages.len();
        let mut forks = Forks::new(binding, attempt, publics, assigned.witness, entropy, stages);
        let masks = Masks::draw(&mut forks.reduction, dims.nvar());
        let mask: Vec<K> = (0..MASK).map(|_| rng::k(&mut forks.reduction)).collect();
        // The mask's bits right after the packed witness, in both copies.
        let half = 1 << dims.shape.log_half;
        let mask_at = half + 64 * dims.shape.witness_len;
        let mut z = assigned.z.to_vec();
        for (bits, m) in z[mask_at..].chunks_mut(64).zip(&mask) {
            bits.iter_mut()
                .enumerate()
                .for_each(|(v, bit)| *bit = m.to_bits() >> v & 1 == 1);
        }
        let mut packed = ring_switch::pack(&assigned.committed[half..mask_at]);
        packed.extend(mask);
        let message = [&packed[..], &masks.aux_block()].concat();
        let first = iopp::commit_first(dims, &message, &mut forks);
        let root = first.root();

        let mut transcript = transcript::start(binding);
        transcript.absorb(&root);
        let inputs = 1 + self.num_public;
        let products = assigned.products;
        let (reduction, outcome) = outer::prove(
            &*self.matrices,
            products,
            &z,
            inputs,
            &masks,
            &mut transcript,
        )
        .map_err(|OutOfDraws| Restart::LastChallenge)?;
        let point = &outcome.r[1..];
        let columns = ring_switch::columns(&packed, point);
        transcript.absorb_ef(&columns);
        if !ring_switch::mask_spans(point, dims.shape.witness_len) {
            return Err(Restart::MaskSpan);
        }
        let claim = self.first_claim(publics, &outcome, &columns, &mut transcript);
        let iopp = iopp::prove(dims, first, claim, &mut forks, &mut transcript)
            .map_err(|OutOfDraws| Restart::CodeSwitch)?;
        Ok(DProof {
            root,
            reduction,
            columns,
            iopp,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::instance::Instance;
    use crate::circuit::r1cs::bytes_bits;
    use crate::circuit::tracer::{self, Tracer};
    use crate::config::DParams;
    use crate::field::{EF, PrimeCharacteristicRing};
    use crate::outer::Reduction;
    use crate::verify::VerifyError;

    const MSG: [u8; 32] = [4; 32];
    const BASE_CASE: Result<(), VerifyError> =
        Err(VerifyError::Stages(iopp::VerifyError::BaseCase));

    /// A tracer: the configuration, the public values and the witness of
    /// `block`.
    fn instance(block: &[u8; 64]) -> (DConfig, Vec<bool>, Vec<bool>) {
        let hash = *blake3::hash(block).as_bytes();
        let (_, publics, witness) = Instance::from_r1cs(&tracer::circuit(&hash, block));
        let tracer = Tracer::new_unchecked(DParams::test()).unwrap();
        (tracer.config, publics, witness)
    }

    /// A prover that skips its checks is caught by the stages: an
    /// unsatisfying `z`, and a commitment to another witness than the
    /// reduction's.
    #[test]
    fn cheating_provers_are_rejected() {
        let (config, publics, witness) = instance(&[3; 64]);
        let half = 1 << config.dims.shape.log_half;
        let z = config.instance().z(&publics, &witness);
        let binding = config.binding(&publics, &MSG);
        let run = |z: &[bool], committed: &[bool]| {
            let assigned = Assigned {
                publics: &publics,
                witness: &witness,
                z,
                committed,
                products: &config.matrices.products(z),
            };
            let proof = config.attempt(&assigned, &binding, 0, &[1; 32]);
            config.verify(&publics, &MSG, &proof.expect("no restart").to_bytes())
        };
        assert_eq!(run(&z, &z), Ok(()));

        // One internal witness bit flipped: some constraint fails.
        let mut bad = z.clone();
        bad[half + 5000] ^= true;
        assert!(config.instance().first_violation(&bad).is_some());
        assert_eq!(run(&bad, &bad), BASE_CASE);

        // The true witness in the reduction, another one committed.
        let mut other = z.clone();
        other[half + 7 * 64 + 9] ^= true;
        assert_eq!(run(&z, &other), BASE_CASE);
    }

    /// A reduction whose every message is zero, for a hash whose preimage the
    /// prover does not know, passes the reduction (whose checks are all
    /// consumed or moved into the claim) and ring switching; the stages, run
    /// honestly on the committed witness of another block, catch the false
    /// claim at the base case.
    #[test]
    fn zero_reduction_is_caught_by_the_stages() {
        let (config, _, witness) = instance(&[9; 64]);
        let publics = bytes_bits(&[0x5a; 32]);
        let dims = &config.dims;
        let nvar = dims.nvar();
        let half = 1 << dims.shape.log_half;
        let binding = config.binding(&publics, &MSG);
        let stages = dims.stages.len();
        let mut forks = Forks::new(&binding, 0, &publics, &witness, &[2; 32], stages);
        let masks = Masks::draw(&mut forks.reduction, nvar);
        let mut packed =
            ring_switch::pack(&assignment(dims.shape.log_half, &publics, &witness)[half..]);
        packed.truncate(dims.shape.witness_len + MASK);
        let message = [&packed[..], &masks.aux_block()].concat();
        let first = iopp::commit_first(dims, &message, &mut forks);
        let root = first.root();
        let mut t = transcript::start(&binding);
        t.absorb(&root);
        let reduction = Reduction {
            outer_mask_sum: EF::ZERO,
            outer: vec![[EF::ZERO; 5]; nvar],
            values: [EF::ZERO; 3],
            inner_mask_sum: EF::ZERO,
            inner: vec![[EF::ZERO; 2]; nvar],
        };
        // The verifier's own replay drives the transcript as the forger's.
        let outcome = outer::verify(&*config.matrices, &reduction, &mut t).unwrap();
        let columns = ring_switch::columns(&packed, &outcome.r[1..]);
        t.absorb_ef(&columns);
        let claim = config.first_claim(&publics, &outcome, &columns, &mut t);
        let iopp = iopp::prove(dims, first, claim, &mut forks, &mut t).unwrap();
        let proof = DProof {
            root,
            reduction,
            columns,
            iopp,
        };
        assert_eq!(config.verify(&publics, &MSG, &proof.to_bytes()), BASE_CASE);
    }

    /// Changing any item of the binding makes an honest proof fail.
    #[test]
    fn every_binding_item_is_bound() {
        let (config, publics, witness) = instance(&[5; 64]);
        let proof = config.prove(&publics, &witness, &MSG).unwrap();
        assert_eq!(config.verify(&publics, &MSG, &proof), Ok(()));
        type Change = fn(&mut DConfig);
        let changes: [(&str, Change); 5] = [
            ("statement", |c| c.statement = "another statement"),
            ("suite", |c| c.suite = "bin-sha256"),
            ("protocol", |c| c.protocol = "logos-pq/prover-d/v2"),
            // The list changes, the stages' lengths do not.
            ("configuration", |c| c.params.stages[1].log_inv_rate += 1),
            ("digest", |c| c.digest[0] ^= 1),
        ];
        for (what, change) in changes {
            let (mut other, _, _) = instance(&[5; 64]);
            change(&mut other);
            let verdict = other.verify(&publics, &MSG, &proof);
            assert!(verdict.is_err(), "{what} is not bound");
        }
        let mut msg = MSG;
        msg[31] ^= 1;
        assert!(config.verify(&publics, &msg, &proof).is_err());
        let mut p = publics.clone();
        p[0] ^= true;
        assert!(config.verify(&p, &MSG, &proof).is_err());
        assert_eq!(
            config.verify(&publics, &MSG[..31], &proof),
            Err(VerifyError::ByteInputs {
                expected: 32,
                got: 31
            })
        );
    }
}
