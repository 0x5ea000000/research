//! The prover: the restart loop and one attempt (spec §12.6, steps 1–14).

use std::sync::Arc;

use p3_field::{Field, PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::Trace;
use pq_primitives::Suite;
use pq_prover::{ProofRng, os_entropy};

use super::deep::{combine_ext, divide_by_vanishing, eval_columns};
use super::proof::{Proof, observe_cap};
use super::{Prepared, ProveError, Restart, prefix, prefix_shared};
use crate::arith::logup;
use crate::arith::quotient::{self, Alphas, Ldes};
use crate::binding::Batching;
use crate::domain::Coset;
use crate::field::{self, BExt};
use crate::iopp::Iopp;
use crate::mat::flatten_ext;
use crate::merkle;
use crate::transcript::Op;
use crate::zk::retry::{MAX_ATTEMPTS, zeta_ok};
use crate::zk::rng::{Forks, salts};
use crate::zk::{masks, randomizer};
use crate::{Mat, Transcript, ntt};

// ---------------------------------------------------------------------------
// Test hooks and the attempt record.

/// Restarts forced on the first attempts (test entry points only, feature
/// `test-config`): with `bad_zeta = n`, `ζ` is replaced by a point of `H′`
/// or of the LDE coset on attempts `0 … n − 1`; with `logup_zero = n`, `α_L`
/// by the value that zeroes the first interaction's fingerprint on row 0.
/// The forced value goes through the real checks.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Hooks {
    pub bad_zeta: usize,
    pub logup_zero: usize,
}

/// What the prover did (test entry points only): its attempts, the
/// restarts and the rejected `ζ`, the released `ζ`, the heads of its masks
/// (`trace_mask`: `r`'s first coefficients over the main columns;
/// `quotient_mask`: `t_0`'s) and of the committed coefficients they must
/// equal (`ŵ`'s coefficients from `X^{|H|}` on; `q̂_0`'s from `X^{k̂}` on),
/// of the randomizer, the opened positions (sorted), (feature `test-config`)
/// the masked main trace's values at `x·g` for the first opened input point
/// `x` (the first point of the first opened leaf), (feature `test-config`)
/// the IOPP's inputs and (feature `log`) its transcript operations.
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct Record<S: Suite, EF> {
    pub attempts: usize,
    pub restarts: Vec<Restart>,
    pub rejected_zetas: Vec<EF>,
    pub zeta: EF,
    pub trace_mask: Vec<S::F>,
    pub trace_mask_applied: Vec<S::F>,
    pub quotient_mask: Vec<S::F>,
    pub quotient_mask_applied: Vec<S::F>,
    pub randomizer: Vec<EF>,
    pub positions: Vec<usize>,
    pub next_of_first: Vec<S::F>,
    #[cfg(feature = "test-config")]
    pub iopp: Option<super::IoppInputs<S, EF>>,
    pub log: Vec<Op>,
}

// Without `S: Default`, which `derive` would ask for.
impl<S: Suite, EF: Default> Default for Record<S, EF> {
    fn default() -> Self {
        Self {
            attempts: 0,
            restarts: Vec::new(),
            rejected_zetas: Vec::new(),
            zeta: EF::default(),
            trace_mask: Vec::new(),
            trace_mask_applied: Vec::new(),
            quotient_mask: Vec::new(),
            quotient_mask_applied: Vec::new(),
            randomizer: Vec::new(),
            positions: Vec::new(),
            next_of_first: Vec::new(),
            #[cfg(feature = "test-config")]
            iopp: None,
            log: Vec::new(),
        }
    }
}

/// A proof's bytes and what the prover did.
#[doc(hidden)]
pub type Proved<S, EF> = (Vec<u8>, Record<S, EF>);

/// Why an attempt stops.
enum Stop {
    Restart(Restart),
    Unsatisfied,
}

/// The inputs shared by every attempt of one proof.
struct Inputs<'a, F> {
    publics: &'a [F],
    /// The hedge's witness (§12.5).
    witness: &'a [F],
    binding: &'a [F],
    /// The main trace (`|H|` rows, natural order).
    main: &'a Mat<F>,
    /// Its columns' coefficients.
    main_coeffs: &'a Mat<F>,
    /// Whether the prover checks the quotient's degree (and refuses an
    /// unsatisfied trace).
    check: bool,
}

impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// A proof of `witness` for `publics` and `byte_inputs`, with
    /// operating-system entropy for every attempt (spec §12.5).
    ///
    /// # Errors
    ///
    /// A [`ProveError`]; a witness that does not satisfy the AIR is
    /// [`ProveError::Unsatisfied`], never a proof.
    pub fn prove(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<Vec<u8>, ProveError> {
        self.prove_counted(publics, witness, byte_inputs)
            .map(|(proof, _)| proof)
    }

    /// [`Self::prove`], with the number of attempts the proof took (1
    /// without a restart, spec §12.6).
    ///
    /// # Errors
    ///
    /// As [`Self::prove`].
    pub fn prove_counted(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<(Vec<u8>, usize), ProveError> {
        self.prove_witness(
            publics,
            witness,
            byte_inputs,
            &mut |_| os_entropy().map_err(ProveError::Entropy),
            &Hooks::default(),
        )
        .map(|(proof, record)| (proof, record.attempts))
    }

    /// The proof of `witness` with `entropy(attempt)` on every attempt and
    /// the restarts `hooks` forces (none but in the test entry points), and
    /// what the prover did.
    pub(super) fn prove_witness(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: &mut dyn FnMut(usize) -> Result<[u8; 32], ProveError>,
        hooks: &Hooks,
    ) -> Result<Proved<S, EF>, ProveError> {
        phase!(Witness);
        let trace = self.trace(publics, witness)?;
        self.prove_inner(publics, witness, &trace, byte_inputs, entropy, hooks, true)
    }

    /// The main trace of `witness`.
    pub(super) fn trace(
        &self,
        publics: &[S::F],
        witness: &[S::F],
    ) -> Result<Trace<S::F>, ProveError> {
        if publics.len() != self.circuit().num_public() {
            return Err(ProveError::Publics {
                expected: self.circuit().num_public(),
                got: publics.len(),
            });
        }
        self.circuit()
            .trace(publics, witness)
            .map_err(ProveError::Witness)
    }

    /// The restart loop (spec §12.6): attempts `0 … MAX_ATTEMPTS − 1`, each
    /// with `entropy(attempt)`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn prove_inner(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        trace: &Trace<S::F>,
        byte_inputs: &[&[u8]],
        entropy: &mut dyn FnMut(usize) -> Result<[u8; 32], ProveError>,
        hooks: &Hooks,
        check: bool,
    ) -> Result<Proved<S, EF>, ProveError> {
        phase!(Other);
        let binding = self.binding(byte_inputs).map_err(ProveError::ByteInputs)?;
        let main = &trace.main;
        phase!(TraceLde);
        let main_coeffs = ntt::coeffs_from_evals(main.clone());
        let inputs = Inputs {
            publics,
            witness,
            binding: &binding,
            main,
            main_coeffs: &main_coeffs,
            check,
        };
        let mut record = Record::default();
        for attempt in 0..MAX_ATTEMPTS {
            let e = entropy(attempt)?;
            record.attempts = attempt + 1;
            match self.attempt(&inputs, attempt, &e, hooks, &mut record) {
                Ok(proof) => return Ok((proof, record)),
                Err(Stop::Restart(r)) => record.restarts.push(r),
                Err(Stop::Unsatisfied) => return Err(ProveError::Unsatisfied),
            }
        }
        Err(ProveError::TooManyRetries {
            attempts: MAX_ATTEMPTS,
        })
    }

    /// One attempt: spec §12.6, steps 1–14.
    fn attempt(
        &self,
        inputs: &Inputs<'_, S::F>,
        attempt: usize,
        entropy: &[u8; 32],
        hooks: &Hooks,
        record: &mut Record<S, EF>,
    ) -> Result<Vec<u8>, Stop> {
        let d = &self.dims;
        let p = &self.params;
        let program = &self.program;
        let k = EF::DIMENSION;
        let (n, t, lde) = (d.n(), d.t(), d.lde());
        let shift = ntt::default_shift::<S::F>();
        let w = program.main_width();
        let a = Some(d.arity);
        let leaves = 1usize << d.log_leaves();
        let eval_blowup = d.log_eval - d.log_t;

        phase!(Randomness);
        let mut root = ProofRng::<S>::attempt_root(
            inputs.binding,
            attempt as u64,
            inputs.publics,
            inputs.witness,
            entropy,
        );
        let mut forks = Forks::new(&mut root, self.bulk);

        // Step 1.
        phase!(Other);
        let mut transcript = Transcript::<S>::new(inputs.binding);
        phase!(TraceLde);

        // Step 2: the masked main trace and the randomizer, one tree.
        let r = masks::draw_trace(&mut forks.trace, d.trace_mask, w);
        record.trace_mask = r.values.iter().take(16).copied().collect();
        let mut main_coeffs = inputs.main_coeffs.clone();
        main_coeffs.values.resize(t * w, S::F::ZERO);
        masks::mask_trace(&mut main_coeffs, n, &r);
        record.trace_mask_applied = main_coeffs.values[n * w..]
            .iter()
            .take(16)
            .copied()
            .collect();
        let main_eval = Arc::new(ntt::evals_on_coset(main_coeffs.clone(), eval_blowup, shift));
        let rand_values = randomizer::draw(&mut forks.randomizer, t, k);
        record.randomizer = rand_values
            .values
            .chunks_exact(k)
            .take(4)
            .map(randomizer::value::<S::F, EF>)
            .collect();
        let rand_lde = Arc::new(randomizer::lde(rand_values, p.log_blowup, shift));
        let main_k = prefix_shared(&main_eval, lde);
        let salts1 = salts(&mut forks.input_salts, leaves, p.salt_elems);
        phase!(Merkle);
        let (cap1, tree1) = merkle::commit::<S>(
            &[Arc::clone(&main_k), Arc::clone(&rand_lde)],
            Some(salts1),
            p.cap_height,
            a,
        );

        // Step 3.
        phase!(Other);
        transcript.observe_slice(inputs.publics);
        if let Some(prep) = &self.prep {
            observe_cap(&mut transcript, prep.tree.cap());
        }
        observe_cap(&mut transcript, &cap1);

        // Step 4.
        let lookup_pow = transcript.grind(p.pow.lookup);
        let mut challenges = (EF::ZERO, EF::ZERO);
        // Step 5: the LogUp trace.
        let mut aux_parts = None;
        if self.has_bus() {
            let alpha: EF = transcript.sample_ext();
            let beta: EF = transcript.sample_ext();
            let alpha = if attempt < hooks.logup_zero {
                logup::zeroing_alpha(program, inputs.main, inputs.publics, (0, 0), beta)
            } else {
                alpha
            };
            challenges = (alpha, beta);
            phase!(LogUp);
            let aux = logup::aux_trace(
                program,
                &self.layout,
                inputs.main,
                inputs.publics,
                challenges,
            )
            .map_err(|_| Stop::Restart(Restart::LogUpZero))?;
            let flat = flatten_ext::<S::F, EF>(&aux);
            let kw = flat.width;
            let mut coeffs = ntt::coeffs_from_evals(flat);
            coeffs.values.resize(t * kw, S::F::ZERO);
            let r = masks::draw_trace(&mut forks.trace, d.trace_mask, kw);
            masks::mask_trace(&mut coeffs, n, &r);
            let eval = Arc::new(ntt::evals_on_coset(coeffs.clone(), eval_blowup, shift));
            let on_k = prefix_shared(&eval, lde);
            let s = salts(&mut forks.input_salts, leaves, p.salt_elems);
            phase!(Merkle);
            let (cap, tree) = merkle::commit::<S>(&[on_k], Some(s), p.cap_height, a);
            phase!(Other);
            observe_cap(&mut transcript, &cap);
            aux_parts = Some((coeffs, eval, cap, tree));
        }

        // Step 6.
        let alphas = match p.batching {
            Batching::Powers => Alphas::Powers(transcript.sample_ext()),
            Batching::Independent => Alphas::Independent(
                (0..self.num_constraints())
                    .map(|_| transcript.sample_ext())
                    .collect(),
            ),
        };

        // Step 7: the quotient, its masked chunks.
        phase!(Quotient);
        let q = 1usize << d.log_q;
        let domain = Coset::new(d.log_q, shift);
        let prep_q = self.prep.as_ref().map(|pk| prefix(&pk.evals, q));
        let empty = Mat::new(Vec::new(), 0);
        let aux_q: Mat<EF> = match &aux_parts {
            Some((_, eval, _, _)) => {
                let flat = prefix(eval, q);
                Mat::new(
                    flat.values
                        .chunks_exact(k)
                        .map(field::combine_basis::<S::F, EF>)
                        .collect(),
                    flat.width / k,
                )
            }
            None => Mat::new(Vec::new(), 0),
        };
        let main_q = prefix(&main_eval, q);
        let ldes = Ldes {
            domain,
            main: &main_q,
            prep: prep_q.as_deref().unwrap_or(&empty),
            aux: &aux_q,
            periodic: &self.periodic,
        };
        let mut values = quotient::numerator(
            program,
            &self.layout,
            &ldes,
            inputs.publics,
            challenges,
            &alphas,
        );
        divide_by_vanishing(&mut values, &domain, d.log_n);
        let flat: Vec<S::F> = values
            .iter()
            .flat_map(|v| v.as_basis_coefficients_slice().to_vec())
            .collect();
        let q_coeffs = ntt::coeffs_from_coset_evals(Mat::new(flat, k), shift);
        if inputs.check
            && q_coeffs.values[d.quotient_coeffs * k..]
                .iter()
                .any(|c| !c.is_zero())
        {
            return Err(Stop::Unsatisfied);
        }
        let t_masks = masks::draw_quotient(&mut forks.quotient, d.chunks, d.quotient_mask, k);
        record.quotient_mask = t_masks
            .first()
            .map(|m| m.values.iter().take(16).copied().collect())
            .unwrap_or_default();
        let chunk_coeffs = masks::split_quotient(&q_coeffs, d.chunk, d.chunks, &t_masks, t);
        record.quotient_mask_applied = (d.chunk..t)
            .flat_map(|row| {
                let at = row * chunk_coeffs.width;
                chunk_coeffs.values[at..at + k].to_vec()
            })
            .take(record.quotient_mask.len())
            .collect();
        let chunk_lde = Arc::new(ntt::evals_on_coset(
            chunk_coeffs.clone(),
            p.log_blowup,
            shift,
        ));
        let sq = salts(&mut forks.input_salts, leaves, p.salt_elems);
        phase!(Merkle);
        let (cap_q, tree_q) =
            merkle::commit::<S>(&[Arc::clone(&chunk_lde)], Some(sq), p.cap_height, a);
        phase!(Other);
        observe_cap(&mut transcript, &cap_q);

        // Step 8.
        let ood_pow = transcript.grind(p.pow.ood);
        let mut zeta: EF = transcript.sample_ext();
        if attempt < hooks.bad_zeta {
            zeta = if attempt.is_multiple_of(2) {
                EF::from(S::F::two_adic_generator(d.log_t).exp_u64(attempt as u64 + 1))
            } else {
                EF::from(shift * S::F::two_adic_generator(d.log_lde).exp_u64(attempt as u64))
            };
        }
        // Step 9.
        if !zeta_ok(zeta, d.log_t, d.log_lde, shift) {
            record.rejected_zetas.push(zeta);
            return Err(Stop::Restart(Restart::Zeta));
        }
        record.zeta = zeta;
        let g = S::F::two_adic_generator(d.log_n);
        let zeta_next = zeta * g;

        // Step 10: the openings.
        phase!(Ood);
        let prep_z = self
            .prep
            .as_ref()
            .map(|pk| eval_columns(&pk.coeffs, zeta))
            .unwrap_or_default();
        let main_z = eval_columns(&main_coeffs, zeta);
        let (aux_z, aux_zn) = match &aux_parts {
            Some((coeffs, ..)) => (
                eval_columns(coeffs, zeta)
                    .chunks_exact(k)
                    .map(combine_ext::<S::F, EF>)
                    .collect(),
                eval_columns(coeffs, zeta_next)
                    .chunks_exact(k)
                    .map(combine_ext::<S::F, EF>)
                    .collect(),
            ),
            None => (Vec::new(), Vec::new()),
        };
        let chunks_z: Vec<EF> = eval_columns(&chunk_coeffs, zeta)
            .chunks_exact(k)
            .map(combine_ext::<S::F, EF>)
            .collect();
        let prep_zn = self
            .prep
            .as_ref()
            .filter(|_| !program.next_prep().is_empty())
            .map(|pk| eval_columns(&pk.coeffs, zeta_next))
            .unwrap_or_default();
        let main_zn = if program.next_main().is_empty() {
            Vec::new()
        } else {
            eval_columns(&main_coeffs, zeta_next)
        };
        let mut opened: Vec<EF> = Vec::new();
        opened.extend(&prep_z);
        opened.extend(&main_z);
        opened.extend(&aux_z);
        opened.extend(&chunks_z);
        opened.extend(program.next_prep().iter().map(|&c| prep_zn[c]));
        opened.extend(program.next_main().iter().map(|&c| main_zn[c]));
        if self.has_bus() {
            opened.push(aux_zn[self.layout.accumulator()]);
        }
        phase!(Other);
        for v in &opened {
            transcript.observe_ext(v);
        }

        // Step 11.
        let batch_pow = transcript.grind(p.pow.batch);
        phase!(Deep);
        let gammas = self.gammas(&mut transcript, opened.len());
        let deep = self.deep(&gammas, &opened, zeta, zeta_next);

        // Step 12: f on K, stored order (the input trees' matrices), on the
        // points the IOPP reads (a prefix of K's stored order).
        let prep_k = self.prep.as_ref().map(|pk| &*pk.tree.matrices()[0]);
        let aux_k = aux_parts.as_ref().map(|(.., tree)| &*tree.matrices()[0]);
        let mats = [prep_k, Some(&*main_k), aux_k, Some(&*chunk_lde)];
        let f_len = I::codeword_len(p, &self.iopp, d.log_t);
        let f = self.deep_codeword(&deep, mats, &rand_lde, f_len);
        #[cfg(debug_assertions)]
        if inputs.check {
            // The honest f has degree < T: its interpolant on K has no
            // coefficient beyond T, and the prefix is its values there.
            let full = if f_len == lde {
                f.clone()
            } else {
                self.deep_codeword(&deep, mats, &rand_lde, lde)
            };
            debug_assert_eq!(f[..], full[..f_len], "f's prefix");
            let coeffs =
                ntt::coeffs_from_coset_evals(crate::iopp::fold::flatten::<S::F, EF>(&full), shift);
            debug_assert!(
                coeffs.values[t * k..].iter().all(|c| c.is_zero()),
                "the DEEP codeword has degree < T"
            );
        }

        // Step 13.
        phase!(Fri);
        #[cfg(feature = "test-config")]
        let iopp_start = transcript.clone();
        let (iopp_proof, positions) = I::prove(
            p,
            &self.iopp,
            &f,
            d.log_t,
            &mut transcript,
            &mut forks.iopp_salts,
        );
        #[cfg(feature = "test-config")]
        {
            record.iopp = Some(super::IoppInputs {
                codeword: f,
                transcript: iopp_start,
                salt_seed: forks.iopp_seed,
            });
        }

        // Step 14.
        phase!(Openings);
        let mut sorted = positions;
        sorted.sort_unstable();
        sorted.dedup();
        record.positions.clone_from(&sorted);
        #[cfg(feature = "test-config")]
        if let Some(&j) = sorted.first() {
            // Leaf `j`'s first point is the point of natural index `j`.
            let x = shift * S::F::two_adic_generator(d.log_lde).exp_u64(j as u64);
            let g = S::F::two_adic_generator(d.log_n);
            record.next_of_first = eval_columns::<S::F, S::F>(&main_coeffs, x * g);
        }
        let proof = Proof::<S, EF, I::Proof> {
            round1_cap: cap1,
            lookup_pow,
            aux_cap: aux_parts.as_ref().map(|(_, _, cap, _)| cap.clone()),
            quotient_cap: cap_q,
            ood_pow,
            values: opened,
            batch_pow,
            iopp: iopp_proof,
            prep_open: self.prep.as_ref().map(|pk| pk.tree.open(&sorted)),
            round1_open: tree1.open(&sorted),
            aux_open: aux_parts.as_ref().map(|(.., tree)| tree.open(&sorted)),
            quotient_open: tree_q.open(&sorted),
        };
        #[cfg(feature = "log")]
        {
            record.log = transcript.log().to_vec();
        }
        Ok(self.encode(&proof))
    }

    /// The DEEP coefficients of step 11: `γ^j`, or one challenge per opening.
    pub(super) fn gammas(&self, transcript: &mut Transcript<S>, count: usize) -> Vec<EF> {
        match self.params.batching {
            Batching::Powers => {
                let gamma: EF = transcript.sample_ext();
                gamma.powers().take(count).collect()
            }
            Batching::Independent => (0..count).map(|_| transcript.sample_ext()).collect(),
        }
    }
}
