//! The verifier (spec §12.6, steps 3–14).

use p3_field::{Field, PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::Suite;

use super::deep::periodic_at;
use super::proof::{Proof, observe_cap};
use super::{Prepared, VerifyError, reverse_bits};
use crate::arith::program::RowView;
use crate::arith::quotient::{self, Alphas};
use crate::binding::Batching;
use crate::domain::Coset;
use crate::field::BExt;
use crate::iopp::Iopp;
use crate::merkle::{self, Cap, MultiOpening};
use crate::transcript::Op;
use crate::zk::retry::zeta_ok;
use crate::{Transcript, ntt};

impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// Verifies `proof` for `publics` and `byte_inputs`.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`] for a rejected proof; never a panic.
    pub fn verify(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
    ) -> Result<(), VerifyError> {
        self.verify_with_log(publics, byte_inputs, proof, &mut Vec::new())
    }

    /// [`Self::verify`], the transcript's operations appended to `log`
    /// (feature `log`; nothing otherwise).
    pub(super) fn verify_with_log(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
        log: &mut Vec<Op>,
    ) -> Result<(), VerifyError> {
        if publics.len() != self.circuit().num_public() {
            return Err(VerifyError::Publics {
                expected: self.circuit().num_public(),
                got: publics.len(),
            });
        }
        let binding = self.binding(byte_inputs).map_err(VerifyError::ByteInputs)?;
        let proof = self.decode(proof)?;
        let mut transcript = Transcript::<S>::new(&binding);
        let result = self.verify_transcript(publics, &proof, &mut transcript);
        #[cfg(feature = "log")]
        log.extend_from_slice(transcript.log());
        #[cfg(not(feature = "log"))]
        let _ = log;
        result
    }

    /// The verifier's steps 3–14 on a decoded proof.
    fn verify_transcript(
        &self,
        publics: &[S::F],
        proof: &Proof<S, EF, I::Proof>,
        transcript: &mut Transcript<S>,
    ) -> Result<(), VerifyError> {
        let d = &self.dims;
        let p = &self.params;
        let program = &self.program;
        let shift = ntt::default_shift::<S::F>();

        // Step 3.
        transcript.observe_slice(publics);
        if let Some(prep) = &self.prep {
            observe_cap(transcript, prep.tree.cap());
        }
        observe_cap(transcript, &proof.round1_cap);
        // Step 4.
        if !transcript.check_pow(p.pow.lookup, proof.lookup_pow) {
            return Err(VerifyError::Pow("lookup"));
        }
        let mut challenges = (EF::ZERO, EF::ZERO);
        if self.has_bus() {
            let alpha: EF = transcript.sample_ext();
            let beta: EF = transcript.sample_ext();
            challenges = (alpha, beta);
        }
        // Step 5.
        if let Some(cap) = &proof.aux_cap {
            observe_cap(transcript, cap);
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
        // Step 7.
        observe_cap(transcript, &proof.quotient_cap);
        // Steps 8–9.
        if !transcript.check_pow(p.pow.ood, proof.ood_pow) {
            return Err(VerifyError::Pow("ood"));
        }
        let zeta: EF = transcript.sample_ext();
        if !zeta_ok(zeta, d.log_t, d.log_lde, shift) {
            return Err(VerifyError::Zeta);
        }
        let g = S::F::two_adic_generator(d.log_n);
        let zeta_next = zeta * g;
        // Step 10.
        for v in &proof.values {
            transcript.observe_ext(v);
        }
        self.check_constraints(publics, &proof.values, zeta, challenges, &alphas)?;
        // Step 11.
        if !transcript.check_pow(p.pow.batch, proof.batch_pow) {
            return Err(VerifyError::Pow("batch"));
        }
        let gammas = self.gammas(transcript, proof.values.len());
        let deep = self.deep(&gammas, &proof.values, zeta, zeta_next);

        // Steps 13–14: the IOPP, with the input openings.
        let widths = self.widths();
        let mut called = false;
        let mut input = |positions: &[usize]| -> Result<Vec<EF>, VerifyError> {
            if called {
                return Err(VerifyError::Input("asked twice"));
            }
            called = true;
            let mut sorted = positions.to_vec();
            sorted.sort_unstable();
            sorted.dedup();
            let height = d.lde();
            let arity = Some(d.arity);
            let salt = p.salt_elems;
            let check = |name, cap: &Cap<S>, o: &MultiOpening<S>, ws: &[usize], s| {
                merkle::verify_opening::<S>(cap, height, arity, &sorted, o, ws, s)
                    .map_err(|e| VerifyError::Merkle(name, e))
            };
            if let (Some(prep), Some(o)) = (&self.prep, &proof.prep_open) {
                check("preprocessed", prep.tree.cap(), o, &widths[0], 0)?;
            }
            check(
                "round-1",
                &proof.round1_cap,
                &proof.round1_open,
                &widths[1],
                salt,
            )?;
            if let (Some(cap), Some(o)) = (&proof.aux_cap, &proof.aux_open) {
                check("LogUp", cap, o, &widths[2], salt)?;
            }
            check(
                "quotient",
                &proof.quotient_cap,
                &proof.quotient_open,
                &widths[3],
                salt,
            )?;
            let wd = [
                widths[0][0],
                widths[1][0] + widths[1][1],
                widths[2][0],
                widths[3][0],
            ];
            let log_a = d.arity.trailing_zeros() as usize;
            let stride = d.lde() / d.arity;
            let mut out = Vec::with_capacity(positions.len() * d.arity);
            for &j in positions {
                let leaf = sorted.binary_search(&j).expect("an opened position");
                fn rows<S: Suite>(
                    o: Option<&MultiOpening<S>>,
                    leaf: usize,
                    width: usize,
                    u: usize,
                ) -> &[S::F] {
                    o.map_or(&[][..], |o| &o.rows[leaf][u * width..(u + 1) * width])
                }
                for u in 0..d.arity {
                    let i = j + reverse_bits(u, log_a) * stride;
                    let x = shift * S::F::two_adic_generator(d.log_lde).exp_u64(i as u64);
                    let r1 = rows(Some(&proof.round1_open), leaf, wd[1], u);
                    let (main, rand) = r1.split_at(program.main_width());
                    let rows4 = [
                        rows(proof.prep_open.as_ref(), leaf, wd[0], u),
                        main,
                        rows(proof.aux_open.as_ref(), leaf, wd[2], u),
                        rows(Some(&proof.quotient_open), leaf, wd[3], u),
                    ];
                    out.push(deep.at(rows4, rand, x));
                }
            }
            Ok(out)
        };
        I::verify(p, &self.iopp, &proof.iopp, d.log_t, transcript, &mut input)?;
        if !called {
            return Err(VerifyError::Input("never asked"));
        }
        Ok(())
    }

    /// The constraints at `ζ` (spec §12.6, *The quotient*): `Σ_c a_c·C_c(ζ)
    /// = Z_H(ζ)·Σ_i ζ^{i·k̂}·q̂_i(ζ)`, from step 10's values.
    fn check_constraints(
        &self,
        publics: &[S::F],
        values: &[EF],
        zeta: EF,
        challenges: (EF, EF),
        alphas: &Alphas<EF>,
    ) -> Result<(), VerifyError> {
        let program = &self.program;
        let d = &self.dims;
        let (pw, mw, aw) = (
            program.prep().width,
            program.main_width(),
            self.layout.num_columns(),
        );
        let mut it = values.iter().copied();
        let mut take = |n: usize| -> Vec<EF> { (&mut it).take(n).collect() };
        let prep = take(pw);
        let main = take(mw);
        let aux = take(aw);
        let chunks = take(d.chunks);
        let mut prep_next = vec![EF::ZERO; pw];
        for (&c, v) in program
            .next_prep()
            .iter()
            .zip(take(program.next_prep().len()))
        {
            prep_next[c] = v;
        }
        let mut main_next = vec![EF::ZERO; mw];
        for (&c, v) in program
            .next_main()
            .iter()
            .zip(take(program.next_main().len()))
        {
            main_next[c] = v;
        }
        let acc_next = if aw > 0 { take(1)[0] } else { EF::ZERO };
        let n = d.n();
        let periodic: Vec<EF> = program
            .periodic()
            .iter()
            .map(|c| periodic_at(c, n, zeta))
            .collect();
        let h = Coset::<S::F>::subgroup(d.log_n);
        let row = RowView {
            main: &main,
            next: &main_next,
            prep: &prep,
            prep_next: &prep_next,
            periodic: &periodic,
            publics,
            first: h.first_row_selector_at(zeta),
            last: h.last_row_selector_at(zeta),
            transition: zeta - h.generator().inverse(),
        };
        let coefficients = alphas.coefficients(self.num_constraints());
        let lhs = quotient::combine_at(
            program,
            &self.layout,
            &row,
            &aux,
            acc_next,
            challenges,
            &coefficients,
        );
        let step = zeta.exp_u64(d.chunk as u64);
        let q = chunks.iter().rev().fold(EF::ZERO, |acc, &c| acc * step + c);
        if lhs == h.vanishing_at(zeta) * q {
            Ok(())
        } else {
            Err(VerifyError::Constraints)
        }
    }
}
