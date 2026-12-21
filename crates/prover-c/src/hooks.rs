//! The test hooks: forced draws of the reduction's last challenge, forced
//! restarts and the messages a cheating prover changes ([`Faults`]), and the
//! record of what each attempt committed ([`Draws`]). They exist with the
//! feature `test-config` only; without it every hook of [`Hooks`] does
//! nothing, and those that take a message give it back.

use core::marker::PhantomData;

use p3_field::{Algebra, Field, TwoAdicField};
use pq_primitives::Suite;
use pq_prover_b::Transcript;
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::MultiOpening;

#[cfg(feature = "test-config")]
use crate::cheat::{self, Cheat, Part};
use crate::code::Rows;
use crate::config::{Dims, PowSites, Stage};
use crate::iopp::FirstOracle;
use crate::proof::CProof;
#[cfg(feature = "test-config")]
use crate::prove::Proven;
use crate::stage::{Claim, Folded};

/// Draws and restarts forced on given attempts, and what the prover changes.
#[cfg(feature = "test-config")]
#[derive(Clone, Debug, Default)]
pub struct Faults {
    /// `(attempt, draws)`: what the attempt's first draws of the reduction's
    /// last challenge are replaced with, 0 for `false` and 1 for `true`.
    pub last_challenge: Vec<(usize, Vec<bool>)>,
    /// The attempts abandoned after their last message, as if the draws of
    /// their last `β_i` had run out.
    pub pad_form: Vec<usize>,
    /// The message that every attempt changes.
    pub cheat: Option<Cheat>,
}

/// A released proof and every attempt's record.
#[cfg(feature = "test-config")]
pub type Traced<F> = (Proven, Vec<Draws<F>>);

/// What an attempt committed in its first oracle besides the witness, and
/// its proof if a fault abandoned it whole.
#[cfg(feature = "test-config")]
#[derive(Clone)]
pub struct Draws<F> {
    /// The auxiliary block: the reduction's masks, then zeros.
    pub aux: Vec<F>,
    /// The mask slots, row by row.
    pub mask: Vec<F>,
    /// The seeds, row by row.
    pub seeds: Vec<F>,
    /// The tree's salts, by leaf.
    pub salts: Vec<Vec<F>>,
    /// The encoding of a proof that was never released.
    pub proof: Option<Vec<u8>>,
}

/// The test hooks of a prover or a verifier: none without the feature
/// `test-config`.
pub(crate) struct Hooks<'a, F> {
    #[cfg(feature = "test-config")]
    faults: Option<&'a Faults>,
    #[cfg(feature = "test-config")]
    draws: Option<&'a mut Vec<Draws<F>>>,
    /// The open attempt.
    #[cfg(feature = "test-config")]
    attempt: usize,
    /// Its draws of the last challenge so far.
    #[cfg(feature = "test-config")]
    drawn: usize,
    /// The main block of the first oracle's message as extension elements,
    /// by coordinates, if the prover's witness is not over the base field.
    #[cfg(feature = "test-config")]
    pub(crate) extension_main: Option<Vec<F>>,
    _marker: PhantomData<&'a F>,
}

#[cfg_attr(not(feature = "test-config"), allow(unused_variables))]
impl<'a, F: Field> Hooks<'a, F> {
    /// No fault, no record.
    pub(crate) fn none() -> Self {
        Self {
            #[cfg(feature = "test-config")]
            faults: None,
            #[cfg(feature = "test-config")]
            draws: None,
            #[cfg(feature = "test-config")]
            attempt: 0,
            #[cfg(feature = "test-config")]
            drawn: 0,
            #[cfg(feature = "test-config")]
            extension_main: None,
            _marker: PhantomData,
        }
    }

    /// The faults `faults`, every attempt recorded in `draws`.
    #[cfg(feature = "test-config")]
    pub(crate) fn new(faults: &'a Faults, draws: &'a mut Vec<Draws<F>>) -> Self {
        Self {
            faults: Some(faults),
            draws: Some(draws),
            ..Self::none()
        }
    }

    /// Opens attempt `attempt`.
    pub(crate) fn start(&mut self, attempt: usize) {
        #[cfg(feature = "test-config")]
        {
            (self.attempt, self.drawn) = (attempt, 0);
        }
    }

    /// Records the open attempt's first oracle.
    pub(crate) fn committed<S, EF>(&mut self, first: &FirstOracle<S, EF>)
    where
        S: Suite<F = F>,
        F: TwoAdicField,
    {
        #[cfg(feature = "test-config")]
        if let Some(draws) = self.draws.as_mut() {
            let (rows, tree) = (&first.oracle.rows, &first.oracle.tree);
            let leaves: Vec<usize> = (0..1 << tree.log_leaves()).collect();
            draws.push(Draws {
                aux: rows.aux.clone(),
                mask: rows.mask.clone(),
                seeds: rows.seed.clone(),
                salts: tree.open(&leaves).salts,
                proof: None,
            });
        }
    }

    /// A draw of the reduction's last challenge: `x`, or the forced value.
    pub(crate) fn last_draw<EF: Field>(&mut self, x: EF) -> EF {
        #[cfg(feature = "test-config")]
        {
            let forced = self
                .faults
                .iter()
                .flat_map(|f| &f.last_challenge)
                .find(|(attempt, _)| *attempt == self.attempt)
                .and_then(|(_, draws)| draws.get(self.drawn));
            self.drawn += 1;
            if let Some(&one) = forced {
                return EF::from_bool(one);
            }
        }
        x
    }

    /// Whether the open attempt, whose proof is `proof`, is abandoned.
    pub(crate) fn abandons<S, EF>(&mut self, proof: &CProof<S, EF>) -> bool
    where
        S: Suite<F = F>,
        F: TwoAdicField,
        EF: BExt<F>,
    {
        #[cfg(feature = "test-config")]
        if self
            .faults
            .is_some_and(|f| f.pad_form.contains(&self.attempt))
        {
            if let Some(last) = self.draws.as_mut().and_then(|d| d.last_mut()) {
                last.proof = Some(proof.to_bytes());
            }
            return true;
        }
        false
    }

    /// The change of the messages, if the prover makes one.
    #[cfg(feature = "test-config")]
    fn cheat(&self) -> Option<Cheat> {
        self.faults.and_then(|f| f.cheat)
    }

    /// The reduction's `µ̃`, before `transcript` observes it.
    pub(crate) fn mask_sum<S, T, EF>(
        &self,
        sum: EF,
        dims: &Dims,
        products: &[Vec<T>; 3],
        transcript: &Transcript<S>,
    ) -> EF
    where
        S: Suite<F = F>,
        T: Field,
        EF: BExt<F> + Algebra<T>,
    {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::MaskSum) {
            return sum + cheat::violation::<S, T, EF>(dims, products, transcript.clone());
        }
        sum
    }

    /// `v_A`, `v_B`, `v_C`; the zerocheck's claim is true for
    /// `v_A·v_B − v_C = product()`.
    pub(crate) fn values<EF: Field>(
        &self,
        values: [EF; 3],
        product: impl FnOnce() -> EF,
    ) -> [EF; 3] {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::Values) {
            let [a, b, _] = values;
            return [a, b, a * b - product()];
        }
        values
    }

    /// The first oracle's rows as extension elements, its main block the
    /// prover's, if that is not over the base field.
    pub(crate) fn extension_rows<EF: BExt<F>>(&self, rows: &Rows<F>) -> Option<Rows<EF>> {
        #[cfg(feature = "test-config")]
        if let Some(main) = &self.extension_main {
            let lift = |part: &[F]| part.iter().map(|&x| EF::from(x)).collect();
            return Some(Rows {
                main: main
                    .chunks_exact(EF::DIMENSION)
                    .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
                    .collect(),
                aux: lift(&rows.aux),
                mask: lift(&rows.mask),
                seed: lift(&rows.seed),
            });
        }
        None
    }

    /// Stage `stage`'s `µ̃_i`, before `transcript` observes it, for the claim
    /// `claim` on `rows`.
    pub(crate) fn stage_mask_sum<S, T, EF>(
        &self,
        sum: EF,
        stage: usize,
        claim: &Claim<EF>,
        rows: &Rows<T>,
        transcript: &Transcript<S>,
    ) -> EF
    where
        S: Suite<F = F>,
        T: Field,
        EF: BExt<F> + Algebra<T>,
    {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::StageMaskSum(stage)) {
            let epsilon: EF = transcript.clone().sample_ext();
            return sum + epsilon * cheat::claim_gap(claim, rows);
        }
        sum
    }

    /// The row that stage `stage`'s code switch commits, the folded one.
    pub(crate) fn next_row<EF: Field>(
        &self,
        row: Rows<EF>,
        stage: usize,
        folded: &Folded<EF>,
    ) -> Rows<EF> {
        #[cfg(feature = "test-config")]
        if let Some(part) = match self.cheat() {
            Some(Cheat::NextRow(i, part)) if i == stage => Some(part),
            Some(Cheat::Columns(i)) if i == stage => Some(Part::Main),
            _ => None,
        } {
            let mut row = row;
            cheat::fit(folded, &mut row, part, folded.value);
            return row;
        }
        row
    }

    /// Stage `stage`'s `y_i`, before `transcript` observes it.
    pub(crate) fn answer<S, EF>(
        &self,
        answer: EF,
        stage: usize,
        dims: &Dims,
        (folded, row): (&Folded<EF>, &Rows<EF>),
        transcript: &Transcript<S>,
    ) -> EF
    where
        S: Suite<F = F>,
        EF: BExt<F>,
    {
        #[cfg(feature = "test-config")]
        match self.cheat() {
            Some(Cheat::Answer(i)) if i == stage => return answer + EF::ONE,
            Some(Cheat::FittedAnswer(i)) if i == stage => {
                let at = &dims.stages[stage - 1];
                let rho: EF = cheat::foreseen_batching(at, &dims.pow, transcript.clone());
                return answer + (folded.on(row) - folded.value) * rho.inverse();
            }
            _ => {}
        }
        answer
    }

    /// Stage `number`'s opening at `leaves`, `row` being the row committed
    /// next.
    pub(crate) fn columns<S, EF>(
        &self,
        opening: MultiOpening<S>,
        number: usize,
        (stage, leaves): (&Stage, &[usize]),
        gamma: &[EF],
        row: &Rows<EF>,
    ) -> MultiOpening<S>
    where
        S: Suite<F = F>,
        F: TwoAdicField,
        EF: BExt<F>,
    {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::Columns(number)) {
            assert!(number > 1, "a column of base elements");
            let mut opening = opening;
            cheat::columns_of(stage, leaves, &mut opening, gamma, row);
            return opening;
        }
        opening
    }

    /// `μ_⋆`, before `transcript` observes it.
    pub(crate) fn masked_value<S, EF>(
        &self,
        value: EF,
        pow: &PowSites,
        folded: &Folded<EF>,
        row: &Rows<EF>,
        transcript: &Transcript<S>,
    ) -> EF
    where
        S: Suite<F = F>,
        EF: BExt<F>,
    {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::MaskedValue) {
            let mut transcript = transcript.clone();
            transcript.grind(pow.batch);
            let gamma: EF = transcript.sample_ext();
            return value + gamma * (folded.on(row) - folded.value);
        }
        value
    }

    /// The disclosed row, on which the folded claim's form must be `target`.
    pub(crate) fn disclosure<EF: Field>(
        &self,
        row: Rows<EF>,
        folded: &Folded<EF>,
        target: EF,
    ) -> Rows<EF> {
        #[cfg(feature = "test-config")]
        if let Some(Cheat::Disclosure(part)) = self.cheat() {
            let mut row = row;
            cheat::fit(folded, &mut row, part, target);
            return row;
        }
        row
    }
}
