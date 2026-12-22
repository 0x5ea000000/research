//! The test hooks: forced draws of the reduction's last challenge, forced
//! restarts, the messages a cheating prover changes and the class of its
//! randomness it sets to zero ([`Faults`]), the verifier's randomness given
//! in advance, and the record of what each attempt committed ([`Draws`]).
//! They exist with the feature `test-config` only; without it every hook of
//! [`Hooks`] does nothing, and those that take a message give it back.

use core::marker::PhantomData;

use p3_field::{Algebra, Field, TwoAdicField};
use pq_primitives::Suite;
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::MultiOpening;
use pq_prover_b::{Mat, Transcript};

#[cfg(feature = "test-config")]
use crate::cheat::{self, Cheat, Part};
use crate::code::Rows;
use crate::config::{Dims, PowSites, Stage};
use crate::iopp::{FirstOracle, StageRandomness};
#[cfg(feature = "test-config")]
use crate::mask::StageMask;
use crate::outer::Masks;
use crate::proof::CProof;
#[cfg(feature = "test-config")]
use crate::prove::Proven;
use crate::stage::{Claim, Folded, OutOfDomain};
use crate::transcript;

/// A class of an attempt's one-time randomness (spec §14.5). A test sets one
/// class to zero, one at a time, to show that a zero-knowledge test catches
/// its loss; a prover that releases a proof never does.
#[cfg(feature = "test-config")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MaskClass {
    /// The reduction's inner masks `ξ̄_A`, `ξ̄_B`, `ξ̄_C`.
    Inner,
    /// The reduction's outer mask `ξ`.
    Outer,
    /// Every stage's mask tuple `σ_i`.
    StageMasks,
    /// Every stage's seeds.
    Seeds,
    /// Every code switch's pad.
    Pads,
    /// The base-case mask row `g`.
    BaseCase,
    /// The Merkle salts.
    Salts,
}

/// Every class, for a test that takes them one at a time.
#[cfg(feature = "test-config")]
pub const MASK_CLASSES: [MaskClass; 7] = [
    MaskClass::Inner,
    MaskClass::Outer,
    MaskClass::StageMasks,
    MaskClass::Seeds,
    MaskClass::Pads,
    MaskClass::BaseCase,
    MaskClass::Salts,
];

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
    /// The class of its randomness that every attempt sets to zero.
    pub zeroed: Option<MaskClass>,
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
    /// The pads the attempt's code switches used, stage by stage, each as
    /// the coordinates of its elements; empty if the attempt stopped before
    /// its stages.
    pub pads: Vec<Vec<F>>,
    /// The encoding of a proof that was never released.
    pub proof: Option<Vec<u8>>,
}

/// The challenges that a hook foresaw for the message it made up, if it made
/// one up; nothing without the feature `test-config`.
#[must_use]
pub(crate) struct Foreseen<S: Suite, EF> {
    #[cfg(feature = "test-config")]
    forecast: Option<cheat::Forecast<S, EF>>,
    _marker: PhantomData<(fn() -> S, EF)>,
}

#[cfg_attr(not(feature = "test-config"), allow(unused_variables))]
impl<S: Suite, EF: BExt<S::F>> Foreseen<S, EF> {
    fn nothing() -> Self {
        Self {
            #[cfg(feature = "test-config")]
            forecast: None,
            _marker: PhantomData,
        }
    }

    /// `challenges`, before `transcript` observes the message.
    #[cfg(feature = "test-config")]
    fn new(transcript: &Transcript<S>, challenges: Vec<EF>) -> Self {
        Self {
            forecast: Some(cheat::Forecast::new(transcript, challenges)),
            ..Self::nothing()
        }
    }

    /// Checks what was foreseen, now that `transcript` has just given the
    /// real challenges `drawn`.
    pub(crate) fn check(self, transcript: &Transcript<S>, drawn: &[EF]) {
        #[cfg(feature = "test-config")]
        if let Some(forecast) = self.forecast {
            forecast.check(transcript, drawn);
        }
    }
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
    /// The challenges given in advance, in place of the duplex's.
    #[cfg(feature = "test-config")]
    program: Option<&'a [F]>,
    /// The pads of the open attempt's code switches as it uses them, until
    /// they join its record.
    #[cfg(feature = "test-config")]
    pads: core::cell::RefCell<Vec<Vec<F>>>,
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
            #[cfg(feature = "test-config")]
            program: None,
            #[cfg(feature = "test-config")]
            pads: core::cell::RefCell::new(Vec::new()),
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

    /// These hooks with the challenges `challenges` in place of the duplex's
    /// samples.
    #[cfg(feature = "test-config")]
    #[must_use]
    pub(crate) fn with_program(mut self, challenges: &'a [F]) -> Self {
        self.program = Some(challenges);
        self
    }

    /// The transcript a proof starts from: the duplex of §1.5 over the
    /// binding and the public values, or, with challenges given in advance,
    /// one that serves them instead of sampling.
    pub(crate) fn transcript<S: Suite<F = F>>(
        &self,
        binding: &[F],
        publics: &[F],
    ) -> Transcript<S> {
        #[cfg(feature = "test-config")]
        if let Some(challenges) = self.program {
            return transcript::programmed::<S>(binding, publics, challenges);
        }
        transcript::start::<S>(binding, publics)
    }

    /// Whether the attempt sets the class `class` of its randomness to zero.
    #[cfg(feature = "test-config")]
    fn zeroes(&self, class: MaskClass) -> bool {
        self.faults.is_some_and(|f| f.zeroed == Some(class))
    }

    /// The reduction's masks, zeroed by class.
    pub(crate) fn reduction_masks<EF: Field>(&self, masks: &mut Masks<EF>) {
        #[cfg(feature = "test-config")]
        {
            if self.zeroes(MaskClass::Inner) {
                masks.zero_inner();
            }
            if self.zeroes(MaskClass::Outer) {
                masks.zero_outer();
            }
        }
    }

    /// A stage's mask tuple and seeds, zeroed by class.
    pub(crate) fn stage_randomness<T: Field, EF: Field>(
        &self,
        randomness: &mut StageRandomness<T, EF>,
    ) {
        #[cfg(feature = "test-config")]
        {
            if self.zeroes(MaskClass::StageMasks) {
                randomness.mask = StageMask::zeroed(randomness.mask.log_rows());
            }
            if self.zeroes(MaskClass::Seeds) {
                randomness.seeds.iter_mut().for_each(|x| *x = T::ZERO);
            }
        }
    }

    /// A code switch's pad, zeroed by class, and kept for the attempt's
    /// record as it is used.
    pub(crate) fn pad<EF: BExt<F>>(&self, pad: &mut [EF]) {
        #[cfg(feature = "test-config")]
        {
            if self.zeroes(MaskClass::Pads) {
                pad.iter_mut().for_each(|x| *x = EF::ZERO);
            }
            let coordinates = pad
                .iter()
                .flat_map(|x| x.as_basis_coefficients_slice().to_vec())
                .collect();
            self.pads.borrow_mut().push(coordinates);
        }
    }

    /// Adds the pads the open attempt used to its record.
    pub(crate) fn record_pads(&mut self) {
        #[cfg(feature = "test-config")]
        {
            let pads = self.pads.take();
            if let Some(last) = self.draws.as_mut().and_then(|d| d.last_mut()) {
                last.pads = pads;
            }
        }
    }

    /// The base-case mask row, zeroed by class.
    pub(crate) fn base_row<EF: Field>(&self, g: &mut Rows<EF>) {
        #[cfg(feature = "test-config")]
        if self.zeroes(MaskClass::BaseCase) {
            for part in [&mut g.main, &mut g.aux, &mut g.mask, &mut g.seed] {
                part.iter_mut().for_each(|x| *x = EF::ZERO);
            }
        }
    }

    /// A tree's salts, zeroed by class.
    pub(crate) fn salts(&self, salts: &mut Mat<F>) {
        #[cfg(feature = "test-config")]
        if self.zeroes(MaskClass::Salts) {
            salts.values.iter_mut().for_each(|x| *x = F::ZERO);
        }
    }

    /// Opens attempt `attempt`.
    pub(crate) fn start(&mut self, attempt: usize) {
        #[cfg(feature = "test-config")]
        {
            (self.attempt, self.drawn) = (attempt, 0);
            self.pads.borrow_mut().clear();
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
                pads: Vec::new(),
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
    ) -> (EF, Foreseen<S, EF>)
    where
        S: Suite<F = F>,
        T: Field,
        EF: BExt<F> + Algebra<T>,
    {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::MaskSum) {
            let (sum, challenges) = cheat::mask_sum(sum, dims, products, transcript.clone());
            return (sum, Foreseen::new(transcript, challenges));
        }
        (sum, Foreseen::nothing())
    }

    /// `v_A`, `v_B`, `v_C`; `claim` gives the last round's value,
    /// `U^ξ(α)` and `ε·eq(β, α)`, the terms of the zerocheck's claim.
    pub(crate) fn values<EF: Field>(
        &self,
        values: [EF; 3],
        claim: impl FnOnce() -> [EF; 3],
    ) -> [EF; 3] {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::Values) {
            let [target, mask, weight] = claim();
            return cheat::values(values, target, mask, weight);
        }
        values
    }

    /// The first oracle's rows as extension elements, its main block the
    /// prover's, if that is not over the base field; `claim` is true of them.
    pub(crate) fn extension_rows<EF: BExt<F>>(
        &self,
        rows: &Rows<F>,
        claim: &Claim<EF>,
    ) -> Option<Rows<EF>> {
        #[cfg(feature = "test-config")]
        if let Some(main) = &self.extension_main {
            let lift = |part: &[F]| part.iter().map(|&x| EF::from(x)).collect();
            let rows = Rows {
                main: main
                    .chunks_exact(EF::DIMENSION)
                    .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
                    .collect(),
                aux: lift(&rows.aux),
                mask: lift(&rows.mask),
                seed: lift(&rows.seed),
            };
            assert_eq!(cheat::form_on(claim, &rows), claim.value);
            return Some(rows);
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
    ) -> (EF, Foreseen<S, EF>)
    where
        S: Suite<F = F>,
        T: Field,
        EF: BExt<F> + Algebra<T>,
    {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::StageMaskSum(stage)) {
            let (sum, epsilon) = cheat::stage_mask_sum(sum, claim, rows, transcript.clone());
            return (sum, Foreseen::new(transcript, vec![epsilon]));
        }
        (sum, Foreseen::nothing())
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

    /// Stage `number`'s `y_i`, before `transcript` observes it: `ood` holds the
    /// honest one, for the committed `row` and `pad`.
    pub(crate) fn answer<S, EF>(
        &self,
        ood: OutOfDomain<EF>,
        number: usize,
        dims: &Dims,
        folded: &Folded<EF>,
        message: (&Rows<EF>, &[EF]),
        transcript: &Transcript<S>,
    ) -> (OutOfDomain<EF>, Foreseen<S, EF>)
    where
        S: Suite<F = F>,
        F: TwoAdicField,
        EF: BExt<F>,
    {
        #[cfg(feature = "test-config")]
        match self.cheat() {
            Some(Cheat::Answer(i)) if i == number => {
                let answer = ood.answer + EF::ONE;
                return (OutOfDomain { answer, ..ood }, Foreseen::nothing());
            }
            Some(Cheat::FittedAnswer(i)) if i == number => {
                let (stage, unbound) = (&dims.stages[number - 1], transcript.clone());
                let (answer, rho) =
                    cheat::answer(stage, &dims.pow, folded, message, ood.clone(), unbound);
                let foreseen = Foreseen::new(transcript, vec![rho]);
                return (OutOfDomain { answer, ..ood }, foreseen);
            }
            _ => {}
        }
        (ood, Foreseen::nothing())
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

    /// `μ_⋆`, before `transcript` observes it: `value`, the folded claim's form
    /// on the mask row of `rows`, which holds the folded row too.
    pub(crate) fn masked_value<S, EF>(
        &self,
        value: EF,
        pow: &PowSites,
        folded: &Folded<EF>,
        rows: (&Rows<EF>, &Rows<EF>),
        transcript: &Transcript<S>,
    ) -> (EF, Foreseen<S, EF>)
    where
        S: Suite<F = F>,
        EF: BExt<F>,
    {
        #[cfg(feature = "test-config")]
        if self.cheat() == Some(Cheat::MaskedValue) {
            let (value, gamma) = cheat::masked_value(pow, folded, rows, transcript.clone());
            return (value, Foreseen::new(transcript, vec![gamma]));
        }
        (value, Foreseen::nothing())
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
