//! The test hooks: forced draws of the reduction's last challenge and forced
//! restarts ([`Faults`]), and the record of what each attempt committed
//! ([`Draws`]). They exist with the feature `test-config` only; without it
//! every hook of [`Hooks`] does nothing.

use core::marker::PhantomData;

use p3_field::{Field, TwoAdicField};
use pq_primitives::Suite;
use pq_prover_b::field::BExt;

use crate::iopp::FirstOracle;
use crate::proof::CProof;
#[cfg(feature = "test-config")]
use crate::prove::Proven;

/// Draws and restarts forced on given attempts.
#[cfg(feature = "test-config")]
#[derive(Clone, Debug, Default)]
pub struct Faults {
    /// `(attempt, draws)`: what the attempt's first draws of the reduction's
    /// last challenge are replaced with, 0 for `false` and 1 for `true`.
    pub last_challenge: Vec<(usize, Vec<bool>)>,
    /// The attempts abandoned after their last message, as if the draws of
    /// their last `β_i` had run out.
    pub pad_form: Vec<usize>,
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
}
