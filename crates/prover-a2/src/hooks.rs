//! The prover's test hooks: restarts forced on given attempts ([`Faults`])
//! and the record of each attempt's draws ([`Draws`]). They exist with the
//! feature `test-config` only; without it every hook of [`Hooks`] does
//! nothing.

use core::marker::PhantomData;

use p3_field::{ExtensionField, TwoAdicField};
use p3_matrix::dense::RowMajorMatrix;

#[cfg(feature = "test-config")]
use crate::prove::Proven;
use crate::prove::Restart;

/// Which bad out-of-domain point a forced attempt draws.
#[cfg(feature = "test-config")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BadZeta {
    /// `ζ = 0`.
    Zero,
    /// `ζ` the generator of `H′`.
    TraceDomain,
    /// `ζ` a point of the LDE coset `K`.
    LdeCoset,
}

#[cfg(feature = "test-config")]
impl BadZeta {
    /// The point, for `H′` of `2^log_t` points and `K` of `2^log_lde`.
    pub(crate) fn point<F: TwoAdicField, EF: ExtensionField<F>>(
        self,
        log_t: usize,
        log_lde: usize,
    ) -> EF {
        match self {
            Self::Zero => EF::ZERO,
            Self::TraceDomain => EF::from(F::two_adic_generator(log_t)),
            Self::LdeCoset => EF::from(F::GENERATOR * F::two_adic_generator(log_lde)),
        }
    }
}

/// Restarts forced on given attempts: the attempt's `ζ` replaced by a bad
/// point, its `α_L` shifted so that the first tuple of the first lookup has
/// a zero fingerprint on row 0, or the batching challenge it recovers
/// replaced by a base-field element. The prover's own checks then see a bad
/// challenge.
#[cfg(feature = "test-config")]
#[derive(Clone, Debug, Default)]
pub struct Faults {
    /// `(attempt, point)`.
    pub zeta: Vec<(usize, BadZeta)>,
    /// The attempts whose `α_L` makes a fingerprint zero.
    pub zero_fingerprint: Vec<usize>,
    /// The attempts whose recovered `α` is in a proper subfield.
    pub alpha: Vec<usize>,
}

/// A released proof and every attempt's draws.
#[cfg(feature = "test-config")]
pub type Traced<F> = (Proven, Vec<Draws<F>>);

/// What an attempt drew from its mask and randomizer generators (spec
/// §13.5, forks 1–4); `None` for a draw the attempt did not reach.
#[cfg(feature = "test-config")]
#[derive(Clone, Debug)]
pub struct Draws<F: Clone + Send + Sync> {
    /// The attempt.
    pub attempt: usize,
    /// Fork 1: the main trace's masks, `h_w × w_main`.
    pub main: Option<RowMajorMatrix<F>>,
    /// Fork 2: the LogUp trace's masks, `h_w × k·(n_L + 1)`.
    pub logup: Option<RowMajorMatrix<F>>,
    /// Fork 3: the quotient's masks, `d − 1` of `h_q × k`.
    pub quotient: Option<Vec<RowMajorMatrix<F>>>,
    /// Fork 4: the randomizer's values on `H′`, `T × k`.
    pub randomizer: Option<RowMajorMatrix<F>>,
    /// Why the attempt restarted (`None`: released).
    pub restart: Option<Restart>,
}

/// A draw an attempt records under `test-config`.
#[cfg_attr(not(feature = "test-config"), allow(dead_code))]
pub(crate) enum Draw<'b, F: Clone + Send + Sync> {
    Main(&'b RowMajorMatrix<F>),
    LogUp(&'b RowMajorMatrix<F>),
    Quotient(&'b [RowMajorMatrix<F>]),
    Randomizer(&'b RowMajorMatrix<F>),
}

/// The test hooks of an attempt: none without the feature `test-config`.
pub(crate) struct Hooks<'a, F: Clone + Send + Sync> {
    #[cfg(feature = "test-config")]
    faults: Option<&'a Faults>,
    #[cfg(feature = "test-config")]
    draws: Option<&'a mut Vec<Draws<F>>>,
    _marker: PhantomData<&'a F>,
}

#[cfg_attr(not(feature = "test-config"), allow(unused_variables))]
impl<'a, F: Clone + Send + Sync> Hooks<'a, F> {
    /// No fault, no record.
    pub(crate) fn none() -> Self {
        Self {
            #[cfg(feature = "test-config")]
            faults: None,
            #[cfg(feature = "test-config")]
            draws: None,
            _marker: PhantomData,
        }
    }

    /// The faults `faults`, every attempt's draws recorded in `draws`.
    #[cfg(feature = "test-config")]
    pub(crate) fn new(faults: &'a Faults, draws: &'a mut Vec<Draws<F>>) -> Self {
        Self {
            faults: Some(faults),
            draws: Some(draws),
            _marker: PhantomData,
        }
    }

    /// Opens attempt `attempt`'s record.
    pub(crate) fn start(&mut self, attempt: usize) {
        #[cfg(feature = "test-config")]
        if let Some(draws) = self.draws.as_mut() {
            draws.push(Draws {
                attempt,
                main: None,
                logup: None,
                quotient: None,
                randomizer: None,
                restart: None,
            });
        }
    }

    /// Records a draw of the open attempt.
    pub(crate) fn record(&mut self, draw: Draw<'_, F>) {
        #[cfg(feature = "test-config")]
        if let Some(last) = self.draws.as_mut().and_then(|d| d.last_mut()) {
            match draw {
                Draw::Main(m) => last.main = Some(m.clone()),
                Draw::LogUp(m) => last.logup = Some(m.clone()),
                Draw::Quotient(m) => last.quotient = Some(m.to_vec()),
                Draw::Randomizer(m) => last.randomizer = Some(m.clone()),
            }
        }
    }

    /// Records why the open attempt restarted.
    pub(crate) fn restarted(&mut self, restart: Restart) {
        #[cfg(feature = "test-config")]
        if let Some(last) = self.draws.as_mut().and_then(|d| d.last_mut()) {
            last.restart = Some(restart);
        }
    }

    /// Whether attempt `attempt` is forced to a zero fingerprint.
    pub(crate) fn zero_fingerprint(&self, attempt: usize) -> bool {
        #[cfg(feature = "test-config")]
        if let Some(f) = self.faults {
            return f.zero_fingerprint.contains(&attempt);
        }
        false
    }

    /// Attempt `attempt`'s `ζ`: `zeta`, or the forced bad point.
    pub(crate) fn zeta<EF: ExtensionField<F>>(
        &self,
        attempt: usize,
        zeta: EF,
        log_t: usize,
        log_lde: usize,
    ) -> EF
    where
        F: TwoAdicField,
    {
        #[cfg(feature = "test-config")]
        if let Some(&(_, bad)) = self
            .faults
            .and_then(|f| f.zeta.iter().find(|(a, _)| *a == attempt))
        {
            return bad.point::<F, EF>(log_t, log_lde);
        }
        zeta
    }

    /// Attempt `attempt`'s batching challenge: `alpha`, or a base-field
    /// element if it is forced into a proper subfield.
    pub(crate) fn alpha<EF: ExtensionField<F>>(&self, attempt: usize, alpha: EF) -> EF
    where
        F: TwoAdicField,
    {
        #[cfg(feature = "test-config")]
        if self.faults.is_some_and(|f| f.alpha.contains(&attempt)) {
            return EF::from(F::GENERATOR);
        }
        alpha
    }
}
