//! Per-phase wall-clock timers of the prover (feature `profile`, for the
//! benchmarks; without it the timers compile to nothing). The prover's
//! orchestrating thread moves from phase to phase ([`switch`]); a few leaf
//! routines (the salts, grinding, the Merkle openings, FRI's layer trees,
//! STIR's and WHIR's round trees) open a nested phase ([`enter`]) wherever they are
//! called. Each phase's time is exclusive: a nested phase stops the
//! enclosing one's clock. The timers are per thread; rayon's workers record
//! nothing, the calling thread's phase covers the parallel section's wall
//! time. STIR's multi-openings count in [`Phase::Openings`], as every
//! multi-opening does.
//!
//! A benchmark calls [`reset`] before a proof and [`take`] after it.

use std::cell::RefCell;
use std::time::{Duration, Instant};

/// The prover's phases.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    /// The witness's main trace (`Circuit::trace`).
    Witness,
    /// Randomness: the attempt's root and forks, the masks, the randomizer,
    /// every salt.
    Randomness,
    /// The main trace's interpolation, mask and low-degree extension, and the
    /// randomizer's.
    TraceLde,
    /// The input trees: round 1, the LogUp trace, the quotient chunks.
    Merkle,
    /// The LogUp trace, its interpolation, mask and extension.
    LogUp,
    /// The quotient: the numerator, the division, the chunks and their
    /// extension.
    Quotient,
    /// The out-of-domain evaluations at `ζ` and `ζ·g`.
    Ood,
    /// The DEEP coefficients, weights and codeword.
    Deep,
    /// FRI's folds and final polynomial.
    Fri,
    /// FRI's layer trees.
    FriMerkle,
    /// STIR's folds: `r_0^fold` and `f`'s fold into `ĝ_1`, each `PolyFold`,
    /// the final polynomial's absorption and the final indices.
    StirFold,
    /// STIR's out-of-domain samples and replies, each round's message,
    /// quotients and degree corrections.
    StirQuotient,
    /// STIR's interpolation of `ĝ_1` and each `g_i` on `L_i`.
    StirLde,
    /// STIR's round trees and the absorption of their caps.
    StirMerkle,
    /// WHIR's folds: round 0's challenges and `f`'s fold into `f̂_1`, the
    /// final polynomial's absorption and the final indices.
    WhirFold,
    /// WHIR's out-of-domain samples and replies, each shift message, the
    /// weight and the sumcheck rounds.
    WhirSumcheck,
    /// WHIR's interpolation of `f̂_1` and each `f_i` on `L_i`.
    WhirLde,
    /// WHIR's round trees and the absorption of their caps.
    WhirMerkle,
    /// Every proof-of-work search.
    Grinding,
    /// The Merkle multi-openings and the encoding.
    Openings,
    /// The binding and the rest.
    Other,
}

impl Phase {
    /// Every phase, in [`take`]'s order.
    pub const ALL: [Self; 21] = [
        Self::Witness,
        Self::Randomness,
        Self::TraceLde,
        Self::Merkle,
        Self::LogUp,
        Self::Quotient,
        Self::Ood,
        Self::Deep,
        Self::Fri,
        Self::FriMerkle,
        Self::StirFold,
        Self::StirQuotient,
        Self::StirLde,
        Self::StirMerkle,
        Self::WhirFold,
        Self::WhirSumcheck,
        Self::WhirLde,
        Self::WhirMerkle,
        Self::Grinding,
        Self::Openings,
        Self::Other,
    ];

    /// The phase's name.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Witness => "witness",
            Self::Randomness => "randomness",
            Self::TraceLde => "trace_lde",
            Self::Merkle => "merkle",
            Self::LogUp => "logup",
            Self::Quotient => "quotient",
            Self::Ood => "ood",
            Self::Deep => "deep",
            Self::Fri => "fri",
            Self::FriMerkle => "fri_merkle",
            Self::StirFold => "stir_fold",
            Self::StirQuotient => "stir_quotient",
            Self::StirLde => "stir_lde",
            Self::StirMerkle => "stir_merkle",
            Self::WhirFold => "whir_fold",
            Self::WhirSumcheck => "whir_sumcheck",
            Self::WhirLde => "whir_lde",
            Self::WhirMerkle => "whir_merkle",
            Self::Grinding => "grinding",
            Self::Openings => "openings",
            Self::Other => "other",
        }
    }

    fn index(self) -> usize {
        self as usize
    }
}

#[derive(Default)]
struct Timers {
    totals: [Duration; Phase::ALL.len()],
    /// The open phases, innermost last, each with the time its clock last
    /// started.
    stack: Vec<(Phase, Instant)>,
}

thread_local! {
    static TIMERS: RefCell<Timers> = RefCell::new(Timers::default());
}

/// Clears this thread's timers.
pub fn reset() {
    TIMERS.with(|t| *t.borrow_mut() = Timers::default());
}

/// Moves the current phase to `phase`: the open phase's time stops, `phase`'s
/// starts (it opens the first phase if none is open).
pub fn switch(phase: Phase) {
    let now = Instant::now();
    TIMERS.with(|t| {
        let mut t = t.borrow_mut();
        let t = &mut *t;
        match t.stack.last_mut() {
            Some((p, since)) => {
                t.totals[p.index()] += now - *since;
                *p = phase;
                *since = now;
            }
            None => t.stack.push((phase, now)),
        }
    });
}

/// A nested phase, closed when the guard drops.
pub struct Guard(());

/// Opens the nested phase `phase` until the returned guard drops.
pub fn enter(phase: Phase) -> Guard {
    let now = Instant::now();
    TIMERS.with(|t| {
        let mut t = t.borrow_mut();
        let t = &mut *t;
        if let Some((p, since)) = t.stack.last() {
            t.totals[p.index()] += now - *since;
        }
        t.stack.push((phase, now));
    });
    Guard(())
}

impl Drop for Guard {
    fn drop(&mut self) {
        let now = Instant::now();
        TIMERS.with(|t| {
            let mut t = t.borrow_mut();
            let t = &mut *t;
            if let Some((p, since)) = t.stack.pop() {
                t.totals[p.index()] += now - since;
            }
            if let Some((_, since)) = t.stack.last_mut() {
                *since = now;
            }
        });
    }
}

/// This thread's time per phase since [`reset`] (in [`Phase::ALL`]'s
/// order), the running phase counted up to now; the timers are cleared.
pub fn take() -> [Duration; Phase::ALL.len()] {
    let now = Instant::now();
    TIMERS.with(|t| {
        let mut t = t.borrow_mut();
        let t = &mut *t;
        // Only the innermost phase's clock runs.
        if let Some((p, since)) = t.stack.last() {
            t.totals[p.index()] += now - *since;
        }
        t.stack.clear();
        let totals = t.totals;
        t.totals = Default::default();
        totals
    })
}
