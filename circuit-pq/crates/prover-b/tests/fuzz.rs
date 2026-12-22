//! A fuzzer over prover B's proof bytes, FRI (spec §12.7), STIR (spec §12.8)
//! and WHIR (spec §12.9; §12.4 for all): every mutant of an honest proof is
//! rejected, and the verifier never panics.
//!
//! For ZKTransfer, PoL and PoQ on each suite, kb-rpo also over KB⁶ (PoQ in
//! its core role only: its three roles are one circuit, so one role covers
//! its proof's layout), an honest proof is cut into its fields in the order of the
//! encoding (the caps, the proof-of-work witnesses, the values at `ζ` and
//! `ζ·g`; the IOPP's: FRI's caps, witnesses, final polynomial and layer
//! openings, or STIR's first witness, round caps, out-of-domain replies,
//! round witnesses, final polynomial, query witness and round openings, or
//! WHIR's round-0 witnesses, round caps, out-of-domain replies, round
//! witnesses, sumcheck values, sumcheck witnesses, final polynomial, query
//! witness and round openings; then the input trees' multi-openings), and
//! verified after:
//!
//! - **single-bit flips**: per field, 20 000 distinct flipped bits (every
//!   bit of a field of fewer bits);
//! - **structural mutations**: truncation (at every field boundary and at
//!   random lengths), appended bytes, a LEB128 length duplicated or changed
//!   by one, two multi-openings swapped (and two leaves of one), two of the
//!   IOPP's round caps swapped, one of STIR's or WHIR's round messages
//!   dropped, an element set to `p` or to the largest
//!   integer of its width (each fixed-width element of the fixed fields, a
//!   sample of the openings'), and each coordinate of the final polynomial
//!   (and of STIR's and WHIR's replies, and WHIR's sumcheck values) set to
//!   `p`.
//!
//! Every mutant must be rejected (`Err`) without a panic; the counts are
//! printed. Release builds, ignored by default:
//! `cargo test --release -p pq-prover-b --test fuzz -- --ignored --nocapture`.

mod common;
#[path = "common/fuzz.rs"]
mod fuzzer;

use common::{Instance, entropy, fri, log_degree_of, params, statements, stir_fit_first, whir_fit};
use fuzzer::{Cursor, Effort, Layout, fuzz_proof};
use p3_field::{PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
use pq_prover_b::field::{BExt, Gl3, Kb5, Kb6};
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::fri::{FriParams, FriProof};
use pq_prover_b::iopp::stir::{Stir, StirParams, StirProof};
use pq_prover_b::iopp::whir::{Whir, WhirParams, WhirProof};
use pq_prover_b::stark::{BParams, Prepared};
use pq_prover_b::{Batching, Fri};
use rand::SeedableRng;
use rand::rngs::StdRng;

/// The counts of the mutations.
const EFFORT: Effort = Effort {
    flips: 20_000,
    truncations: 2_000,
    opening_elems: 500,
};

/// A candidate under the fuzzer: its configuration and its proof's
/// layout.
trait Fuzzed<S: AirSuite, EF: BExt<S::F>>: Iopp<S, EF>
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    /// The candidate's name in the counts.
    const NAME: &'static str;

    /// The fields whose every coordinate is also set to `p`.
    const TO_P: &'static [&'static str];

    /// The configuration of the honest proofs for the tested degree
    /// `2^log_degree`.
    fn config(log_degree: usize) -> (BParams, Self::Params);

    /// Cuts the IOPP's proof into its fields.
    fn lay_out(proof: &Self::Proof, c: &mut Cursor<S>);
}

/// FRI: blowup 2, 16 queries, independent batching, binary folds to 8
/// coefficients, input coset leaves off.
impl<S: AirSuite, EF: BExt<S::F>> Fuzzed<S, EF> for Fri
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    const NAME: &'static str = "FRI";
    const TO_P: &'static [&'static str] = &["FRI final polynomial"];

    fn config(_: usize) -> (BParams, FriParams) {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        (b, fri(1, 3, false))
    }

    fn lay_out(fri: &FriProof<S, EF>, c: &mut Cursor<S>) {
        for round in &fri.rounds {
            if let Some(cap) = &round.cap {
                c.cap("FRI caps", cap, true);
            }
            c.elem("FRI commit pows");
        }
        c.exts(
            "FRI final polynomial",
            fri.final_coeffs.len(),
            EF::DIMENSION,
        );
        c.elem("FRI query pow");
        for o in &fri.openings {
            c.opening("FRI openings", o);
        }
    }
}

/// STIR: blowup 2, 16 queries per round, independent batching, a first
/// fold of 2, later folds of 8 to 8 coefficients, one out-of-domain
/// sample (`stir_fit_first`: three to four rounds).
impl<S: AirSuite, EF: BExt<S::F>> Fuzzed<S, EF> for Stir
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    const NAME: &'static str = "STIR";
    const TO_P: &'static [&'static str] = &["STIR replies", "STIR final polynomial"];

    fn config(log_degree: usize) -> (BParams, StirParams) {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        let p = stir_fit_first(&mut b, log_degree, 1, 3, 3, 1, 16);
        assert!(p.round_queries.len() >= 3 && p.ood_samples == 1, "{p:?}");
        (b, p)
    }

    fn lay_out(stir: &StirProof<S, EF>, c: &mut Cursor<S>) {
        let k = EF::DIMENSION;
        c.elem("STIR first commit witness");
        for round in &stir.rounds {
            let start = c.at;
            c.cap("STIR caps", &round.cap, true);
            c.exts("STIR replies", round.ood_answers.len(), k);
            c.elem("STIR commit witnesses");
            c.lay.rounds.push(start..c.at);
        }
        c.exts("STIR final polynomial", stir.final_poly.len(), k);
        c.elem("STIR query witness");
        for o in &stir.openings {
            c.opening("STIR openings", o);
        }
    }
}

/// WHIR: blowup 2, 16 queries per round, independent batching, a first
/// fold of 2, later folds of 8 to 8 coefficients, one out-of-domain sample
/// (`whir_fit`: three to four folds).
impl<S: AirSuite, EF: BExt<S::F>> Fuzzed<S, EF> for Whir
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    const NAME: &'static str = "WHIR";
    const TO_P: &'static [&'static str] = &[
        "WHIR replies",
        "WHIR sumcheck values",
        "WHIR final polynomial",
    ];

    fn config(log_degree: usize) -> (BParams, WhirParams) {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        let p = whir_fit(&mut b, log_degree, 1, 3, 3, 1, 16);
        assert!(p.round_queries.len() >= 3 && p.ood_samples == 1, "{p:?}");
        (b, p)
    }

    fn lay_out(whir: &WhirProof<S, EF>, c: &mut Cursor<S>) {
        let k = EF::DIMENSION;
        for _ in &whir.fold0_pows {
            c.elem("WHIR round-0 commit witnesses");
        }
        for round in &whir.rounds {
            let start = c.at;
            c.cap("WHIR caps", &round.cap, true);
            c.exts("WHIR replies", round.ood_answers.len(), k);
            c.elem("WHIR commit witnesses");
            for _ in &round.sumcheck {
                c.exts("WHIR sumcheck values", 2, k);
                c.elem("WHIR sumcheck witnesses");
            }
            c.lay.rounds.push(start..c.at);
        }
        c.exts("WHIR final polynomial", whir.final_poly.len(), k);
        c.elem("WHIR query witness");
        for o in &whir.openings {
            c.opening("WHIR openings", o);
        }
    }
}

/// Cuts `proof` into its fields.
fn layout<S: AirSuite, EF: BExt<S::F>, I: Fuzzed<S, EF>>(
    prepared: &Prepared<S, EF, I>,
    proof: &[u8],
) -> Layout
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    let parts = prepared.parts(proof).expect("an honest proof decodes");
    let k = EF::DIMENSION;
    let mut c = Cursor::<S>::new();
    let has_aux = parts.caps.len() == 3;
    c.cap("round-1 cap", &parts.caps[0], false);
    c.elem("lookup pow");
    if has_aux {
        c.cap("LogUp cap", &parts.caps[1], false);
    }
    c.cap(
        "quotient cap",
        parts.caps.last().expect("a quotient cap"),
        false,
    );
    c.elem("ood pow");
    c.exts("values", parts.zeta_values.len(), k);
    c.elem("batch pow");
    I::lay_out(&parts.iopp, &mut c);
    if let Some(o) = &parts.prep {
        c.opening("preprocessed opening", o);
    }
    c.opening("round-1 opening", &parts.round1);
    if let Some(o) = &parts.aux {
        c.opening("LogUp opening", o);
    }
    c.opening("quotient opening", &parts.quotient);
    assert_eq!(c.at, proof.len(), "the layout covers the proof");
    c.lay
}

/// The fuzz totals of the candidate `I` on one suite: `(mutants,
/// accepted, panicked)`.
fn fuzz<S: AirSuite, EF: BExt<S::F>, I: Fuzzed<S, EF>>() -> (usize, usize, usize)
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    let mut rng = StdRng::seed_from_u64(0x00f0_220f);
    let mut totals = (0, 0, 0);
    let insts: Vec<Instance<S>> = statements::<S>().into_iter().take(3).collect();
    for inst in insts {
        let (b, p) = I::config(log_degree_of(&(inst.circuit)()));
        let prepared =
            Prepared::<S, EF, I>::new(inst.id, (inst.circuit)(), b, p).expect("configuration");
        let bytes = inst.byte_inputs();
        let proof = prepared
            .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(1))
            .expect("prove");
        let verify = |m: &[u8]| prepared.verify(&inst.publics, &bytes, m).is_ok();
        let lay = layout(&prepared, &proof);
        let what = format!("{} {} {}", I::NAME, S::NAME, inst.name);
        let sum = fuzz_proof::<S>(&what, &proof, &lay, I::TO_P, EFFORT, &mut rng, verify);
        totals = (totals.0 + sum.0, totals.1 + sum.1, totals.2 + sum.2);
    }
    println!(
        "{} {}: {} mutants, {} accepted, {} panics",
        I::NAME,
        S::NAME,
        totals.0,
        totals.1,
        totals.2
    );
    totals
}

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty) => {
        mod $module {
            use super::*;

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn every_mutant_rejected_without_panic() {
                let (_, accepted, panicked) = fuzz::<$s, $ef, Fri>();
                assert_eq!((accepted, panicked), (0, 0), "FRI {}", stringify!($s));
            }

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn stir_every_mutant_rejected_without_panic() {
                let (_, accepted, panicked) = fuzz::<$s, $ef, Stir>();
                assert_eq!((accepted, panicked), (0, 0), "STIR {}", stringify!($s));
            }

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn whir_every_mutant_rejected_without_panic() {
                let (_, accepted, panicked) = fuzz::<$s, $ef, Whir>();
                assert_eq!((accepted, panicked), (0, 0), "WHIR {}", stringify!($s));
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3);
suite!(gl_rpo, GlRpo, Gl3);
suite!(kb_p2, KbP2, Kb5);
suite!(kb_rpo, KbRpo, Kb5);
suite!(kb_rpo_kb6, KbRpo, Kb6);
