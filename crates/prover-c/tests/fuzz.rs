//! A fuzzer over prover C's proof bytes (spec §14.4), prover B's
//! (`crates/prover-b/tests/common/fuzz.rs`): every mutant of an honest proof
//! is rejected, and the verifier never panics.
//!
//! An honest proof, made without proof of work so that a mutant is not
//! refused there first, is cut into its fields in the order of the encoding
//! and verified after single-bit flips in every field and structural
//! mutations: truncation, appended bytes, a LEB128 length duplicated or
//! changed by one, openings, leaves or caps swapped, a stage's messages
//! dropped, elements set to `p` or to the largest integer of their width.
//!
//! - `mutants_rejected`: a small sample on the path circuit.
//! - `every_mutant_rejected_without_panic` (ignored): at least 200 000
//!   mutants a suite, on ZKTransfer, PoL and PoQ (one role: the roles are one
//!   circuit), in release builds:
//!   `cargo test --release -p pq-prover-c --test fuzz -- --ignored
//!   --nocapture`.

#[path = "common/circuits.rs"]
mod circuits;
mod common;
#[path = "../../prover-b/tests/common/fuzz.rs"]
mod fuzzer;

use circuits::{Instance, entropy, path, statements};
use common::rng;
use fuzzer::{Cursor, Effort, Layout, Totals, fuzz_proof};
use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover_b::BExt;
use pq_prover_b::field::{Gl3, Kb5};
use pq_prover_c::config::PowSites;
use pq_prover_c::stage::SumcheckMessages;
use pq_prover_c::{CConfig, CParams, CProof};

/// The field whose every coordinate is also set to `p`.
const TO_P: &[&str] = &["disclosure"];

/// Cuts `proof` into its fields.
fn layout<S, EF>(cfg: &CConfig<S, EF>, proof: &[u8]) -> Layout
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let parts = CProof::<S, EF>::from_bytes(cfg.dims(), proof).expect("an honest proof decodes");
    let k = EF::DIMENSION;
    let mut c = Cursor::<S>::new();
    c.cap("caps", &parts.cap, true);
    let r = &parts.reduction;
    c.exts("reduction mask sum", 1, k);
    c.elem("reduction witnesses");
    c.exts("reduction rounds", r.rounds.as_flattened().len(), k);
    c.exts("values", r.values.len(), k);
    c.elem("reduction witnesses");
    let sumcheck = |c: &mut Cursor<S>, m: &SumcheckMessages<S::F, EF>| {
        c.exts("stage mask sums", 1, k);
        for _ in &m.rounds {
            c.exts("round coefficients", 2, k);
            c.elem("fold witnesses");
        }
    };
    for (i, p) in parts.iopp.switches.iter().enumerate() {
        let start = c.at;
        sumcheck(&mut c, &p.sumcheck);
        c.cap("caps", &p.cap, true);
        c.elem("stage witnesses");
        c.exts("answers", 1, k);
        c.elem("stage witnesses");
        c.elem("stage witnesses");
        c.opening(&format!("opening {}", i + 1), &p.opening);
        c.lay.rounds.push(start..c.at);
    }
    sumcheck(&mut c, &parts.iopp.last.sumcheck);
    let base = &parts.iopp.last.base;
    c.exts("masked value", 1, k);
    c.elem("stage witnesses");
    c.exts("disclosure", cfg.dims().last().row.degree(), k);
    c.elem("stage witnesses");
    c.opening("last opening", &base.opening);
    assert_eq!(c.at, proof.len(), "the layout covers the proof");
    c.lay
}

/// The counts of the mutants of one proof of each of `instances`, none of
/// which is accepted and none of which makes the verifier panic.
fn fuzz<S, EF>(instances: &[Instance<S>], effort: Effort) -> usize
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let mut rng = rng(0xc);
    let mut mutants = 0;
    for inst in instances {
        let p = CParams {
            pow: PowSites::default(),
            ..inst.config::<EF>().params().clone()
        };
        let cfg = CConfig::<S, EF>::new(inst.id, &(inst.circuit)(), p).expect("legal");
        let bytes = inst.byte_inputs();
        let proof = cfg
            .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(1))
            .expect("proves")
            .bytes;
        let verify = |m: &[u8]| cfg.verify(&inst.publics, &bytes, m).is_ok();
        let what = format!("{} {}", S::NAME, inst.name);
        let lay = layout(&cfg, &proof);
        let (count, accepted, panicked): Totals =
            fuzz_proof::<S>(&what, &proof, &lay, TO_P, effort, &mut rng, verify);
        assert_eq!((accepted, panicked), (0, 0), "{what}");
        mutants += count;
    }
    println!("{}: {mutants} mutants rejected", S::NAME);
    mutants
}

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty) => {
        mod $module {
            use super::*;

            #[test]
            fn mutants_rejected() {
                let effort = Effort {
                    flips: 48,
                    truncations: 64,
                    opening_elems: 16,
                };
                fuzz::<$s, $ef>(&[path::<$s>(1)], effort);
            }

            #[test]
            #[ignore = "the proof fuzzer (an hour on 32 threads): release, run on demand"]
            fn every_mutant_rejected_without_panic() {
                let effort = Effort {
                    flips: 20_000,
                    truncations: 2_000,
                    opening_elems: 500,
                };
                let instances: Vec<_> = statements::<$s>().into_iter().take(3).collect();
                assert!(fuzz::<$s, $ef>(&instances, effort) >= 200_000);
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3);
suite!(gl_rpo, GlRpo, Gl3);
suite!(kb_p2, KbP2, Kb5);
suite!(kb_rpo, KbRpo, Kb5);
suite!(gl_rpo_p2, GlRpoP2, Gl3);
suite!(kb_rpo_p2, KbRpoP2, Kb5);
