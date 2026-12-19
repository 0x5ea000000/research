//! Prover B's STARK layer (spec §12.6) end to end, with the direct
//! low-degree test of `tests/common` standing in for the IOPP, on the four
//! suites (GL³ on the Goldilocks suites, KB⁵ on the KoalaBear ones and KB⁶
//! on kb-p2; GL⁵ and KB⁸ on the gate circuit).
//!
//! - `honest_proof_verifies`: the gate and hash smoke circuits, and in
//!   release builds ZKTransfer, PoL and PoQ (three roles), with both
//!   batchings; a changed public value or byte input is rejected.
//! - `unsatisfied_witness_refused_at_power_of_two_bound`: the same where
//!   the bound on the quotient's coefficients is a power of two (a
//!   multiplication chain of 512 rows), which a quotient domain of exactly
//!   that size left unchecked.
//! - `fresh_key_verifies`: a verifier that rebuilds everything from the
//!   circuit and the parameters accepts.
//! - `same_entropy_same_bytes`, `bytes_identical_across_thread_counts`:
//!   proofs are a function of the inputs and the entropy alone.
//! - `prover_and_verifier_logs_equal`: the prover's and the
//!   verifier's transcript operations are equal, every statement, both
//!   batchings.
//! - `proof_bytes_pinned`: FNV-1a-64 of a fixed-entropy
//!   proof of the gate circuit per suite (the direct low-degree test, the
//!   default bulk generator): a change of the proof bytes, for instance by a
//!   performance change, fails here.
//! - `malformed_proofs_rejected`: truncation, trailing bytes, a flipped
//!   byte anywhere: `Err`, never a panic.
//! - `pow_cap_enforced`: 24 bits on KoalaBear, 57 on
//!   Goldilocks, at every site.
//! - `log_blowup_zero_refused`: `|K| = T` is refused at configuration time.
//! - `prove_counted_counts_attempts`: `Prepared::prove_counted` returns
//!   the restart loop's attempts (with OS entropy, and through its
//!   test twin with fixed entropy): three forced restarts (`ζ` forced into
//!   `H′` or the LDE coset) give 4, none gives 1; the proof and the count
//!   are those of `prove_with_hooks`, and the proof verifies.
//! - `prove_trace_mutated_rejected`: proving a given
//!   trace (the A/B cross-check's entry point) without the prover's own
//!   check: the honest trace's proof verifies, and for traces with one cell
//!   changed the verifier rejects exactly when `Circuit::check` does.

mod common;

use common::{Direct, GATE, Instance, entropy, fnv1a64, gate, hash, instances, params, statements};
use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::{Circuit, CircuitBuilder};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::stark::{Hooks, Prepared, ProveError, VerifyError};
use pq_prover_b::{Batching, ConfigError};

const BATCHINGS: [Batching; 2] = [Batching::Powers, Batching::Independent];

fn prepare<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    batching: Batching,
) -> Prepared<S, EF, Direct>
where
    S::F: TwoAdicField + Ord,
{
    Prepared::new(inst.id, (inst.circuit)(), params::<S>(batching, 16), ()).expect("configuration")
}

fn honest<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        for batching in BATCHINGS {
            let prepared = prepare::<S, EF>(&inst, batching);
            let bytes = inst.byte_inputs();
            let proof = prepared
                .prove(&inst.publics, &inst.witness, &bytes)
                .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name));
            prepared
                .verify(&inst.publics, &bytes, &proof)
                .unwrap_or_else(|e| panic!("{} {} {batching:?}: {e}", S::NAME, inst.name));
            println!(
                "{} {} {batching:?}: {} bytes",
                S::NAME,
                inst.name,
                proof.len()
            );
            // A changed public value is rejected.
            let mut publics = inst.publics.clone();
            publics[0] += S::F::from_u64(1);
            assert!(prepared.verify(&publics, &bytes, &proof).is_err());
            // A changed byte input is rejected; one of another length too.
            if let Some(first) = inst.bytes.first() {
                let mut changed = inst.bytes.clone();
                changed[0][0] ^= 1;
                let changed: Vec<&[u8]> = changed.iter().map(Vec::as_slice).collect();
                assert!(prepared.verify(&inst.publics, &changed, &proof).is_err());
                let mut longer = inst.bytes.clone();
                longer[0] = [first.as_slice(), &[0]].concat();
                let longer: Vec<&[u8]> = longer.iter().map(Vec::as_slice).collect();
                assert!(matches!(
                    prepared.verify(&inst.publics, &longer, &proof),
                    Err(VerifyError::ByteInputs(_))
                ));
            }
        }
    }
}

/// Another extension of the field, on the gate circuit.
fn honest_gate<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    for batching in BATCHINGS {
        let prepared = prepare::<S, EF>(&inst, batching);
        let proof = prepared
            .prove(&inst.publics, &inst.witness, &[])
            .expect("prove");
        prepared.verify(&inst.publics, &[], &proof).expect("verify");
    }
}

/// An unsatisfied witness is refused by the prover, never proven.
fn unsatisfied<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let prepared = prepare::<S, EF>(&inst, Batching::Powers);
    let mut publics = inst.publics.clone();
    publics[1] += S::F::from_u64(1);
    assert!(matches!(
        prepared.prove(&publics, &inst.witness, &[]),
        Err(ProveError::Unsatisfied)
    ));
}

/// A chain of `GATES` multiplications by the public `b`, `a·b^GATES` the
/// other public: a trace of 512 rows (more gate rows than the minimum
/// height of 256), degree 3.
const GATES: usize = 300;

fn chain_circuit<S: AirSuite>() -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let mut y = b.witness();
    for _ in 0..GATES {
        y = b.mul(y, publics[0]);
    }
    b.assert_eq(y, publics[1]);
    b.build()
}

/// The former blind spot of the prover's satisfiability check: with the
/// quotient domain the smallest power of two `≥ K_q`, a configuration
/// whose bound `K_q` is itself a power of two left no coefficient to
/// check, and an unsatisfied witness was proven instead of refused. With
/// the domain `≥ K_q + |H|` the check is complete there too.
fn unsatisfied_at_power_of_two_bound<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let base = Prepared::<S, EF, Direct>::new(
        GATE,
        chain_circuit::<S>(),
        params::<S>(Batching::Powers, 16),
        (),
    )
    .expect("configuration");
    let (n, degree, k) = (base.dims().n(), base.dims().degree, EF::DIMENSION);
    // K_q = D·(|H| + h_w − 1) − |H| + 1 with h_w = 2·(k + queries).
    let bound = |q: usize| degree * (n + 2 * (k + q) - 1) - n + 1;
    let queries = (1..n / 2)
        .find(|&q| bound(q).is_power_of_two() && bound(q) >= 2 * n && 2 * (k + q) <= n)
        .unwrap_or_else(|| panic!("{}: no query count gives a power-of-two bound", S::NAME));
    let prepared = Prepared::<S, EF, Direct>::new(
        GATE,
        chain_circuit::<S>(),
        params::<S>(Batching::Powers, queries),
        (),
    )
    .expect("configuration");
    let d = prepared.dims();
    assert!(d.quotient_coeffs.is_power_of_two() && d.quotient_coeffs >= d.t());
    assert!(
        1usize << d.log_q >= d.quotient_coeffs + d.n(),
        "{}: quotient domain 2^{} below K_q + |H| = {}",
        S::NAME,
        d.log_q,
        d.quotient_coeffs + d.n()
    );
    let a = S::F::from_u64(3);
    let b = S::F::from_u64(7);
    let honest = vec![b, a * b.exp_u64(GATES as u64)];
    let proof = prepared.prove(&honest, &[a], &[]).expect("prove");
    prepared.verify(&honest, &[], &proof).expect("verify");
    let mut publics = honest;
    publics[1] += S::F::ONE;
    assert!(
        matches!(
            prepared.prove(&publics, &[a], &[]),
            Err(ProveError::Unsatisfied)
        ),
        "{}: an unsatisfied witness proven at K_q = {}",
        S::NAME,
        d.quotient_coeffs
    );
}

fn fresh_key<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let proof = prepare::<S, EF>(&inst, Batching::Powers)
        .prove(&inst.publics, &inst.witness, &[])
        .expect("prove");
    let fresh = prepare::<S, EF>(&hash::<S>(), Batching::Powers);
    fresh.verify(&inst.publics, &[], &proof).expect("verify");
    // Under the other batching (another binding) the proof is rejected.
    let other = prepare::<S, EF>(&hash::<S>(), Batching::Independent);
    assert!(other.verify(&inst.publics, &[], &proof).is_err());
}

fn same_entropy<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = prepare::<S, EF>(&inst, Batching::Powers);
    let prove = |i| {
        prepared
            .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(i))
            .expect("prove")
    };
    let (a, b, c) = (prove(1), prove(1), prove(2));
    assert_eq!(a, b);
    assert_ne!(a, c);
    prepared.verify(&inst.publics, &[], &a).expect("verify");
}

fn thread_counts<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let insts = if cfg!(debug_assertions) {
        vec![hash::<S>()]
    } else {
        let mut v = statements::<S>();
        v.truncate(2);
        v
    };
    for inst in insts {
        let prepared = prepare::<S, EF>(&inst, Batching::Independent);
        let bytes = inst.byte_inputs();
        let run = |threads| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .expect("pool")
                .install(|| {
                    prepared
                        .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(7))
                        .expect("prove")
                })
        };
        assert_eq!(run(1), run(16), "{} {}", S::NAME, inst.name);
    }
}

fn logs_equal<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        for batching in BATCHINGS {
            let prepared = prepare::<S, EF>(&inst, batching);
            let bytes = inst.byte_inputs();
            let (proof, record) = prepared
                .prove_with_hooks(
                    &inst.publics,
                    &inst.witness,
                    &bytes,
                    entropy(3),
                    &Default::default(),
                )
                .expect("prove");
            let (result, log) = prepared.verify_logged(&inst.publics, &bytes, &proof);
            result.expect("verify");
            assert!(!log.is_empty());
            assert_eq!(
                record.log,
                log,
                "{} {} {batching:?}: prover and verifier transcripts differ",
                S::NAME,
                inst.name
            );
        }
    }
}

fn pinned<S: AirSuite, EF: BExt<S::F>>(expected: u64)
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let proof = prepare::<S, EF>(&inst, Batching::Powers)
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(42))
        .expect("prove");
    let got = fnv1a64(&proof);
    assert_eq!(
        got,
        expected,
        "{}: proof bytes changed: {got:#018x} ({} bytes)",
        S::NAME,
        proof.len()
    );
}

fn malformed<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let prepared = prepare::<S, EF>(&inst, Batching::Powers);
    let proof = prepared
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(5))
        .expect("prove");
    let verify = |p: &[u8]| prepared.verify(&inst.publics, &[], p);
    verify(&proof).expect("honest");
    assert!(matches!(verify(&[]), Err(VerifyError::Decode(_))));
    assert!(matches!(
        verify(&proof[..proof.len() - 1]),
        Err(VerifyError::Decode(_))
    ));
    let mut longer = proof.clone();
    longer.push(0);
    assert!(matches!(verify(&longer), Err(VerifyError::Decode(_))));
    // A flipped bit at positions spread over the whole proof.
    let step = (proof.len() / 97).max(1);
    for i in (0..proof.len()).step_by(step) {
        let mut p = proof.clone();
        p[i] ^= 0x10;
        assert!(verify(&p).is_err(), "{}: flip at {i} accepted", S::NAME);
    }
}

fn pow_cap<S: AirSuite, EF: BExt<S::F>>(cap: usize)
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let base = params::<S>(Batching::Powers, 16);
    for site in 0..5 {
        for (bits, ok) in [(cap, true), (cap + 1, false)] {
            let mut p = base.clone();
            let slot = match site {
                0 => &mut p.pow.lookup,
                1 => &mut p.pow.ood,
                2 => &mut p.pow.batch,
                3 => &mut p.pow.commit,
                _ => &mut p.pow.query,
            };
            *slot = bits;
            let r = Prepared::<S, EF, Direct>::new(inst.id, (inst.circuit)(), p, ());
            if ok {
                assert!(r.is_ok(), "{} site {site} {bits}", S::NAME);
            } else {
                assert!(
                    matches!(r, Err(ConfigError::PowCap { max, .. }) if max == cap),
                    "{} site {site} {bits}",
                    S::NAME
                );
            }
        }
    }
}

/// No blowup (`|K| = T`) is refused at configuration time: §12.6 relies on
/// `|K| > T`.
fn no_blowup<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let mut p = params::<S>(Batching::Powers, 16);
    p.log_blowup = 0;
    assert!(matches!(
        Prepared::<S, EF, Direct>::new(inst.id, (inst.circuit)(), p, ()),
        Err(ConfigError::Parameter { what: "log_blowup" })
    ));
}

fn prove_trace<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = prepare::<S, EF>(&inst, Batching::Powers);
    let honest = (inst.circuit)()
        .trace(&inst.publics, &inst.witness)
        .expect("trace");
    let proof = prepared
        .prove_trace(&inst.publics, &honest, &[], entropy(11))
        .expect("prove");
    prepared
        .verify(&inst.publics, &[], &proof)
        .expect("the honest trace verifies");
    // One cell changed, over a spread of cells: B rejects exactly when the
    // circuit's own check does (a free cell may be changed honestly).
    let circuit = (inst.circuit)();
    let (h, w) = (
        honest.main.values.len() / honest.main.width,
        honest.main.width,
    );
    let mut rejected = 0;
    for i in 0..24 {
        let (row, col) = ((i * 37) % h, (i * 5) % w);
        let mut mutated = honest.clone();
        let v = mutated.get(row, col);
        mutated.set(row, col, v + S::F::from_u64(1));
        let proof = prepared
            .prove_trace(&inst.publics, &mutated, &[], entropy(12))
            .expect("a proof is emitted");
        let b = prepared.verify(&inst.publics, &[], &proof).is_ok();
        let a = circuit.check(&mutated, &inst.publics).is_ok();
        assert_eq!(b, a, "{}: cell ({row}, {col}): B {b}, circuit {a}", S::NAME);
        rejected += usize::from(!b);
    }
    assert!(rejected > 0, "{}: no mutation rejected", S::NAME);
}

fn prove_counted<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let prepared = prepare::<S, EF>(&inst, Batching::Powers);
    let (proof, attempts) = prepared
        .prove_counted(&inst.publics, &inst.witness, &[])
        .expect("prove");
    assert!((1..=8).contains(&attempts));
    prepared.verify(&inst.publics, &[], &proof).expect("verify");
    for restarts in [0, 3] {
        let hooks = Hooks {
            bad_zeta: restarts,
            ..Hooks::default()
        };
        let (proof, attempts) = prepared
            .prove_counted_with_hooks(&inst.publics, &inst.witness, &[], entropy(9), &hooks)
            .expect("prove");
        assert_eq!(attempts, restarts + 1, "{}", S::NAME);
        let (same, record) = prepared
            .prove_with_hooks(&inst.publics, &inst.witness, &[], entropy(9), &hooks)
            .expect("prove");
        assert_eq!((proof.clone(), attempts), (same, record.attempts));
        prepared.verify(&inst.publics, &[], &proof).expect("verify");
    }
}

macro_rules! suite {
    ($m:ident, $s:ty, $ef:ty, $ef2:ty, $pin:expr, $cap:expr) => {
        mod $m {
            use super::*;

            #[test]
            fn honest_proof_verifies() {
                honest::<$s, $ef>();
                honest_gate::<$s, $ef2>();
            }

            #[test]
            fn unsatisfied_witness_refused() {
                unsatisfied::<$s, $ef>();
            }

            #[test]
            fn unsatisfied_witness_refused_at_power_of_two_bound() {
                unsatisfied_at_power_of_two_bound::<$s, $ef>();
            }

            #[test]
            fn fresh_key_verifies() {
                fresh_key::<$s, $ef>();
            }

            #[test]
            fn same_entropy_same_bytes() {
                same_entropy::<$s, $ef>();
            }

            #[test]
            fn bytes_identical_across_thread_counts() {
                thread_counts::<$s, $ef>();
            }

            #[test]
            fn prover_and_verifier_logs_equal() {
                logs_equal::<$s, $ef>();
            }

            #[test]
            fn proof_bytes_pinned() {
                pinned::<$s, $ef>($pin);
            }

            #[test]
            fn malformed_proofs_rejected() {
                malformed::<$s, $ef>();
            }

            #[test]
            fn pow_cap_enforced() {
                pow_cap::<$s, $ef>($cap);
            }

            #[test]
            fn log_blowup_zero_refused() {
                no_blowup::<$s, $ef>();
            }

            #[test]
            fn prove_counted_counts_attempts() {
                prove_counted::<$s, $ef>();
            }

            #[test]
            fn prove_trace_mutated_rejected() {
                prove_trace::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, Gl5, 0x6d79_0642_e32f_73c3, 57);
suite!(gl_rpo, GlRpo, Gl3, Gl5, 0x45e5_cc3b_6d37_9d21, 57);
suite!(kb_p2, KbP2, Kb5, Kb8, 0x3205_f4b9_bd9d_9393, 24);
suite!(kb_p2_kb6, KbP2, Kb6, Kb8, 0x2d0e_0c21_9cc7_2c5e, 24);
suite!(kb_rpo, KbRpo, Kb5, Kb8, 0xf578_f7c0_e0b1_d51e, 24);
