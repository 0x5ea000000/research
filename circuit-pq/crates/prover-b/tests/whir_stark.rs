//! The WHIR candidate of prover B (spec §12.9) through the STARK layer
//! (spec §12.6); WHIR alone is in `tests/whir.rs`.
//!
//! - `whir_proves_every_statement`: ZKTransfer, PoL and PoQ in its three
//!   roles, the six suites, the main shape's folds (first fold 2, later
//!   folds 16, final length 64), every extension of each field (in
//!   debug builds PoL, on the six suites' first extension and on kb-p2
//!   KB⁶), each proof of the size model's length (`common::size`);
//! - `whir_rejects_a_wrong_public_input`: a changed message, output or key
//!   part is rejected;
//! - `whir_proof_decodes_only_under_its_configuration`: the proof under
//!   another WHIR configuration of the same round count, or under STIR or
//!   FRI with the same shared parameters, is rejected;
//! - `whir_first_fold_shapes_prove`: first folds of 2, 4 and 8 on PoL, its
//!   input leaves holding `2^{k_0}` rows and `n_D = t_0·2^{k_0}`;
//! - `whir_same_entropy_same_bytes`, `whir_bytes_identical_across_thread_counts`;
//! - `whir_prover_and_verifier_logs_equal`: equal transcript operations,
//!   both batchings;
//! - `whir_proof_bytes_pinned`: FNV-1a-64 of a fixed-entropy proof of the
//!   hash smoke circuit per suite: a change of WHIR's proof bytes fails
//!   here;
//! - `whir_malformed_proofs_rejected`: truncation, a trailing byte, a
//!   flipped bit anywhere: `Err`, never a panic;
//! - `whir_proves_with_more_constraints_than_coefficients`: PoL on gl-rpo
//!   GL³, kb-rpo KB⁵ and kb-rpo KB⁶ at the configuration the calculator
//!   tunes for the benchmark's proven-UDR row at blowup 2 (main shape),
//!   taken from `pq_security`'s tuner, whose round 2 carries `t_1 + s`
//!   constraints (274 on gl-rpo and 272 on kb-rpo at the time of writing)
//!   on `2^{m_2} = 128` coefficients, `t_1` drawn from 256 leaves: it proves and verifies, and a changed
//!   public value is rejected (the grinding lowered in debug builds).

mod common;

use common::size::assert_size_is_the_models;
use common::{
    Instance, entropy, fnv1a64, hash, instances, log_degree_of, params, stir_fit_first, whir_fit,
};
use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_circuit::statements::encoding::{
    pol_public_values, poq_public_values, transfer_public_values,
};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::iopp::whir::{Whir, WhirParams};
use pq_prover_b::merkle::MultiOpening;
use pq_prover_b::stark::{BParams, Prepared, VerifyError};
use pq_prover_b::statements::{BPol, BPoq, BTransfer};
use pq_prover_b::{Batching, Fri, ProofShape, Stir};

const BATCHINGS: [Batching; 2] = [Batching::Powers, Batching::Independent];

/// WHIR's parameters for the tested degree `2^log_degree`: blowup 2,
/// `batching`, a first fold of `2^first`, later folds of `2^log_folding`
/// to `2^log_final_len` coefficients, `s` out-of-domain samples, `t`
/// queries per round (`whir_fit`).
fn whir_config<S: AirSuite>(
    log_degree: usize,
    batching: Batching,
    first: usize,
    log_folding: usize,
    log_final_len: usize,
    t: usize,
) -> (BParams, WhirParams)
where
    S::F: TwoAdicField,
{
    let mut b = params::<S>(batching, t);
    b.pow.commit = 1;
    let p = whir_fit(&mut b, log_degree, first, log_folding, log_final_len, 1, t);
    (b, p)
}

fn prepare<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    b: BParams,
    p: WhirParams,
) -> Prepared<S, EF, Whir>
where
    S::F: TwoAdicField + Ord,
{
    Prepared::new(inst.id, (inst.circuit)(), b, p)
        .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name))
}

/// The smoke configuration: a first fold of 2, later folds of 4 to 8
/// coefficients, one out-of-domain sample, 8 queries per round.
fn smoke<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    batching: Batching,
) -> Prepared<S, EF, Whir>
where
    S::F: TwoAdicField + Ord,
{
    let log_degree = log_degree_of(&(inst.circuit)());
    let (b, p) = whir_config::<S>(log_degree, batching, 1, 2, 3, 8);
    prepare::<S, EF>(inst, b, p)
}

/// The statements' configuration: the main shape's folds (first fold 2,
/// later folds 16, final length 64), 16 queries per round.
fn statement_config<S: AirSuite>(circuit: &pq_circuit::Circuit<S>) -> (BParams, WhirParams)
where
    S::F: TwoAdicField,
{
    whir_config::<S>(log_degree_of(circuit), Batching::Independent, 1, 4, 6, 16)
}

fn prove_all<S: AirSuite, EF: BExt<S::F>>(all: bool)
where
    S::F: TwoAdicField + Ord,
{
    use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
    if all {
        let (b, p) = statement_config(&transfer_circuit::<S>());
        let t = BTransfer::<S, EF, Whir>::new(b, p).expect("ZKTransfer configuration");
        let (public, witness) = mutations::transfer::instance::<S>(1, 2, 3);
        let (proof, outputs) = t.prove(&public, &witness).expect("ZKTransfer proof");
        t.verify(&public, &outputs, &proof)
            .expect("ZKTransfer verifies");
        assert_size_is_the_models(
            &format!("{} k={} transfer", S::NAME, EF::DIMENSION),
            t.prepared(),
            &transfer_public_values::<S>(&public, &outputs).expect("encodable"),
            &[&public.msg],
            &proof,
        );
        println!(
            "{} k={} whir transfer: {} bytes",
            S::NAME,
            EF::DIMENSION,
            proof.len()
        );
        let mut changed = public.clone();
        changed.msg[0] ^= 1;
        assert!(t.verify(&changed, &outputs, &proof).is_err());
        let mut wrong = outputs.clone();
        wrong.excess_value += 1;
        assert!(t.verify(&public, &wrong, &proof).is_err());
    }

    let (b, p) = statement_config(&pol_circuit::<S>());
    let pol = BPol::<S, EF, Whir>::new(b, p).expect("PoL configuration");
    let (_, public, witness) = mutations::pol::instance::<S>(1);
    let (proof, outputs) = pol.prove(&public, &witness).expect("PoL proof");
    pol.verify(&public, &outputs, &proof).expect("PoL verifies");
    assert_size_is_the_models(
        &format!("{} k={} pol", S::NAME, EF::DIMENSION),
        pol.prepared(),
        &pol_public_values::<S>(&public, &outputs).expect("encodable"),
        &[&public.msg],
        &proof,
    );
    println!(
        "{} k={} whir pol: {} bytes",
        S::NAME,
        EF::DIMENSION,
        proof.len()
    );
    let mut changed = public.clone();
    changed.msg[31] ^= 1;
    assert!(pol.verify(&changed, &outputs, &proof).is_err());

    if all {
        let (b, p) = statement_config(&poq_circuit::<S>());
        let poq = BPoq::<S, EF, Whir>::new(b, p).expect("PoQ configuration");
        for (name, role) in ["core", "leader", "pow"]
            .into_iter()
            .zip(mutations::poq::ROLES)
        {
            let (public, witness) = mutations::poq::instance::<S>(1, role);
            let (proof, nullifier) = poq.prove(&public, &witness).expect("PoQ proof");
            poq.verify(&public, &nullifier, &proof)
                .expect("PoQ verifies");
            assert_size_is_the_models(
                &format!("{} k={} poq-{name}", S::NAME, EF::DIMENSION),
                poq.prepared(),
                &poq_public_values::<S>(&public, &nullifier).expect("encodable"),
                &[&public.k_part_one, &public.k_part_two],
                &proof,
            );
            println!(
                "{} k={} whir poq-{name}: {} bytes",
                S::NAME,
                EF::DIMENSION,
                proof.len()
            );
            let mut changed = public.clone();
            changed.k_part_two[0] ^= 1;
            assert!(poq.verify(&changed, &nullifier, &proof).is_err());
        }
    }
}

/// A wrong public value of the gate circuit and the hash smoke circuit,
/// and (release) of PoL, is rejected.
fn wrong_public_input<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        let prepared = smoke::<S, EF>(&inst, Batching::Independent);
        let bytes = inst.byte_inputs();
        let proof = prepared
            .prove(&inst.publics, &inst.witness, &bytes)
            .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name));
        prepared
            .verify(&inst.publics, &bytes, &proof)
            .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name));
        for k in 0..inst.publics.len() {
            let mut changed = inst.publics.clone();
            changed[k] += S::F::from_u64(1);
            assert!(
                prepared.verify(&changed, &bytes, &proof).is_err(),
                "{} {}: public value {k} changed",
                S::NAME,
                inst.name
            );
        }
    }
}

/// The proof decodes and verifies under its own configuration only: under
/// another WHIR configuration (each parameter changed, the round count
/// kept), under STIR or under FRI, it is rejected.
fn decodes_only_under_its_configuration<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = smoke::<S, EF>(&inst, Batching::Powers);
    let (b, p) = (prepared.params().clone(), prepared.iopp_params().clone());
    let proof = prepared
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(11))
        .expect("prove");
    prepared.verify(&inst.publics, &[], &proof).expect("verify");
    let mut others: Vec<WhirParams> = Vec::new();
    let mut q = p.clone();
    q.ood_samples += 1;
    others.push(q);
    for i in 1..p.round_queries.len() {
        let mut q = p.clone();
        q.round_queries[i] -= 1;
        others.push(q);
    }
    let mut q = p.clone();
    q.log_first_folding += 1;
    q.log_final_len -= 1;
    others.push(q);
    for q in others {
        let other = prepare::<S, EF>(&inst, b.clone(), q.clone());
        assert!(
            other.verify(&inst.publics, &[], &proof).is_err(),
            "{}: accepted under {q:?}",
            S::NAME
        );
    }
    // STIR with WHIR's folds, samples and shared parameters.
    let mut stir_b = b.clone();
    let log_degree = log_degree_of(&(inst.circuit)());
    let stir_p = stir_fit_first(&mut stir_b, log_degree, 1, 2, 3, 1, 8);
    assert_eq!(stir_b, b);
    let stir = Prepared::<S, EF, Stir>::new(inst.id, (inst.circuit)(), stir_b, stir_p)
        .expect("STIR configuration");
    assert!(stir.verify(&inst.publics, &[], &proof).is_err(), "STIR");
    let fri = Prepared::<S, EF, Fri>::new(inst.id, (inst.circuit)(), b, common::fri(2, 3, true))
        .expect("FRI configuration");
    assert!(fri.verify(&inst.publics, &[], &proof).is_err(), "FRI");
}

/// PoL with first folds of 2, 4 and 8: it proves and verifies, `a =
/// 2^{k_0}`, `n_D = 2^{k_0}·t_0`, and every input tree's opened leaf holds
/// `2^{k_0}` rows of the tree's width.
fn first_fold_shapes<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = if cfg!(debug_assertions) {
        hash::<S>()
    } else {
        common::statements::<S>().into_iter().nth(1).expect("PoL")
    };
    let log_degree = log_degree_of(&(inst.circuit)());
    let bytes = inst.byte_inputs();
    for first in [1, 2, 3] {
        let (b, p) = whir_config::<S>(log_degree, Batching::Independent, first, 4, 3, 8);
        let prepared = prepare::<S, EF>(&inst, b.clone(), p.clone());
        let shape = ProofShape::of(&prepared);
        let a = 1usize << first;
        assert_eq!(shape.input_leaf_arity, a, "a = 2^k_0");
        assert_eq!(shape.revealed_functionals, a * b.num_queries, "t_0·2^k_0");
        let proof = prepared
            .prove(&inst.publics, &inst.witness, &bytes)
            .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
        prepared
            .verify(&inst.publics, &bytes, &proof)
            .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
        let parts = prepared.parts(&proof).expect("parts");
        let k = EF::DIMENSION;
        let trees: [(Option<&MultiOpening<S>>, usize); 4] = [
            (parts.prep.as_ref(), shape.prep_width),
            (Some(&parts.round1), shape.widths[0]),
            (parts.aux.as_ref(), shape.aux_ext_cols * k),
            (
                Some(&parts.quotient),
                *shape.widths.last().expect("quotient"),
            ),
        ];
        for (o, width) in trees.into_iter().filter_map(|(o, w)| o.map(|o| (o, w))) {
            assert!(!o.rows.is_empty());
            assert!(
                o.rows.iter().all(|r| r.len() == a * width),
                "{} {p:?}: an input leaf of another height than {a}",
                S::NAME
            );
        }
        println!("{} {} k_0 {a}: {} bytes", S::NAME, inst.name, proof.len());
    }
}

fn same_entropy<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = smoke::<S, EF>(&inst, Batching::Powers);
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
        let mut v = common::statements::<S>();
        v.truncate(2);
        v
    };
    for inst in insts {
        let log_degree = log_degree_of(&(inst.circuit)());
        let (b, p) = whir_config::<S>(log_degree, Batching::Independent, 2, 3, 2, 8);
        let prepared = prepare::<S, EF>(&inst, b, p);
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
        let one = run(1);
        assert_eq!(one, run(8), "{} {}", S::NAME, inst.name);
        assert_eq!(one, run(16), "{} {}", S::NAME, inst.name);
    }
}

fn logs_equal<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        for batching in BATCHINGS {
            let log_degree = log_degree_of(&(inst.circuit)());
            let (mut b, p) = whir_config::<S>(log_degree, batching, 1, 2, 1, 6);
            b.pow.commit = 2;
            let prepared = prepare::<S, EF>(&inst, b, p.clone());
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
            result.unwrap_or_else(|e| panic!("{} {} {p:?}: {e}", S::NAME, inst.name));
            assert!(!log.is_empty());
            assert_eq!(
                record.log,
                log,
                "{} {} {batching:?} {p:?}: prover and verifier transcripts differ",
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
    let inst = hash::<S>();
    let prepared = smoke::<S, EF>(&inst, Batching::Powers);
    let proof = prepared
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(42))
        .expect("prove");
    prepared.verify(&inst.publics, &[], &proof).expect("verify");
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
    let inst = hash::<S>();
    let prepared = smoke::<S, EF>(&inst, Batching::Powers);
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
    let step = (proof.len() / 211).max(1);
    for i in (0..proof.len()).step_by(step) {
        let mut p = proof.clone();
        p[i] ^= 0x04;
        assert!(verify(&p).is_err(), "{}: flip at {i} accepted", S::NAME);
    }
}

/// The configuration the calculator tunes for PoL's proven-UDR row at
/// blowup 2 on the main shape (first fold 2, later folds 16, final length
/// 64, one out-of-domain sample, the root as the cap, independent batching,
/// 16 bits of commit and query grinding), as the benchmark's main matrix:
/// `pq_security::prover_b_whir::tune_whir`, so the configuration proven
/// below is the benchmark's, whatever the tuner finds.
fn tuned_pol_udr_blowup_2<S: AirSuite, EF: BExt<S::F>>(inst: &Instance<S>) -> (BParams, WhirParams)
where
    S::F: TwoAdicField + Ord,
{
    use p3_field::{BasedVectorSpace, PrimeField64};
    use pq_security::prover_b::ZkShape;
    use pq_security::prover_b_whir::{BTunedWhir, BWhirTuneTarget, tune_whir};
    use pq_security::{Extension, HashConfig, Regime, TuneTarget};

    let log_degree = log_degree_of(&(inst.circuit)());
    let (b, p) = whir_config::<S>(log_degree, Batching::Independent, 1, 2, 3, 8);
    let shape = ProofShape::of(&prepare::<S, EF>(inst, b, p));
    let calc = pq_security::prover_b::Instance::from_shape(&shape);
    let ext = Extension::of(
        <S::F as PrimeField64>::ORDER_U64,
        <EF as BasedVectorSpace<S::F>>::DIMENSION,
    )
    .expect("a known extension");
    let target = BWhirTuneTarget {
        log_first_folding: 1,
        base: TuneTarget {
            regime: Regime::ProvenUdr,
            log_blowup: 1,
            log_folding_factor: 4,
            log_final_poly_len: 6,
            cap_height: 0,
            query_pow: 16,
            max_grinding: 16,
        },
        batching: Batching::Independent,
    };
    let zk = ZkShape {
        salt_elems: pq_prover_b::zk::salt_elems::<S::F>(),
    };
    match tune_whir(&calc, &target, ext, &HashConfig::of_suite::<S>(), &zk).expect("tune") {
        BTunedWhir::Feasible { params, whir, .. } => (params, whir),
        BTunedWhir::Infeasible { reason } => panic!("{}: {reason}", S::NAME),
    }
}

/// PoL at the calculator's proven-UDR configuration at blowup 2
/// ([`tuned_pol_udr_blowup_2`]), its commit and query grinding lowered to 2
/// bits in debug builds: with `log2 T = 12`, round 2 has `m_2 = 7`, and
/// `t_1 + s > 2^7`; `t_1` also exceeds the 256 leaves of `f_1`'s tree its
/// shift indices are drawn from (with replacement, spec §12.9).
fn more_constraints_than_coefficients<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = common::statements::<S>().into_iter().nth(1).expect("PoL");
    let log_degree = log_degree_of(&(inst.circuit)());
    assert_eq!(log_degree, 12, "{}: PoL's tested degree", S::NAME);
    let (mut b, p) = tuned_pol_udr_blowup_2::<S, EF>(&inst);
    assert_eq!(
        (b.pow.commit, b.pow.query, b.log_blowup),
        (16, 16, 1),
        "{}",
        S::NAME
    );
    if cfg!(debug_assertions) {
        b.pow.commit = 2;
        b.pow.query = 2;
    }
    let rounds = pq_prover_b::iopp::whir::rounds(log_degree + 1, log_degree, &p);
    assert_eq!(rounds.len(), 3);
    assert_eq!(rounds[2].log_degree, 7);
    assert_eq!(rounds[1].log_leaves(), 8);
    let t_1 = p.round_queries[1];
    assert!(t_1 + p.ood_samples > 1 << rounds[2].log_degree, "{p:?}");
    assert!(t_1 > 1 << rounds[1].log_leaves(), "{p:?}");
    let prepared = prepare::<S, EF>(&inst, b, p.clone());
    let bytes = inst.byte_inputs();
    let proof = prepared
        .prove(&inst.publics, &inst.witness, &bytes)
        .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
    prepared
        .verify(&inst.publics, &bytes, &proof)
        .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
    let mut changed = inst.publics.clone();
    changed[0] += S::F::ONE;
    assert!(
        prepared.verify(&changed, &bytes, &proof).is_err(),
        "{}: a changed public value",
        S::NAME
    );
    println!("{} {p:?}: {} bytes", S::NAME, proof.len());
}

#[test]
fn whir_proves_with_more_constraints_than_coefficients() {
    more_constraints_than_coefficients::<GlRpo, Gl3>();
    more_constraints_than_coefficients::<KbRpo, Kb5>();
    more_constraints_than_coefficients::<KbRpo, Kb6>();
}

/// The tests of a suite on an extension `$ef`. Every statement is proven on
/// `$ef` and on each `$ef2` (release); PoL on `$ef` (debug).
macro_rules! suite {
    ($m:ident, $s:ty, $ef:ty, [$($ef2:ty),*], $pin:expr) => {
        mod $m {
            use super::*;

            #[test]
            fn whir_proves_every_statement() {
                let release = !cfg!(debug_assertions);
                prove_all::<$s, $ef>(release);
                if release {
                    $(prove_all::<$s, $ef2>(true);)*
                }
            }

            #[test]
            fn whir_rejects_a_wrong_public_input() {
                wrong_public_input::<$s, $ef>();
            }

            #[test]
            fn whir_proof_decodes_only_under_its_configuration() {
                decodes_only_under_its_configuration::<$s, $ef>();
            }

            #[test]
            fn whir_first_fold_shapes_prove() {
                first_fold_shapes::<$s, $ef>();
            }

            #[test]
            fn whir_same_entropy_same_bytes() {
                same_entropy::<$s, $ef>();
            }

            #[test]
            fn whir_bytes_identical_across_thread_counts() {
                thread_counts::<$s, $ef>();
            }

            #[test]
            fn whir_prover_and_verifier_logs_equal() {
                logs_equal::<$s, $ef>();
            }

            #[test]
            fn whir_proof_bytes_pinned() {
                pinned::<$s, $ef>($pin);
            }

            #[test]
            fn whir_malformed_proofs_rejected() {
                malformed::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, [Gl5], 0xe863_d497_e30e_1b3b);
suite!(gl_rpo, GlRpo, Gl3, [Gl5], 0x5df7_a02b_31cb_a4d7);
suite!(kb_p2, KbP2, Kb5, [Kb8], 0xa930_d8d9_5cb1_423d);
suite!(kb_p2_kb6, KbP2, Kb6, [], 0x4540_28ac_f153_6927);
suite!(kb_rpo, KbRpo, Kb5, [Kb8, Kb6], 0x7d2d_337d_2aaf_9d5d);
suite!(gl_rpo_p2, GlRpoP2, Gl3, [Gl5], 0xa4c5_30c2_8cad_8426);
suite!(kb_rpo_p2, KbRpoP2, Kb5, [Kb8, Kb6], 0x52dd_4a85_3841_5f29);
