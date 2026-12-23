//! Prover C (spec §14), whole: the statements' proofs, the binding, the
//! encoding, the restarts and an independent verifier.
//!
//! - `honest_proofs_verify`: the path circuit and, in release builds, the
//!   committed vectors of the three statements, on the six suites with their
//!   smallest extension, GL⁵, KB⁶ and KB⁸ once each; the verifier builds its
//!   own configuration, and decoding then encoding gives the same bytes.
//! - `entropy_decides_the_bytes`, `proof_bytes_are_pinned`,
//!   `circuit_digests_are_pinned`.
//! - `refused_before_any_commitment`: a false statement and arguments of
//!   other lengths.
//! - `binding_is_the_specified_list`, `another_binding_is_rejected`.
//! - `the_decoder_refuses`, `every_reduction_message_is_checked`,
//!   `the_reductions_proofs_of_work_are_checked`.
//! - `last_challenge_is_never_boolean`,
//!   `a_restart_draws_everything_afresh`,
//!   `every_attempt_rejected_gives_no_proof`.
//! - `an_independent_verifier_agrees`: the verifier of `common/reference.rs`
//!   gives the same verdict, reason included, on the honest proofs and on
//!   1 000 sampled mutations per suite (200 in debug builds); `every_row_*`:
//!   likewise on a circuit with every kind of row, 100 mutations (20).
//! - `fold_witnesses_meet_their_difficulty_*`: at 8 bits, against the
//!   reference verifier, with the proof's count of witnesses.
//! - `size_equals_the_calculators`.
//!
//! The parameters are taken by hand; no security claim is made on them.

#[path = "common/circuits.rs"]
mod circuits;
mod common;
#[path = "common/reference.rs"]
mod reference;

use std::collections::{BTreeMap, HashSet};

use circuits::{Instance, PATH, entropy, every_row, path, small, statements};
use common::rng;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations::path_circuit;
use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
use pq_circuit::{Circuit, CircuitBuilder};
use pq_primitives::{
    GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite, bytes_to_elems, proof_leaf_hash,
};
use pq_prover::{BulkRng, ProofRng, StatementId};
use pq_prover_b::BExt;
use pq_prover_b::encode::{DecodeError, elem_bytes};
use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_c::config::{MAX_ATTEMPTS, PowSites};
use pq_prover_c::rng::{Forks, draw};
use pq_prover_c::testing::Faults;
use pq_prover_c::{
    CConfig, CParams, CProof, ProveError, Refusal, Restart, VerifyError, iopp, mask::StageMask,
};
use pq_security::prover_c::{self as calculator, CPow, CShape};
use pq_security::{Extension, HashConfig, prover_c_size};
use rand::RngExt;
use reference::{Params, Reason, System};
use sha2::{Digest as _, Sha256};

fn prove<S, EF>(inst: &Instance<S>, seed: u64) -> (CConfig<S, EF>, Vec<u8>)
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let cfg = inst.config::<EF>();
    let proven = cfg
        .prove_with_entropy(
            &inst.publics,
            &inst.witness,
            &inst.byte_inputs(),
            entropy(seed),
        )
        .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name));
    assert_eq!((proven.attempts, proven.restarts.len()), (1, 0));
    (cfg, proven.bytes)
}

fn accepted<S, EF>(inst: &Instance<S>)
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let what = format!("{} {}, degree {}", S::NAME, inst.name, EF::DIMENSION);
    let (cfg, bytes) = prove::<S, EF>(inst, 1);
    let verifier = inst.config::<EF>();
    let verdict = verifier.verify(&inst.publics, &inst.byte_inputs(), &bytes);
    assert_eq!(verdict, Ok(()), "{what}");
    let proof = CProof::<S, EF>::from_bytes(cfg.dims(), &bytes).expect("decodes");
    assert_eq!(proof.to_bytes(), bytes, "{what}");
}

/// The path circuit, and in release builds the three statements.
fn instances<S: AirSuite>() -> Vec<Instance<S>> {
    let mut out = vec![path::<S>(1)];
    if !cfg!(debug_assertions) {
        out.extend(statements::<S>());
    }
    out
}

#[test]
fn gl5_kb6_and_kb8_proofs_verify() {
    instances::<GlP2>().iter().for_each(accepted::<_, Gl5>);
    instances::<KbP2>().iter().for_each(accepted::<_, Kb6>);
    instances::<KbRpo>().iter().for_each(accepted::<_, Kb8>);
}

fn entropy_decides_the_bytes<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let (cfg, a) = prove::<S, EF>(&inst, 7);
    assert_eq!(a, prove::<S, EF>(&inst, 7).1);
    assert_ne!(a, prove::<S, EF>(&inst, 8).1);
    // Operating-system entropy, and the other bulk generator.
    let fresh = |cfg: &CConfig<S, EF>| {
        let bytes = cfg
            .prove(&inst.publics, &inst.witness, &inst.byte_inputs())
            .expect("proves");
        let verdict = cfg.verify(&inst.publics, &inst.byte_inputs(), &bytes);
        assert_eq!(verdict, Ok(()));
        bytes
    };
    assert_ne!(fresh(&cfg), fresh(&cfg));
    fresh(&cfg.with_bulk_rng(BulkRng::CounterPoseidon2));
}

fn hex(bytes: impl AsRef<[u8]>) -> String {
    bytes.as_ref().iter().map(|b| format!("{b:02x}")).collect()
}

fn proof_bytes_are_pinned<S, EF>(pin: &str)
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let (_, bytes) = prove::<S, EF>(&path::<S>(1), 42);
    assert_eq!(
        hex(Sha256::digest(&bytes)),
        pin,
        "{}, {} bytes",
        S::NAME,
        bytes.len()
    );
}

/// Item 4 of the binding for ZKTransfer, PoL and PoQ.
fn circuit_digests_are_pinned<S, EF>(pins: [&[u64]; 3])
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let statements: [(StatementId, Circuit<S>); 3] = [
        (StatementId::ZK_TRANSFER, transfer_circuit::<S>()),
        (StatementId::POL, pol_circuit::<S>()),
        (StatementId::POQ, poq_circuit::<S>()),
    ];
    let digests = statements.map(|(id, circuit)| {
        let p = small::<S::F>(EF::DIMENSION, circuit.r1cs().log_witness());
        let cfg = CConfig::<S, EF>::new(id, &circuit, p).expect("legal");
        let digest = &cfg.circuit_digest().0;
        digest
            .iter()
            .map(PrimeField64::as_canonical_u64)
            .collect::<Vec<_>>()
    });
    assert_eq!(digests.each_ref().map(|d| &d[..]), pins, "{}", S::NAME);
}

fn refused_before_any_commitment<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let cfg = inst.config::<EF>();
    let bytes = inst.byte_inputs();
    // An attempt starts with its entropy: none is asked for.
    let refused = |publics: &[S::F], witness: &[S::F], bytes: &[&[u8]]| {
        cfg.prove_with_entropy(publics, witness, bytes, || panic!("an attempt started"))
            .expect_err("no proof")
    };
    let mut other = inst.publics.clone();
    other[0] += S::F::ONE;
    let e = refused(&other, &inst.witness, &bytes);
    assert!(matches!(e, ProveError::Unsatisfied { .. }), "{e}");
    let mut other = inst.witness.clone();
    other[1] += S::F::ONE;
    let e = refused(&inst.publics, &other, &bytes);
    assert!(matches!(e, ProveError::Unsatisfied { .. }), "{e}");
    let e = refused(&inst.publics[1..], &inst.witness, &bytes);
    assert!(matches!(e, ProveError::Witness(_)), "{e}");
    let e = refused(&inst.publics, &inst.witness[1..], &bytes);
    assert!(matches!(e, ProveError::Witness(_)), "{e}");
    let e = refused(&inst.publics, &inst.witness, &bytes[1..]);
    assert!(matches!(e, ProveError::ByteInputs(_)), "{e}");
    // An entropy source that fails.
    let e = cfg
        .prove_with_entropy(&inst.publics, &inst.witness, &bytes, || Err("none".into()))
        .expect_err("no proof");
    assert!(matches!(e, ProveError::Entropy(_)), "{e}");
}

/// The path circuit with its first two root gates in the other order: the
/// same constraints and lengths, another circuit.
fn reordered_path<S: AirSuite>() -> Circuit<S> {
    use pq_primitives::Dst;
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let sk: Vec<_> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let sibling: Vec<_> = (0..d).map(|_| b.witness()).collect();
    let bit = b.witness();
    b.assert_bool(bit);
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &[sibling], &[bit]);
    let publics = b.public(d);
    for e in [1, 0].into_iter().chain(2..d) {
        b.assert_eq(publics[e], root.digest[e]);
    }
    b.build()
}

/// The configurations one value of §14.2's list away from `p`, by name. Five
/// values are not changed alone: `d_r1cs` and `d_s` are constants, `k` is the
/// degree of the type `EF`, a suite has one legal `salt_elems`, and `n` moves
/// with the lists. `binding_is_the_specified_list` compares the whole list
/// with the specified one, theirs included.
fn neighbours(p: &CParams) -> Vec<(&'static str, CParams)> {
    let mut out = Vec::new();
    let mut with = |name, change: &dyn Fn(&mut CParams)| {
        let mut p = p.clone();
        change(&mut p);
        out.push((name, p));
    };
    with("a_1", &|p| p.aux += 1);
    with("cap_height", &|p| p.cap_height += 1);
    with("pow_zero", &|p| p.pow.zero += 1);
    with("pow_ood", &|p| p.pow.ood += 1);
    with("pow_batch", &|p| p.pow.batch += 1);
    with("pow_query", &|p| p.pow.query += 1);
    with("pow_fold", &|p| p.pow.fold += 1);
    with("k_1", &|p| p.foldings[0] += 1);
    with("k_2", &|p| p.foldings[1] += 1);
    with("k_3", &|p| p.foldings[2] -= 1);
    with("log_m_1", &|p| p.log_domains[0] += 1);
    with("log_m_2", &|p| p.log_domains[1] += 1);
    with("log_m_3", &|p| p.log_domains[2] += 1);
    with("t_1", &|p| p.queries[0] -= 1);
    with("t_2", &|p| p.queries[1] -= 1);
    with("t_3", &|p| p.queries[2] -= 1);
    with("n", &|p| {
        p.foldings.pop();
        p.log_domains.pop();
        p.queries.pop();
        p.log_domains[1] += 1;
    });
    out
}

fn binding_is_the_specified_list<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let f = |x: usize| S::F::from_u64(x as u64);
    let inst = path::<S>(1);
    let cfg = inst.config::<EF>();
    let circuit = (inst.circuit)();
    let digest = proof_leaf_hash::<S>(&circuit.r1cs().digest_input());
    assert_eq!(cfg.circuit_digest(), &digest);
    let string = |b: &[u8]| [vec![f(b.len())], bytes_to_elems::<S::F>(b)].concat();
    let p = cfg.params().clone();
    let list = |p: &CParams| -> Vec<S::F> {
        let mut v = vec![EF::DIMENSION, 6, 3, p.foldings.len(), p.aux, p.salt_elems];
        v.extend([
            p.cap_height,
            p.pow.zero,
            p.pow.ood,
            p.pow.batch,
            p.pow.query,
            p.pow.fold,
        ]);
        v.extend(p.foldings.iter().chain(&p.log_domains).chain(&p.queries));
        assert_eq!(v.len(), 12 + 3 * p.foldings.len());
        [vec![v.len()], v].concat().into_iter().map(f).collect()
    };
    let whole = |p: &CParams| {
        [
            string(PATH.name().as_bytes()),
            string(S::NAME.as_bytes()),
            string(b"logos-pq/prover-c/v1"),
            list(p),
            vec![f(S::DIGEST_LEN)],
            digest.0.clone(),
            string(&inst.bytes[0]),
            string(&inst.bytes[1]),
        ]
        .concat()
    };
    let binding = cfg.binding(&inst.byte_inputs()).expect("lengths");
    assert_eq!(binding, whole(&p));
    let mut seen = HashSet::from([format!("{binding:?}")]);
    for (name, q) in neighbours(&p) {
        let other = CConfig::<S, EF>::new(PATH, &(inst.circuit)(), q.clone()).expect(name);
        let binding = other.binding(&inst.byte_inputs()).expect("lengths");
        assert_eq!(binding, whole(&q), "{name}");
        assert!(seen.insert(format!("{binding:?}")), "{name}");
    }
}

/// An honest proof under one other value of the binding or one other public
/// value. `$other` is another suite of the field.
fn another_binding_is_rejected<S, O, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    O: AirSuite<F = S::F>,
    EF: BExt<S::F>,
{
    let mut inst = path::<S>(1);
    // No proof of work: no witness that passes or fails by chance. Lengths
    // for twice the witness, which the other suite's system may have.
    let log_witness = (inst.circuit)().r1cs().log_witness();
    let p = CParams {
        pow: PowSites::default(),
        ..small::<S::F>(EF::DIMENSION, log_witness + 1)
    };
    let config =
        |id, circuit: &Circuit<S>, p: &CParams| CConfig::<S, EF>::new(id, circuit, p.clone());
    let cfg = config(PATH, &(inst.circuit)(), &p).expect("legal");
    let proof = cfg
        .prove_with_entropy(
            &inst.publics,
            &inst.witness,
            &inst.byte_inputs(),
            entropy(1),
        )
        .expect("proves")
        .bytes;
    let verdict = |cfg: &CConfig<S, EF>, publics: &[S::F], bytes: &[&[u8]]| {
        cfg.verify(publics, bytes, &proof)
    };
    let bytes = inst.byte_inputs();
    assert_eq!(verdict(&cfg, &inst.publics, &bytes), Ok(()));

    let id = StatementId::new("logos-pq/test/path/v2", &[16, 16]);
    let other = config(id, &(inst.circuit)(), &p).expect("legal");
    assert!(verdict(&other, &inst.publics, &bytes).is_err(), "statement");
    let other = config(PATH, &reordered_path::<S>(), &p).expect("legal");
    assert_eq!(other.dims(), cfg.dims());
    assert_ne!(other.circuit_digest(), cfg.circuit_digest());
    assert!(verdict(&other, &inst.publics, &bytes).is_err(), "circuit");
    let other = CConfig::<O, EF>::new(PATH, &path_circuit::<O>(1).circuit, p.clone())
        .expect("legal")
        .verify(&inst.publics, &bytes, &proof);
    assert!(other.is_err(), "suite");
    for (name, q) in neighbours(&p) {
        let other = config(PATH, &(inst.circuit)(), &q).expect(name);
        assert!(verdict(&other, &inst.publics, &bytes).is_err(), "{name}");
    }
    for i in 0..inst.publics.len() {
        let mut publics = inst.publics.clone();
        publics[i] += S::F::ONE;
        assert!(verdict(&cfg, &publics, &bytes).is_err(), "public {i}");
    }
    let expected = inst.publics.len();
    assert_eq!(
        verdict(&cfg, &inst.publics[1..], &bytes),
        Err(VerifyError::Publics {
            expected,
            got: expected - 1
        })
    );
    // The last byte, 0, is in no element's value but in the length.
    let short = [bytes[0], &bytes[1][..15]];
    for wrong in [&short[..], &bytes[..1]] {
        assert!(matches!(
            verdict(&cfg, &inst.publics, wrong),
            Err(VerifyError::ByteInputs(_))
        ));
    }
    let swapped = [bytes[1], bytes[0]];
    assert!(verdict(&cfg, &inst.publics, &swapped).is_err());
    for (i, at) in [(0, 0), (1, 15)] {
        inst.bytes[i][at] ^= 1;
        assert!(
            verdict(&cfg, &inst.publics, &inst.byte_inputs()).is_err(),
            "byte input {i}"
        );
        inst.bytes[i][at] ^= 1;
    }
}

fn the_decoder_refuses<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let (cfg, good) = prove::<S, EF>(&inst, 1);
    let verdict = |bytes: &[u8]| {
        let decoded = CProof::<S, EF>::from_bytes(cfg.dims(), bytes).map(|_| ());
        let e = decoded.expect_err("not a proof");
        assert_eq!(
            cfg.verify(&inst.publics, &inst.byte_inputs(), bytes),
            Err(VerifyError::Decode(e))
        );
        e
    };
    for len in (0..good.len()).step_by(97).chain([good.len() - 1]) {
        verdict(&good[..len]);
    }
    let long = [&good[..], &[0]].concat();
    assert_eq!(verdict(&long), DecodeError::TrailingBytes);
    // Every element before the first multi-opening's count.
    let width = elem_bytes::<S::F>();
    let head = &cfg.dims().stages[0];
    let elements = (S::DIGEST_LEN << head.cap_height)
        + EF::DIMENSION * (1 + 5 * (cfg.dims().log_witness + 1) + 3)
        + 2;
    for i in 0..elements {
        let mut bad = good.clone();
        let p = S::F::ORDER_U64.to_le_bytes();
        bad[i * width..(i + 1) * width].copy_from_slice(&p[..width]);
        assert_eq!(verdict(&bad), DecodeError::NonCanonical, "element {i}");
    }
}

/// Each message of the reduction changed alone, with no proof of work.
fn every_reduction_message_is_checked<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let mut p = inst.config::<EF>().params().clone();
    p.pow = PowSites::default();
    let cfg = CConfig::<S, EF>::new(PATH, &(inst.circuit)(), p).expect("legal");
    let bytes = inst.byte_inputs();
    let good = cfg
        .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(1))
        .expect("proves")
        .bytes;
    let proof = CProof::<S, EF>::from_bytes(cfg.dims(), &good).expect("decodes");
    let nvar = cfg.dims().log_witness + 1;
    assert_eq!(proof.reduction.rounds.len(), nvar);
    type Change<S, EF> = Box<dyn Fn(&mut CProof<S, EF>)>;
    let mut changes: Vec<(String, Change<S, EF>)> = vec![
        ("cap".into(), Box::new(|p| p.cap[0].0[0] += S::F::ONE)),
        (
            "mask sum".into(),
            Box::new(|p| p.reduction.mask_sum += EF::ONE),
        ),
    ];
    for j in 0..nvar {
        for c in 0..5 {
            changes.push((
                format!("round {j}, coefficient {c}"),
                Box::new(move |p| p.reduction.rounds[j][c] += EF::ONE),
            ));
        }
    }
    for m in 0..3 {
        changes.push((
            format!("value {m}"),
            Box::new(move |p| p.reduction.values[m] += EF::ONE),
        ));
    }
    for (name, change) in changes {
        let mut bad = proof.clone();
        change(&mut bad);
        let verdict = cfg.verify(&inst.publics, &bytes, &bad.to_bytes());
        assert!(
            matches!(verdict, Err(VerifyError::Stages(_))),
            "{name}: {verdict:?}"
        );
    }
}

type Site<S, EF> = fn(&mut CProof<S, EF>) -> &mut <S as Suite>::F;

/// At the reduction's two sites a witness that fails its check is refused,
/// and at 0 bits every witness but 0.
fn the_reductions_proofs_of_work_are_checked<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let sites: [(&str, Site<S, EF>); 2] = [
        ("pow_zero", |p| &mut p.reduction.zero_pow),
        ("pow_batch", |p| &mut p.reduction.batch_pow),
    ];
    let inst = path::<S>(1);
    let bytes = inst.byte_inputs();
    for bits in [0, 3] {
        let mut p = inst.config::<EF>().params().clone();
        (p.pow.zero, p.pow.batch) = (bits, bits);
        let cfg = CConfig::<S, EF>::new(PATH, &(inst.circuit)(), p).expect("legal");
        let good = cfg
            .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(1))
            .expect("proves")
            .bytes;
        let proof = CProof::<S, EF>::from_bytes(cfg.dims(), &good).expect("decodes");
        for (name, site) in sites {
            let verdicts = (1..=if bits == 0 { 1 } else { 64 }).map(|delta| {
                let mut bad = proof.clone();
                *site(&mut bad) += S::F::from_u64(delta);
                cfg.verify(&inst.publics, &bytes, &bad.to_bytes())
            });
            assert!(
                verdicts
                    .into_iter()
                    .any(|v| v == Err(VerifyError::Pow(name))),
                "{name}, {bits} bits"
            );
        }
    }
}

/// `α_nvar` drawn as 0, then as 1: each is drawn again, by the prover and by
/// the verifier; a verifier rejects a ninth draw.
fn last_challenge_is_never_boolean<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let cfg = inst.config::<EF>();
    let bytes = inst.byte_inputs();
    let prove = |draws: &[bool]| {
        let faults = Faults {
            last_challenge: vec![(0, draws.to_vec())],
            ..Faults::default()
        };
        cfg.prove_traced(&inst.publics, &inst.witness, &bytes, entropy(1), &faults)
            .expect("proves")
            .0
    };
    let seven = [false, true, true, false, false, true, false];
    let mut proofs = HashSet::new();
    for draws in [&[][..], &[false], &[true], &[false, true], &seven] {
        let proven = prove(draws);
        assert_eq!(proven.attempts, 1, "{draws:?}");
        let verdict =
            |seen: &[bool]| cfg.verify_with_last_draws(&inst.publics, &bytes, &proven.bytes, seen);
        assert_eq!(verdict(draws), Ok(()), "{draws:?}");
        // The verifier that saw one draw fewer has another challenge.
        if let Some((_, fewer)) = draws.split_last() {
            assert!(verdict(fewer).is_err(), "{draws:?}");
        }
        assert_eq!(verdict(&[true; 8]), Err(VerifyError::OutOfDraws));
        // How many draws were made decides the proof, not their values.
        proofs.insert(proven.bytes);
    }
    assert_eq!(proofs.len(), 4);
    // The eighth: the attempt is abandoned.
    assert_eq!(prove(&[false; 8]).restarts, [Restart::LastChallenge]);
}

/// What an attempt draws (spec §14.5, §14.6), recomputed from its root:
/// extension elements as their coordinates, seeds by row, salts by leaf.
fn draws_of<S, EF>(cfg: &CConfig<S, EF>, inst: &Instance<S>, attempt: u64, e: [u8; 32]) -> Drawn<S>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let dims = cfg.dims();
    let k = EF::DIMENSION;
    let binding = cfg.binding(&inst.byte_inputs()).expect("lengths");
    let mut root = ProofRng::<S>::attempt_root(&binding, attempt, &inst.publics, &inst.witness, &e);
    let mut forks = Forks::new(&mut root, cfg.bulk_rng(), dims.stages.len());
    let mut all = Vec::new();
    let mut take = |rng: &mut ProofRng<S>, count: usize, by: usize| {
        let drawn: Vec<S::F> = draw(rng, count * by);
        all.extend(drawn.chunks(by).map(<[S::F]>::to_vec));
        drawn
    };
    let masks = take(&mut forks.reduction, 3 + 5 * (dims.log_witness + 2), k);
    let mut first = Vec::new();
    for (i, stage) in dims.stages.iter().enumerate() {
        let sigma = take(&mut forks.stages[i], 2 * (stage.log_fold + 1), k);
        let coordinates = if i == 0 { 1 } else { k };
        let seeds = take(
            &mut forks.stages[i],
            1 << stage.log_fold,
            stage.row.seed * coordinates,
        );
        if i == 0 {
            first = vec![sigma, seeds];
        }
    }
    for (rng, stage) in forks.pads.iter_mut().zip(&dims.stages) {
        take(rng, stage.pad, k);
    }
    take(&mut forks.base_case, dims.last().row.degree(), k);
    let salts = dims
        .stages
        .iter()
        .map(|s| {
            let salts = take(&mut forks.salts, 1 << s.log_domain, dims.salt_elems);
            salts
                .chunks(dims.salt_elems)
                .map(<[S::F]>::to_vec)
                .collect()
        })
        .collect();
    let seeds = first.pop().expect("seeds");
    let sigma = first.pop().expect("masks");
    Drawn {
        all,
        masks,
        sigma,
        seeds,
        salts,
    }
}

struct Drawn<S: Suite> {
    /// Every value drawn.
    all: Vec<Vec<S::F>>,
    /// `ξ̄`, then `ξ`.
    masks: Vec<S::F>,
    /// `σ_1`.
    sigma: Vec<S::F>,
    /// Stage 1's seeds.
    seeds: Vec<S::F>,
    /// The salts of each tree, by leaf.
    salts: Vec<Vec<Vec<S::F>>>,
}

/// An attempt abandoned before the stages, or after its last message: the
/// next one uses its own generators alone, none of whose values and salts
/// the first one drew.
fn a_restart_draws_everything_afresh<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let cfg = inst.config::<EF>();
    let bytes = inst.byte_inputs();
    let early = Faults {
        last_challenge: vec![(0, vec![true; 8])],
        ..Faults::default()
    };
    let late = Faults {
        pad_form: vec![0],
        ..Faults::default()
    };
    let same = entropy(1)().expect("entropy");
    let run = |faults: &Faults, first: [u8; 32]| {
        let mut entropies = vec![same, first];
        let next = move || Ok(entropies.pop().expect("two attempts"));
        let (proven, draws) = cfg
            .prove_traced(&inst.publics, &inst.witness, &bytes, next, faults)
            .expect("released at the second attempt");
        assert_eq!(proven.attempts, 2);
        assert_eq!(draws.len(), 2);
        assert_eq!(
            cfg.verify(&inst.publics, &bytes, &proven.bytes),
            Ok(()),
            "a proof released after a restart"
        );
        (proven, draws)
    };
    // One entropy for both attempts: only the counter tells them apart.
    let (a, _) = run(&early, same);
    let (b, draws) = run(&late, same);
    let (c, _) = run(&late, [9; 32]);
    assert_eq!(a.restarts, [Restart::LastChallenge]);
    assert_eq!(b.restarts, [Restart::PadForm]);
    // The released proof depends neither on what the first attempt drew nor
    // on how far it went.
    assert_eq!(a.bytes, b.bytes);
    assert_eq!(b.bytes, c.bytes);

    // What each attempt committed first is what its own generators give.
    let expected = [0, 1].map(|a| draws_of(&cfg, &inst, a, same));
    for (attempt, want) in draws.iter().zip(&expected) {
        assert_eq!(attempt.aux[..want.masks.len()], want.masks);
        assert!(attempt.aux[want.masks.len()..].iter().all(|x| x.is_zero()));
        let sigma: Vec<EF> = want
            .sigma
            .chunks(EF::DIMENSION)
            .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
            .collect();
        let mask = StageMask::new(sigma.chunks(2).map(|c| [c[0], c[1]]).collect());
        assert_eq!(attempt.mask, mask.base_slots::<S::F>());
        assert_eq!(attempt.seeds, want.seeds);
        assert_eq!(attempt.salts, want.salts[0]);
    }
    // Nothing is drawn in both.
    let first: HashSet<&Vec<S::F>> = expected[0].all.iter().collect();
    assert_eq!(first.len(), expected[0].all.len());
    assert!(expected[1].all.iter().all(|x| !first.contains(x)));

    // The messages of both attempts: the opened salts are those of their
    // attempt, and no mask sum, answer, disclosed value or cap is in both.
    let abandoned = draws[0].proof.clone().expect("a whole proof");
    let sent = [&abandoned, &b.bytes].map(|bytes| {
        let proof = CProof::<S, EF>::from_bytes(cfg.dims(), bytes).expect("decodes");
        let stages = &proof.iopp;
        let base = &stages.last.base;
        let openings = stages.switches.iter().map(|s| &s.opening);
        let salts: Vec<Vec<Vec<S::F>>> = openings
            .chain([&base.opening])
            .map(|o| o.salts.clone())
            .collect();
        let mut values = vec![proof.reduction.mask_sum, stages.last.sumcheck.mask_sum];
        values.extend(
            stages
                .switches
                .iter()
                .flat_map(|s| [s.sumcheck.mask_sum, s.answer]),
        );
        let d = &base.disclosure;
        for part in [&d.main, &d.aux, &d.mask, &d.seed] {
            values.extend(part);
        }
        (salts, values, proof.cap[0].clone())
    });
    for ((salts, ..), want) in sent.iter().zip(&expected) {
        for (opened, tree) in salts.iter().zip(&want.salts) {
            assert!(!opened.is_empty());
            assert!(opened.iter().all(|s| tree.contains(s)));
        }
    }
    let [(_, x, cap_x), (_, y, cap_y)] = &sent;
    assert!(x.iter().all(|v| !y.contains(v)));
    assert_ne!(cap_x, cap_y);
}

fn every_attempt_rejected_gives_no_proof<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let faults = Faults {
        last_challenge: (0..MAX_ATTEMPTS).map(|a| (a, vec![false; 8])).collect(),
        ..Faults::default()
    };
    let out = inst.config::<EF>().prove_traced(
        &inst.publics,
        &inst.witness,
        &inst.byte_inputs(),
        entropy(1),
        &faults,
    );
    assert!(matches!(
        out,
        Err(ProveError::TooManyRetries { attempts: 8 })
    ));
}

/// The crate's verdict in the reference's terms.
fn reason(e: &VerifyError) -> Reason {
    use iopp::VerifyError as Stage;
    match *e {
        VerifyError::Decode(_) => Reason::Decode,
        VerifyError::Pow(site) => Reason::Pow(0, site),
        VerifyError::OutOfDraws | VerifyError::Stages(Stage::OutOfDraws) => Reason::OutOfDraws,
        VerifyError::Stages(Stage::Pow { stage, site }) => Reason::Pow(stage, site),
        VerifyError::Stages(Stage::Merkle { stage, .. }) => Reason::Merkle(stage),
        VerifyError::Stages(Stage::BaseCase) => Reason::BaseCase,
        ref e => panic!("not a verdict on a decoded proof: {e}"),
    }
}

/// A change of a proof's bytes: a bit, an element-sized run, a truncation or
/// an insertion, two runs exchanged.
fn mutate(bytes: &mut Vec<u8>, r: &mut rand::rngs::StdRng) {
    let len = bytes.len();
    let at = r.random_range(0..len);
    match r.random_range(0..10) {
        0..6 => bytes[at] ^= 1 << r.random_range(0..8),
        6 => {
            let end = (at + 8).min(len);
            bytes[at..end].fill(0);
            bytes[at] = r.random();
        }
        7 => bytes.truncate(at),
        8 => bytes.insert(at, r.random()),
        _ => {
            let other = r.random_range(0..len);
            for i in 0..36.min(len - at.max(other)) {
                bytes.swap(at + i, other + i);
            }
        }
    }
}

/// The reference's configuration of `p`.
fn reference_params(p: &CParams) -> Params {
    Params {
        aux: p.aux,
        salt: p.salt_elems,
        cap: p.cap_height,
        pow: [p.pow.zero, p.pow.ood, p.pow.batch, p.pow.query, p.pow.fold],
        k: p.foldings.clone(),
        log_m: p.log_domains.clone(),
        t: p.queries.clone(),
    }
}

/// Fewer in debug builds, where the reference's verifications are slow.
const MUTATIONS: usize = if cfg!(debug_assertions) { 200 } else { 1000 };

/// Proves `inst` under each configuration and gives the proof, each public
/// value changed and `count` mutations to both verifiers: one verdict, one
/// reason. Returns how often each reason was given.
fn both_verifiers<S, EF>(
    inst: &Instance<S>,
    configurations: Vec<(CParams, usize)>,
) -> BTreeMap<String, usize>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let system = System::<S>::new((inst.circuit)().r1cs().digest_input());
    let bytes = inst.byte_inputs();
    let mut r = rng(17);
    let mut reasons = BTreeMap::new();
    for (p, count) in configurations {
        let cfg = CConfig::<S, EF>::new(inst.id, &(inst.circuit)(), p.clone()).expect("legal");
        let params = reference_params(&p);
        let proof = cfg
            .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(3))
            .expect("proves")
            .bytes;
        let id = inst.id.name();
        let both = |publics: &[S::F], proof: &[u8]| {
            let ours = cfg.verify(publics, &bytes, proof).map_err(|e| reason(&e));
            let theirs = reference::verify::<S, EF>(&system, &params, id, &bytes, publics, proof);
            assert_eq!(ours, theirs);
            ours
        };
        assert_eq!(both(&inst.publics, &proof), Ok(()), "{}", S::NAME);
        for i in 0..inst.publics.len() {
            let mut publics = inst.publics.clone();
            publics[i] += S::F::ONE;
            assert!(both(&publics, &proof).is_err());
        }
        for _ in 0..count {
            let mut bad = proof.clone();
            while bad == proof {
                mutate(&mut bad, &mut r);
            }
            let verdict = both(&inst.publics, &bad).expect_err("a changed proof");
            *reasons.entry(format!("{verdict:?}")).or_default() += 1;
        }
    }
    println!("{}, {}: {reasons:?}", S::NAME, inst.name);
    reasons
}

fn an_independent_verifier_agrees<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let base = inst.config::<EF>().params().clone();
    let one_stage = CParams {
        foldings: vec![3],
        log_domains: vec![base.log_domains[0]],
        queries: vec![9],
        ..base.clone()
    };
    let no_work = CParams {
        pow: PowSites::default(),
        ..base.clone()
    };
    let reasons = both_verifiers::<S, EF>(
        &inst,
        vec![
            (base, MUTATIONS / 4),
            (one_stage, MUTATIONS / 4),
            (no_work, MUTATIONS / 2),
        ],
    );
    for kind in ["Decode", "Pow", "Merkle(1)", "Merkle(3)", "BaseCase"] {
        assert!(
            reasons.keys().any(|k| k.starts_with(kind)),
            "no mutation reaches {kind}"
        );
    }
}

/// The same on every kind of row: the path circuit has no byte check, no
/// compression and no sponge of several blocks.
fn an_independent_verifier_agrees_on_every_row<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = every_row::<S>();
    let p = CParams {
        pow: PowSites::default(),
        ..inst.config::<EF>().params().clone()
    };
    both_verifiers::<S, EF>(&inst, vec![(p, MUTATIONS / 10)]);
}

#[test]
fn every_row_gl_p2() {
    an_independent_verifier_agrees_on_every_row::<GlP2, Gl3>();
}

#[test]
fn every_row_gl_rpo() {
    an_independent_verifier_agrees_on_every_row::<GlRpo, Gl3>();
}

#[test]
fn every_row_kb_p2() {
    an_independent_verifier_agrees_on_every_row::<KbP2, Kb5>();
}

#[test]
fn every_row_kb_rpo() {
    an_independent_verifier_agrees_on_every_row::<KbRpo, Kb5>();
}

/// Every proof-of-work witness of a decoded proof, in no particular order:
/// the reduction's two, each stage's fold witnesses, each code switch's
/// out-of-domain, query and batch witnesses, and the base case's two.
fn witnesses<S: Suite, EF>(p: &mut CProof<S, EF>) -> Vec<&mut S::F> {
    let mut out = vec![&mut p.reduction.zero_pow, &mut p.reduction.batch_pow];
    for s in &mut p.iopp.switches {
        out.extend(s.sumcheck.fold_pows.iter_mut());
        out.extend([&mut s.ood_pow, &mut s.query_pow, &mut s.batch_pow]);
    }
    let last = &mut p.iopp.last;
    out.extend(last.sumcheck.fold_pows.iter_mut());
    out.extend([&mut last.base.batch_pow, &mut last.base.query_pow]);
    out
}

/// At `pow_fold = 8` the reference verifier, which recomputes each fold
/// witness's check at its place in the transcript (after its round's two
/// coefficients, before `γ_{i,j}`), accepts the proof; each fold witness
/// changed until it fails is refused at that site by both verifiers; and the
/// proof holds `3n + 1 + Σ k_i` witnesses.
fn fold_witnesses_meet_their_difficulty<S, EF>()
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let mut p = inst.config::<EF>().params().clone();
    p.pow.fold = 8;
    let cfg = CConfig::<S, EF>::new(PATH, &(inst.circuit)(), p.clone()).expect("legal");
    let bytes = inst.byte_inputs();
    let good = cfg
        .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(1))
        .expect("proves")
        .bytes;
    let system = System::<S>::new((inst.circuit)().r1cs().digest_input());
    let params = reference_params(&p);
    let both = |proof: &[u8]| {
        let ours = cfg
            .verify(&inst.publics, &bytes, proof)
            .map_err(|e| reason(&e));
        let theirs =
            reference::verify::<S, EF>(&system, &params, PATH.name(), &bytes, &inst.publics, proof);
        assert_eq!(ours, theirs);
        ours
    };
    assert_eq!(both(&good), Ok(()), "{}", S::NAME);

    let proof = CProof::<S, EF>::from_bytes(cfg.dims(), &good).expect("decodes");
    let n = p.foldings.len();
    let fold_pows = |p: &CProof<S, EF>| -> Vec<usize> {
        let stages = p.iopp.switches.iter().map(|s| &s.sumcheck);
        stages
            .chain([&p.iopp.last.sumcheck])
            .map(|s| s.fold_pows.len())
            .collect()
    };
    assert_eq!(fold_pows(&proof), p.foldings);
    // The decoded proof's witnesses, each its own element of the encoding:
    // changing one changes the bytes of one base element, at an offset no
    // other witness has; and there are `3n + 1 + Σ k_i` of them.
    let e = elem_bytes::<S::F>();
    let count = witnesses(&mut proof.clone()).len();
    let mut offsets = HashSet::new();
    for w in 0..count {
        let mut bad = proof.clone();
        *witnesses(&mut bad)[w] += S::F::ONE;
        let changed = bad.to_bytes();
        assert_eq!(changed.len(), good.len());
        let diff: Vec<usize> = (0..good.len()).filter(|&i| good[i] != changed[i]).collect();
        let (first, last) = (diff[0], diff[diff.len() - 1]);
        assert!(
            last - first < e,
            "{}: witness {w} spans {first}..={last}",
            S::NAME
        );
        offsets.insert(first);
    }
    assert_eq!(
        offsets.len(),
        count,
        "{}: a witness shares an element",
        S::NAME
    );
    assert_eq!(count, 3 * n + 1 + p.foldings.iter().sum::<usize>());

    for (i, &k) in p.foldings.iter().enumerate() {
        for j in 0..k {
            let refused = (1..=64u64).any(|delta| {
                let mut bad = proof.clone();
                let witness = match bad.iopp.switches.get_mut(i) {
                    Some(s) => &mut s.sumcheck.fold_pows[j],
                    None => &mut bad.iopp.last.sumcheck.fold_pows[j],
                };
                *witness += S::F::from_u64(delta);
                both(&bad.to_bytes()) == Err(Reason::Pow(i + 1, "pow_fold"))
            });
            assert!(refused, "{}, stage {}, round {j}", S::NAME, i + 1);
        }
    }
}

#[test]
fn fold_witnesses_meet_their_difficulty_gl() {
    fold_witnesses_meet_their_difficulty::<GlP2, Gl3>();
}

#[test]
fn fold_witnesses_meet_their_difficulty_kb() {
    fold_witnesses_meet_their_difficulty::<KbRpo, Kb5>();
}

/// The whole proof against the calculator's size model: every part that the
/// configuration fixes is exact, and the openings follow their leaf and
/// sibling counts.
fn size_equals_the_calculators<S, EF>(ext: Extension)
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let inst = path::<S>(1);
    let (cfg, bytes) = prove::<S, EF>(&inst, 1);
    let r1cs = (inst.circuit)().r1cs();
    let p = cfg.params();
    let dims = calculator::dims_for(
        &CShape::from_r1cs(&r1cs),
        &calculator::CParams {
            log_blowup: 1,
            foldings: p.foldings.clone(),
            queries: p.queries.clone(),
            pow: CPow::default(),
            cap_height: p.cap_height,
            salt: p.salt_elems,
        },
        ext,
        &HashConfig::of_suite::<S>(),
    )
    .expect("legal");
    let model = prover_c_size::size(&dims);
    let e = elem_bytes::<S::F>();
    let proof = CProof::<S, EF>::from_bytes(cfg.dims(), &bytes).expect("decodes");
    let base = &proof.iopp.last.base.opening;
    let openings = proof.iopp.switches.iter().map(|s| &s.opening);
    let variable: usize = openings
        .chain([base])
        .zip(&dims.stages)
        .map(|(o, s)| {
            // Both counts are below 128: one byte each.
            assert!(o.rows.len() < 128 && o.siblings.len() < 128);
            let leaf = (s.leaf_elems + dims.salt_elems) * e;
            2 + o.rows.len() * leaf + o.siblings.len() * S::DIGEST_LEN * e
        })
        .sum();
    let exact = model.caps + model.pow + model.reduction + model.stage_messages + model.disclosure;
    assert_eq!(bytes.len() as f64, exact + variable as f64, "{}", S::NAME);
}

/// The configuration's refusals are the constructor's (`tests/config.rs`
/// covers each).
#[test]
fn an_illegal_configuration_is_refused() {
    let inst = path::<GlP2>(1);
    let p = inst.config::<Gl3>().params().clone();
    let refusal = |p: CParams| {
        CConfig::<GlP2, Gl3>::new(PATH, &(inst.circuit)(), p)
            .err()
            .expect("refused")
    };
    let short = CParams {
        aux: p.aux - 1,
        ..p.clone()
    };
    assert!(matches!(refusal(short), Refusal::AuxBlock { .. }));
    let salt = CParams { salt_elems: 4, ..p };
    assert!(matches!(refusal(salt), Refusal::Salt { .. }));
}

macro_rules! suite_tests {
    ($m:ident, $s:ty, $other:ty, $ef:ty, $ext:expr, $pin:expr, $digests:expr) => {
        mod $m {
            use super::*;

            #[test]
            fn honest_proofs_verify() {
                instances::<$s>().iter().for_each(accepted::<$s, $ef>);
            }
            #[test]
            fn entropy_decides_the_bytes() {
                super::entropy_decides_the_bytes::<$s, $ef>();
            }
            #[test]
            fn proof_bytes_are_pinned() {
                super::proof_bytes_are_pinned::<$s, $ef>($pin);
            }
            #[test]
            fn circuit_digests_are_pinned() {
                super::circuit_digests_are_pinned::<$s, $ef>($digests);
            }
            #[test]
            fn refused_before_any_commitment() {
                super::refused_before_any_commitment::<$s, $ef>();
            }
            #[test]
            fn binding_is_the_specified_list() {
                super::binding_is_the_specified_list::<$s, $ef>();
            }
            #[test]
            fn another_binding_is_rejected() {
                super::another_binding_is_rejected::<$s, $other, $ef>();
            }
            #[test]
            fn the_decoder_refuses() {
                super::the_decoder_refuses::<$s, $ef>();
            }
            #[test]
            fn every_reduction_message_is_checked() {
                super::every_reduction_message_is_checked::<$s, $ef>();
            }
            #[test]
            fn the_reductions_proofs_of_work_are_checked() {
                super::the_reductions_proofs_of_work_are_checked::<$s, $ef>();
            }
            #[test]
            fn last_challenge_is_never_boolean() {
                super::last_challenge_is_never_boolean::<$s, $ef>();
            }
            #[test]
            fn a_restart_draws_everything_afresh() {
                super::a_restart_draws_everything_afresh::<$s, $ef>();
            }
            #[test]
            fn every_attempt_rejected_gives_no_proof() {
                super::every_attempt_rejected_gives_no_proof::<$s, $ef>();
            }
            #[test]
            fn an_independent_verifier_agrees() {
                super::an_independent_verifier_agrees::<$s, $ef>();
            }
            #[test]
            fn size_equals_the_calculators() {
                super::size_equals_the_calculators::<$s, $ef>($ext);
            }
        }
    };
}

suite_tests!(
    gl_p2,
    GlP2,
    GlRpoP2,
    Gl3,
    Extension::GL3,
    "9d7661535a92d5e82069bb4e17fdfe4f3dd202255035db522dcbee1d27432c08",
    [
        &[
            1001214007531124482,
            15827091308905159964,
            12377175121709855492,
            526016113352970149
        ],
        &[
            6442802725526273766,
            15800102198031271796,
            13041213932863618941,
            14252846709310734987
        ],
        &[
            12274048085552869058,
            16930578208088353554,
            2642075383124891355,
            17687482338365351952
        ],
    ]
);
suite_tests!(
    gl_rpo,
    GlRpo,
    GlRpoP2,
    Gl3,
    Extension::GL3,
    "9096f24c8cc1b8c818b1840013ff183d122df7dafcd175e2db4bc0630ff3b57c",
    [
        &[
            10537448276279739637,
            8369459241177499940,
            201891210672664320,
            17726412736857093082
        ],
        &[
            7719384224218388712,
            13117382439525194732,
            2512825209366982851,
            17628938217541687972
        ],
        &[
            4167247624933800633,
            4814725639610042194,
            15416525675642002764,
            12431546419014218689
        ],
    ]
);
suite_tests!(
    kb_p2,
    KbP2,
    KbRpoP2,
    Kb5,
    Extension::KB5,
    "398b1ebee3f6c25d528e54c0d02306ad7a2d15d5ecda12b35d5fc139e73152b3",
    [
        &[
            92008236, 1264902218, 1582185813, 131778966, 1732641060, 1067107973, 1757040569,
            1676961375, 2073548654
        ],
        &[
            1263557206, 578373270, 2031388007, 638902404, 1662283143, 1450130087, 2029570349,
            1566761085, 25925049
        ],
        &[
            758560638, 1054445710, 1981343163, 1392262296, 1152411313, 1806678923, 787890289,
            121690377, 992043329
        ],
    ]
);
suite_tests!(
    kb_rpo,
    KbRpo,
    KbRpoP2,
    Kb5,
    Extension::KB5,
    "edbddd936739f04dad257ea7c081dd93489fdf272a05a1d85571d6b1fb9d12e0",
    [
        &[
            1023502151, 574324601, 639269280, 762442173, 183609885, 1884677019, 629982052,
            608771949, 1798222935
        ],
        &[
            1168786910, 1298005158, 919517181, 827356942, 991247510, 525131253, 140659509,
            1953796059, 921641539
        ],
        &[
            1517268766, 376678367, 115808455, 1323770148, 545584204, 346889696, 240182429,
            803953637, 1989405666
        ],
    ]
);
suite_tests!(
    gl_rpo_p2,
    GlRpoP2,
    GlRpo,
    Gl3,
    Extension::GL3,
    "2471c2b7958e73c84ba41479f9027380e462f8bc85bd2a7b817ef51f8a5fc41f",
    [
        &[
            18069906606227680477,
            5684803260084170410,
            17479369164819031010,
            6683341923327176471
        ],
        &[
            17569950809722923421,
            4111203930289028709,
            17226738031779164324,
            3726060627939636799
        ],
        &[
            2209109361516929565,
            10294138939941285105,
            16883175188872207457,
            11223700520954204508
        ],
    ]
);
suite_tests!(
    kb_rpo_p2,
    KbRpoP2,
    KbRpo,
    Kb5,
    Extension::KB5,
    "448b4377d989f9ad26ed8bff18df75e30c2dfbeae7f71f0b057894c21a64eb52",
    [
        &[
            1709780944, 1059126936, 259714453, 953292472, 1444405196, 1766544504, 1864123753,
            1242054844, 1474268701
        ],
        &[
            1894797967, 1567408581, 1004052023, 1968979051, 220981893, 1529204986, 1616839326,
            2108468172, 1810969064
        ],
        &[
            1077577347, 2035710818, 1491817177, 1509477137, 30067427, 965056625, 1899079146,
            1586016813, 1915774319
        ],
    ]
);
