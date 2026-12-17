//! The STIR candidate of prover B (spec §12.8) through the STARK layer
//! (spec §12.6); STIR alone is in `tests/stir.rs`.
//!
//! - `stir_first_fold_two_proves_and_verifies`: PoL with a first fold of
//!   2, later folds of 16 to 64 coefficients, 0 and 1 out-of-domain
//!   samples, on gl-p2 GL³ and kb-p2 KB⁵; its input leaves hold 2 rows and
//!   `n_D = 2·t_0`;
//! - `stir_every_shape_proves`: fold arity 4, 8, 16 × final length 1, 8,
//!   64 × 0, 1, 2 out-of-domain samples × cap height 0, 2, every `t_i = 8`,
//!   on PoL (release; the hash smoke circuit with `t_i = 4` in debug) on
//!   gl-p2 GL³ and kb-p2 KB⁵; the shapes §12.8 refuses are counted (PoL:
//!   36 proven, the 18 to a constant refused, `d_M = 4 ≤ t_{M−1} + s`);
//! - `stir_statements_prove_and_verify`: ZKTransfer, PoL and PoQ in its
//!   three roles, the six suites, both extensions of each field (PoL on
//!   the first extension in debug builds);
//! - `stir_poq_roles_hide_role`: the three PoQ roles' proofs have equal
//!   fixed-length parts, and their multi-openings are the function of the
//!   query indices that §12.3 and §12.4 define;
//! - `stir_same_entropy_same_bytes`, `stir_bytes_identical_across_thread_counts`;
//! - `stir_prover_and_verifier_logs_equal`: equal transcript operations,
//!   both batchings;
//! - `stir_proof_bytes_pinned`: FNV-1a-64 of a fixed-entropy proof of the
//!   hash smoke circuit per suite: a change of STIR's proof bytes fails
//!   here;
//! - `stir_malformed_proofs_rejected`: truncation, a trailing byte, a
//!   flipped bit anywhere: `Err`, never a panic.

mod common;

use common::{
    Instance, entropy, fnv1a64, hash, index_draws, instances, log_degree_of, params, sorted,
    split_draws, stir_fit, stir_fit_first,
};
use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover_b::encode::elem_bytes;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb8};
use pq_prover_b::iopp::stir::{self, Stir, StirParams};
use pq_prover_b::merkle::MultiOpening;
use pq_prover_b::stark::{BParams, Prepared, VerifyError};
use pq_prover_b::statements::{BPol, BPoq, BTransfer};
use pq_prover_b::{Batching, ConfigError, ProofShape};

const BATCHINGS: [Batching; 2] = [Batching::Powers, Batching::Independent];

/// STIR's parameters for `inst`: blowup 2, `batching`, folds of
/// `2^log_folding` to `2^log_final_len` coefficients, `s` out-of-domain
/// samples, `t` queries per round (`stir_fit`).
fn stir_config<S: AirSuite>(
    inst: &Instance<S>,
    batching: Batching,
    log_folding: usize,
    log_final_len: usize,
    s: usize,
    t: usize,
) -> (BParams, StirParams)
where
    S::F: TwoAdicField,
{
    let mut b = params::<S>(batching, t);
    b.pow.commit = 1;
    let log_degree = log_degree_of(&(inst.circuit)());
    let p = stir_fit(&mut b, log_degree, log_folding, log_final_len, s, t);
    (b, p)
}

fn prepare<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    b: BParams,
    p: StirParams,
) -> Prepared<S, EF, Stir>
where
    S::F: TwoAdicField + Ord,
{
    Prepared::new(inst.id, (inst.circuit)(), b, p)
        .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name))
}

/// The smoke configuration: binary-squared folds to 8 coefficients, one
/// out-of-domain sample, 8 queries per round (the hash circuit's masks
/// allow `t_0·k_0 ≤ 125`).
fn smoke<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    batching: Batching,
) -> Prepared<S, EF, Stir>
where
    S::F: TwoAdicField + Ord,
{
    let (b, p) = stir_config(inst, batching, 2, 3, 1, 8);
    prepare::<S, EF>(inst, b, p)
}

fn every_shape<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    // PoL in release, every t_i = 8; the hash smoke circuit in debug with
    // t_i = 4, so that 16-point input leaves fit its masks.
    let (inst, t) = if cfg!(debug_assertions) {
        (hash::<S>(), 4)
    } else {
        let pol = common::statements::<S>().into_iter().nth(1).expect("PoL");
        assert_eq!(pol.name, "pol");
        (pol, 8)
    };
    let log_degree = log_degree_of(&(inst.circuit)());
    let bytes = inst.byte_inputs();
    let (mut proven, mut refused) = (0, 0);
    for log_folding in [2, 3, 4] {
        for log_final_len in [0, 3, 6] {
            for s in [0, 1, 2] {
                for cap in [0, 2] {
                    let m = pq_prover_b::iopp::fri::fold_schedule(
                        log_degree,
                        log_folding,
                        log_final_len,
                    )
                    .len()
                    .saturating_sub(1);
                    let mut b = params::<S>(Batching::Independent, t);
                    b.cap_height = cap;
                    b.pow.commit = 1;
                    let p = common::stir(log_folding, log_final_len, s, vec![t; m]);
                    let prepared =
                        match Prepared::<S, EF, Stir>::new(inst.id, (inst.circuit)(), b, p.clone())
                        {
                            Ok(prepared) => prepared,
                            Err(ConfigError::Iopp(why)) => {
                                println!(
                                    "{} {} {p:?} cap {cap}: refused: {why}",
                                    S::NAME,
                                    inst.name
                                );
                                // The refused shapes are §12.8's: no round,
                                // or t_{i−1} + s ≥ d_i.
                                assert!(
                                    why.contains("t_{i-1} + s") || why.contains("one round"),
                                    "{p:?}: {why}"
                                );
                                if !cfg!(debug_assertions) {
                                    // PoL (T = 2^14): only the shapes to a
                                    // constant end with a d_M of 4.
                                    assert_eq!(log_final_len, 0, "{p:?}: {why}");
                                }
                                refused += 1;
                                continue;
                            }
                            Err(e) => panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name),
                        };
                    let shape = ProofShape::of(&prepared);
                    assert_eq!(shape.input_leaf_arity, 1 << log_folding);
                    assert_eq!(shape.revealed_functionals, t << log_folding);
                    let proof = prepared
                        .prove(&inst.publics, &inst.witness, &bytes)
                        .unwrap_or_else(|e| {
                            panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name)
                        });
                    prepared
                        .verify(&inst.publics, &bytes, &proof)
                        .unwrap_or_else(|e| {
                            panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name)
                        });
                    println!(
                        "{} {} k {} final {} s {s} cap {cap}: {} bytes",
                        S::NAME,
                        inst.name,
                        1 << log_folding,
                        1 << log_final_len,
                        proof.len()
                    );
                    proven += 1;
                }
            }
        }
    }
    println!(
        "{} {} (log T = {log_degree}): {proven} shapes proven, {refused} refused",
        S::NAME,
        inst.name
    );
    assert_eq!(proven + refused, 54);
    if !cfg!(debug_assertions) {
        // PoL has T = 2^14: every shape to a constant (log_final_len = 0)
        // ends with d_M = 4 ≤ t + s and is refused; the 36 others prove.
        assert_eq!(log_degree, 14);
        assert_eq!((proven, refused), (36, 18));
    }
}

/// PoL with a first fold of 2 and later folds of 16 to 64 coefficients
/// (`r = 1, 4, 3`), `s = 0, 1`, 16 queries per round: it proves and
/// verifies, `a = k_0 = 2`, `n_D = 2·t_0`, and every input tree's opened
/// leaf holds 2 rows of the tree's width.
fn first_fold_two<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let pol = common::statements::<S>().into_iter().nth(1).expect("PoL");
    assert_eq!(pol.name, "pol");
    let log_degree = log_degree_of(&(pol.circuit)());
    let bytes = pol.byte_inputs();
    for s in [0, 1] {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        let p = stir_fit_first(&mut b, log_degree, 1, 4, 6, s, 16);
        assert_eq!(
            (p.log_first_folding, p.log_folding, p.ood_samples),
            (1, 4, s)
        );
        let rounds = stir::rounds(log_degree + b.log_blowup, log_degree, &p);
        assert_eq!(
            rounds.iter().map(|r| r.log_fold).collect::<Vec<_>>(),
            vec![1, 4, 3]
        );
        let prepared = prepare::<S, EF>(&pol, b.clone(), p.clone());
        let shape = ProofShape::of(&prepared);
        assert_eq!(shape.input_leaf_arity, 2, "a = k_0");
        assert_eq!(shape.revealed_functionals, 2 * b.num_queries, "t_0·k_0");
        let proof = prepared
            .prove(&pol.publics, &pol.witness, &bytes)
            .unwrap_or_else(|e| panic!("{} s {s}: {e}", S::NAME));
        prepared
            .verify(&pol.publics, &bytes, &proof)
            .unwrap_or_else(|e| panic!("{} s {s}: {e}", S::NAME));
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
                o.rows.iter().all(|r| r.len() == 2 * width),
                "{} s {s}: an input leaf of another height than 2",
                S::NAME
            );
        }
        let mut tampered = proof.clone();
        let last = tampered.len() - 1;
        tampered[last / 2] ^= 0x10;
        assert!(prepared.verify(&pol.publics, &bytes, &tampered).is_err());
        println!(
            "{} {} k_0 2, k 16, final 64, s {s}: {} bytes",
            S::NAME,
            pol.name,
            proof.len()
        );
    }
}

#[test]
fn stir_first_fold_two_proves_and_verifies() {
    first_fold_two::<GlP2, Gl3>();
    first_fold_two::<KbP2, Kb5>();
}

#[test]
fn stir_every_shape_proves_gl_p2() {
    every_shape::<GlP2, Gl3>();
}

#[test]
fn stir_every_shape_proves_kb_p2() {
    every_shape::<KbP2, Kb5>();
}

/// The statements' configuration: main-shape folds of 16 to 8
/// coefficients, one out-of-domain sample, 16 queries per round.
fn statement_config<S: AirSuite>(circuit: &pq_circuit::Circuit<S>) -> (BParams, StirParams)
where
    S::F: TwoAdicField,
{
    let mut b = params::<S>(Batching::Independent, 16);
    b.pow.commit = 1;
    let p = stir_fit(&mut b, log_degree_of(circuit), 4, 3, 1, 16);
    (b, p)
}

fn prove_all<S: AirSuite, EF: BExt<S::F>>(all: bool)
where
    S::F: TwoAdicField + Ord,
{
    use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
    if all {
        let (b, p) = statement_config(&transfer_circuit::<S>());
        let t = BTransfer::<S, EF, Stir>::new(b, p).expect("ZKTransfer configuration");
        let (public, witness) = mutations::transfer::instance::<S>(1, 2, 3);
        let (proof, outputs) = t.prove(&public, &witness).expect("ZKTransfer proof");
        t.verify(&public, &outputs, &proof)
            .expect("ZKTransfer verifies");
        println!(
            "{} k={} stir transfer: {} bytes",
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
    let pol = BPol::<S, EF, Stir>::new(b, p).expect("PoL configuration");
    let (_, public, witness) = mutations::pol::instance::<S>(1);
    let (proof, outputs) = pol.prove(&public, &witness).expect("PoL proof");
    pol.verify(&public, &outputs, &proof).expect("PoL verifies");
    println!(
        "{} k={} stir pol: {} bytes",
        S::NAME,
        EF::DIMENSION,
        proof.len()
    );
    let mut changed = public.clone();
    changed.msg[31] ^= 1;
    assert!(pol.verify(&changed, &outputs, &proof).is_err());

    if all {
        let (b, p) = statement_config(&poq_circuit::<S>());
        let poq = BPoq::<S, EF, Stir>::new(b, p).expect("PoQ configuration");
        for (name, role) in ["core", "leader", "pow"]
            .into_iter()
            .zip(mutations::poq::ROLES)
        {
            let (public, witness) = mutations::poq::instance::<S>(1, role);
            let (proof, nullifier) = poq.prove(&public, &witness).expect("PoQ proof");
            poq.verify(&public, &nullifier, &proof)
                .expect("PoQ verifies");
            println!(
                "{} k={} stir poq-{name}: {} bytes",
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

/// Both extensions of the field, every statement (release); PoL on the
/// first extension (debug).
fn statements<S: AirSuite, EF1: BExt<S::F>, EF2: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let release = !cfg!(debug_assertions);
    prove_all::<S, EF1>(release);
    if release {
        prove_all::<S, EF2>(true);
    }
}

/// The bytes of a LEB128 length.
fn leb_len(mut n: usize) -> usize {
    let mut bytes = 1;
    while n >= 0x80 {
        n >>= 7;
        bytes += 1;
    }
    bytes
}

/// The encoded length of a multi-opening (§12.4).
fn encoded_len<S: Suite>(o: &MultiOpening<S>) -> usize {
    let eb = elem_bytes::<S::F>();
    let contents: usize = o
        .rows
        .iter()
        .zip(o.salts.iter().map(Vec::len).chain(core::iter::repeat(0)))
        .map(|(r, s)| r.len() + s)
        .sum();
    leb_len(o.rows.len())
        + contents * eb
        + leb_len(o.siblings.len())
        + o.siblings.len() * S::DIGEST_LEN * eb
}

/// The §12.3 sibling count of the sorted, deduplicated leaf set `leaves` in
/// a tree of `2^log_leaves` leaves below a cap of height `cap`.
fn siblings(leaves: &[usize], log_leaves: usize, cap: usize) -> usize {
    let mut path = leaves.to_vec();
    let mut count = 0;
    for _ in 0..log_leaves - cap.min(log_leaves) {
        let mut next = Vec::new();
        let mut k = 0;
        while k < path.len() {
            let i = path[k];
            if i.is_multiple_of(2) && path.get(k + 1) == Some(&(i + 1)) {
                k += 2;
            } else {
                count += 1;
                k += 1;
            }
            next.push(i >> 1);
        }
        next.dedup();
        path = next;
    }
    count
}

/// The encoded length of an opening of `leaves` (sorted, deduplicated) in a
/// tree of `2^log_leaves` leaves of `leaf_len` elements plus `salt` salt
/// elements, below a cap of height `cap`.
fn model_len<S: Suite>(
    leaves: &[usize],
    log_leaves: usize,
    leaf_len: usize,
    salt: usize,
    cap: usize,
) -> usize {
    let eb = elem_bytes::<S::F>();
    let sib = siblings(leaves, log_leaves, cap);
    leb_len(leaves.len())
        + leaves.len() * (leaf_len + salt) * eb
        + leb_len(sib)
        + sib * S::DIGEST_LEN * eb
}

fn roles_hide_role<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (mut b, p) = statement_config(&pq_circuit::statements::poq::poq_circuit::<S>());
    // Fewer input queries, so that some repeat in neither or all roles.
    b.num_queries = 8;
    let poq = BPoq::<S, EF, Stir>::new(b.clone(), p.clone()).expect("PoQ configuration");
    let prepared = poq.prepared();
    let shape = ProofShape::of(prepared);
    let k = EF::DIMENSION;
    let log_lde = shape.log_committed;
    let a = shape.input_leaf_arity;
    let log_leaves = log_lde - a.trailing_zeros() as usize;
    let rounds = stir::rounds(log_lde, shape.log_degree, &p);
    let mut fixed = Vec::new();
    for role in mutations::poq::ROLES {
        let (public, witness) = mutations::poq::instance::<S>(1, role);
        let (proof, nullifier) = poq.prove(&public, &witness).expect("PoQ proof");
        let publics = pq_circuit::statements::encoding::poq_public_values::<S>(&public, &nullifier)
            .expect("encodable");
        let bytes = [&public.k_part_one[..], &public.k_part_two[..]];
        let (result, log) = prepared.verify_logged(&publics, &bytes, &proof);
        result.expect("verifies");
        let draws = split_draws(&b, &p, &index_draws(&log));
        let parts = prepared.parts(&proof).expect("parts");

        // The input trees: opened at round 1's shift indices.
        let input = sorted(draws[0].iter().map(|&(_, j)| j).collect());
        let mut model = 0;
        let mut actual = 0;
        let trees: [(Option<&MultiOpening<S>>, usize, usize); 4] = [
            (parts.prep.as_ref(), shape.prep_width, 0),
            (Some(&parts.round1), shape.widths[0], b.salt_elems),
            (parts.aux.as_ref(), shape.aux_ext_cols * k, b.salt_elems),
            (
                Some(&parts.quotient),
                *shape.widths.last().expect("quotient"),
                b.salt_elems,
            ),
        ];
        for (o, width, salt) in trees {
            if let Some(o) = o {
                assert_eq!(o.rows.len(), input.len());
                actual += encoded_len::<S>(o);
                model += model_len::<S>(&input, log_leaves, a * width, salt, b.cap_height);
            }
        }
        // Round i's tree: opened at round i + 1's indices (the final ones
        // for i = M).
        assert_eq!(parts.iopp.openings.len(), rounds.len() - 1);
        for (i, o) in parts.iopp.openings.iter().enumerate() {
            let r = rounds[i + 1];
            let set = sorted(draws[i + 1].iter().map(|&(_, j)| j).collect());
            assert_eq!(o.rows.len(), set.len());
            actual += encoded_len::<S>(o);
            model += model_len::<S>(
                &set,
                r.log_leaves(),
                (1 << r.log_fold) * k,
                b.salt_elems,
                b.cap_height,
            );
        }
        assert_eq!(
            actual,
            model,
            "{} {role:?}: the openings' length is not the function of the queries",
            S::NAME
        );
        fixed.push(proof.len() - actual);
    }
    assert!(
        fixed.windows(2).all(|w| w[0] == w[1]),
        "{}: fixed-length parts differ across roles: {fixed:?}",
        S::NAME
    );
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
        let (b, p) = stir_config(&inst, Batching::Independent, 3, 2, 1, 8);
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
        assert_eq!(run(1), run(16), "{} {}", S::NAME, inst.name);
    }
}

fn logs_equal<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        for batching in BATCHINGS {
            let (mut b, p) = stir_config(&inst, batching, 2, 1, 1, 6);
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

macro_rules! suite {
    ($m:ident, $s:ty, $ef:ty, $ef2:ty, $pin:expr) => {
        mod $m {
            use super::*;

            #[test]
            fn stir_statements_prove_and_verify() {
                statements::<$s, $ef, $ef2>();
            }

            #[test]
            fn stir_poq_roles_hide_role() {
                roles_hide_role::<$s, $ef>();
            }

            #[test]
            fn stir_same_entropy_same_bytes() {
                same_entropy::<$s, $ef>();
            }

            #[test]
            fn stir_bytes_identical_across_thread_counts() {
                thread_counts::<$s, $ef>();
            }

            #[test]
            fn stir_prover_and_verifier_logs_equal() {
                logs_equal::<$s, $ef>();
            }

            #[test]
            fn stir_proof_bytes_pinned() {
                pinned::<$s, $ef>($pin);
            }

            #[test]
            fn stir_malformed_proofs_rejected() {
                malformed::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, Gl5, 0x771e_50db_c835_f045);
suite!(gl_rpo, GlRpo, Gl3, Gl5, 0x2a4d_5ebe_1574_20c9);
suite!(kb_p2, KbP2, Kb5, Kb8, 0x4c36_5087_4ef1_5ac0);
suite!(kb_rpo, KbRpo, Kb5, Kb8, 0x2691_0875_bcef_d403);
suite!(gl_rpo_p2, GlRpoP2, Gl3, Gl5, 0x27f7_12e2_4984_3aa2);
suite!(kb_rpo_p2, KbRpoP2, Kb5, Kb8, 0x69dd_050d_7659_e646);
