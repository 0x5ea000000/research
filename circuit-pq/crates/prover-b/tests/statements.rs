//! Prover B's zero-knowledge proofs of the three statements with FRI
//! (spec §12.6, §12.7), through the statement wrappers [`BTransfer`],
//! [`BPol`] and [`BPoq`].
//!
//! - `statements_prove_and_verify`: ZKTransfer, PoL and PoQ in its three
//!   roles prove and verify on the six suites, both extensions of each
//!   field (GL³ and GL⁵; KB⁵ and KB⁸); a changed byte input or output is
//!   rejected. In debug builds only PoL, on the first extension.
//! - `poq_roles_hide_role`: proofs of the three PoQ roles have the same
//!   fixed-length part, and their variable part (the multi-openings) is the
//!   function of the opened leaf sets that §12.3 and §12.4 define,
//!   recomputed from the query indices the verifier draws: the length
//!   depends on the queries alone, never on the role.

mod common;

use common::{fri, params};
use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover_b::encode::elem_bytes;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb8};
use pq_prover_b::iopp::fri::{FriParams, layers};
use pq_prover_b::merkle::MultiOpening;
use pq_prover_b::stark::BParams;
use pq_prover_b::statements::{BPol, BPoq, BTransfer};
use pq_prover_b::transcript::Op;
use pq_prover_b::{Batching, ProofShape};

/// The statements' test configuration: blowup 2, 16 queries, binary folds
/// to a final polynomial of 8 coefficients, input coset leaves off.
fn config<S: Suite>() -> (BParams, FriParams) {
    let mut b = params::<S>(Batching::Independent, 16);
    b.pow.commit = 1;
    (b, fri(1, 3, false))
}

fn prove_all<S: AirSuite, EF: BExt<S::F>>(all: bool)
where
    S::F: TwoAdicField + Ord,
{
    let (b, p) = config::<S>();
    if all {
        let t = BTransfer::<S, EF>::new(b.clone(), p).expect("ZKTransfer configuration");
        let (public, witness) = mutations::transfer::instance::<S>(1, 2, 3);
        let (proof, outputs) = t.prove(&public, &witness).expect("ZKTransfer proof");
        t.verify(&public, &outputs, &proof)
            .expect("ZKTransfer verifies");
        println!(
            "{} k={} transfer: {} bytes",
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

    let pol = BPol::<S, EF>::new(b.clone(), p).expect("PoL configuration");
    let (_, public, witness) = mutations::pol::instance::<S>(1);
    let (proof, outputs) = pol.prove(&public, &witness).expect("PoL proof");
    pol.verify(&public, &outputs, &proof).expect("PoL verifies");
    println!("{} k={} pol: {} bytes", S::NAME, EF::DIMENSION, proof.len());
    let mut changed = public.clone();
    changed.msg[31] ^= 1;
    assert!(pol.verify(&changed, &outputs, &proof).is_err());

    if all {
        let poq = BPoq::<S, EF>::new(b, p).expect("PoQ configuration");
        for (name, role) in ["core", "leader", "pow"]
            .into_iter()
            .zip(mutations::poq::ROLES)
        {
            let (public, witness) = mutations::poq::instance::<S>(1, role);
            let (proof, nullifier) = poq.prove(&public, &witness).expect("PoQ proof");
            poq.verify(&public, &nullifier, &proof)
                .expect("PoQ verifies");
            println!(
                "{} k={} poq-{name}: {} bytes",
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

// ---------------------------------------------------------------------------
// Role hiding.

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

fn sorted(mut v: Vec<usize>) -> Vec<usize> {
    v.sort_unstable();
    v.dedup();
    v
}

fn roles_hide_role<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    // Both input-leaf layouts in release; coset leaves (which open the most
    // points per query) in debug.
    let shapes = if cfg!(debug_assertions) {
        vec![fri(2, 2, true)]
    } else {
        vec![fri(1, 3, false), fri(2, 2, true)]
    };
    for p in shapes {
        let (mut b, _) = config::<S>();
        b.num_queries = 8;
        let poq = BPoq::<S, EF>::new(b.clone(), p).expect("PoQ configuration");
        let prepared = poq.prepared();
        let shape = ProofShape::of(prepared);
        let k = EF::DIMENSION;
        let log_lde = shape.log_committed;
        let log_leaves = log_lde - shape.input_leaf_arity.trailing_zeros() as usize;
        let mut fixed = Vec::new();
        for role in mutations::poq::ROLES {
            let (public, witness) = mutations::poq::instance::<S>(1, role);
            let (proof, nullifier) = poq.prove(&public, &witness).expect("PoQ proof");
            let publics =
                pq_circuit::statements::encoding::poq_public_values::<S>(&public, &nullifier)
                    .expect("encodable");
            let bytes = [&public.k_part_one[..], &public.k_part_two[..]];
            let (result, log) = prepared.verify_logged(&publics, &bytes, &proof);
            result.expect("verifies");
            let queries: Vec<usize> = log
                .iter()
                .filter_map(|op| match op {
                    Op::SampleIndex { index, .. } => Some(*index),
                    _ => None,
                })
                .collect();
            assert_eq!(queries.len(), b.num_queries);
            let parts = prepared.parts(&proof).expect("parts");

            // The input trees: the opened leaves are the query indices.
            let input = sorted(queries.clone());
            let a = shape.input_leaf_arity;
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
            // FRI's layers: each query's index folded down the schedule.
            let mut index: Vec<usize> = queries.clone();
            let mut opened = parts.iopp.openings.iter();
            for layer in layers(log_lde, shape.log_degree, &p) {
                let log_leaves_l = layer.log_height - layer.log_arity;
                let leaf: Vec<usize> = index
                    .iter()
                    .map(|&i| i & ((1 << log_leaves_l) - 1))
                    .collect();
                if layer.committed {
                    let o = opened.next().expect("an opening per committed layer");
                    let set = sorted(leaf.clone());
                    assert_eq!(o.rows.len(), set.len());
                    actual += encoded_len::<S>(o);
                    model += model_len::<S>(
                        &set,
                        log_leaves_l,
                        (1 << layer.log_arity) * k,
                        b.salt_elems,
                        b.cap_height,
                    );
                }
                index = leaf;
            }
            assert!(opened.next().is_none());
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
            "{} {p:?}: fixed-length parts differ across roles: {fixed:?}",
            S::NAME
        );
    }
}

macro_rules! suite {
    ($m:ident, $s:ty, $ef:ty, $ef2:ty) => {
        mod $m {
            use super::*;

            #[test]
            fn statements_prove_and_verify() {
                statements::<$s, $ef, $ef2>();
            }

            #[test]
            fn poq_roles_hide_role() {
                roles_hide_role::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, Gl5);
suite!(gl_rpo, GlRpo, Gl3, Gl5);
suite!(kb_p2, KbP2, Kb5, Kb8);
suite!(kb_rpo, KbRpo, Kb5, Kb8);
suite!(gl_rpo_p2, GlRpoP2, Gl3, Gl5);
suite!(kb_rpo_p2, KbRpoP2, Kb5, Kb8);
