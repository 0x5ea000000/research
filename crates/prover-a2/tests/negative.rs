//! A2's verifier rejects (spec §2.6 N6, §13.4, §13.6), each time for the
//! reason the mutation calls for, on the six suites.
//!
//! - `honest_proof_rejected_with_other_inputs`: an honest proof verifies,
//!   and is rejected with any one public value changed, another count of
//!   public values, another statement ID, suite or extension, any one field
//!   of the configuration changed, a byte input changed, shorter, longer or
//!   missing, another key, or a preprocessed cap sent with the proof.
//! - `each_part_rejected_at_its_check`: one value of every part of the
//!   proof changed; the caps and the values the constraints read fail the
//!   constraints at `ζ`, what the query indices depend on and the input
//!   leaves fail the input openings, FRI's sibling values the final
//!   polynomial, FRI's salts and sibling digests the layer openings.
//! - `repeated_queries_must_agree`: two queries of one leaf with different
//!   rows or salts.
//! - `witness_rejected_at_its_site`: each proof-of-work witness changed,
//!   and a witness other than `0` at a site of `0` bits.
//! - `bad_zeta_rejected`: `ζ = 0`, `ζ ∈ H′`, `ζ ∈ K`.
//! - `decoder_rejects`: truncated and padded proofs, counts that are too
//!   large, not minimal or above 64 bits, non-canonical elements, another
//!   number of roots in a cap.
//! - `cheating_prover_rejected`: a trace that does not satisfy the
//!   constraints, with a low-degree quotient that is wrong at `ζ`, and with
//!   a false claim that makes the constraints hold at `ζ`. The same provers
//!   on an honest trace make proofs that verify.
//! - `next_row_violations_rejected`: traces of the Merkle path circuits of 3
//!   and 4 levels that violate a constraint on the next row, an accumulator
//!   not linked to the digest below or a path bit not held over its
//!   permutation, fail the constraints at `ζ`: in zero knowledge the next row
//!   is opened at `ζ·g`, `g` of order `|H|`, not `|H′|`. In a few of them the
//!   wire bus is unbalanced too: the last level changed under the honest
//!   root, and the bit not held where its port reads the permutation's first
//!   row. An honest trace of each of the two circuits verifies.
//!
//! The proofs are made without proof of work, except where the witnesses
//! are tested: a changed transcript then passes no check by chance. Release
//! builds add ZKTransfer, PoL and PoQ in its three roles to the first test.

mod common;

use std::sync::Arc;

use common::{
    Gl3, Gl5, Instance, Kb5, Kb8, bound_instances, entropy, for_each_suite, gate, hash, params,
    params_without_grinding, slices,
};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_merkle_tree::{MerkleTreeError, PrunedProofError};
use pq_circuit::Trace;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite, path_root};
use pq_prover::StatementId;
use pq_prover_a2::decode::decode;
use pq_prover_a2::encode::{A2Proof, encode};
use pq_prover_a2::testing::{BadZeta, Cheat, Faults};
use pq_prover_a2::{
    A2Config, A2Params, A2VerifierKey, GlA2Config, KbA2Config, Refusal, VerifyError,
};
use pq_prover_b::encode::{DecodeError, Writer, elem_bytes};

/// Asserts that a verification was rejected with the given error.
macro_rules! rejected {
    ($result:expr, $error:pat, $($what:tt)+) => {
        match $result {
            Err($error) => {}
            other => panic!("{}: {other:?}", format!($($what)+)),
        }
    };
}

/// A changed field's name, the changed parameters, and whether an error is
/// the expected one.
type Changed = (&'static str, A2Params, Reason);
type Reason = fn(&VerifyError) -> bool;

/// The parameters one field away from `p`, and how a proof made under `p`
/// (without proof of work) is rejected under them: at decoding if the field
/// changes the proof's shape, else by the constraints, the transcript being
/// another one, or by a witness that is `0` at a site that now asks for
/// work.
fn changed_params(p: &A2Params) -> Vec<Changed> {
    let shape: Reason = |e| matches!(e, VerifyError::Decode(_));
    let bound: Reason = |e| matches!(e, VerifyError::Constraints);
    let mut out: Vec<Changed> = Vec::new();
    let mut with = |name, reason, f: &dyn Fn(&mut A2Params)| {
        let mut p = *p;
        f(&mut p);
        out.push((name, p, reason));
    };
    with("log_blowup + 1", bound, &|p| p.log_blowup += 1);
    with("num_queries + 1", shape, &|p| p.num_queries += 1);
    with("num_queries - 1", shape, &|p| p.num_queries -= 1);
    with(
        "pow_lookup + 1",
        |e| matches!(e, VerifyError::Pow("lookup") | VerifyError::Constraints),
        &|p| p.grinding.lookup += 1,
    );
    with(
        "pow_ood + 1",
        |e| matches!(e, VerifyError::Pow("ood") | VerifyError::Constraints),
        &|p| p.grinding.ood += 1,
    );
    with("pow_batch + 1", bound, &|p| p.grinding.batch += 1);
    with("pow_commit + 1", bound, &|p| {
        p.grinding.commit_per_round += 1
    });
    with("pow_query + 1", bound, &|p| p.grinding.query += 1);
    with("log_arity + 1", shape, &|p| p.log_arity += 1);
    with("log_arity - 1", shape, &|p| p.log_arity -= 1);
    with("log_final_len + 1", shape, &|p| p.log_final_len += 1);
    with("log_final_len - 1", shape, &|p| p.log_final_len -= 1);
    with("cap_height + 1", shape, &|p| p.cap_height += 1);
    with("cap_height - 1", shape, &|p| p.cap_height -= 1);
    out
}

/// The unsigned LEB128 encoding of `n`.
fn leb128(mut n: u64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let group = (n & 0x7f) as u8;
        n >>= 7;
        if n == 0 {
            out.push(group);
            return out;
        }
        out.push(group | 0x80);
    }
}

macro_rules! suite_tests {
    ($m:ident, $s:ident, $cfg:ident, $d:literal, $ef:ty, $ef2:ty, $s2:ident) => {
        mod $m {
            use super::*;

            type S = $s;
            type F = <S as Suite>::F;
            type EF = $ef;
            const K: usize = <EF as BasedVectorSpace<F>>::DIMENSION;
            type Cfg = $cfg<S, EF>;
            type Proof = A2Proof<F, EF, $d>;

            /// A configuration with its verifier key and an honest proof of
            /// an instance.
            struct Setup {
                inst: Instance<S>,
                cfg: Cfg,
                key: A2VerifierKey<F, $d>,
                bytes: Vec<u8>,
            }

            impl Setup {
                fn new(inst: Instance<S>, params: A2Params) -> Self {
                    Self::cheating(inst, params, &Faults::default())
                }

                fn cheating(inst: Instance<S>, params: A2Params, faults: &Faults) -> Self {
                    let cfg: Cfg =
                        A2Config::new(inst.id, (inst.circuit)(), params).expect("accepted");
                    let key = cfg.setup();
                    let (proven, _) = cfg
                        .prove_traced(
                            &key,
                            &inst.publics,
                            &inst.witness,
                            &inst.byte_inputs(),
                            entropy(11),
                            faults,
                        )
                        .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name));
                    Self {
                        key: key.verifier_key(),
                        inst,
                        cfg,
                        bytes: proven.bytes,
                    }
                }

                fn verify(&self, bytes: &[u8]) -> Result<(), VerifyError> {
                    self.cfg.verify(
                        &self.key,
                        &self.inst.publics,
                        &self.inst.byte_inputs(),
                        bytes,
                    )
                }

                fn proof(&self) -> Proof {
                    decode::<S, EF, $d>(&self.bytes, &self.cfg.proof_shape()).expect("decode")
                }

                /// Verifies the proof changed by `f`, which must change it.
                fn mutated(&self, f: impl FnOnce(&mut Proof)) -> Result<(), VerifyError> {
                    let mut proof = self.proof();
                    f(&mut proof);
                    let bytes = encode::<S, EF, $d>(&proof);
                    assert_ne!(bytes, self.bytes, "the mutation changes the proof");
                    self.verify(&bytes)
                }
            }

            #[test]
            fn honest_proof_rejected_with_other_inputs() {
                for inst in bound_instances::<S>() {
                    let name = format!("{} {}", S::NAME, inst.name);
                    let base = params_without_grinding::<S, EF>();
                    let s = Setup::new(inst, base);
                    let (cfg, key, inst, proof) = (&s.cfg, &s.key, &s.inst, &s.bytes);
                    let inputs = inst.byte_inputs();
                    s.verify(proof).expect("the honest proof");

                    // Each public value changed, in turn; one missing, one more.
                    for i in 0..inst.publics.len() {
                        let mut publics = inst.publics.clone();
                        publics[i] += F::ONE;
                        rejected!(
                            cfg.verify(key, &publics, &inputs, proof),
                            VerifyError::Constraints,
                            "{name}: public value {i}"
                        );
                    }
                    let mut publics = inst.publics.clone();
                    publics.push(F::ZERO);
                    for publics in [&publics[..], &publics[..publics.len() - 2], &[]] {
                        rejected!(
                            cfg.verify(key, publics, &inputs, proof),
                            VerifyError::Publics { .. },
                            "{name}: {} public values",
                            publics.len()
                        );
                    }

                    // Another statement ID: the same circuit and byte lengths.
                    let other = StatementId::new("logos-pq/test/other/v1", inst.id.byte_lengths());
                    let other: Cfg =
                        A2Config::new(other, (inst.circuit)(), base).expect("accepted");
                    rejected!(
                        other.verify(&other.setup().verifier_key(), &inst.publics, &inputs, proof),
                        VerifyError::Constraints,
                        "{name}: another statement"
                    );

                    // Another suite of the field: its own honest instance of
                    // the statement. Its circuit, and so where the proof
                    // fails, may differ.
                    let inst2 = bound_instances::<$s2>()
                        .into_iter()
                        .find(|i| i.name == inst.name)
                        .expect("the same statement");
                    let other: $cfg<$s2, EF> =
                        A2Config::new(inst2.id, (inst2.circuit)(), base).expect("accepted");
                    rejected!(
                        other.verify(
                            &other.setup().verifier_key(),
                            &inst2.publics,
                            &inst2.byte_inputs(),
                            proof
                        ),
                        VerifyError::Constraints | VerifyError::Decode(_),
                        "{name}: suite {}",
                        <$s2>::NAME
                    );

                    // Each field of the configuration.
                    let other: $cfg<S, $ef2> = A2Config::new(
                        inst.id,
                        (inst.circuit)(),
                        params_without_grinding::<S, $ef2>(),
                    )
                    .expect("accepted");
                    rejected!(
                        other.verify(&other.setup().verifier_key(), &inst.publics, &inputs, proof),
                        VerifyError::Decode(_),
                        "{name}: the other extension"
                    );
                    for (field, changed, reason) in changed_params(&base) {
                        let other: Cfg = A2Config::new(inst.id, (inst.circuit)(), changed)
                            .unwrap_or_else(|e| panic!("{name}: {field}: {e}"));
                        match other.verify(
                            &other.setup().verifier_key(),
                            &inst.publics,
                            &inputs,
                            proof,
                        ) {
                            Err(e) if reason(&e) => {}
                            r => panic!("{name}: {field}: {r:?}"),
                        }
                    }
                    for salt_elems in [base.salt_elems - 1, base.salt_elems + 1] {
                        let changed = A2Params { salt_elems, ..base };
                        assert!(matches!(
                            Cfg::new(inst.id, (inst.circuit)(), changed).err(),
                            Some(Refusal::SaltRule { .. } | Refusal::SaltElems { .. })
                        ));
                    }

                    // Each byte input changed, a byte shorter, a byte longer;
                    // one missing.
                    for i in 0..inst.bytes.len() {
                        for at in [0, inst.bytes[i].len() - 1] {
                            let mut bytes = inst.bytes.clone();
                            bytes[i][at] ^= 1;
                            rejected!(
                                cfg.verify(key, &inst.publics, &slices(&bytes), proof),
                                VerifyError::Constraints,
                                "{name}: byte input {i}, byte {at}"
                            );
                        }
                        let mut shorter = inst.bytes.clone();
                        shorter[i].pop();
                        let mut longer = inst.bytes.clone();
                        longer[i].push(0);
                        for bytes in [shorter, longer] {
                            rejected!(
                                cfg.verify(key, &inst.publics, &slices(&bytes), proof),
                                VerifyError::ByteInputs(_),
                                "{name}: byte input {i} of {} bytes",
                                bytes[i].len()
                            );
                        }
                    }
                    rejected!(
                        cfg.verify(key, &inst.publics, &inputs[1..], proof),
                        VerifyError::ByteInputs(_),
                        "{name}: a byte input missing"
                    );

                    // Another key: its digest, its preprocessed cap, none.
                    let mut other = key.clone();
                    other.digest.0[0] += F::ONE;
                    rejected!(
                        cfg.verify(&other, &inst.publics, &inputs, proof),
                        VerifyError::Constraints,
                        "{name}: another circuit digest"
                    );
                    let prep = key.prep_cap.as_ref().expect("preprocessed columns");
                    let mut roots = prep.roots().to_vec();
                    roots[0][0] += F::ONE;
                    let mut other = key.clone();
                    other.prep_cap = Some(roots.into());
                    rejected!(
                        cfg.verify(&other, &inst.publics, &inputs, proof),
                        VerifyError::Constraints,
                        "{name}: another preprocessed cap"
                    );
                    let mut other = key.clone();
                    other.prep_cap = None;
                    rejected!(
                        cfg.verify(&other, &inst.publics, &inputs, proof),
                        VerifyError::Key,
                        "{name}: no preprocessed cap"
                    );
                    for len in [0, $d - 1, $d + 1] {
                        let mut other = key.clone();
                        other.digest.0.resize(len, F::ZERO);
                        rejected!(
                            cfg.verify(&other, &inst.publics, &inputs, proof),
                            VerifyError::Key,
                            "{name}: a circuit digest of {len} elements"
                        );
                    }

                    // A preprocessed cap sent with the proof: the verifier
                    // reads its key's only.
                    let mut w = Writer::<S>::new();
                    prep.roots().iter().for_each(|d| w.elems(d));
                    let cap = w.finish();
                    for at in [0, cap.len(), proof.len()] {
                        let with_cap = [&proof[..at], &cap, &proof[at..]].concat();
                        rejected!(
                            s.verify(&with_cap),
                            VerifyError::Decode(_),
                            "{name}: a preprocessed cap at byte {at}"
                        );
                    }
                    rejected!(
                        s.verify(&[&cap[..], &proof[cap.len()..]].concat()),
                        VerifyError::Constraints,
                        "{name}: the preprocessed cap as the main cap"
                    );

                    s.verify(proof).expect("the honest proof, still");
                }
            }

            #[test]
            fn each_part_rejected_at_its_check() {
                let s = Setup::new(hash::<S>(), params_without_grinding::<S, EF>());
                let dims = s.cfg.dims().clone();
                let proof = s.proof();
                let name = S::NAME;
                let last = (1usize << dims.cap_height) - 1;

                // The caps of steps 3, 5 and 7: every later challenge changes.
                for i in [0, last] {
                    for (cap, r) in [
                        ("main", s.mutated(|p| p.main_cap[i][$d - 1] += F::ONE)),
                        (
                            "LogUp",
                            s.mutated(|p| p.logup_cap.as_mut().expect("a bus")[i][0] += F::ONE),
                        ),
                        ("quotient", s.mutated(|p| p.quotient_cap[i][0] += F::ONE)),
                    ] {
                        rejected!(r, VerifyError::Constraints, "{name}: {cap} cap, root {i}");
                    }
                }

                // The opened values. The chunks' are all in q(ζ); the
                // randomizer's are in no constraint, and change α and the
                // queries; a trace column's next value may be in none.
                let trees = proof.opened.len();
                assert_eq!(trees, 4, "preprocessed, main, LogUp, quotient");
                for tree in 0..trees {
                    for point in 0..proof.opened[tree].len() {
                        let mut constrained = 0;
                        let width = proof.opened[tree][point].len();
                        for column in 0..width {
                            let r = s.mutated(|p| p.opened[tree][point][column] += EF::ONE);
                            let what =
                                format!("{name}: tree {tree}, point {point}, column {column}");
                            if tree == 3 {
                                if column < dims.chunks * K {
                                    rejected!(r, VerifyError::Constraints, "{what}");
                                } else {
                                    rejected!(r, VerifyError::InputOpening(_), "{what}");
                                }
                                continue;
                            }
                            match r {
                                Err(VerifyError::Constraints) => constrained += 1,
                                Err(VerifyError::InputOpening(_)) => {}
                                r => panic!("{what}: {r:?}"),
                            }
                        }
                        assert!(tree == 3 || constrained > 0, "{name}: tree {tree}");
                    }
                }

                // FRI's messages before the queries: other query indices.
                for round in 0..proof.layer_caps.len() {
                    rejected!(
                        s.mutated(|p| p.layer_caps[round][0][0] += F::ONE),
                        VerifyError::InputOpening(_),
                        "{name}: layer cap {round}"
                    );
                }
                for i in 0..proof.final_poly.len() {
                    rejected!(
                        s.mutated(|p| p.final_poly[i] += EF::ONE),
                        VerifyError::InputOpening(_),
                        "{name}: final coefficient {i}"
                    );
                }

                // The input trees' openings: the row, the salt, the siblings.
                for tree in 0..trees {
                    let o = &proof.input_openings[tree];
                    for query in 0..o.rows.len() {
                        for column in [0, o.rows[query].len() - 1] {
                            rejected!(
                                s.mutated(|p| {
                                    p.input_openings[tree].rows[query][column] += F::ONE
                                }),
                                VerifyError::InputOpening(_),
                                "{name}: tree {tree}, query {query}, column {column}"
                            );
                        }
                        rejected!(
                            s.mutated(|p| p.input_openings[tree].salts[query][0] += F::ONE),
                            VerifyError::InputOpening(_),
                            "{name}: tree {tree}, query {query}, salt"
                        );
                    }
                    for sibling in [0, o.siblings.len() - 1] {
                        rejected!(
                            s.mutated(|p| {
                                p.input_openings[tree].siblings[sibling][0] += F::ONE
                            }),
                            VerifyError::InputOpening(MerkleTreeError::CapMismatch),
                            "{name}: tree {tree}, sibling {sibling}"
                        );
                    }
                    for (what, r) in [
                        (
                            "fewer",
                            s.mutated(|p| {
                                p.input_openings[tree].siblings.pop();
                            }),
                        ),
                        (
                            "more",
                            s.mutated(|p| p.input_openings[tree].siblings.push([F::ZERO; $d])),
                        ),
                    ] {
                        rejected!(
                            r,
                            VerifyError::InputOpening(MerkleTreeError::MalformedPrunedProof(
                                PrunedProofError::SiblingCountMismatch { .. }
                            )),
                            "{name}: tree {tree}, one sibling {what}"
                        );
                    }
                }

                // FRI's layer openings. A sibling value enters the fold,
                // whose end is compared first.
                for (round, o) in proof.layer_openings.iter().enumerate() {
                    for query in 0..o.values.len() {
                        for i in 0..o.values[query].len() {
                            rejected!(
                                s.mutated(|p| {
                                    p.layer_openings[round].values[query][i] += EF::ONE
                                }),
                                VerifyError::FinalPoly,
                                "{name}: round {round}, query {query}, sibling value {i}"
                            );
                        }
                        rejected!(
                            s.mutated(|p| p.layer_openings[round].salts[query][0] += F::ONE),
                            VerifyError::LayerOpening(_),
                            "{name}: round {round}, query {query}, salt"
                        );
                    }
                    if !o.siblings.is_empty() {
                        rejected!(
                            s.mutated(|p| p.layer_openings[round].siblings[0][0] += F::ONE),
                            VerifyError::LayerOpening(MerkleTreeError::CapMismatch),
                            "{name}: round {round}, sibling"
                        );
                        rejected!(
                            s.mutated(|p| {
                                p.layer_openings[round].siblings.pop();
                            }),
                            VerifyError::LayerOpening(MerkleTreeError::MalformedPrunedProof(
                                PrunedProofError::SiblingCountMismatch { .. }
                            )),
                            "{name}: round {round}, one sibling fewer"
                        );
                    }
                }
            }

            #[test]
            fn repeated_queries_must_agree() {
                // The most queries the masks allow on the gate circuit's 256
                // rows: some repeat among the 2^10 leaves.
                let p = A2Params {
                    num_queries: 128 - K,
                    ..params_without_grinding::<S, EF>()
                };
                let s = Setup::new(gate::<S>(3), p);
                s.verify(&s.bytes).expect("the honest proof");
                let proof = s.proof();
                let repeated = |salts: &[Vec<F>]| {
                    (0..salts.len())
                        .flat_map(|j| (0..j).map(move |i| (i, j)))
                        .find(|&(i, j)| salts[i] == salts[j])
                        .expect("a repeated query")
                };
                for tree in 0..proof.input_openings.len() {
                    let (i, j) = repeated(&proof.input_openings[tree].salts);
                    assert_eq!(
                        proof.input_openings[tree].rows[i],
                        proof.input_openings[tree].rows[j]
                    );
                    for query in [i, j] {
                        for r in [
                            s.mutated(|p| p.input_openings[tree].rows[query][0] += F::ONE),
                            s.mutated(|p| p.input_openings[tree].salts[query][0] += F::ONE),
                        ] {
                            rejected!(
                                r,
                                VerifyError::InputOpening(MerkleTreeError::MalformedPrunedProof(
                                    PrunedProofError::InconsistentDuplicateOpenings { .. }
                                )),
                                "{}: tree {tree}, query {query}",
                                S::NAME
                            );
                        }
                    }
                }
                for round in 0..proof.layer_openings.len() {
                    let (_, j) = repeated(&proof.layer_openings[round].salts);
                    rejected!(
                        s.mutated(|p| p.layer_openings[round].salts[j][0] += F::ONE),
                        VerifyError::LayerOpening(MerkleTreeError::MalformedPrunedProof(
                            PrunedProofError::InconsistentDuplicateOpenings { .. }
                        )),
                        "{}: round {round}, query {j}",
                        S::NAME
                    );
                }
            }

            /// The witness of each site: its site's name and its place.
            fn sites(rounds: usize) -> Vec<(&'static str, Box<dyn Fn(&mut Proof) -> &mut F>)> {
                let mut out: Vec<(&'static str, Box<dyn Fn(&mut Proof) -> &mut F>)> = vec![
                    ("lookup", Box::new(|p| &mut p.lookup_witness)),
                    ("ood", Box::new(|p| &mut p.ood_witness)),
                    ("batch", Box::new(|p| &mut p.batch_witness)),
                    ("query", Box::new(|p| &mut p.query_witness)),
                ];
                for round in 0..rounds {
                    out.push(("commit", Box::new(move |p| &mut p.commit_witnesses[round])));
                }
                out
            }

            #[test]
            fn witness_rejected_at_its_site() {
                // No work asked for: only 0 is a witness.
                let s = Setup::new(gate::<S>(3), params_without_grinding::<S, EF>());
                let rounds = s.proof().layer_caps.len();
                for (site, at) in sites(rounds) {
                    match s.mutated(|p| *at(p) = F::ONE) {
                        Err(VerifyError::Pow(got)) if got == site => {}
                        r => panic!("{}: {site} at 0 bits: {r:?}", S::NAME),
                    }
                }
                // Work asked for (1 to 3 bits): another witness is another
                // transcript, rejected later if it passes its site's check.
                let s = Setup::new(gate::<S>(3), params::<S, EF>());
                s.verify(&s.bytes).expect("the honest proof");
                for (site, at) in sites(rounds) {
                    let mut at_site = 0;
                    for delta in 1..=32 {
                        match s.mutated(|p| *at(p) += F::from_u64(delta)) {
                            Err(VerifyError::Pow(got)) => at_site += usize::from(got == site),
                            Err(_) => {}
                            Ok(()) => panic!("{}: {site} + {delta}: accepted", S::NAME),
                        }
                    }
                    assert!(at_site > 0, "{}: {site} never checked", S::NAME);
                }
            }

            #[test]
            fn bad_zeta_rejected() {
                let s = Setup::new(gate::<S>(3), params::<S, EF>());
                for zeta in [BadZeta::Zero, BadZeta::TraceDomain, BadZeta::LdeCoset] {
                    rejected!(
                        s.cfg.verify_with_bad_zeta(
                            &s.key,
                            &s.inst.publics,
                            &s.inst.byte_inputs(),
                            &s.bytes,
                            zeta
                        ),
                        VerifyError::Zeta,
                        "{}: {zeta:?}",
                        S::NAME
                    );
                }
            }

            #[test]
            fn decoder_rejects() {
                let s = Setup::new(hash::<S>(), params::<S, EF>());
                let shape = s.cfg.proof_shape();
                let (proof, bytes) = (s.proof(), &s.bytes);
                let eb = elem_bytes::<F>();
                let digest = $d * eb;
                let name = S::NAME;
                let decode_error = |bytes: &[u8]| match s.verify(bytes) {
                    Err(VerifyError::Decode(e)) => e,
                    r => panic!("{name}: {r:?}"),
                };

                // Truncated, at every length in debug steps; padded.
                for len in (0..bytes.len()).step_by(37).chain([bytes.len() - 1]) {
                    assert_eq!(decode_error(&bytes[..len]), DecodeError::Eof, "{len} bytes");
                }
                for tail in [&[0u8][..], &[0xff], &vec![0; eb], bytes] {
                    assert_eq!(
                        decode_error(&[&bytes[..], tail].concat()),
                        DecodeError::TrailingBytes
                    );
                }

                // The first sibling count: after the fixed-length items and the
                // first input tree's rows and salts.
                let exts: usize = shape.trees.iter().map(|t| t.points * t.width).sum();
                let layer_caps: usize = shape.layers.iter().map(|l| l.cap).sum();
                let fixed = (3 * shape.input_cap + layer_caps) * digest
                    + (exts + shape.final_len) * K * eb
                    + (4 + shape.layers.len()) * eb;
                let count_at =
                    fixed + shape.num_queries * (shape.trees[0].width + shape.salt_elems) * eb;
                let count = proof.input_openings[0].siblings.len();
                let honest = leb128(count as u64);
                assert_eq!(bytes[count_at..count_at + honest.len()], honest[..]);
                let with_count = |encoded: &[u8]| {
                    [
                        &bytes[..count_at],
                        encoded,
                        &bytes[count_at + honest.len()..],
                    ]
                    .concat()
                };
                // Above the bound, however large.
                let bound = shape.input_max_siblings as u64;
                for n in [bound + 1, 1 << 32, u64::MAX] {
                    assert_eq!(
                        decode_error(&with_count(&leb128(n))),
                        DecodeError::TooLong,
                        "{n} siblings"
                    );
                }
                // Within the bound, and more than the bytes that remain.
                assert!(count < bound as usize);
                let mut short = with_count(&leb128(bound));
                short.truncate(count_at + leb128(bound).len() + (bound as usize - 1) * digest);
                assert_eq!(decode_error(&short), DecodeError::Eof);
                // Not minimal; above 64 bits.
                let mut padded = honest.clone();
                *padded.last_mut().expect("a byte") |= 0x80;
                padded.push(0);
                assert_eq!(decode_error(&with_count(&padded)), DecodeError::NonMinimal);
                assert_eq!(
                    decode_error(&with_count(&[[0xff; 9].as_slice(), &[0x02]].concat())),
                    DecodeError::Overflow
                );

                // Each element of the fixed-length items and of the first
                // leaf, as its value + p (where it fits), p, and the largest
                // integer of its width.
                let p = F::ORDER_U64;
                let max = u64::MAX >> (64 - 8 * eb);
                let leaf = (shape.trees[0].width + shape.salt_elems) * eb;
                for at in (0..fixed + leaf).step_by(eb) {
                    let mut le = [0u8; 8];
                    le[..eb].copy_from_slice(&bytes[at..at + eb]);
                    let x = u64::from_le_bytes(le);
                    for y in [x.checked_add(p), Some(p), Some(max)] {
                        let Some(y) = y.filter(|&y| y <= max) else {
                            continue;
                        };
                        let mut m = bytes.clone();
                        m[at..at + eb].copy_from_slice(&y.to_le_bytes()[..eb]);
                        assert_eq!(decode_error(&m), DecodeError::NonCanonical, "byte {at}");
                    }
                }

                // A root more or fewer in each cap: no cap has a count of its
                // own, so the items after it move.
                let lookup = eb;
                let main = shape.input_cap * digest;
                for at in [0, main + lookup, 2 * main + lookup] {
                    let more = [&bytes[..at], &bytes[at..at + digest], &bytes[at..]].concat();
                    let fewer = [&bytes[..at], &bytes[at + digest..]].concat();
                    decode_error(&more);
                    decode_error(&fewer);
                }

                // Any bytes: an error, never a panic.
                assert_eq!(decode_error(&[]), DecodeError::Eof);
                assert_eq!(
                    decode_error(&vec![0xff; bytes.len()]),
                    DecodeError::NonCanonical
                );
            }

            #[test]
            fn next_row_violations_rejected() {
                use pq_circuit::mutations::{
                    CircuitRef, hold, link, path_circuit, path_io, path_witness,
                };
                let p = params_without_grinding::<S, EF>();
                let verdict = |circuit: &CircuitRef<S>, publics: &[F], trace: &Trace<F>| {
                    let cfg =
                        Cfg::new_shared(common::HASH, Arc::clone(circuit), p).expect("accepted");
                    let key = cfg.setup();
                    let proof = cfg
                        .prove_trace(&key, publics, trace, &[], [12; 32])
                        .expect("the unchecked prover");
                    cfg.verify(&key.verifier_key(), publics, &[], &proof)
                };
                // The circuits of `hold` (3 levels) and `link` (4 levels).
                for depth in [3, 4] {
                    let honest: CircuitRef<S> = Arc::new(path_circuit::<S>(depth));
                    let (sk, path, leaf) = path_io::<S>(depth, 11, &[]);
                    let root = path_root::<S>(&leaf, &path).0;
                    let trace = (*honest)
                        .as_ref()
                        .trace(&root, &path_witness::<S>(&sk, &path))
                        .expect("trace");
                    verdict(&honest, &root, &trace).unwrap_or_else(|e| {
                        panic!("{}: the honest trace, {depth} levels: {e}", S::NAME)
                    });
                }
                let cases = [("link", link::<S>()), ("hold", hold::<S>())];
                for (what, cases) in cases {
                    assert!(!cases.is_empty());
                    for case in cases {
                        rejected!(
                            verdict(case.circuit_ref(), &case.publics, &case.trace()),
                            VerifyError::Constraints,
                            "{} {what}, {}",
                            S::NAME,
                            case.label
                        );
                    }
                }
            }

            #[test]
            fn cheating_prover_rejected() {
                let p = params::<S, EF>();
                let cheat = |inst, cheat| {
                    Setup::cheating(
                        inst,
                        p,
                        &Faults {
                            cheat: Some(cheat),
                            ..Faults::default()
                        },
                    )
                };
                let wrong = || {
                    let mut inst = gate::<S>(3);
                    inst.publics[1] += F::ONE;
                    inst
                };
                // On a trace that satisfies the constraints neither deviates.
                for c in [Cheat::WrongQuotient, Cheat::FalseOpening] {
                    let s = cheat(gate::<S>(3), c);
                    s.verify(&s.bytes)
                        .unwrap_or_else(|e| panic!("{}: {c:?}, honest trace: {e}", S::NAME));
                }
                let s = cheat(wrong(), Cheat::WrongQuotient);
                rejected!(
                    s.verify(&s.bytes),
                    VerifyError::Constraints,
                    "{}: a wrong quotient",
                    S::NAME
                );
                // The constraints hold on the claimed values and the rows sent
                // are the committed ones: the folds give the false claim away.
                let s = cheat(wrong(), Cheat::FalseOpening);
                rejected!(
                    s.verify(&s.bytes),
                    VerifyError::FinalPoly,
                    "{}: a false opening",
                    S::NAME
                );
            }
        }
    };
}

for_each_suite!(suite_tests);
