//! The masked WHIR alone (spec §14.6, items 8 and *The base case*): a linear
//! claim on a first oracle committed by the test, over the five extensions
//! and one to four stages, with small parameters taken by hand (no security
//! claim is made on them).
//!
//! - `honest_claims_are_accepted`, through the encoding of §14.4;
//! - `a_wrong_claim_is_rejected`, `a_wrong_oracle_is_rejected`: the prover
//!   runs the protocol on them, so only the last checks can fail;
//! - `a_non_base_symbol_is_refused`: by the decoder and by the leaf's length;
//! - `every_changed_message_is_rejected`, `malformed_proofs_do_not_panic`;
//! - `round_polynomials_and_folds_equal_a_naive_evaluation`;
//! - `transcript_follows_the_protocol_order`;
//! - `draws_and_leaves_follow_the_specification`: the generators' order, the
//!   leaf's contents and the salts;
//! - `later_messages_follow_the_generators`: every later oracle, answer and
//!   the disclosure recomputed from the generators and the challenges;
//! - `each_proof_of_work_is_checked`, `a_site_at_zero_bits_takes_only_zero`;
//! - `large_witnesses`: a witness of `2^12` elements;
//! - `size_equals_the_calculators`.

mod common;

use common::{bits, eq, params, random, rng};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite, proof_leaf_hash};
use pq_prover::{BulkRng, ProofRng};
use pq_prover_b::encode::{DecodeError, Reader, Writer, elem_bytes};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::merkle::{Cap, MerkleError};
use pq_prover_b::transcript::{Op, Transcript};
use pq_prover_c::code::{Rows, encode_rows, eval_row_at};
use pq_prover_c::config::{Dims, PowSites};
use pq_prover_c::iopp::{
    FirstOracle, IoppProof, StageRandomness, VerifyError, decode, encode, prove, verify,
};
use pq_prover_c::mask::StageMask;
use pq_prover_c::rng::{Forks, draw};
use pq_prover_c::stage::{Claim, LinearForm, prove_sumcheck, verify_sumcheck};
use pq_security::prover_c::{self as calculator, CPow, CShape};
use pq_security::{Extension, HashConfig, prover_c_size};

const SEED: [u8; 32] = [7; 32];

/// The configurations: `log_witness`, foldings, queries.
const CASES: &[(usize, &[usize], &[usize])] = &[
    (6, &[3], &[12]),
    (6, &[2, 2], &[14, 12]),
    (8, &[3, 2], &[14, 12]),
    (9, &[3, 2, 2], &[14, 12, 10]),
    (10, &[4, 2, 1, 2], &[14, 12, 10, 10]),
    // ℓ_n = 1.
    (6, &[2, 3, 1], &[12, 12, 12]),
    (12, &[2, 3], &[14, 12]),
];

/// The last case, for `large_witnesses` alone: half the message and a row of
/// stage 1 are both longer than the 1024 elements of one task of the
/// parallel loops.
const LARGE: usize = CASES.len() - 1;

struct Instance<S: Suite, EF> {
    dims: Dims,
    main: Vec<S::F>,
    aux: Vec<S::F>,
    claim: Claim<EF>,
}

fn dot<F: Copy, EF: p3_field::Algebra<F> + Copy>(c: &[EF], f: &[F]) -> EF {
    assert_eq!(c.len(), f.len());
    c.iter().zip(f).fold(EF::ZERO, |acc, (&c, &f)| acc + c * f)
}

fn instance<S: Suite, EF: BExt<S::F>>(case: usize) -> Instance<S, EF>
where
    S::F: TwoAdicField,
{
    let (log_witness, foldings, queries) = CASES[case];
    let p = params::<S::F>(EF::DIMENSION, log_witness, foldings, queries, 2);
    let dims = Dims::new::<S::F, EF>(log_witness, &p).expect("legal");
    let mut r = rng(case as u64);
    let aux_len = p.aux << foldings[0];
    let main: Vec<S::F> = random(&mut r, 1 << log_witness);
    let aux: Vec<S::F> = random(&mut r, aux_len);
    let form = LinearForm {
        main: random::<S::F, EF>(&mut r, main.len()),
        aux: random::<S::F, EF>(&mut r, aux_len),
    };
    let value = dot(&form.main, &main) + dot(&form.aux, &aux);
    Instance {
        dims,
        main,
        aux,
        claim: Claim { form, value },
    }
}

/// The transcript the caller hands over: it has observed the first cap and
/// the claim.
fn bound<S: Suite, EF: BExt<S::F>>(cap: &Cap<S>, claim: &Claim<EF>) -> Transcript<S>
where
    S::F: TwoAdicField,
{
    let mut t = Transcript::new(&[]);
    for d in cap {
        t.observe_digest(d);
    }
    for c in claim.form.main.iter().chain(&claim.form.aux) {
        t.observe_ext(c);
    }
    t.observe_ext(&claim.value);
    t
}

impl<S, EF> Instance<S, EF>
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    fn forks(&self) -> Forks<S> {
        let mut root = ProofRng::hedge(&random::<S::F, S::F>(&mut rng(99), 5));
        Forks::new(&mut root, BulkRng::ChaCha12, self.dims.stages.len())
    }

    fn commit(&self, forks: &mut Forks<S>) -> FirstOracle<S, EF> {
        let randomness = StageRandomness::first(&self.dims, forks);
        FirstOracle::commit(
            &self.dims,
            self.main.clone(),
            self.aux.clone(),
            randomness,
            forks,
        )
    }

    fn prove(&self) -> (Cap<S>, IoppProof<S, EF>) {
        let mut forks = self.forks();
        let first = self.commit(&mut forks);
        let cap = first.cap().clone();
        let mut t = bound(&cap, &self.claim);
        let proof = prove(&self.dims, first, self.claim.clone(), &mut t, &mut forks)
            .expect("no resampling runs out");
        (cap, proof)
    }

    fn verify(&self, cap: &Cap<S>, proof: &IoppProof<S, EF>) -> Result<(), VerifyError> {
        let mut t = bound(cap, &self.claim);
        verify(&self.dims, cap, self.claim.clone(), proof, &mut t)
    }
}

fn bytes<S: Suite, EF: BExt<S::F>>(proof: &IoppProof<S, EF>) -> Vec<u8>
where
    S::F: TwoAdicField,
{
    let mut w = Writer::<S>::new();
    encode(proof, &mut w);
    w.finish()
}

fn from_bytes<S: Suite, EF: BExt<S::F>>(
    dims: &Dims,
    bytes: &[u8],
) -> Result<IoppProof<S, EF>, DecodeError>
where
    S::F: TwoAdicField,
{
    let mut r = Reader::<S>::new(bytes);
    let proof = decode(dims, &mut r)?;
    r.finish()?;
    Ok(proof)
}

/// Runs `$f::<S, EF>(case)` for the five extensions and every case but the
/// large one.
macro_rules! everywhere {
    ($f:ident) => {
        for case in 0..LARGE {
            $f::<GlP2, Gl3>(case);
            $f::<GlRpo, Gl5>(case);
            $f::<KbP2, Kb5>(case);
            $f::<KbRpo, Kb6>(case);
            $f::<KbP2, Kb8>(case);
        }
    };
}

fn honest_claim<S: Suite, EF: BExt<S::F>>(case: usize)
where
    S::F: TwoAdicField + Ord,
{
    let inst = instance::<S, EF>(case);
    let (cap, proof) = inst.prove();
    assert_eq!(inst.verify(&cap, &proof), Ok(()), "case {case}");
    let encoded = bytes(&proof);
    let decoded = from_bytes::<S, EF>(&inst.dims, &encoded).expect("decodes");
    assert_eq!(bytes(&decoded), encoded);
    assert_eq!(inst.verify(&cap, &decoded), Ok(()), "case {case}");
}

#[test]
fn honest_claims_are_accepted() {
    everywhere!(honest_claim);
}

/// A false claim, proven by the honest prover: the sumcheck's checks are
/// consumed by the recovered coefficients, so the base case rejects.
#[test]
fn a_wrong_claim_is_rejected() {
    fn run<S: Suite, EF: BExt<S::F>>(case: usize)
    where
        S::F: TwoAdicField + Ord,
    {
        type Alter<S, EF> = fn(&mut Instance<S, EF>);
        let changes: [Alter<S, EF>; 3] = [
            |i| i.claim.value += EF::ONE,
            |i| i.claim.form.main[3] += EF::ONE,
            |i| i.claim.form.aux[1] += EF::ONE,
        ];
        for change in changes {
            let mut inst = instance::<S, EF>(case);
            change(&mut inst);
            let (cap, proof) = inst.prove();
            assert_eq!(inst.verify(&cap, &proof), Err(VerifyError::BaseCase));
        }
    }
    everywhere!(run);
}

/// The claim is true of the prover's message, but the committed oracle
/// encodes another one: with one element of the witness, or one of the
/// auxiliary block, changed.
#[test]
fn a_wrong_oracle_is_rejected() {
    fn run<S: Suite, EF: BExt<S::F>>(case: usize)
    where
        S::F: TwoAdicField + Ord,
    {
        for in_main in [true, false] {
            let inst = instance::<S, EF>(case);
            let mut other = instance::<S, EF>(case);
            if in_main {
                other.main[5] += S::F::ONE;
            } else {
                other.aux[2] += S::F::ONE;
            }
            let mut forks = inst.forks();
            let mut first = inst.commit(&mut forks);
            // The same randomness, another message.
            first.oracle.tree = other.commit(&mut other.forks()).oracle.tree;
            let cap = first.cap().clone();
            let mut t = bound::<S, EF>(&cap, &inst.claim);
            let proof = prove(&inst.dims, first, inst.claim.clone(), &mut t, &mut forks)
                .expect("no resampling runs out");
            // With one stage the recomputed mask row differs from the
            // committed one; later the consistency claims are false.
            let want = if inst.dims.stages.len() == 1 {
                VerifyError::Merkle {
                    stage: 1,
                    error: MerkleError::Mismatch,
                }
            } else {
                VerifyError::BaseCase
            };
            assert_eq!(inst.verify(&cap, &proof), Err(want), "case {case}");
            // The right oracle's proof against another cap.
            let (_, honest) = inst.prove();
            assert!(inst.verify(&cap, &honest).is_err());
        }
    }
    everywhere!(run);
}

/// Stage 1's leaf holds base elements only (spec §14.3): the canonical
/// encoding of an element at or above `p` is refused by the decoder, and a
/// leaf given as extension coordinates has another length. In memory the
/// oracle's message and its tree are of the base field by their types.
#[test]
fn a_non_base_symbol_is_refused() {
    fn run<S: Suite, EF: BExt<S::F>>(case: usize)
    where
        S::F: TwoAdicField + Ord,
    {
        let inst = instance::<S, EF>(case);
        let (cap, proof) = inst.prove();
        let first = inst.commit(&mut inst.forks());
        let _: &Vec<S::F> = &first.oracle.rows.main;
        let _: &[std::sync::Arc<pq_prover_b::Mat<S::F>>] = first.oracle.tree.matrices();

        // Where the first opened leaf's first symbol starts.
        let mut prefix = proof.clone();
        let opening = if inst.dims.stages.len() == 1 {
            &mut prefix.last.base.opening
        } else {
            prefix.switches.truncate(1);
            &mut prefix.switches[0].opening
        };
        let leaves = opening.rows.len();
        let symbol = opening.rows[0][0];
        opening.rows[0][0] += S::F::ONE;
        let (honest, changed) = (bytes(&proof), bytes(&prefix));
        let at = honest
            .iter()
            .zip(&changed)
            .position(|(a, b)| a != b)
            .expect("one symbol differs");
        let width = elem_bytes::<S::F>();
        let start = (at.saturating_sub(width - 1)..=at)
            .find(|&s| honest[s..s + width] == symbol.as_canonical_u64().to_le_bytes()[..width])
            .expect("the symbol's bytes");
        assert!(leaves > 0);
        for value in [S::F::ORDER_U64, S::F::ORDER_U64 + 1] {
            let mut bad = honest.clone();
            bad[start..start + width].copy_from_slice(&value.to_le_bytes()[..width]);
            assert_eq!(
                from_bytes::<S, EF>(&inst.dims, &bad).map(|_| ()),
                Err(DecodeError::NonCanonical)
            );
        }

        // Every symbol of the first opened leaf written as k coordinates.
        let mut wide = proof.clone();
        let opening = if inst.dims.stages.len() == 1 {
            &mut wide.last.base.opening
        } else {
            &mut wide.switches[0].opening
        };
        let coords: Vec<S::F> = opening.rows[0]
            .iter()
            .flat_map(|&x| EF::from(x).as_basis_coefficients_slice().to_vec())
            .collect();
        opening.rows[0] = coords;
        assert_eq!(
            inst.verify(&cap, &wide),
            Err(VerifyError::Merkle {
                stage: 1,
                error: MerkleError::RowLength
            })
        );
    }
    everywhere!(run);
}

type Change<S, EF> = Box<dyn Fn(&mut IoppProof<S, EF>)>;

/// One change per element of every message of `proof`, by name; of an
/// opening, the first element of its first row and salt and its first
/// sibling. Without `all`, of a part of the disclosure only the first and
/// the last element.
fn changes<S: Suite, EF: BExt<S::F>>(
    proof: &IoppProof<S, EF>,
    all: bool,
) -> Vec<(String, Change<S, EF>)>
where
    S::F: TwoAdicField,
{
    let mut out: Vec<(String, Change<S, EF>)> = Vec::new();
    let one = S::F::ONE;
    for i in 0..proof.switches.len() {
        let mut add = |name: String, f: Change<S, EF>| out.push((format!("{name}, {i}"), f));
        add(
            "mask sum".into(),
            Box::new(move |p| p.switches[i].sumcheck.mask_sum += EF::ONE),
        );
        for j in 0..proof.switches[i].sumcheck.rounds.len() {
            for c in 0..2 {
                add(
                    format!("round {j}.{c}"),
                    Box::new(move |p| p.switches[i].sumcheck.rounds[j][c] += EF::ONE),
                );
            }
            add(
                format!("fold witness {j}"),
                Box::new(move |p| p.switches[i].sumcheck.fold_pows[j] += one),
            );
        }
        for d in 0..proof.switches[i].cap.len() {
            add(
                format!("cap {d}"),
                Box::new(move |p| p.switches[i].cap[d].0[1] += one),
            );
        }
        add(
            "out-of-domain witness".into(),
            Box::new(move |p| p.switches[i].ood_pow += one),
        );
        add(
            "answer".into(),
            Box::new(move |p| p.switches[i].answer += EF::ONE),
        );
        add(
            "query witness".into(),
            Box::new(move |p| p.switches[i].query_pow += one),
        );
        add(
            "batch witness".into(),
            Box::new(move |p| p.switches[i].batch_pow += one),
        );
        add(
            "opened row".into(),
            Box::new(move |p| p.switches[i].opening.rows[0][0] += one),
        );
        add(
            "opened salt".into(),
            Box::new(move |p| p.switches[i].opening.salts[0][0] += one),
        );
        add(
            "sibling".into(),
            Box::new(move |p| p.switches[i].opening.siblings[0].0[0] += one),
        );
    }
    let mut add = |name: String, f: Change<S, EF>| out.push((format!("last {name}"), f));
    add(
        "mask sum".into(),
        Box::new(|p| p.last.sumcheck.mask_sum += EF::ONE),
    );
    for j in 0..proof.last.sumcheck.rounds.len() {
        for c in 0..2 {
            add(
                format!("round {j}.{c}"),
                Box::new(move |p| p.last.sumcheck.rounds[j][c] += EF::ONE),
            );
        }
        add(
            format!("fold witness {j}"),
            Box::new(move |p| p.last.sumcheck.fold_pows[j] += one),
        );
    }
    add(
        "masked value".into(),
        Box::new(|p| p.last.base.masked_value += EF::ONE),
    );
    add(
        "batch witness".into(),
        Box::new(move |p| p.last.base.batch_pow += one),
    );
    add(
        "query witness".into(),
        Box::new(move |p| p.last.base.query_pow += one),
    );
    type Part<EF> = fn(&mut Rows<EF>) -> &mut Vec<EF>;
    let parts: [(&str, Part<EF>, usize); 4] = [
        ("f*", |r| &mut r.main, proof.last.base.disclosure.main.len()),
        ("v*", |r| &mut r.aux, proof.last.base.disclosure.aux.len()),
        ("s*", |r| &mut r.mask, proof.last.base.disclosure.mask.len()),
        ("r*", |r| &mut r.seed, proof.last.base.disclosure.seed.len()),
    ];
    for (name, part, len) in parts {
        for j in (0..len).filter(|&j| all || j == 0 || j + 1 == len) {
            add(
                format!("{name} {j}"),
                Box::new(move |p| part(&mut p.last.base.disclosure)[j] += EF::ONE),
            );
        }
    }
    add(
        "opened row".into(),
        Box::new(move |p| p.last.base.opening.rows[0][0] += one),
    );
    add(
        "opened salt".into(),
        Box::new(move |p| p.last.base.opening.salts[0][0] += one),
    );
    add(
        "sibling".into(),
        Box::new(move |p| p.last.base.opening.siblings[0].0[0] += one),
    );
    out
}

#[test]
fn every_changed_message_is_rejected() {
    fn run<S: Suite, EF: BExt<S::F>>(case: usize)
    where
        S::F: TwoAdicField + Ord,
    {
        let inst = instance::<S, EF>(case);
        let (cap, proof) = inst.prove();
        for (name, change) in changes(&proof, case < 2) {
            let mut bad = proof.clone();
            change(&mut bad);
            assert!(inst.verify(&cap, &bad).is_err(), "case {case}: {name}");
        }
    }
    everywhere!(run);
}

/// Truncations, extensions and changed bytes of the encoding, and proofs of
/// other shapes in memory: an error each time.
#[test]
fn malformed_proofs_do_not_panic() {
    fn run<S: Suite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        let inst = instance::<S, EF>(1);
        let (cap, proof) = inst.prove();
        let good = bytes(&proof);
        for len in 0..good.len() {
            assert!(from_bytes::<S, EF>(&inst.dims, &good[..len]).is_err());
        }
        let mut long = good.clone();
        long.push(0);
        assert_eq!(
            from_bytes::<S, EF>(&inst.dims, &long).map(|_| ()),
            Err(DecodeError::TrailingBytes)
        );
        for at in (0..good.len()).step_by(7) {
            let mut bad = good.clone();
            bad[at] ^= 1 << (at % 8);
            if let Ok(p) = from_bytes::<S, EF>(&inst.dims, &bad) {
                assert!(inst.verify(&cap, &p).is_err(), "byte {at}");
            }
        }
        let shapes: [Change<S, EF>; 13] = [
            Box::new(|p| p.switches.clear()),
            Box::new(|p| {
                p.switches[0].sumcheck.rounds.pop();
            }),
            Box::new(|p| {
                p.switches[0].sumcheck.fold_pows.pop();
            }),
            Box::new(|p| p.last.sumcheck.fold_pows.push(S::F::ZERO)),
            Box::new(|p| {
                p.switches[0].cap.pop();
            }),
            Box::new(|p| p.switches[0].cap[0].0.clear()),
            Box::new(|p| p.switches[0].opening.rows.clear()),
            Box::new(|p| p.switches[0].opening.rows[0].clear()),
            Box::new(|p| p.switches[0].opening.salts.clear()),
            Box::new(|p| p.last.sumcheck.rounds.clear()),
            Box::new(|p| p.last.base.disclosure.seed.clear()),
            Box::new(|p| {
                p.last.base.opening.rows[0].pop();
            }),
            Box::new(|p| {
                p.last.base.opening.rows.pop();
            }),
        ];
        for (i, change) in shapes.iter().enumerate() {
            let mut bad = proof.clone();
            change(&mut bad);
            assert!(inst.verify(&cap, &bad).is_err(), "shape {i}");
        }
        // A cap and a claim of other lengths.
        assert_eq!(
            inst.verify(&cap[..1].to_vec(), &proof),
            Err(VerifyError::Shape)
        );
        let mut short = instance::<S, EF>(1);
        short.claim.form.aux.pop();
        assert_eq!(short.verify(&cap, &proof), Err(VerifyError::Shape));
    }
    run::<GlP2, Gl3>();
    run::<KbP2, Kb5>();
}

/// `H(x) = U(x) + ε·(⟨c(x, ·), f(x, ·)⟩ + ⟨d(x, ·), v(x, ·)⟩)` at a point, by
/// the definitions.
fn summed<EF: Field>(
    x: &[EF],
    epsilon: EF,
    parts: [(&[EF], &[EF]); 2],
    mask_rows: &[[EF; 2]],
) -> EF {
    let at = |flat: &[EF]| -> Vec<EF> {
        let len = flat.len() >> x.len();
        (0..len)
            .map(|j| {
                (0..1 << x.len())
                    .map(|b| eq(b, x) * flat[b * len + j])
                    .sum()
            })
            .collect()
    };
    let mask = |e: usize| -> EF {
        mask_rows
            .iter()
            .enumerate()
            .map(|(b, row)| eq(b, x) * row[e])
            .sum()
    };
    let claimed: EF = parts
        .iter()
        .map(|(c, f)| dot::<EF, EF>(&at(c), &at(f)))
        .sum();
    mask(0) + mask(1) * x.iter().copied().sum::<EF>() + epsilon * claimed
}

fn naive_rounds<S: Suite, EF: BExt<S::F>>(case: usize)
where
    S::F: TwoAdicField + Ord,
{
    let inst = instance::<S, EF>(case);
    let first = inst.commit(&mut inst.forks());
    let k = inst.dims.stages[0].log_fold;
    let mut t = Transcript::<S>::new(&[]);
    let mut same = t.clone();
    let fold_pow = inst.dims.pow.fold;
    let (msg, folded, row) = prove_sumcheck::<S, S::F, EF>(
        true,
        &first.oracle.rows,
        &first.oracle.mask,
        inst.claim.clone(),
        fold_pow,
        &mut t,
    );
    let verified = verify_sumcheck::<S, EF>(true, &msg, inst.claim.clone(), fold_pow, &mut same);
    assert!(
        verified == Ok(folded.clone()),
        "both sides derive one claim"
    );
    // The challenges, from the messages alone.
    let mut t = Transcript::<S>::new(&[]);
    t.observe_ext(&msg.mask_sum);
    let epsilon: EF = t.sample_ext();
    let lift = |v: &[S::F]| -> Vec<EF> { v.iter().map(|&x| EF::from(x)).collect() };
    let (main, aux) = (lift(&inst.main), lift(&inst.aux));
    let form = &inst.claim.form;
    let parts = [(&form.main[..], &main[..]), (&form.aux[..], &aux[..])];
    let mask_rows = first.oracle.mask.rows();
    let h = |x: &[EF]| summed(x, epsilon, parts, &mask_rows);
    let mut gamma: Vec<EF> = Vec::new();
    let mut target = msg.mask_sum + epsilon * inst.claim.value;
    for (j, (&[c0, c2], &witness)) in msg.rounds.iter().zip(&msg.fold_pows).enumerate() {
        let c1 = target - c0.double() - c2;
        let at = |x: EF| c0 + x * (c1 + x * c2);
        for x in 0..3 {
            let x = EF::from_usize(x);
            let naive: EF = (0..1usize << (k - j - 1))
                .map(|a| {
                    let tail = bits(a, k - j - 1).into_iter().map(EF::from_usize);
                    let point: Vec<EF> = gamma.iter().copied().chain([x]).chain(tail).collect();
                    h(&point)
                })
                .sum();
            assert_eq!(at(x), naive, "case {case}, round {j}");
        }
        t.observe_ext(&c0);
        t.observe_ext(&c2);
        assert!(t.check_pow(fold_pow, witness), "case {case}, round {j}");
        gamma.push(t.sample_ext());
        target = at(gamma[j]);
    }
    assert_eq!(folded.gamma, gamma);
    assert_eq!(folded.value, target);
    assert_eq!(target, h(&gamma));
    // The folds, and the claim's three parts.
    let fold = |flat: &[EF]| naive_fold(flat, &gamma);
    assert_eq!(row.main, fold(&main));
    assert_eq!(row.aux, fold(&aux));
    assert_eq!(row.mask, fold(&lift(&first.oracle.rows.mask)));
    assert_eq!(row.seed, fold(&lift(&first.oracle.rows.seed)));
    let scaled = |c: &[EF]| -> Vec<EF> { fold(c).into_iter().map(|x| x * epsilon).collect() };
    assert_eq!(folded.form.main, scaled(&form.main));
    assert_eq!(folded.form.aux, scaled(&form.aux));
    assert_eq!(
        folded.value,
        dot::<EF, EF>(&folded.form.main, &row.main)
            + dot::<EF, EF>(&folded.form.aux, &row.aux)
            + dot::<EF, EF>(&folded.mask_form, &row.mask)
    );
}

#[test]
fn round_polynomials_and_folds_equal_a_naive_evaluation() {
    everywhere!(naive_rounds);
}

/// Every message is observed, and every challenge sampled, in the order of
/// §14.6, *Protocol order*, item 8.
#[test]
fn transcript_follows_the_protocol_order() {
    enum Event<'a, F> {
        Observe(&'a [F]),
        Sample(usize),
        Pow(usize, F),
        Indices(usize, usize),
    }
    fn run<S: Suite, EF: BExt<S::F>>(case: usize)
    where
        S::F: TwoAdicField + Ord,
    {
        let inst = instance::<S, EF>(case);
        let (cap, proof) = inst.prove();
        let start = bound::<S, EF>(&cap, &inst.claim).log().len();
        let mut t = bound::<S, EF>(&cap, &inst.claim);
        verify(&inst.dims, &cap, inst.claim.clone(), &proof, &mut t).expect("accepts");
        let log = &t.log()[start..];

        let k = EF::DIMENSION;
        let pow = inst.dims.pow;
        let n = inst.dims.stages.len();
        let mut events = Vec::new();
        for (i, s) in inst.dims.stages.iter().enumerate() {
            let sumcheck = match proof.switches.get(i) {
                Some(p) => &p.sumcheck,
                None => &proof.last.sumcheck,
            };
            events.push(Event::Observe(
                sumcheck.mask_sum.as_basis_coefficients_slice(),
            ));
            events.push(Event::Sample(k));
            for (round, &witness) in sumcheck.rounds.iter().zip(&sumcheck.fold_pows) {
                for c in round {
                    events.push(Event::Observe(c.as_basis_coefficients_slice()));
                }
                events.push(Event::Pow(pow.fold, witness));
                events.push(Event::Sample(k));
            }
            if i + 1 < n {
                let p = &proof.switches[i];
                for d in &p.cap {
                    events.push(Event::Observe(&d.0));
                }
                events.push(Event::Pow(pow.ood, p.ood_pow));
                events.push(Event::Sample(k * (1 + s.pad)));
                events.push(Event::Observe(p.answer.as_basis_coefficients_slice()));
                events.push(Event::Pow(pow.query, p.query_pow));
                events.push(Event::Indices(s.log_domain, s.row.seed));
                events.push(Event::Pow(pow.batch, p.batch_pow));
                events.push(Event::Sample(k));
            } else {
                let p = &proof.last.base;
                events.push(Event::Observe(p.masked_value.as_basis_coefficients_slice()));
                events.push(Event::Pow(pow.batch, p.batch_pow));
                events.push(Event::Sample(k));
                let d = &p.disclosure;
                for part in [&d.main, &d.aux, &d.mask, &d.seed] {
                    for x in part {
                        events.push(Event::Observe(x.as_basis_coefficients_slice()));
                    }
                }
                events.push(Event::Pow(pow.query, p.query_pow));
                events.push(Event::Indices(s.log_domain, s.row.seed));
            }
        }
        let mut log = log.iter();
        for e in events {
            match e {
                Event::Observe(xs) => {
                    for x in xs {
                        assert_eq!(log.next(), Some(&Op::Observe(x.as_canonical_u64())));
                    }
                }
                Event::Sample(count) => {
                    for _ in 0..count {
                        assert!(matches!(log.next(), Some(Op::Sample(_))));
                    }
                }
                Event::Pow(bits, witness) => assert_eq!(
                    log.next(),
                    Some(&Op::Pow {
                        bits,
                        witness: witness.as_canonical_u64(),
                        valid: true
                    })
                ),
                Event::Indices(want, count) => {
                    for _ in 0..count {
                        assert!(
                            matches!(log.next(), Some(Op::SampleIndex { log_n, .. }) if *log_n == want)
                        );
                    }
                }
            }
        }
        assert_eq!(log.next(), None);
    }
    everywhere!(run);
}

/// The generators fork in §14.5's order and draw in §14.6's; a leaf is its
/// column, the base-case mask row's value in the last tree, then its salt.
#[test]
fn draws_and_leaves_follow_the_specification() {
    fn run<S: Suite, EF: BExt<S::F>>(case: usize)
    where
        S::F: TwoAdicField + Ord,
    {
        let inst = instance::<S, EF>(case);
        let n = inst.dims.stages.len();
        let mut root = ProofRng::<S>::hedge(&random::<S::F, S::F>(&mut rng(99), 5));
        let mut generators: Vec<ProofRng<S>> = (0..2 * n + 2)
            .map(|_| ProofRng::bulk_from_rng(&mut root, BulkRng::ChaCha12))
            .collect();
        let mut forks = inst.forks();
        let first = inst.commit(&mut forks);

        // Generator 2 of §14.5 at stage 1: σ in the order (j, e), the seeds.
        let s = inst.dims.stages[0];
        let sigma: Vec<EF> = draw(&mut generators[1], 2 * (s.log_fold + 1));
        let top = sigma.len() - 2;
        // Row 0 is b = 0: every product but the empty one vanishes.
        assert_eq!(first.oracle.mask.rows()[0], [sigma[top], sigma[top + 1]]);
        let ones = vec![EF::ONE; s.log_fold];
        assert_eq!(
            first.oracle.mask.at(&ones),
            [0, 1].map(|e| sigma.iter().skip(e).step_by(2).copied().sum())
        );
        // σ_0 alone changes the row 1…1 only.
        let rows = first.oracle.mask.rows();
        let head = 1usize << (s.log_fold - 1);
        assert_eq!(
            rows[2 * head - 1][0] - rows[head - 1][0],
            sigma[0],
            "σ_0 multiplies X_1···X_k"
        );
        let seeds: Vec<S::F> = draw(&mut generators[1], s.row.seed << s.log_fold);
        assert_eq!(first.oracle.rows.seed, seeds);

        // The first tree's leaves.
        let salt_len = inst.dims.salt_elems;
        let salts: Vec<S::F> = draw(&mut generators[2 * n + 1], salt_len << s.log_domain);
        let g = (n == 1).then(|| {
            let r = s.row;
            let rng = &mut generators[2 * n];
            Rows::<EF> {
                main: draw(rng, r.main),
                aux: draw(rng, r.aux),
                mask: draw(rng, r.mask),
                seed: draw(rng, r.seed),
            }
        });
        let word = encode_rows::<S::F, S::F>(&s.row, &first.oracle.rows, s.log_domain);
        for x in 0..1usize << s.log_domain {
            let stored = x.reverse_bits() >> (usize::BITS as usize - s.log_domain);
            let mut leaf = word.values[stored * word.width..(stored + 1) * word.width].to_vec();
            if let Some(g) = &g {
                let h = pq_prover_c::code::domain_point::<S::F>(s.log_domain, x);
                leaf.extend(eval_row_at(g, h).as_basis_coefficients_slice());
            }
            leaf.extend(&salts[x * salt_len..(x + 1) * salt_len]);
            assert_eq!(first.oracle.tree.node(0, x), proof_leaf_hash::<S>(&leaf));
        }

        // The later trees' salts follow in the same stream, tree by tree.
        let mut t = bound(first.cap(), &inst.claim);
        let start = t.log().len();
        let proof = prove(&inst.dims, first, inst.claim.clone(), &mut t, &mut forks)
            .expect("no resampling runs out");
        let mut draws = t.log()[start..].iter().filter_map(|op| match op {
            Op::SampleIndex { index, .. } => Some(*index),
            _ => None,
        });
        for (i, s) in inst.dims.stages.iter().enumerate() {
            let mut opened: Vec<usize> = draws.by_ref().take(s.row.seed).collect();
            opened.sort_unstable();
            opened.dedup();
            let opening = match proof.switches.get(i) {
                Some(p) => &p.opening,
                None => &proof.last.base.opening,
            };
            let tree: Vec<S::F> = if i == 0 {
                salts.clone()
            } else {
                draw(&mut generators[2 * n + 1], salt_len << s.log_domain)
            };
            for (x, salt) in opened.iter().zip(&opening.salts) {
                assert_eq!(salt[..], tree[x * salt_len..(x + 1) * salt_len]);
            }
        }
    }
    everywhere!(run);
}

/// The fold of a flat part by `γ`, by its definition.
fn naive_fold<EF: Field>(flat: &[EF], gamma: &[EF]) -> Vec<EF> {
    let len = flat.len() >> gamma.len();
    (0..len)
        .map(|j| {
            (0..1 << gamma.len())
                .map(|b| eq(b, gamma) * flat[b * len + j])
                .sum()
        })
        .collect()
}

/// The prover's later messages recomputed here from the generators of §14.5
/// and the challenges: each stage's mask sum, each out-of-domain answer
/// (which holds the pad) and the disclosure (which holds the last stage's
/// masks and seeds, and the base-case mask row).
fn later_messages<S: Suite, EF: BExt<S::F>>(case: usize)
where
    S::F: TwoAdicField + Ord,
{
    let inst = instance::<S, EF>(case);
    let n = inst.dims.stages.len();
    let pow = inst.dims.pow;
    let mut root = ProofRng::<S>::hedge(&random::<S::F, S::F>(&mut rng(99), 5));
    let mut generators: Vec<ProofRng<S>> = (0..2 * n + 2)
        .map(|_| ProofRng::bulk_from_rng(&mut root, BulkRng::ChaCha12))
        .collect();
    let (cap, proof) = inst.prove();
    let first = inst.commit(&mut inst.forks());
    let lift = |v: &[S::F]| -> Vec<EF> { v.iter().map(|&x| EF::from(x)).collect() };
    let rows = &first.oracle.rows;
    let mut parts = [&rows.main, &rows.aux, &rows.mask, &rows.seed].map(|p| lift(p));
    let mut mask_sum = first.oracle.mask.sum();
    let mut t = bound::<S, EF>(&cap, &inst.claim);
    for (i, stage) in inst.dims.stages.iter().enumerate() {
        let sumcheck = match proof.switches.get(i) {
            Some(p) => &p.sumcheck,
            None => &proof.last.sumcheck,
        };
        assert_eq!(sumcheck.mask_sum, mask_sum, "case {case}, stage {i}");
        t.observe_ext(&sumcheck.mask_sum);
        let _: EF = t.sample_ext();
        let mut gamma: Vec<EF> = Vec::new();
        for (round, &witness) in sumcheck.rounds.iter().zip(&sumcheck.fold_pows) {
            t.observe_ext(&round[0]);
            t.observe_ext(&round[1]);
            assert!(t.check_pow(pow.fold, witness));
            gamma.push(t.sample_ext());
        }
        let [main, aux, mask, seed] = parts.each_ref().map(|p| naive_fold(p, &gamma));
        let Some(p) = proof.switches.get(i) else {
            let base = &proof.last.base;
            t.observe_ext(&base.masked_value);
            assert!(t.check_pow(pow.batch, base.batch_pow));
            let gamma: EF = t.sample_ext();
            let d = &base.disclosure;
            for (sent, row) in [
                (&d.main, main),
                (&d.aux, aux),
                (&d.mask, mask),
                (&d.seed, seed),
            ] {
                let g: Vec<EF> = draw(&mut generators[2 * n], row.len());
                let want: Vec<EF> = g.iter().zip(&row).map(|(&g, &x)| g + x * gamma).collect();
                assert_eq!(sent, &want, "case {case}");
            }
            continue;
        };
        p.cap.iter().for_each(|d| t.observe_digest(d));
        assert!(t.check_pow(pow.ood, p.ood_pow));
        let z: EF = t.sample_ext();
        let beta: Vec<EF> = (0..stage.pad).map(|_| t.sample_ext()).collect();
        let pad: Vec<EF> = draw(&mut generators[n + 1 + i], stage.pad);
        let known = [main.clone(), aux, mask, seed].concat();
        let answer: EF = known
            .iter()
            .enumerate()
            .map(|(j, &c)| c * common::pow(z, j))
            .sum::<EF>()
            + dot::<EF, EF>(&beta, &pad);
        assert_eq!(p.answer, answer, "case {case}, stage {i}");
        t.observe_ext(&p.answer);
        assert!(t.check_pow(pow.query, p.query_pow));
        for _ in 0..stage.row.seed {
            t.sample_index(stage.log_domain);
        }
        assert!(t.check_pow(pow.batch, p.batch_pow));
        let _: EF = t.sample_ext();

        let next = &inst.dims.stages[i + 1];
        let rng = &mut generators[i + 2];
        let sigma: Vec<EF> = draw(rng, 2 * (next.log_fold + 1));
        let mask = StageMask::new(sigma.chunks(2).map(|c| [c[0], c[1]]).collect());
        mask_sum = mask.sum();
        parts = [
            main.clone(),
            [known[main.len()..].to_vec(), pad].concat(),
            mask.slots(),
            draw(rng, next.row.seed << next.log_fold),
        ];
    }
}

#[test]
fn later_messages_follow_the_generators() {
    everywhere!(later_messages);
}

type Witness<S, EF> = fn(&mut IoppProof<S, EF>) -> &mut <S as Suite>::F;

/// The proof-of-work sites of a proof of two stages of two rounds each, in
/// protocol order.
fn pow_sites<S: Suite, EF: BExt<S::F>>() -> [(usize, &'static str, Witness<S, EF>); 9]
where
    S::F: TwoAdicField,
{
    [
        (1, "pow_fold", |p| &mut p.switches[0].sumcheck.fold_pows[0]),
        (1, "pow_fold", |p| &mut p.switches[0].sumcheck.fold_pows[1]),
        (1, "pow_ood", |p| &mut p.switches[0].ood_pow),
        (1, "pow_query", |p| &mut p.switches[0].query_pow),
        (1, "pow_batch", |p| &mut p.switches[0].batch_pow),
        (2, "pow_fold", |p| &mut p.last.sumcheck.fold_pows[0]),
        (2, "pow_fold", |p| &mut p.last.sumcheck.fold_pows[1]),
        (2, "pow_batch", |p| &mut p.last.base.batch_pow),
        (2, "pow_query", |p| &mut p.last.base.query_pow),
    ]
}

/// Each site's witness, changed until its check fails, is rejected there.
#[test]
fn each_proof_of_work_is_checked() {
    fn run<S: Suite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        let inst = instance::<S, EF>(1);
        let (cap, proof) = inst.prove();
        for (stage, site, witness) in pow_sites::<S, EF>() {
            let refused = (1..64).any(|delta| {
                let mut bad = proof.clone();
                *witness(&mut bad) += S::F::from_u64(delta);
                inst.verify(&cap, &bad) == Err(VerifyError::Pow { stage, site })
            });
            assert!(refused, "stage {stage}, {site}");
        }
    }
    run::<GlP2, Gl3>();
    run::<KbP2, Kb5>();
}

/// At 0 bits a site's witness is `0` (spec §14.4) and nothing of it enters
/// the transcript: only its own check can refuse another value.
#[test]
fn a_site_at_zero_bits_takes_only_zero() {
    fn run<S: Suite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        let mut inst = instance::<S, EF>(1);
        inst.dims.pow = PowSites::default();
        let (cap, proof) = inst.prove();
        assert_eq!(inst.verify(&cap, &proof), Ok(()));
        for (stage, site, witness) in pow_sites::<S, EF>() {
            let mut bad = proof.clone();
            assert_eq!(*witness(&mut bad), S::F::ZERO);
            *witness(&mut bad) = S::F::ONE;
            assert_eq!(
                inst.verify(&cap, &bad),
                Err(VerifyError::Pow { stage, site })
            );
        }
    }
    run::<GlP2, Gl3>();
    run::<KbP2, Kb5>();
}

/// A witness of `2^12` elements, where every parallel loop has more than one
/// block.
#[test]
fn large_witnesses() {
    fn run<S: Suite, EF: BExt<S::F>>()
    where
        S::F: TwoAdicField + Ord,
    {
        honest_claim::<S, EF>(LARGE);
        naive_rounds::<S, EF>(LARGE);
        later_messages::<S, EF>(LARGE);
    }
    run::<GlP2, Gl3>();
    run::<KbP2, Kb5>();
}

/// The proof's bytes against the calculator's size model (`pq-security`),
/// without the caller's parts: the first cap, the reduction and its two
/// proof-of-work witnesses (`tests/prove.rs` has them). Everything but the
/// openings is exact; the openings follow their leaf and sibling counts,
/// whose means over several proofs are the model's within 5 %.
#[test]
fn size_equals_the_calculators() {
    fn run<S: Suite, EF: BExt<S::F>>(ext: Extension, case: usize)
    where
        S::F: TwoAdicField + Ord,
    {
        let (log_witness, foldings, queries) = CASES[case];
        let mut inst = instance::<S, EF>(case);
        let dims = calculator::dims_for(
            &CShape {
                log_witness,
                num_constraints: 1,
                num_public: 1,
            },
            &calculator::CParams {
                log_blowup: 2,
                foldings: foldings.to_vec(),
                queries: queries.to_vec(),
                pow: CPow::default(),
                cap_height: 2,
                salt: inst.dims.salt_elems,
            },
            ext,
            &HashConfig::of_suite::<S>(),
        )
        .expect("legal");
        let model = prover_c_size::size(&dims);
        let e = elem_bytes::<S::F>() as f64;
        let digest = S::DIGEST_LEN as f64 * e;
        let first_cap = 4.0 * digest;
        // The fold witnesses, one a round, which the model does not count.
        let fold_pows = foldings.iter().sum::<usize>() as f64 * e;
        let exact = model.caps - first_cap + model.pow - 2.0 * e
            + fold_pows
            + model.stage_messages
            + model.disclosure;
        const PROOFS: usize = 12;
        let (mut leaves, mut siblings) = (0.0, 0.0);
        for _ in 0..PROOFS {
            // Another claim, so other query indices.
            inst.main[0] += S::F::ONE;
            inst.claim.value += inst.claim.form.main[0];
            let (_, proof) = inst.prove();
            let openings: Vec<_> = proof
                .switches
                .iter()
                .map(|p| &p.opening)
                .chain([&proof.last.base.opening])
                .collect();
            let mut variable = 0.0;
            for (o, s) in openings.iter().zip(&dims.stages) {
                let row = (s.leaf_elems + dims.salt_elems) as f64 * e;
                variable += o.rows.len() as f64 * row + o.siblings.len() as f64 * digest;
                // Both counts are below 128: one byte each.
                assert!(o.rows.len() < 128 && o.siblings.len() < 128);
                variable += 2.0;
                leaves += o.rows.len() as f64;
                siblings += o.siblings.len() as f64;
            }
            assert_eq!(bytes(&proof).len() as f64, exact + variable, "case {case}");
        }
        for (got, want, what) in [
            (leaves, model.opened_leaves, "leaves"),
            (siblings, model.merkle_digests, "siblings"),
        ] {
            let mean = got / PROOFS as f64;
            assert!(
                (mean / want - 1.0).abs() < 0.05,
                "case {case}: {mean} {what}, expected {want}"
            );
        }
    }
    for case in 0..LARGE {
        run::<GlP2, Gl3>(Extension::GL3, case);
        run::<GlRpo, Gl5>(Extension::GL5, case);
        run::<KbP2, Kb5>(Extension::KB5, case);
        run::<KbRpo, Kb6>(Extension::KB6, case);
        run::<KbP2, Kb8>(Extension::KB8, case);
    }
}

/// Two bulk generators and two runs: the proof depends on the entropy only
/// through the generators, and the same generators give the same bytes.
#[test]
fn same_generators_give_the_same_proof() {
    let inst = instance::<KbP2, Kb5>(2);
    let run = |bulk: BulkRng, seed: [u8; 32]| {
        let mut root = ProofRng::<KbP2>::bulk_from_seed(seed, BulkRng::ChaCha12);
        let mut forks = Forks::new(&mut root, bulk, inst.dims.stages.len());
        let first = inst.commit(&mut forks);
        let cap = first.cap().clone();
        let mut t = bound(&cap, &inst.claim);
        let proof = prove(&inst.dims, first, inst.claim.clone(), &mut t, &mut forks)
            .expect("no resampling runs out");
        assert_eq!(inst.verify(&cap, &proof), Ok(()));
        bytes(&proof)
    };
    let a = run(BulkRng::ChaCha12, SEED);
    assert_eq!(a, run(BulkRng::ChaCha12, SEED));
    assert_ne!(a, run(BulkRng::ChaCha12, [8; 32]));
    assert_ne!(a, run(BulkRng::CounterPoseidon2, SEED));
}
