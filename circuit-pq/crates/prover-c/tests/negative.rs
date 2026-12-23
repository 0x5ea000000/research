//! Provers of C that cheat consistently (spec §14.6): each alters one
//! message, then follows the protocol honestly on its own transcript, so
//! that one check alone stands between it and an accepted proof. Each test
//! names that check and asserts the verifier's reason.
//!
//! Most start from a false statement. An honest continuation then carries a
//! false claim from the reduction to the base case; a cheating prover makes
//! it true again by changing one message:
//!
//! - `a_violated_constraint`: no change; the disclosed row does not satisfy
//!   the folded claim. `every_kind_of_row_violated`: likewise, for each kind of
//!   row of the constraint system.
//! - `false_values`: `v_C` hides the violation from the zerocheck.
//! - `false_mask_sums`: `µ̃`, or a stage's `µ̃_i`, makes up for the violation
//!   under the challenge that would follow the honest sum.
//! - `a_next_oracle_of_another_row`: a code switch commits a row that
//!   satisfies the folded claim, but that the queried columns do not fold
//!   to; and, for a true statement, a row of another seed.
//! - `columns_that_were_not_committed`: the same, with columns that fold to
//!   that row and the Merkle paths of the committed ones.
//! - `a_wrong_out_of_domain_answer`: `y_i` alone is wrong, for a true
//!   statement; or it makes up for the violation under the `ρ_i` that would
//!   follow the honest answer.
//! - `a_wrong_disclosure`: a disclosed row that satisfies the folded claim,
//!   but is not the committed one under the mask row.
//! - `a_wrong_masked_value`: `μ_⋆` makes up for the violation under the `γ_⋆`
//!   that would follow the honest value.
//! - `a_witness_outside_the_base_field`: a statement true over the extension
//!   only, proven on its extension witness.
//! - `a_wrong_fold_witness_is_rejected`: not a cheat that keeps a claim
//!   true, but a fold's proof-of-work witness that fails its bits, at stage 1
//!   and at stage `n`.
//!
//! **Chance.** No parameter here is secure, yet a cheating proof passes by
//! chance with negligible probability, whatever the query counts. Where a
//! claim stays false, a proof passes if a challenge of `EF` is a root of a
//! non-zero polynomial of the transcript before it, or is the one the prover
//! foresaw: the degrees add up to less than 2^8, so at most `2^8/|EF|`, below
//! `2^−146`. Where a row or a column is altered, one coefficient of one
//! polynomial is, by a non-zero amount: the difference `c·X^j` vanishes at no
//! point of the domain, a coset without 0, so every query sees it. The
//! entropy is fixed besides: every run makes the same proofs.
//!
//! The verifier would refuse a change that misses its aim too, and for the same
//! reason. So the prover asserts that each change makes its claim true, under
//! the challenges that an unobserved message would give.
//!
//! The other checks of the verifier are tested where their messages are:
//! `tests/iopp.rs` and `tests/prove.rs`.

#[path = "common/circuits.rs"]
mod circuits;
mod common;

use std::collections::BTreeSet;

use circuits::{Instance, entropy, every_row, path};
use common::params;
use p3_field::{Algebra, ExtensionField, Field, PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::{Circuit, CircuitBuilder, R1cs, Wire};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::StatementId;
use pq_prover_b::BExt;
use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::merkle::MerkleError;
use pq_prover_c::testing::{Cheat, Part};
use pq_prover_c::{CConfig, CParams, CProof, VerifyError, iopp};

const BASE_CASE: VerifyError = VerifyError::Stages(iopp::VerifyError::BaseCase);

/// Stage `stage`'s leaves do not hash to its cap.
fn mismatch(stage: usize) -> VerifyError {
    VerifyError::Stages(iopp::VerifyError::Merkle {
        stage,
        error: MerkleError::Mismatch,
    })
}

/// A statement, true or not, with the variables its prover takes.
struct Run<S: AirSuite, EF> {
    cfg: CConfig<S, EF>,
    publics: Vec<S::F>,
    variables: Vec<S::F>,
    bytes: Vec<Vec<u8>>,
}

impl<S, EF> Run<S, EF>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    /// `inst` with three stages, or with one.
    fn new(inst: Instance<S>, stages: usize) -> Self {
        let mut p = inst.config::<EF>().params().clone();
        if stages == 1 {
            p = CParams {
                foldings: vec![3],
                log_domains: vec![p.log_domains[0]],
                queries: vec![9],
                ..p
            };
        }
        let circuit = (inst.circuit)();
        let variables = circuit
            .r1cs()
            .assign(&inst.publics, &inst.witness, &[])
            .expect("lengths");
        let cfg = CConfig::new(inst.id, &circuit, p).expect("legal");
        assert_eq!(cfg.dims().stages.len(), stages);
        Self {
            cfg,
            publics: inst.publics,
            variables,
            bytes: inst.bytes,
        }
    }

    /// The path circuit with its witness.
    fn honest(stages: usize) -> Self {
        Self::new(path::<S>(1), stages)
    }

    /// The path circuit with the witness of another root: one constraint is
    /// violated.
    fn violated(stages: usize) -> Self {
        let mut inst = path::<S>(1);
        inst.publics[0] += S::F::ONE;
        let run = Self::new(inst, stages);
        let system = (path::<S>(1).circuit)().r1cs();
        assert!(system.check(&run.publics, &run.variables).is_err());
        run
    }

    fn byte_inputs(&self) -> Vec<&[u8]> {
        self.bytes.iter().map(Vec::as_slice).collect()
    }

    /// The proof of a prover that does not check `variables` and makes the
    /// change `cheat`.
    fn prove<T>(&self, variables: &[T], cheat: Option<Cheat>) -> Vec<u8>
    where
        T: ExtensionField<S::F>,
        EF: Algebra<T>,
    {
        let bytes = self.byte_inputs();
        self.cfg
            .prove_unchecked(&self.publics, variables, &bytes, entropy(1), cheat)
            .expect("proves")
            .bytes
    }

    fn verify(&self, proof: &[u8]) -> Result<(), VerifyError> {
        self.cfg.verify(&self.publics, &self.byte_inputs(), proof)
    }

    /// The verdict on the proof that changes no message.
    fn verdict(&self) -> Result<(), VerifyError> {
        self.verify(&self.prove(&self.variables, None))
    }

    /// Asserts that the proof with the change `cheat` is refused with
    /// `reason`, and that there is a change.
    fn refused(&self, cheat: Cheat, reason: &VerifyError) {
        let n = self.cfg.dims().stages.len();
        let what = format!("{}, {n} stages, {cheat:?}", S::NAME);
        let proof = self.prove(&self.variables, Some(cheat));
        assert_ne!(proof, self.prove(&self.variables, None), "{what}");
        assert_eq!(self.verify(&proof).as_ref(), Err(reason), "{what}");
    }
}

/// Runs `$f::<S, EF>()` for the five extensions.
macro_rules! everywhere {
    ($f:ident) => {
        $f::<GlP2, Gl3>();
        $f::<GlRpo, Gl5>();
        $f::<KbP2, Kb5>();
        $f::<KbRpo, Kb6>();
        $f::<KbP2, Kb8>();
    };
}

/// The claim is false from the zerocheck on. The control: the same prover's
/// proof of a true statement is accepted.
#[test]
fn a_violated_constraint() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        for stages in [1, 3] {
            assert_eq!(Run::<S, EF>::honest(stages).verdict(), Ok(()));
            assert_eq!(
                Run::<S, EF>::violated(stages).verdict(),
                Err(BASE_CASE),
                "{}",
                S::NAME
            );
        }
    }
    everywhere!(run);
}

/// The kinds of rows of the constraint system (spec §14.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Product,
    Linear,
    ByteBit,
    ByteSum,
    MerkleBit,
    MerkleSwap,
    Sbox,
}

const KINDS: [Kind; 7] = [
    Kind::Product,
    Kind::Linear,
    Kind::ByteBit,
    Kind::ByteSum,
    Kind::MerkleBit,
    Kind::MerkleSwap,
    Kind::Sbox,
];

/// The kind of each row of `every_row`'s system, in §14.6's order: the
/// product, the sum, the byte check, the root's gates, then the calls: a
/// sponge of two blocks, a compression, two Merkle levels.
fn kinds<S: AirSuite>(rows: usize) -> Vec<Kind> {
    let d = S::DIGEST_LEN;
    let mut out = vec![Kind::Product, Kind::Linear];
    out.extend([Kind::ByteBit; 8]);
    out.push(Kind::ByteSum);
    out.extend(vec![Kind::Linear; d]);
    let sboxes = rows - out.len() - 2 * (1 + d);
    assert!(sboxes.is_multiple_of(5), "five permutations");
    let cells = sboxes / 5;
    out.extend(vec![Kind::Sbox; 3 * cells]);
    for _ in 0..2 {
        out.push(Kind::MerkleBit);
        out.extend(vec![Kind::MerkleSwap; d]);
        out.extend(vec![Kind::Sbox; cells]);
    }
    out
}

/// The public root of `every_row`'s variables, whatever they are: the value
/// for which its gates, the rows from `first` on, hold.
fn root_of<S: AirSuite>(system: &R1cs<S::F>, first: usize, variables: &[S::F]) -> Vec<S::F> {
    let d = S::DIGEST_LEN;
    // The row's value is linear in its public element.
    let at = |x: S::F| {
        let [_, _, c] = system.products(&system.z(&vec![x; d], variables));
        c[first..first + d].to_vec()
    };
    let (zero, one) = (at(S::F::ZERO), at(S::F::ONE));
    let values = zero.iter().zip(&one);
    values.map(|(&c, &e)| c * (c - e).inverse()).collect()
}

/// Every kind of row violated, each alone but one: the public root follows
/// the change, so that its gates cannot refuse in the row's place. A left
/// input of a Merkle level is an input of the level's permutation too, so
/// S-boxes fail with its row.
#[test]
fn every_kind_of_row_violated() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        let f = S::F::from_u64;
        let d = S::DIGEST_LEN;
        let inst = every_row::<S>();
        let mut witness = inst.witness.clone();
        let mut run = Run::<S, EF>::new(inst, 3);
        let system = (every_row::<S>().circuit)().r1cs();
        let kinds = kinds::<S>(system.num_constraints());
        let honest = run.variables.clone();
        assert_eq!(run.verdict(), Ok(()), "the control");

        // The variables: the witness, the product and the sum, the byte's
        // bits, the cells of the calls.
        let product = witness.len();
        let bits = product + 2;
        let cells = kinds.iter().filter(|k| **k == Kind::Sbox).count() / 5;
        assert_eq!(honest.len(), bits + 8 + 5 * cells + 2 * d);
        let left = honest.len() - cells - d;

        let assign = |witness: &[S::F], overrides: &[(Wire, S::F)]| {
            system
                .assign(&vec![S::F::ZERO; d], witness, overrides)
                .expect("lengths")
        };
        // One wire increased by one, and what is computed from it.
        let forged = |j: usize| {
            let wire = system.variable_wire(j).expect("a wire");
            assign(&witness, &[(wire, honest[j] + f(1))])
        };
        let edited = |edits: &[(usize, S::F)]| {
            let mut variables = honest.clone();
            edits.iter().for_each(|&(j, x)| variables[j] = x);
            variables
        };
        let last = honest.len() - 1;
        let mut changes: Vec<(Vec<S::F>, &[Kind])> = vec![
            (forged(product), &[Kind::Product]),
            (forged(product + 1), &[Kind::Linear]),
            // The bits 2 and 3 of the byte 200 are 0 and 1: 1·8 is 2·4.
            (
                edited(&[(bits + 2, f(2)), (bits + 3, f(0))]),
                &[Kind::ByteBit],
            ),
            (
                edited(&[(left, honest[left] + f(1))]),
                &[Kind::MerkleSwap, Kind::Sbox],
            ),
            // The last S-box's output, which only the root reads.
            (edited(&[(last, honest[last] + f(1))]), &[Kind::Sbox]),
        ];
        // The checked byte, then the second path bit.
        for (at, value, kind) in [(1, 256, &[Kind::ByteSum]), (3, 2, &[Kind::MerkleBit])] {
            let old = std::mem::replace(&mut witness[at], f(value));
            changes.push((assign(&witness, &[]), kind));
            witness[at] = old;
        }

        let root = kinds.iter().rposition(|k| *k == Kind::Linear);
        let first = root.expect("the root's gates") + 1 - d;
        let mut reached = BTreeSet::new();
        for (variables, want) in changes {
            run.publics = root_of::<S>(&system, first, &variables);
            let [a, b, c] = system.products(&system.z(&run.publics, &variables));
            let violated: BTreeSet<Kind> = (0..kinds.len())
                .filter(|&i| a[i] * b[i] != c[i])
                .map(|i| kinds[i])
                .collect();
            assert_eq!(violated, want.iter().copied().collect(), "{}", S::NAME);
            reached.extend(violated);
            run.variables = variables;
            assert_eq!(run.verdict(), Err(BASE_CASE), "{}, {want:?}", S::NAME);
        }
        assert_eq!(reached, KINDS.into_iter().collect());
    }
    everywhere!(run);
}

/// The zerocheck's part of the claim is true: only the claims `v_M =
/// F̂_M(α)` on the first oracle refuse.
#[test]
fn false_values() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        for stages in [1, 3] {
            Run::<S, EF>::violated(stages).refused(Cheat::Values, &BASE_CASE);
        }
    }
    everywhere!(run);
}

/// The sum fits the challenge drawn after the honest one: the challenge
/// depends on the sum that was sent.
#[test]
fn false_mask_sums() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        for stages in [1, 3] {
            let run = Run::<S, EF>::violated(stages);
            run.refused(Cheat::MaskSum, &BASE_CASE);
            for stage in 1..=stages {
                run.refused(Cheat::StageMaskSum(stage), &BASE_CASE);
            }
        }
    }
    everywhere!(run);
}

/// The folded claim and the out-of-domain claim are true of the committed
/// row: only the queried columns' claims refuse. No folded claim reads the
/// seeds, so wrong ones need no false statement.
#[test]
fn a_next_oracle_of_another_row() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        let (honest, violated) = (Run::<S, EF>::honest(3), Run::<S, EF>::violated(3));
        for stage in [1, 2] {
            for part in [Part::Main, Part::Aux, Part::Mask] {
                violated.refused(Cheat::NextRow(stage, part), &BASE_CASE);
            }
            honest.refused(Cheat::NextRow(stage, Part::Seed), &BASE_CASE);
        }
    }
    everywhere!(run);
}

/// Every claim is true of what the prover sent: only the authentication of
/// the columns refuses. At stage 2, whose columns hold extension elements; a
/// column of stage 1 holds base elements and goes through the same check.
#[test]
fn columns_that_were_not_committed() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        Run::<S, EF>::violated(3).refused(Cheat::Columns(2), &mismatch(2));
    }
    everywhere!(run);
}

/// `y_i` off by one leaves every other claim true: only the out-of-domain
/// claim refuses. The answer that fits a foreseen `ρ_i` does not fit the one
/// that depends on it.
#[test]
fn a_wrong_out_of_domain_answer() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        let (honest, violated) = (Run::<S, EF>::honest(3), Run::<S, EF>::violated(3));
        for stage in [1, 2] {
            honest.refused(Cheat::Answer(stage), &BASE_CASE);
            violated.refused(Cheat::FittedAnswer(stage), &BASE_CASE);
        }
    }
    everywhere!(run);
}

/// The disclosure satisfies the folded claim: only the opening of the last
/// oracle, with the mask row's values that the disclosure gives, refuses.
#[test]
fn a_wrong_disclosure() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        for stages in [1, 3] {
            let violated = Run::<S, EF>::violated(stages);
            for part in [Part::Main, Part::Aux, Part::Mask] {
                violated.refused(Cheat::Disclosure(part), &mismatch(stages));
            }
            let honest = Run::<S, EF>::honest(stages);
            honest.refused(Cheat::Disclosure(Part::Seed), &mismatch(stages));
        }
    }
    everywhere!(run);
}

/// The masked value fits the `γ_⋆` drawn after the honest one.
#[test]
fn a_wrong_masked_value() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        for stages in [1, 3] {
            Run::<S, EF>::violated(stages).refused(Cheat::MaskedValue, &BASE_CASE);
        }
    }
    everywhere!(run);
}

/// The first fold witness of stage 1, and of stage `n`, replaced by a value
/// that fails its `pow_fold = 4` bits (the common configuration's): the
/// verifier refuses it at that site. With one stage the two are one witness,
/// tested once. The control: the honest proof is accepted.
#[test]
fn a_wrong_fold_witness_is_rejected() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        type Witness<S, EF> = Box<dyn Fn(&mut CProof<S, EF>) -> &mut <S as Suite>::F>;
        for stages in [1, 3] {
            let run = Run::<S, EF>::honest(stages);
            assert_eq!(run.cfg.params().pow.fold, 4, "the common configuration");
            let good = run.prove(&run.variables, None);
            assert_eq!(run.verify(&good), Ok(()), "{}", S::NAME);
            let proof = CProof::<S, EF>::from_bytes(run.cfg.dims(), &good).expect("decodes");
            let last: Witness<S, EF> = Box::new(|p| &mut p.iopp.last.sumcheck.fold_pows[0]);
            let mut cases = Vec::new();
            if stages > 1 {
                let first: Witness<S, EF> =
                    Box::new(|p| &mut p.iopp.switches[0].sumcheck.fold_pows[0]);
                cases.push((1, first));
            }
            cases.push((stages, last));
            for (stage, witness) in cases {
                let refused = VerifyError::Stages(iopp::VerifyError::Pow {
                    stage,
                    site: "pow_fold",
                });
                let found = (1..=64u64).any(|delta| {
                    let mut bad = proof.clone();
                    *witness(&mut bad) += S::F::from_u64(delta);
                    run.verify(&bad.to_bytes()) == Err(refused.clone())
                });
                assert!(found, "{}, {stages} stages, stage {stage}", S::NAME);
            }
        }
    }
    everywhere!(run);
}

/// `θ^k` in the basis `1, θ, …, θ^{k−1}` of `EF`: `θ`'s minimal polynomial,
/// which has no root in the base field.
fn minimal_polynomial<S: AirSuite, EF: BExt<S::F>>() -> Vec<S::F> {
    let theta = EF::from_basis_coefficients_fn(|i| S::F::from_bool(i == 1));
    let top = theta.exp_u64(EF::DIMENSION as u64);
    let c = top.as_basis_coefficients_slice().to_vec();
    let value: EF = c
        .iter()
        .enumerate()
        .map(|(j, &c)| theta.exp_u64(j as u64) * c)
        .sum();
    assert_eq!(value, top, "a power basis");
    c
}

/// `w` is a root of [`minimal_polynomial`]: its variables are `w`, …,
/// `w^k` and the sum.
fn root_circuit<S: AirSuite, EF: BExt<S::F>>() -> Circuit<S> {
    let c = minimal_polynomial::<S, EF>();
    let mut b = CircuitBuilder::<S>::new();
    let mut powers = vec![b.witness()];
    for _ in 1..EF::DIMENSION {
        let next = b.mul(powers[powers.len() - 1], powers[0]);
        powers.push(next);
    }
    let terms: Vec<_> = (1..EF::DIMENSION)
        .filter(|&j| !c[j].is_zero())
        .map(|j| (c[j], powers[j - 1]))
        .collect();
    let sum = b.lin(&terms, c[0]);
    b.assert_eq(sum, powers[EF::DIMENSION - 1]);
    b.build()
}

/// No base-field witness exists, and an extension one satisfies every
/// constraint. Its prover runs the reduction and the first stage on it, so
/// all their claims are true of it; the first oracle can hold one coordinate
/// of each element only (`a_non_base_symbol_is_refused` in `tests/iopp.rs`:
/// nothing else is a leaf).
#[test]
fn a_witness_outside_the_base_field() {
    fn run<S, EF>()
    where
        S: AirSuite<F: TwoAdicField + Ord>,
        EF: BExt<S::F>,
    {
        let circuit = root_circuit::<S, EF>;
        let system = circuit().r1cs();
        let theta = EF::from_basis_coefficients_fn(|i| S::F::from_bool(i == 1));
        let mut variables: Vec<EF> = (1..=EF::DIMENSION)
            .map(|j| theta.exp_u64(j as u64))
            .collect();
        variables.push(theta.exp_u64(EF::DIMENSION as u64));
        assert_eq!(variables.len(), system.num_witness());
        // The system holds over the extension.
        let half = 1usize << system.log_witness();
        let mut z = EF::zero_vec(2 * half);
        z[0] = EF::ONE;
        z[half..half + variables.len()].copy_from_slice(&variables);
        let [a, b, c] = system.products(&z);
        assert!(a.iter().zip(&b).zip(&c).all(|((&a, &b), &c)| a * b == c));

        for (foldings, queries, reason) in [
            (&[2][..], &[9][..], mismatch(1)),
            (&[1, 1], &[12, 10], BASE_CASE),
        ] {
            let p = params::<S::F>(EF::DIMENSION, system.log_witness(), foldings, queries, 1);
            let id = StatementId::new("logos-pq/test/root/v1", &[]);
            let run = Run::<S, EF> {
                cfg: CConfig::new(id, &circuit(), p).expect("legal"),
                publics: Vec::new(),
                variables: Vec::new(),
                bytes: Vec::new(),
            };
            let proof = run.prove(&variables, None);
            assert_eq!(run.verify(&proof), Err(reason), "{}", S::NAME);
        }
    }
    run::<GlP2, Gl3>();
    run::<KbP2, Kb5>();
}
