//! A simulator of C's transcripts (feature `test-config`), for the
//! zero-knowledge tests: ePrint 2026/391's simulator of Theorem 12.2
//! composed with Theorem 10.2's, against spec §14.6 (*Zero knowledge* and
//! *What is CFW's and what is C's own*).
//!
//! [`CConfig::simulate`] takes the configuration — the constraint system and
//! the parameters, both public —, the public values, the honest verifier's
//! challenges and a seed, and nothing else: **it has no parameter through
//! which a witness could reach it**. It samples what §14.6 says is uniform
//! and derives the rest from the verifier's own checks, so that
//! [`CConfig::verify_programmed`] accepts what it writes on the same
//! challenges.
//!
//! **What it samples, and why §14.6 calls it uniform.**
//!
//! - `µ̃` and the five coefficients of every reduction round: the round's
//!   check defines the coefficient of degree 1 and refuses nothing, so the
//!   verifier allows every value, and Lemma 6.2 makes the honest ones
//!   uniform over exactly that set (the outer mask `ξ`).
//! - `v_A`, `v_B`, `v_C`: uniform because `α_nvar² − α_nvar` is invertible and
//!   the inner masks `ξ̄_M` are uniform.
//! - `µ̃_i` and the two coefficients of every stage round: as the reduction's,
//!   by each stage's mask tuple `σ_i`.
//! - `y_i`: uniform and independent by Lemma 9.4, the code switch's pad.
//! - The opened columns: a `t_i`-query perfect zero-knowledge encoding has
//!   uniform answers at any `t_i` points (Lemma 3.29), base elements at
//!   stage 1 and `EF` elements later.
//! - The salts of the opened leaves, and the disclosure `(f*, v*, s*, r*)`,
//!   which the uniform mask row `g` translates.
//!
//! **What it derives.** `μ_⋆ = ⟨c'_n, f*⟩ + ⟨d'_n, v*⟩ + ⟨slU_n, s*⟩ −
//! μ'_n·γ_⋆`, the value the base case's check asks for — honestly `⟨·, g⟩`,
//! and the same joint distribution, since the honest disclosure is uniform
//! and the honest folded claim holds. And the mask row's value `g(x)` at
//! each queried point, which the leaf authenticates and the verifier
//! recomputes from the disclosure.
//!
//! **What it does not simulate, and what that leaves owed.**
//!
//! - The proofs of work: a grinding witness is a function of the duplex's
//!   state, which the given challenges replace, so the configuration must
//!   grind nowhere (every site at zero bits sends the witness `0`, prover and
//!   simulator alike). The non-interactive compilation stays a proof
//!   obligation.
//! - The Merkle caps and the sibling digests: the simulator commits uniform
//!   leaves, the honest prover a codeword's. That the two are
//!   indistinguishable is the hiding of a salted tree in the random-oracle
//!   model, which §14.6 owes a proof of, not a distribution this code
//!   reproduces.
//! - The transcript's absorptions: the challenges are given, so what a
//!   programmed transcript observes decides nothing, and the simulator
//!   absorbs neither the binding nor the caps it has not built yet. The
//!   verifier absorbs all of them and draws the same challenges.

use std::sync::Arc;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::Suite;
use pq_prover::ProofRng;
use pq_prover_b::Mat;
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::{self, MultiOpening, Tree};
use pq_prover_b::zk::rng::salts;

use crate::base_case::BaseCase;
use crate::code::{Rows, domain_point, eval_row_at};
use crate::config::{CConfig, PowSites, Stage};
use crate::hooks::Hooks;
use crate::iopp::{CodeSwitch, IoppProof, LastStage, query_columns};
use crate::outer::{self, Reduction, Statement, TERMS};
use crate::proof::CProof;
use crate::rng::draw;
use crate::stage::{
    Claim, OutOfDomain, SumcheckMessages, column_elems, distinct, fold_columns, next_claim,
    sample_out_of_domain, sample_queries, verify_sumcheck,
};
use crate::transcript;

/// The reversal of the low `bits` bits of `i`: leaf `i` of a tree is the row
/// `rev(i)` of the matrices it is committed from (`pq_prover_b::merkle`, *Leaf
/// numbering*).
fn rev(i: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        i.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// One uniform element of `T`.
fn one<S: Suite, T: BasedVectorSpace<S::F>>(rng: &mut ProofRng<S>) -> T {
    draw(rng, 1).pop().expect("one element")
}

/// A stage's sumcheck messages, every one of them uniform, and the fold
/// witnesses of a site of zero bits.
fn sumcheck_messages<S: Suite, EF: BExt<S::F>>(
    stage: &Stage,
    rng: &mut ProofRng<S>,
) -> SumcheckMessages<S::F, EF> {
    SumcheckMessages {
        mask_sum: one(rng),
        rounds: (0..stage.log_fold).map(|_| [one(rng), one(rng)]).collect(),
        fold_pows: vec![S::F::ZERO; stage.log_fold],
    }
}

/// A tree over uniform leaves of `width` base elements, with `fixed` written
/// at the leaves it names. The leaves the verifier does not open are never
/// read; what the cap and the siblings tell of them is the salted tree's
/// business (module documentation).
fn commit_leaves<S: Suite<F: TwoAdicField + Ord>>(
    stage: &Stage,
    width: usize,
    fixed: &[(usize, Vec<S::F>)],
    salt_elems: usize,
    rng: &mut ProofRng<S>,
) -> Tree<S> {
    let height = 1usize << stage.log_domain;
    let mut values: Vec<S::F> = draw(rng, height * width);
    for (leaf, content) in fixed {
        assert_eq!(content.len(), width, "a leaf of the stage");
        let row = rev(*leaf, stage.log_domain);
        values[row * width..(row + 1) * width].copy_from_slice(content);
    }
    let leaf_salts = salts(rng, height, salt_elems);
    let mats = [Arc::new(Mat::new(values, width))];
    merkle::commit::<S>(&mats, Some(leaf_salts), stage.cap_height, None).1
}

/// What one stage of the simulated run leaves for the proof.
struct Simulated<S: Suite, EF> {
    /// The stage's sumcheck messages.
    sumcheck: SumcheckMessages<S::F, EF>,
    /// `y_i`, at a stage before the last.
    answer: EF,
    /// The leaves the verifier opens, and their contents.
    leaves: Vec<(usize, Vec<S::F>)>,
}

impl<S, EF> CConfig<S, EF>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    /// A simulated proof of `publics`, without a witness, for the honest
    /// verifier whose challenges are `challenges` and with the randomness of
    /// `seed` (feature `test-config`; module documentation).
    ///
    /// # Panics
    ///
    /// If the configuration grinds anywhere, `publics` is not the system's,
    /// or the challenges run out.
    #[doc(hidden)]
    pub fn simulate(&self, publics: &[S::F], challenges: &[S::F], seed: [u8; 32]) -> Vec<u8> {
        let dims = &self.dims;
        assert_eq!(
            dims.pow,
            PowSites::default(),
            "a simulated transcript grinds nowhere"
        );
        assert_eq!(publics.len(), self.r1cs.num_public(), "public values");
        let n = dims.stages.len();
        let mut rng = ProofRng::<S>::bulk_from_seed(seed, self.bulk);
        // The challenges are given, so what this transcript observes decides
        // nothing: it serves them in the verifier's own order.
        let mut t = transcript::programmed::<S>(&[], publics, challenges);

        // The reduction, every message of it uniform; the claim is the
        // verifier's own.
        let reduction = Reduction {
            mask_sum: one(&mut rng),
            zero_pow: S::F::ZERO,
            rounds: (0..=dims.log_witness)
                .map(|_| core::array::from_fn(|_| one(&mut rng)))
                .collect::<Vec<[EF; TERMS]>>(),
            values: core::array::from_fn(|_| one(&mut rng)),
            batch_pow: S::F::ZERO,
        };
        let statement = Statement {
            r1cs: &self.r1cs,
            publics,
        };
        let mut claim: Claim<EF> =
            outer::verify(dims, &statement, &reduction, &mut t, &mut Hooks::none())
                .expect("no grinding, and a challenge out of {0, 1}");

        let mut stages: Vec<Simulated<S, EF>> = Vec::with_capacity(n);
        for (i, stage) in dims.stages.iter().enumerate().take(n - 1) {
            let first = i == 0;
            let sumcheck = sumcheck_messages::<S, EF>(stage, &mut rng);
            let folded = verify_sumcheck(first, &sumcheck, claim, dims.pow.fold, &mut t)
                .expect("no grinding");
            let (point, pad_form) =
                sample_out_of_domain(stage.pad, &mut t).expect("a pad form that is not zero");
            let ood = OutOfDomain {
                point,
                pad_form,
                answer: one(&mut rng),
            };
            let queries = sample_queries(stage, &mut t);
            let leaves = distinct(&queries);
            let width = column_elems::<S::F, EF>(first, stage.log_fold);
            let columns: Vec<Vec<S::F>> = leaves.iter().map(|_| draw(&mut rng, width)).collect();
            let folds = folds_of::<S, EF>(first, &leaves, &columns, &folded.gamma);
            let rho: EF = t.sample_ext();
            claim = next_claim(
                &stage.row,
                &folded,
                &ood,
                &query_columns::<S::F, EF>(stage, &queries, &leaves, &folds),
                rho,
            );
            stages.push(Simulated {
                sumcheck,
                answer: ood.answer,
                leaves: leaves.into_iter().zip(columns).collect(),
            });
        }

        // The base case: the disclosure is uniform, `μ_⋆` is what the
        // verifier's check asks of it, and the mask row's values at the
        // queried points are what the verifier recomputes.
        let last = dims.last();
        let first = n == 1;
        let sumcheck = sumcheck_messages::<S, EF>(last, &mut rng);
        let folded =
            verify_sumcheck(first, &sumcheck, claim, dims.pow.fold, &mut t).expect("no grinding");
        // `γ_⋆` follows `μ_⋆` in the transcript, and an observation decides no
        // given challenge, so it is read before `μ_⋆` is made up.
        let gamma: EF = t.sample_ext();
        let row = &last.row;
        let disclosure = Rows {
            main: draw(&mut rng, row.main),
            aux: draw(&mut rng, row.aux),
            mask: draw(&mut rng, row.mask),
            seed: draw(&mut rng, row.seed),
        };
        let masked_value = folded.on(&disclosure) - folded.value * gamma;
        let queries = sample_queries(last, &mut t);
        let leaves = distinct(&queries);
        let width = column_elems::<S::F, EF>(first, last.log_fold);
        let columns: Vec<Vec<S::F>> = leaves.iter().map(|_| draw(&mut rng, width)).collect();
        let folds = folds_of::<S, EF>(first, &leaves, &columns, &folded.gamma);
        let contents: Vec<(usize, Vec<S::F>)> = leaves
            .iter()
            .zip(&folds)
            .zip(&columns)
            .map(|((&x, &fold), column)| {
                let point = domain_point::<S::F>(last.log_domain, x);
                let g: EF = eval_row_at(&disclosure, point) - fold * gamma;
                let content = [column.clone(), g.as_basis_coefficients_slice().to_vec()].concat();
                (x, content)
            })
            .collect();
        stages.push(Simulated {
            sumcheck,
            answer: EF::ZERO,
            leaves: contents,
        });

        // The trees, then the proof: the openings and the caps come from
        // them, the mask row's values left out of the last opening.
        let trees: Vec<Tree<S>> = dims
            .stages
            .iter()
            .zip(&stages)
            .enumerate()
            .map(|(i, (stage, simulated))| {
                let mut width = column_elems::<S::F, EF>(i == 0, stage.log_fold);
                if i + 1 == n {
                    width += EF::DIMENSION;
                }
                commit_leaves::<S>(stage, width, &simulated.leaves, dims.salt_elems, &mut rng)
            })
            .collect();
        let opening = |i: usize| -> MultiOpening<S> {
            let leaves: Vec<usize> = stages[i].leaves.iter().map(|&(x, _)| x).collect();
            trees[i].open(&leaves)
        };
        let switches = stages[..n - 1]
            .iter()
            .enumerate()
            .map(|(i, simulated)| CodeSwitch {
                sumcheck: simulated.sumcheck.clone(),
                cap: trees[i + 1].cap().clone(),
                ood_pow: S::F::ZERO,
                answer: simulated.answer,
                query_pow: S::F::ZERO,
                batch_pow: S::F::ZERO,
                opening: opening(i),
            })
            .collect();
        let mut base_opening = opening(n - 1);
        for r in &mut base_opening.rows {
            r.truncate(r.len() - EF::DIMENSION);
        }
        let proof = CProof {
            cap: trees[0].cap().clone(),
            reduction,
            iopp: IoppProof {
                switches,
                last: LastStage {
                    sumcheck: stages[n - 1].sumcheck.clone(),
                    base: BaseCase {
                        masked_value,
                        batch_pow: S::F::ZERO,
                        disclosure,
                        query_pow: S::F::ZERO,
                        opening: base_opening,
                    },
                },
            },
        };
        proof.to_bytes()
    }
}

/// The folds of the chosen columns, by the verifier's own folding.
fn folds_of<S: Suite, EF: BExt<S::F>>(
    first: bool,
    leaves: &[usize],
    columns: &[Vec<S::F>],
    gamma: &[EF],
) -> Vec<EF> {
    let opening = MultiOpening::<S> {
        rows: columns.to_vec(),
        salts: Vec::new(),
        siblings: Vec::new(),
    };
    fold_columns(first, leaves, &opening, gamma).expect("one column per leaf")
}
