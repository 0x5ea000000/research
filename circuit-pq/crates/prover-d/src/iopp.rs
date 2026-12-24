//! The masked WHIR for a linear claim (ePrint 2026/391, Construction 11.1, as
//! prover C's, spec §14.6): `μ = ⟨c, M⟩` on the message `M` of a first oracle
//! over `K` that the caller committed ([`commit_first`]).
//!
//! **Order**, per stage: the masked sumcheck ([`crate::stage`]), then for `i <
//! n` the code switch (the next oracle's root, `z` and `β`, the answer `y`, a
//! proof of work, the queries, the opening of oracle `i`, `ρ`), for `i = n`
//! the base case ([`crate::base_case`]). The next oracle's message is the
//! folded row's `used` coefficients, then the pad.
//!
//! The caller binds the transcript: before [`prove`] and [`verify`] it has
//! absorbed the first oracle's root, and every value the claim depends on.
//! The first oracle and the generators ([`Forks`]) serve one attempt, and
//! [`prove`] consumes the oracle: two proofs on one oracle would share its
//! masks and its seeds.

use core::fmt;

use crate::base_case::{self, BaseCase};
use crate::config::Dims;
use crate::encode::{DecodeError, Reader, Writer};
use crate::field::{EF, K};
use crate::merkle::{self, Hash, MerkleError, Opening};
use crate::rng::{self, Forks};
use crate::stage::{
    Claim, Elem, Oracle, OutOfDomain, OutOfDraws, SumcheckMessages, distinct, elem_dim,
    fold_columns, next_claim, ood_answer, prove_sumcheck, sample_out_of_domain, sample_queries,
    verify_sumcheck,
};
use crate::transcript::Transcript;

/// The messages of a stage `i < n`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodeSwitch {
    /// The sumcheck's.
    pub sumcheck: SumcheckMessages,
    /// The root of oracle `i + 1`.
    pub root: Hash,
    /// `y_i`.
    pub answer: EF,
    /// The proof-of-work witness before the query indices.
    pub query_pow: u64,
    /// The opening of oracle `i`.
    pub opening: Opening,
}

/// The messages of the last stage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LastStage {
    /// The sumcheck's.
    pub sumcheck: SumcheckMessages,
    /// The base case's.
    pub base: BaseCase,
}

/// A proof of a linear claim on a committed first oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IoppProof {
    /// The stages `1, …, n − 1`.
    pub switches: Vec<CodeSwitch>,
    /// Stage `n`.
    pub last: LastStage,
}

/// Why a proof is rejected. Stages count from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The proof-of-work witness before a stage's queries fails.
    Pow {
        /// The stage.
        stage: usize,
    },
    /// A resampled challenge needs a ninth draw.
    OutOfDraws,
    /// The opening of a stage's oracle is rejected. At the last stage the
    /// leaves hold the mask row's values that the disclosure gives, so a
    /// disclosure that contradicts the oracle is a mismatch here.
    Merkle {
        /// The stage.
        stage: usize,
        /// The tree's verdict.
        error: MerkleError,
    },
    /// The disclosed row does not satisfy the folded claim.
    BaseCase,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pow { stage } => write!(f, "stage {stage}: proof of work before the queries"),
            Self::OutOfDraws => write!(f, "{OutOfDraws}"),
            Self::Merkle { stage, error } => write!(f, "stage {stage}'s oracle: {error}"),
            Self::BaseCase => write!(f, "the disclosed row does not satisfy the claim"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<OutOfDraws> for VerifyError {
    fn from(_: OutOfDraws) -> Self {
        Self::OutOfDraws
    }
}

/// Commits stage `i`'s oracle (from 0) of the flat message `message`, with
/// the base case's mask row at the last stage.
fn commit<T: Elem>(dims: &Dims, i: usize, message: &[T], forks: &mut Forks) -> Oracle {
    let stage = &dims.stages[i];
    let last = i + 1 == dims.stages.len();
    let g = last.then(|| base_case::mask_row(stage, &mut forks.base_case));
    let rng = &mut forks.stages[i];
    Oracle::commit(stage, message, g, dims.salt_elems, rng, &mut forks.salts)
}

/// Oracle 1 of the packed message, before anything is absorbed.
pub fn commit_first(dims: &Dims, message: &[K], forks: &mut Forks) -> Oracle {
    commit(dims, 0, message, forks)
}

/// The prover, from oracle 1 and the claim on its flat message.
///
/// # Errors
///
/// [`OutOfDraws`] when a resampling runs out: the caller starts another
/// attempt, with fresh generators and a new first oracle.
pub fn prove(
    dims: &Dims,
    first: Oracle,
    claim: Claim,
    forks: &mut Forks,
    transcript: &mut Transcript,
) -> Result<IoppProof, OutOfDraws> {
    let (mut oracle, mut claim) = (first, claim);
    let mut switches = Vec::new();
    for (i, stage) in dims.stages[..dims.stages.len() - 1].iter().enumerate() {
        let (sumcheck, folded, row) = prove_sumcheck(stage, &oracle, &claim, transcript);
        let pad = rng::efs(&mut forks.pads[i], stage.pad);
        let next = commit(dims, i + 1, &[&row[..], &pad].concat(), forks);
        transcript.absorb(&next.root());
        let (point, pad_form) = sample_out_of_domain(stage.pad, transcript)?;
        let answer = ood_answer(stage, &row, &pad, point, &pad_form);
        transcript.absorb_ef(&[answer]);
        let query_pow = transcript.grind(stage.pow);
        let queries = sample_queries(stage, transcript);
        let leaves = distinct(&queries);
        let opening = oracle.open(&leaves);
        let columns = fold_columns(&queries, &leaves, &opening, &folded.gamma, elem_dim(i));
        let ood = OutOfDomain {
            point,
            pad_form,
            answer,
        };
        claim = next_claim(stage, folded, &ood, &columns, transcript.sample());
        switches.push(CodeSwitch {
            sumcheck,
            root: next.root(),
            answer,
            query_pow,
            opening,
        });
        oracle = next;
    }
    let (sumcheck, folded, row) = prove_sumcheck(dims.last(), &oracle, &claim, transcript);
    let base = base_case::prove(dims, &folded, &row, &oracle, transcript);
    Ok(IoppProof {
        switches,
        last: LastStage { sumcheck, base },
    })
}

/// The verifier, for the first oracle's `root`. `proof` has the lengths of
/// `dims`, which [`decode`] gives.
///
/// # Errors
///
/// A [`VerifyError`].
pub fn verify(
    dims: &Dims,
    root: &Hash,
    claim: Claim,
    proof: &IoppProof,
    transcript: &mut Transcript,
) -> Result<(), VerifyError> {
    let (mut root, mut claim) = (root, claim);
    for (i, (stage, switch)) in dims.stages.iter().zip(&proof.switches).enumerate() {
        let number = i + 1;
        let folded = verify_sumcheck(stage, &claim, &switch.sumcheck, transcript);
        transcript.absorb(&switch.root);
        let (point, pad_form) = sample_out_of_domain(stage.pad, transcript)?;
        transcript.absorb_ef(&[switch.answer]);
        if !transcript.check_pow(stage.pow, switch.query_pow) {
            return Err(VerifyError::Pow { stage: number });
        }
        let queries = sample_queries(stage, transcript);
        let leaves = distinct(&queries);
        let leaf_len = sent_leaf_len(dims, i);
        merkle::verify(root, stage.log_domain, leaf_len, &leaves, &switch.opening).map_err(
            |error| VerifyError::Merkle {
                stage: number,
                error,
            },
        )?;
        let gamma = &folded.gamma;
        let columns = fold_columns(&queries, &leaves, &switch.opening, gamma, elem_dim(i));
        let ood = OutOfDomain {
            point,
            pad_form,
            answer: switch.answer,
        };
        claim = next_claim(stage, folded, &ood, &columns, transcript.sample());
        root = &switch.root;
    }
    let folded = verify_sumcheck(dims.last(), &claim, &proof.last.sumcheck, transcript);
    base_case::verify(dims, &folded, root, &proof.last.base, transcript)
}

/// The `K` elements of a leaf of stage `i` (from 0) as sent: the columns and
/// the salt, at the last stage without the mask row's value.
pub(crate) fn sent_leaf_len(dims: &Dims, i: usize) -> usize {
    (elem_dim(i) << dims.stages[i].log_fold) + dims.salt_elems
}

/// Writes, per stage, `µ̃_i` and its rounds (`h_0, h_2` each); then for `i <
/// n` the root of oracle `i + 1`, `y_i`, the proof-of-work witness (`u64` LE)
/// and the opening of oracle `i`; for `i = n` `μ_⋆`, the disclosure, the
/// witness and the opening of oracle `n`.
pub fn encode(proof: &IoppProof, w: &mut Writer) {
    let sumcheck = |m: &SumcheckMessages, w: &mut Writer| {
        w.efs(&[m.mask_sum]);
        m.rounds.iter().for_each(|round| w.efs(round));
    };
    for switch in &proof.switches {
        sumcheck(&switch.sumcheck, w);
        w.hash(&switch.root);
        w.efs(&[switch.answer]);
        w.nonce(switch.query_pow);
        w.opening(&switch.opening);
    }
    let LastStage {
        sumcheck: last,
        base,
    } = &proof.last;
    sumcheck(last, w);
    w.efs(&[base.masked_value]);
    w.efs(&base.disclosure);
    w.nonce(base.query_pow);
    w.opening(&base.opening);
}

/// Reads what [`encode`] writes, at the lengths `dims`.
///
/// # Errors
///
/// A [`DecodeError`].
pub fn decode(dims: &Dims, r: &mut Reader<'_>) -> Result<IoppProof, DecodeError> {
    let sumcheck = |log_fold: usize, r: &mut Reader<'_>| {
        Ok(SumcheckMessages {
            mask_sum: r.ef()?,
            rounds: r.rounds(log_fold)?,
        })
    };
    let n = dims.stages.len();
    let mut switches = Vec::with_capacity(n - 1);
    for (i, stage) in dims.stages[..n - 1].iter().enumerate() {
        switches.push(CodeSwitch {
            sumcheck: sumcheck(stage.log_fold, r)?,
            root: r.hash()?,
            answer: r.ef()?,
            query_pow: r.nonce()?,
            opening: r.opening(stage, sent_leaf_len(dims, i))?,
        });
    }
    let stage = dims.last();
    let last = LastStage {
        sumcheck: sumcheck(stage.log_fold, r)?,
        base: BaseCase {
            masked_value: r.ef()?,
            disclosure: r.efs(stage.used)?,
            query_pow: r.nonce()?,
            opening: r.opening(stage, sent_leaf_len(dims, n - 1))?,
        },
    };
    Ok(IoppProof { switches, last })
}

#[cfg(test)]
mod tests {
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use super::*;
    use crate::config::{DParams, Shape, StageParams, stages};
    use crate::field::PrimeCharacteristicRing;

    /// A true claim verifies; a false one, proven honestly otherwise, fails
    /// at the base case, and so does a wrong message; for one to three
    /// stages.
    #[test]
    fn linear_claims_on_a_committed_oracle() {
        let mut rng = StdRng::seed_from_u64(1);
        for foldings in [
            vec![(3, 6), (2, 6)],
            vec![(4, 5)],
            vec![(1, 3), (2, 4), (1, 5)],
        ] {
            let params = DParams {
                stages: foldings
                    .iter()
                    .map(|&(log_fold, queries)| StageParams {
                        log_fold,
                        log_inv_rate: 2,
                        queries,
                        pow: 6,
                    })
                    .collect(),
                salt_elems: 3,
            };
            let dims = Dims {
                // Not read by the stages.
                shape: Shape {
                    log_half: 0,
                    witness_len: 0,
                },
                stages: stages(100, &params).unwrap(),
                salt_elems: 3,
            };
            let message: Vec<K> = (0..100).map(|_| rng::k(&mut rng)).collect();
            let form = rng::efs(&mut rng, 100);
            let value: EF = form.iter().zip(&message).map(|(&c, &m)| c * m).sum();
            let run_with = |value: EF, message: &[K], tamper: &dyn Fn(&mut IoppProof)| {
                let claim = Claim {
                    form: form.clone(),
                    value,
                };
                let mut forks = Forks::new(&[], 0, &[], &[], &[7; 32], dims.stages.len());
                let first = commit_first(&dims, message, &mut forks);
                let root = first.root();
                let mut t = Transcript::new("test");
                let mut proof = prove(&dims, first, claim.clone(), &mut forks, &mut t).unwrap();
                tamper(&mut proof);
                verify(&dims, &root, claim, &proof, &mut Transcript::new("test"))
            };
            let run = |value: EF, message: &[K]| run_with(value, message, &|_| ());
            assert_eq!(run(value, &message), Ok(()));
            // Another witness fails its stage's proof of work.
            let n = dims.stages.len();
            assert_eq!(
                run_with(value, &message, &|p| p.last.base.query_pow ^= 1 << 40),
                Err(VerifyError::Pow { stage: n })
            );
            if n > 1 {
                assert_eq!(
                    run_with(value, &message, &|p| p.switches[0].query_pow ^= 1 << 40),
                    Err(VerifyError::Pow { stage: 1 })
                );
            }
            assert_eq!(run(value + EF::ONE, &message), Err(VerifyError::BaseCase));
            let mut other = message.clone();
            other[50] += K::ONE;
            assert_eq!(run(value, &other), Err(VerifyError::BaseCase));
        }
    }
}
