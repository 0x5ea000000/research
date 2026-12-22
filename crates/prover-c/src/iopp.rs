//! The masked WHIR for a linear claim (spec §14.6, *Protocol order*,
//! item 8): `μ = ⟨c, f⟩ + ⟨d, v⟩` on the message `(f, v)` of a first oracle
//! over the base field that the caller committed ([`FirstOracle`]).
//!
//! The caller binds the transcript: before [`prove`] and [`verify`] it has
//! absorbed the first oracle's cap, and every value the claim depends on.
//! The first oracle and the generators ([`Forks`]) serve one attempt, and
//! [`prove`] consumes the oracle: when a resampling runs out
//! ([`OutOfDraws`]) the caller starts another attempt with fresh generators,
//! and draws and commits a new first oracle from them. Two proofs on one
//! oracle would share its masks, its seeds and, with one stage, the mask row
//! that hides the disclosure.
//!
//! The proof's encoding is §14.4's, from item `µ̃_1` on; the cap of oracle 1
//! is the caller's.

use core::fmt;

use p3_field::{BasedVectorSpace, TwoAdicField};
use pq_primitives::Suite;
use pq_prover_b::Transcript;
use pq_prover_b::encode::{DecodeError, Reader, Writer};
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::{self, Cap, MerkleError, MultiOpening};

use crate::base_case::{self, BaseCase, mask_row};
use crate::code::{Rows, domain_point};
use crate::config::{Dims, Stage};
use crate::hooks::Hooks;
use crate::mask::StageMask;
use crate::rng::{Forks, draw};
use crate::stage::{
    Claim, Folded, Oracle, OutOfDomain, OutOfDraws, SumcheckMessages, column_elems, distinct,
    fold_columns, next_aux, next_claim, ood_answer, prove_sumcheck_hooked, sample_out_of_domain,
    sample_queries, verify_sumcheck,
};

/// A stage's encoding randomness: its mask tuple and its seeds, row by row,
/// elements of `T`. Secret, so without `Debug`.
pub struct StageRandomness<T, EF> {
    /// `σ_i`.
    pub mask: StageMask<EF>,
    /// `r_b`, for every row `b`.
    pub seeds: Vec<T>,
}

impl<T, EF> StageRandomness<T, EF> {
    /// Stage `index + 1`'s, from its own generator: `σ`, then the seeds.
    fn draw<S: Suite>(stage: &Stage, index: usize, forks: &mut Forks<S>) -> Self
    where
        T: BasedVectorSpace<S::F>,
        EF: BExt<S::F>,
    {
        let rng = &mut forks.stages[index];
        Self {
            mask: StageMask::draw(rng, stage.log_fold),
            seeds: draw(rng, stage.row.seed << stage.log_fold),
        }
    }

    /// The first oracle's, which the caller hands to
    /// [`FirstOracle::commit`].
    pub fn first<S: Suite>(dims: &Dims, forks: &mut Forks<S>) -> Self
    where
        T: BasedVectorSpace<S::F>,
        EF: BExt<S::F>,
    {
        Self::draw(&dims.stages[0], 0, forks)
    }
}

/// The first oracle, over the base field, with the base-case mask row when
/// there is one stage. Secret, so without `Debug`.
pub struct FirstOracle<S: Suite, EF> {
    /// The oracle.
    pub oracle: Oracle<S, S::F, EF>,
    /// `g`, if `n = 1`.
    base_mask: Option<Rows<EF>>,
}

impl<S, EF> FirstOracle<S, EF>
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    /// Commits the flat message `(main, aux)`, of `2^{k_1}·ℓ_1` and
    /// `2^{k_1}·a_1` base elements, with the given randomness.
    ///
    /// # Panics
    ///
    /// If a length is not the first stage's.
    pub fn commit(
        dims: &Dims,
        main: Vec<S::F>,
        aux: Vec<S::F>,
        randomness: StageRandomness<S::F, EF>,
        forks: &mut Forks<S>,
    ) -> Self {
        Self::commit_hooked(dims, main, aux, randomness, forks, &Hooks::<S::F>::none())
    }

    /// [`Self::commit`] with the test hooks `hooks`.
    ///
    /// # Panics
    ///
    /// If a length is not the first stage's.
    pub(crate) fn commit_hooked(
        dims: &Dims,
        main: Vec<S::F>,
        aux: Vec<S::F>,
        randomness: StageRandomness<S::F, EF>,
        forks: &mut Forks<S>,
        hooks: &Hooks<'_, S::F>,
    ) -> Self {
        let stage = &dims.stages[0];
        let base_mask = (dims.stages.len() == 1).then(|| {
            let mut g = mask_row(&stage.row, &mut forks.base_case);
            hooks.base_row(&mut g);
            g
        });
        let StageRandomness { mask, seeds } = randomness;
        let rows = Rows {
            main,
            aux,
            mask: mask.base_slots(),
            seed: seeds,
        };
        let oracle = Oracle::commit_hooked(
            stage,
            rows,
            mask,
            base_mask.as_ref(),
            dims.salt_elems,
            &mut forks.salts,
            hooks,
        );
        Self { oracle, base_mask }
    }

    /// The oracle's cap, which the caller absorbs.
    pub fn cap(&self) -> &Cap<S> {
        self.oracle.tree.cap()
    }
}

/// The messages of a stage `i < n`.
pub struct CodeSwitch<S: Suite, EF> {
    /// The sumcheck's.
    pub sumcheck: SumcheckMessages<S::F, EF>,
    /// The cap of oracle `i + 1`.
    pub cap: Cap<S>,
    /// The proof-of-work witness before the out-of-domain point.
    pub ood_pow: S::F,
    /// `y_i`.
    pub answer: EF,
    /// The proof-of-work witness before the query indices.
    pub query_pow: S::F,
    /// The proof-of-work witness before `ρ_i`.
    pub batch_pow: S::F,
    /// The opening of oracle `i`.
    pub opening: MultiOpening<S>,
}

/// The messages of the last stage.
pub struct LastStage<S: Suite, EF> {
    /// The sumcheck's.
    pub sumcheck: SumcheckMessages<S::F, EF>,
    /// The base case's.
    pub base: BaseCase<S, EF>,
}

/// A proof of a linear claim on a committed first oracle.
pub struct IoppProof<S: Suite, EF> {
    /// The stages `1, …, n − 1`.
    pub switches: Vec<CodeSwitch<S, EF>>,
    /// Stage `n`.
    pub last: LastStage<S, EF>,
}

// Clone without a bound on the suite marker `S`.
impl<S: Suite, EF: Clone> Clone for CodeSwitch<S, EF> {
    fn clone(&self) -> Self {
        Self {
            sumcheck: self.sumcheck.clone(),
            cap: self.cap.clone(),
            ood_pow: self.ood_pow,
            answer: self.answer.clone(),
            query_pow: self.query_pow,
            batch_pow: self.batch_pow,
            opening: self.opening.clone(),
        }
    }
}

impl<S: Suite, EF: Clone> Clone for LastStage<S, EF> {
    fn clone(&self) -> Self {
        Self {
            sumcheck: self.sumcheck.clone(),
            base: self.base.clone(),
        }
    }
}

impl<S: Suite, EF: Clone> Clone for IoppProof<S, EF> {
    fn clone(&self) -> Self {
        Self {
            switches: self.switches.clone(),
            last: self.last.clone(),
        }
    }
}

/// Why a proof is rejected. Stages count from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// A length of the claim, the first cap or the proof is not the
    /// configuration's.
    Shape,
    /// A proof-of-work witness of a stage fails at the named site.
    Pow { stage: usize, site: &'static str },
    /// A resampled challenge needs a ninth draw.
    OutOfDraws,
    /// The opening of a stage's oracle is rejected. At the last stage the
    /// leaves hold the mask row's values that the disclosure gives, so a
    /// disclosure that contradicts the oracle is a mismatch here.
    Merkle { stage: usize, error: MerkleError },
    /// The disclosed row does not satisfy the folded claim.
    BaseCase,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape => write!(f, "a length is not the configuration's"),
            Self::Pow { stage, site } => write!(f, "stage {stage}: proof of work at {site}"),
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

/// The queried points with their folded columns, in draw order, repeats
/// included. `folds` holds one value per leaf of `leaves`.
pub(crate) fn query_columns<F: TwoAdicField, EF: Copy>(
    stage: &Stage,
    queries: &[usize],
    leaves: &[usize],
    folds: &[EF],
) -> Vec<(F, EF)> {
    queries
        .iter()
        .map(|x| {
            let at = leaves.partition_point(|l| l < x);
            (domain_point(stage.log_domain, *x), folds[at])
        })
        .collect()
}

/// Proves `claim` on the message of `first`: the masked WHIR alone, as the
/// tests run it. The prover of a statement ([`crate::CConfig::prove`]) calls
/// the same code with its test hooks.
///
/// # Errors
///
/// [`OutOfDraws`]: the attempt is abandoned, and nothing of it may be
/// released. A restart takes fresh generators and a new first oracle.
///
/// # Panics
///
/// If `first`, `claim` or `forks` is not of the configuration `dims`.
pub fn prove<S, EF>(
    dims: &Dims,
    first: FirstOracle<S, EF>,
    claim: Claim<EF>,
    transcript: &mut Transcript<S>,
    forks: &mut Forks<S>,
) -> Result<IoppProof<S, EF>, OutOfDraws>
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    prove_hooked(dims, first, claim, transcript, forks, &Hooks::none())
}

/// [`prove`] with the test hooks `hooks`.
pub(crate) fn prove_hooked<S, EF>(
    dims: &Dims,
    first: FirstOracle<S, EF>,
    claim: Claim<EF>,
    transcript: &mut Transcript<S>,
    forks: &mut Forks<S>,
    hooks: &Hooks<'_, S::F>,
) -> Result<IoppProof<S, EF>, OutOfDraws>
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let n = dims.stages.len();
    let FirstOracle {
        oracle: first,
        mut base_mask,
    } = first;
    let mut claim = claim;
    let mut switches = Vec::with_capacity(n - 1);
    // Oracle i for i ≥ 2, and the base-case mask row once it is committed.
    let mut later: Option<Oracle<S, EF, EF>> = None;
    let bits = dims.pow.fold;
    let fold = |number, later: &Option<Oracle<S, EF, EF>>, claim, transcript: &mut _| {
        if let Some(o) = later {
            prove_sumcheck_hooked(number, &o.rows, &o.mask, claim, bits, transcript, hooks)
        } else if let Some(rows) = hooks.extension_rows(&first.rows, &claim) {
            prove_sumcheck_hooked(number, &rows, &first.mask, claim, bits, transcript, hooks)
        } else {
            let rows = &first.rows;
            prove_sumcheck_hooked(number, rows, &first.mask, claim, bits, transcript, hooks)
        }
    };
    for (i, next) in dims.stages.iter().skip(1).enumerate() {
        let stage = &dims.stages[i];
        let (sumcheck, folded, row) = fold(i + 1, &later, claim, transcript);
        let row = hooks.next_row(row, i + 1, &folded);
        let tree = later.as_ref().map_or(&first.tree, |o| &o.tree);

        // The next oracle.
        let mut pad: Vec<EF> = draw(&mut forks.pads[i], stage.pad);
        hooks.pad(&mut pad);
        let mut randomness = StageRandomness::<EF, EF>::draw(next, i + 1, forks);
        hooks.stage_randomness(&mut randomness);
        let StageRandomness { mask, seeds } = randomness;
        let rows = Rows {
            main: row.main.clone(),
            aux: next_aux(&row, &pad),
            mask: mask.slots(),
            seed: seeds,
        };
        if i + 2 == n {
            let mut g = mask_row(&next.row, &mut forks.base_case);
            hooks.base_row(&mut g);
            base_mask = Some(g);
        }
        let oracle = Oracle::commit_hooked(
            next,
            rows,
            mask,
            base_mask.as_ref(),
            dims.salt_elems,
            &mut forks.salts,
            hooks,
        );
        let cap = oracle.tree.cap().clone();
        cap.iter().for_each(|d| transcript.observe_digest(d));

        // Out of domain.
        let ood_pow = transcript.grind(dims.pow.ood);
        let (point, pad_form) = sample_out_of_domain(stage.pad, transcript)?;
        let ood = OutOfDomain {
            point,
            answer: ood_answer(&row, &pad, point, &pad_form),
            pad_form,
        };
        let (ood, foreseen) = hooks.answer(ood, i + 1, dims, &folded, (&row, &pad), transcript);
        transcript.observe_ext(&ood.answer);

        // In domain.
        let query_pow = transcript.grind(dims.pow.query);
        let queries = sample_queries(stage, transcript);
        let leaves = distinct(&queries);
        let opening = tree.open(&leaves);
        let opening = hooks.columns(opening, i + 1, (stage, &leaves), &folded.gamma, &row);
        let folds =
            fold_columns(i == 0, &leaves, &opening, &folded.gamma).expect("the stage's columns");

        // Batching.
        let batch_pow = transcript.grind(dims.pow.batch);
        let rho = transcript.sample_ext();
        foreseen.check(transcript, &[rho]);
        claim = next_claim(
            &stage.row,
            &folded,
            &ood,
            &query_columns::<S::F, EF>(stage, &queries, &leaves, &folds),
            rho,
        );
        switches.push(CodeSwitch {
            sumcheck,
            cap,
            ood_pow,
            answer: ood.answer,
            query_pow,
            batch_pow,
            opening,
        });
        later = Some(oracle);
    }
    let (sumcheck, folded, row) = fold(n, &later, claim, transcript);
    let tree = later.as_ref().map_or(&first.tree, |o| &o.tree);
    let g = base_mask.as_ref().expect("drawn with oracle n");
    let base = base_case::prove(dims, &folded, &row, g, tree, transcript, hooks);
    Ok(IoppProof {
        switches,
        last: LastStage { sumcheck, base },
    })
}

/// Whether the claim, the first cap and the proof have the configuration's
/// lengths. The openings' are checked with their trees.
fn shape_ok<S: Suite, EF: BExt<S::F>>(
    dims: &Dims,
    first_cap: &Cap<S>,
    claim: &Claim<EF>,
    proof: &IoppProof<S, EF>,
) -> bool {
    let n = dims.stages.len();
    let head = &dims.stages[0];
    let last = dims.last();
    let cap_ok = |cap: &Cap<S>, stage: &Stage| {
        cap.len() == 1 << stage.cap_height && cap.iter().all(|d| d.0.len() == S::DIGEST_LEN)
    };
    let rounds_ok = |m: &SumcheckMessages<S::F, EF>, stage: &Stage| {
        m.rounds.len() == stage.log_fold && m.fold_pows.len() == stage.log_fold
    };
    claim.form.main.len() == head.row.main << head.log_fold
        && claim.form.aux.len() == head.row.aux << head.log_fold
        && cap_ok(first_cap, head)
        && proof.switches.len() == n - 1
        && proof
            .switches
            .iter()
            .zip(&dims.stages)
            .all(|(p, s)| rounds_ok(&p.sumcheck, s))
        && proof
            .switches
            .iter()
            .zip(&dims.stages[1..])
            .all(|(p, s)| cap_ok(&p.cap, s))
        && rounds_ok(&proof.last.sumcheck, last)
        && proof.last.base.disclosure.fits(&last.row, 1)
}

/// Verifies a proof of `claim` on the oracle of cap `first_cap`. It never
/// panics, whatever the proof.
///
/// # Errors
///
/// The first check that fails.
pub fn verify<S, EF>(
    dims: &Dims,
    first_cap: &Cap<S>,
    claim: Claim<EF>,
    proof: &IoppProof<S, EF>,
    transcript: &mut Transcript<S>,
) -> Result<(), VerifyError>
where
    S: Suite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    if !shape_ok(dims, first_cap, &claim, proof) {
        return Err(VerifyError::Shape);
    }
    let mut claim = claim;
    let mut cap = first_cap;
    for (i, (stage, p)) in dims.stages.iter().zip(&proof.switches).enumerate() {
        let merkle_error = |error| VerifyError::Merkle {
            stage: i + 1,
            error,
        };
        let pow_error = |site| VerifyError::Pow { stage: i + 1, site };
        let first = i == 0;
        let folded: Folded<EF> =
            verify_sumcheck(first, &p.sumcheck, claim, dims.pow.fold, transcript)
                .map_err(|_| pow_error("pow_fold"))?;
        p.cap.iter().for_each(|d| transcript.observe_digest(d));

        if !transcript.check_pow(dims.pow.ood, p.ood_pow) {
            return Err(pow_error("pow_ood"));
        }
        let (point, pad_form) = sample_out_of_domain(stage.pad, transcript)?;
        transcript.observe_ext(&p.answer);

        if !transcript.check_pow(dims.pow.query, p.query_pow) {
            return Err(pow_error("pow_query"));
        }
        let queries = sample_queries(stage, transcript);
        let leaves = distinct(&queries);
        merkle::verify_opening::<S>(
            cap,
            1 << stage.log_domain,
            None,
            &leaves,
            &p.opening,
            &[column_elems::<S::F, EF>(first, stage.log_fold)],
            dims.salt_elems,
        )
        .map_err(merkle_error)?;
        let folds =
            fold_columns(first, &leaves, &p.opening, &folded.gamma).map_err(merkle_error)?;

        if !transcript.check_pow(dims.pow.batch, p.batch_pow) {
            return Err(pow_error("pow_batch"));
        }
        let rho = transcript.sample_ext();
        claim = next_claim(
            &stage.row,
            &folded,
            &OutOfDomain {
                point,
                pad_form,
                answer: p.answer,
            },
            &query_columns::<S::F, EF>(stage, &queries, &leaves, &folds),
            rho,
        );
        cap = &p.cap;
    }
    let n = dims.stages.len();
    let folded = verify_sumcheck(
        n == 1,
        &proof.last.sumcheck,
        claim,
        dims.pow.fold,
        transcript,
    )
    .map_err(|_| VerifyError::Pow {
        stage: n,
        site: "pow_fold",
    })?;
    base_case::verify(dims, &folded, cap, &proof.last.base, transcript)
}

/// Encodes a proof (spec §14.4), in the order of *Protocol order*.
pub fn encode<S: Suite, EF: BExt<S::F>>(proof: &IoppProof<S, EF>, w: &mut Writer<S>) {
    let sumcheck = |w: &mut Writer<S>, m: &SumcheckMessages<S::F, EF>| {
        w.ext(&m.mask_sum);
        for (round, &witness) in m.rounds.iter().zip(&m.fold_pows) {
            round.iter().for_each(|c| w.ext(c));
            w.elem(witness);
        }
    };
    for p in &proof.switches {
        sumcheck(w, &p.sumcheck);
        p.cap.iter().for_each(|d| w.digest(d));
        w.elem(p.ood_pow);
        w.ext(&p.answer);
        w.elem(p.query_pow);
        w.elem(p.batch_pow);
        w.opening(&p.opening);
    }
    sumcheck(w, &proof.last.sumcheck);
    let base = &proof.last.base;
    w.ext(&base.masked_value);
    w.elem(base.batch_pow);
    let d = &base.disclosure;
    for part in [&d.main, &d.aux, &d.mask, &d.seed] {
        part.iter().for_each(|x| w.ext(x));
    }
    w.elem(base.query_pow);
    w.opening(&base.opening);
}

/// Decodes a proof of the configuration `dims`: every length from the
/// configuration, stage `i`'s opening of at most `t_i` leaves and
/// `t_i·(log2 m_i − c'_i)` siblings.
///
/// # Errors
///
/// A [`DecodeError`] for bytes that are not a proof's encoding. Trailing
/// bytes are the caller's to refuse ([`Reader::finish`]).
pub fn decode<S: Suite, EF: BExt<S::F>>(
    dims: &Dims,
    r: &mut Reader<'_, S>,
) -> Result<IoppProof<S, EF>, DecodeError> {
    type R<'a, S> = Reader<'a, S>;
    fn exts<S: Suite, EF: BExt<S::F>>(r: &mut R<'_, S>, n: usize) -> Result<Vec<EF>, DecodeError> {
        (0..n).map(|_| r.ext()).collect()
    }
    fn sumcheck<S: Suite, EF: BExt<S::F>>(
        r: &mut R<'_, S>,
        stage: &Stage,
    ) -> Result<SumcheckMessages<S::F, EF>, DecodeError> {
        let mask_sum = r.ext()?;
        let mut rounds = Vec::with_capacity(stage.log_fold);
        let mut fold_pows = Vec::with_capacity(stage.log_fold);
        for _ in 0..stage.log_fold {
            rounds.push([r.ext()?, r.ext()?]);
            fold_pows.push(r.elem()?);
        }
        Ok(SumcheckMessages {
            mask_sum,
            rounds,
            fold_pows,
        })
    }
    let opening = |r: &mut R<'_, S>, i: usize| {
        let stage = &dims.stages[i];
        let queries = stage.row.seed;
        r.opening(
            column_elems::<S::F, EF>(i == 0, stage.log_fold),
            dims.salt_elems,
            queries,
            queries.saturating_mul(stage.log_domain - stage.cap_height),
        )
    };
    let n = dims.stages.len();
    let mut switches = Vec::with_capacity(n - 1);
    for (i, next) in dims.stages.iter().enumerate().skip(1) {
        switches.push(CodeSwitch {
            sumcheck: sumcheck(r, &dims.stages[i - 1])?,
            cap: (0..1usize << next.cap_height)
                .map(|_| r.digest())
                .collect::<Result<_, _>>()?,
            ood_pow: r.elem()?,
            answer: r.ext()?,
            query_pow: r.elem()?,
            batch_pow: r.elem()?,
            opening: opening(r, i - 1)?,
        });
    }
    let row = &dims.last().row;
    let last = LastStage {
        sumcheck: sumcheck(r, dims.last())?,
        base: BaseCase {
            masked_value: r.ext()?,
            batch_pow: r.elem()?,
            disclosure: Rows {
                main: exts(r, row.main)?,
                aux: exts(r, row.aux)?,
                mask: exts(r, row.mask)?,
                seed: exts(r, row.seed)?,
            },
            query_pow: r.elem()?,
            opening: opening(r, n - 1)?,
        },
    };
    Ok(IoppProof { switches, last })
}

#[cfg(test)]
mod tests {
    use p3_goldilocks::Goldilocks;

    use super::*;
    use crate::config::RowLayout;

    /// A repeated query is one claim each time it is drawn.
    #[test]
    fn repeated_queries_keep_their_place() {
        let stage = Stage {
            log_fold: 1,
            row: RowLayout {
                main: 1,
                aux: 1,
                mask: 2,
                seed: 4,
            },
            pad: 1,
            log_domain: 3,
            cap_height: 0,
        };
        let queries = [6, 2, 6, 0];
        let leaves = distinct(&queries);
        assert_eq!(leaves, [0, 2, 6]);
        let columns = query_columns::<Goldilocks, _>(&stage, &queries, &leaves, &['a', 'b', 'c']);
        let point = |x| domain_point::<Goldilocks>(3, x);
        assert_eq!(
            columns,
            [
                (point(6), 'c'),
                (point(2), 'b'),
                (point(6), 'c'),
                (point(0), 'a')
            ]
        );
    }
}
