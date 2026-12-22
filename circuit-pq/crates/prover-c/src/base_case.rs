//! The base case (spec §14.6, *The base case*; ePrint 2026/391,
//! Construction 7.2): the last stage's folded row is disclosed under a
//! one-time mask row `g`, committed with the last oracle. The verifier
//! checks the folded claim on the disclosure and recomputes `g(x)` at each
//! queried point, so that the opened leaf authenticates it.

use p3_field::{Field, TwoAdicField};
use pq_primitives::Suite;
use pq_prover::ProofRng;
use pq_prover_b::Transcript;
use pq_prover_b::field::BExt;
use pq_prover_b::merkle::{self, Cap, MultiOpening, Tree};

use crate::code::{Rows, domain_point, eval_row_at};
use crate::config::{Dims, RowLayout};
use crate::hooks::Hooks;
use crate::iopp::VerifyError;
use crate::rng::draw;
use crate::stage::{Folded, column_elems, distinct, fold_columns, sample_queries};

/// The messages of the base case.
pub struct BaseCase<S: Suite, EF> {
    /// `μ_⋆`, the folded form's value on the mask row.
    pub masked_value: EF,
    /// The proof-of-work witness before `γ_⋆`.
    pub batch_pow: S::F,
    /// `(f*, v*, s*, r*)`.
    pub disclosure: Rows<EF>,
    /// The proof-of-work witness before the query indices.
    pub query_pow: S::F,
    /// The last oracle's opening, without `g`'s values.
    pub opening: MultiOpening<S>,
}

/// The mask row `g`, every part uniform over `EF` and drawn in the order
/// `f_⋆`, `v_⋆`, `s_⋆`, `r_⋆`.
pub fn mask_row<S: Suite, EF: BExt<S::F>>(row: &RowLayout, rng: &mut ProofRng<S>) -> Rows<EF> {
    Rows {
        main: draw(rng, row.main),
        aux: draw(rng, row.aux),
        mask: draw(rng, row.mask),
        seed: draw(rng, row.seed),
    }
}

/// `g + γ·row`, part by part.
pub(crate) fn combine<EF: Field>(g: &Rows<EF>, row: &Rows<EF>, gamma: EF) -> Rows<EF> {
    let add = |g: &[EF], x: &[EF]| g.iter().zip(x).map(|(&g, &x)| g + x * gamma).collect();
    Rows {
        main: add(&g.main, &row.main),
        aux: add(&g.aux, &row.aux),
        mask: add(&g.mask, &row.mask),
        seed: add(&g.seed, &row.seed),
    }
}

/// Observes the disclosure in the order `f*`, `v*`, `s*`, `r*`.
fn observe<S: Suite, EF: BExt<S::F>>(row: &Rows<EF>, transcript: &mut Transcript<S>) {
    for part in [&row.main, &row.aux, &row.mask, &row.seed] {
        part.iter().for_each(|x| transcript.observe_ext(x));
    }
}

/// The prover's side: `row` is the last stage's folded row, `g` the mask row
/// committed in `tree`.
pub(crate) fn prove<S, EF>(
    dims: &Dims,
    folded: &Folded<EF>,
    row: &Rows<EF>,
    g: &Rows<EF>,
    tree: &Tree<S>,
    transcript: &mut Transcript<S>,
    hooks: &Hooks<'_, S::F>,
) -> BaseCase<S, EF>
where
    S: Suite,
    S::F: TwoAdicField,
    EF: BExt<S::F>,
{
    let (stage, pow) = (dims.last(), &dims.pow);
    let (masked_value, foreseen) =
        hooks.masked_value(folded.on(g), pow, folded, (g, row), transcript);
    transcript.observe_ext(&masked_value);
    let batch_pow = transcript.grind(pow.batch);
    let gamma: EF = transcript.sample_ext();
    foreseen.check(transcript, &[gamma]);
    let disclosure = hooks.disclosure(
        combine(g, row, gamma),
        folded,
        masked_value + folded.value * gamma,
    );
    observe(&disclosure, transcript);
    let query_pow = transcript.grind(pow.query);
    let queries = sample_queries(stage, transcript);
    let mut opening = tree.open(&queries);
    // The verifier recomputes g's values: they are not sent.
    for r in &mut opening.rows {
        r.truncate(r.len() - EF::DIMENSION);
    }
    BaseCase {
        masked_value,
        batch_pow,
        disclosure,
        query_pow,
        opening,
    }
}

/// The verifier's side, for the last oracle's `cap`.
pub(crate) fn verify<S, EF>(
    dims: &Dims,
    folded: &Folded<EF>,
    cap: &Cap<S>,
    proof: &BaseCase<S, EF>,
    transcript: &mut Transcript<S>,
) -> Result<(), VerifyError>
where
    S: Suite,
    S::F: TwoAdicField,
    EF: BExt<S::F>,
{
    let (stage, pow) = (dims.last(), &dims.pow);
    let number = dims.stages.len();
    let first = number == 1;
    let merkle_error = |error| VerifyError::Merkle {
        stage: number,
        error,
    };
    let pow_error = |site| VerifyError::Pow {
        stage: number,
        site,
    };
    transcript.observe_ext(&proof.masked_value);
    if !transcript.check_pow(pow.batch, proof.batch_pow) {
        return Err(pow_error("pow_batch"));
    }
    let gamma: EF = transcript.sample_ext();
    observe(&proof.disclosure, transcript);
    if !transcript.check_pow(pow.query, proof.query_pow) {
        return Err(pow_error("pow_query"));
    }
    let leaves = distinct(&sample_queries(stage, transcript));

    if folded.on(&proof.disclosure) != proof.masked_value + folded.value * gamma {
        return Err(VerifyError::BaseCase);
    }
    let columns =
        fold_columns(first, &leaves, &proof.opening, &folded.gamma).map_err(merkle_error)?;
    let mut opening = proof.opening.clone();
    for ((&x, &column), r) in leaves.iter().zip(&columns).zip(&mut opening.rows) {
        let point = domain_point::<S::F>(stage.log_domain, x);
        let g: EF = eval_row_at(&proof.disclosure, point) - column * gamma;
        r.extend_from_slice(g.as_basis_coefficients_slice());
    }
    let width = column_elems::<S::F, EF>(first, stage.log_fold) + EF::DIMENSION;
    merkle::verify_opening::<S>(
        cap,
        1 << stage.log_domain,
        None,
        &leaves,
        &opening,
        &[width],
        dims.salt_elems,
    )
    .map_err(merkle_error)
}

// Clone without a bound on the suite marker `S`.
impl<S: Suite, EF: Clone> Clone for BaseCase<S, EF> {
    fn clone(&self) -> Self {
        Self {
            masked_value: self.masked_value.clone(),
            batch_pow: self.batch_pow,
            disclosure: self.disclosure.clone(),
            query_pow: self.query_pow,
            opening: self.opening.clone(),
        }
    }
}
