//! The base case (ePrint 2026/391, Construction 7.2, as prover C's, spec
//! §14.6): the last stage's folded row `M̄` is disclosed under a one-time mask
//! row `g`, committed with the last oracle. The verifier checks the folded
//! claim on the disclosure `d = g + γ_⋆·M̄` and recomputes `g(x) = P_d(x) +
//! γ_⋆·fold(x)` at each queried point, so that the opened leaf authenticates
//! it: `g` is never sent.

use rand::rngs::StdRng;

use crate::code::{basis_at, eq_table, point};
use crate::config::{Dims, Stage};
use crate::field::{EF, PrimeCharacteristicRing, dot};
use crate::iopp::VerifyError;
use crate::merkle::{self, Hash, MerkleError, Opening};
use crate::rng;
use crate::stage::{Folded, Oracle, distinct, elem_dim, fold_column, sample_queries};
use crate::transcript::Transcript;

/// The messages of the base case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseCase {
    /// `μ_⋆`, the folded form's value on the mask row.
    pub masked_value: EF,
    /// `d`, `used` elements.
    pub disclosure: Vec<EF>,
    /// The proof-of-work witness before the query indices.
    pub query_pow: u64,
    /// The last oracle's opening, without `g`'s values.
    pub opening: Opening,
}

/// The mask row `g`: uniform on the row's `used` coefficients, then zeros.
pub(crate) fn mask_row(stage: &Stage, rng: &mut StdRng) -> Vec<EF> {
    let mut g = rng::efs(rng, stage.used);
    g.resize(1 << stage.log_row, EF::ZERO);
    g
}

/// The prover's side: `row` is the folded row of the last stage's `oracle`.
///
/// # Panics
///
/// If the oracle holds no mask row.
pub(crate) fn prove(
    dims: &Dims,
    folded: &Folded,
    row: &[EF],
    oracle: &Oracle,
    transcript: &mut Transcript,
) -> BaseCase {
    let stage = dims.last();
    let g = oracle.mask_row.as_ref().expect("the last oracle's");
    let masked_value = dot(&folded.form, &g[..stage.used]);
    transcript.absorb_ef(&[masked_value]);
    let gamma = transcript.sample();
    let disclosure: Vec<EF> = g.iter().zip(row).map(|(&g, &m)| g + gamma * m).collect();
    transcript.absorb_ef(&disclosure);
    let query_pow = transcript.grind(stage.pow);
    let queries = sample_queries(stage, transcript);
    BaseCase {
        masked_value,
        disclosure,
        query_pow,
        opening: oracle.open(&distinct(&queries)),
    }
}

/// The verifier's side, for the last oracle's `root`.
pub(crate) fn verify(
    dims: &Dims,
    folded: &Folded,
    root: &Hash,
    proof: &BaseCase,
    transcript: &mut Transcript,
) -> Result<(), VerifyError> {
    let stage = dims.last();
    let number = dims.stages.len();
    let merkle_error = |error| VerifyError::Merkle {
        stage: number,
        error,
    };
    transcript.absorb_ef(&[proof.masked_value]);
    let gamma = transcript.sample();
    transcript.absorb_ef(&proof.disclosure);
    if dot(&folded.form, &proof.disclosure) != proof.masked_value + gamma * folded.value {
        return Err(VerifyError::BaseCase);
    }
    if !transcript.check_pow(stage.pow, proof.query_pow) {
        return Err(VerifyError::Pow { stage: number });
    }
    let leaves = distinct(&sample_queries(stage, transcript));
    let dim = elem_dim(number - 1);
    let columns = dim << stage.log_fold;
    let sent = &proof.opening.leaves;
    if sent.len() != leaves.len() || sent.iter().any(|l| l.len() != columns + dims.salt_elems) {
        return Err(merkle_error(MerkleError::Shape));
    }
    // The leaves as committed, `g(x)` put back between the columns and the
    // salt.
    let eq = eq_table(&folded.gamma);
    let full = leaves
        .iter()
        .zip(sent)
        .map(|(&x, leaf)| {
            let (column, salt) = leaf.split_at(columns);
            let basis = basis_at(point(x), stage.log_row);
            let g = dot(&basis[..stage.used], &proof.disclosure)
                + gamma * fold_column(column, &eq, dim);
            [column, &g.coefficients(), salt].concat()
        })
        .collect();
    let opening = Opening {
        leaves: full,
        siblings: proof.opening.siblings.clone(),
    };
    let leaf_len = columns + 3 + dims.salt_elems;
    merkle::verify(root, stage.log_domain, leaf_len, &leaves, &opening).map_err(merkle_error)
}
