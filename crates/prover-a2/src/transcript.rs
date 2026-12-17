//! A2's transcript up to the opening (spec §13.2, §13.5, §13.6): the
//! binding ([`binding`]), the circuit digest with its constraint
//! fingerprint ([`circuit_digest`]), the LogUp challenges' layout
//! ([`lookup_challenges`]), the zero-fingerprint check
//! ([`has_zero_fingerprint`]) and the restart predicates on `ζ`
//! ([`zeta_ok`]) and on the batching challenge
//! ([`alpha_in_proper_subfield`]).
//!
//! The transcript itself is prover A's duplex (`pq_prover::ProofChallenger`,
//! spec §1.5); from `TwoAdicFriPcs::open` on, it runs Plonky3's own
//! transcript on that duplex.

use std::collections::HashMap;

use p3_air::BaseAir;
use p3_field::{BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, TwoAdicField};
use p3_lookup::logup::RowEvalContext;
use p3_lookup::{Challenges, Kind, Lookup};
use p3_matrix::Matrix;
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixView};
use p3_matrix::stack::VerticalPair;
use p3_maybe_rayon::prelude::*;
use p3_uni_stark::{StarkGenericConfig, Val};
use pq_air::AirSuite;
use pq_circuit::Circuit;
use pq_primitives::{Digest, PROVER_A2_PROTOCOL, Suite, bytes_to_elems, proof_leaf_hash};
use pq_prover::{ByteInputsError, StatementId};

use crate::quotient::{self, PointValues};

/// A2's binding (spec §13.2): §2.6 O6's items 1–2 (the statement ID and
/// the suite name), the protocol string `PROVER_A2_PROTOCOL`, the
/// configuration list `config` (12 values, as `A2Params::config_list`
/// orders them), the circuit digest `digest` ([`circuit_digest`]) and the
/// byte inputs at the statement's fixed lengths; a byte string `b` as
/// `[|b|] ‖ bytes_to_elems(b)`, a list as its element count then its
/// elements. Byte inputs of another count or length are an `Err`, checked
/// before anything is built.
///
/// # Panics
///
/// If `digest` is not `D` elements or a configuration value is not below
/// `p` (neither comes from a verifier's input: the calculator refuses such
/// a configuration).
pub fn binding<S: Suite>(
    statement: &StatementId,
    config: &[u64; 12],
    digest: &Digest<S::F>,
    byte_inputs: &[&[u8]],
) -> Result<Vec<S::F>, ByteInputsError> {
    let expected = statement.byte_lengths();
    if byte_inputs.len() != expected.len()
        || byte_inputs.iter().zip(expected).any(|(b, &n)| b.len() != n)
    {
        return Err(ByteInputsError {
            expected: expected.to_vec(),
            got: byte_inputs.iter().map(|b| b.len()).collect(),
        });
    }
    assert_eq!(digest.0.len(), S::DIGEST_LEN, "a digest of D elements");
    let mut elems = Vec::new();
    push_bytes(&mut elems, statement.name().as_bytes());
    push_bytes(&mut elems, S::NAME.as_bytes());
    push_bytes(&mut elems, PROVER_A2_PROTOCOL.as_bytes());
    let config: Vec<S::F> = config.iter().map(|&v| element(v)).collect();
    push_list(&mut elems, &config);
    push_list(&mut elems, &digest.0);
    for bytes in byte_inputs {
        push_bytes(&mut elems, bytes);
    }
    Ok(elems)
}

/// An integer below `p` as one element.
fn element<F: p3_field::PrimeField64>(x: u64) -> F {
    assert!(x < F::ORDER_U64, "binding: {x} is not below p");
    F::from_u64(x)
}

/// A list: its element count, then its elements.
fn push_list<F: p3_field::PrimeField64>(out: &mut Vec<F>, list: &[F]) {
    out.push(element(list.len() as u64));
    out.extend_from_slice(list);
}

/// A byte string: its byte length, then `bytes_to_elems` (spec §2.2).
fn push_bytes<F: p3_field::PrimeField64>(out: &mut Vec<F>, bytes: &[u8]) {
    out.push(element(bytes.len() as u64));
    out.extend(bytes_to_elems::<F>(bytes));
}

/// The fingerprint stream of spec §13.2: `b_0 ‖ b_1 ‖ …`, `b_i` the proof
/// leaf sponge over `c_A ‖ [i]`, read element by element.
struct Stream<S: Suite> {
    seed: Vec<S::F>,
    block: u64,
    buf: Vec<S::F>,
    pos: usize,
}

impl<S: Suite> Stream<S> {
    fn new(c_a: &Digest<S::F>) -> Self {
        Self {
            seed: c_a.0.clone(),
            block: 0,
            buf: Vec::new(),
            pos: 0,
        }
    }

    fn elem(&mut self) -> S::F {
        if self.pos == self.buf.len() {
            let mut input = self.seed.clone();
            input.push(S::F::from_u64(self.block));
            self.buf = proof_leaf_hash::<S>(&input).0;
            self.block += 1;
            self.pos = 0;
        }
        let x = self.buf[self.pos];
        self.pos += 1;
        x
    }

    fn elems(&mut self, n: usize) -> Vec<S::F> {
        (0..n).map(|_| self.elem()).collect()
    }

    /// An extension value: `k` successive elements, its coordinates in
    /// `BasedVectorSpace` order.
    fn ext<EF: BasedVectorSpace<S::F>>(&mut self) -> EF {
        let coords = self.elems(EF::DIMENSION);
        EF::from_basis_coefficients_slice(&coords).expect("k coordinates")
    }

    fn exts<EF: BasedVectorSpace<S::F>>(&mut self, n: usize) -> Vec<EF> {
        (0..n).map(|_| self.ext()).collect()
    }
}

/// The constraint fingerprint of `circuit` with the packed lookups
/// `lookups` (spec §13.2): A2's constraints, folded by a challenge `γ` as
/// [`quotient::fold_at`] folds them at `ζ`, at values drawn from the
/// fingerprint stream of the O6 circuit digest `c_A`, in the order of
/// §13.2; its `k` coordinates.
pub fn constraint_fingerprint<SC, S>(circuit: &Circuit<S>, lookups: &[Lookup<S::F>]) -> Vec<S::F>
where
    SC: StarkGenericConfig,
    S: AirSuite<F = Val<SC>>,
    pq_circuit::StatementAir<S>:
        for<'a> p3_air::Air<p3_batch_stark::folder::VerifierConstraintFolderWithLookups<'a, SC>>,
{
    type EF<SC> = <SC as StarkGenericConfig>::Challenge;
    let air = circuit.air();
    let mut stream = Stream::<S>::new(&pq_prover::circuit_digest(circuit));
    let w_main = BaseAir::<S::F>::width(air);
    let w_prep = BaseAir::<S::F>::preprocessed_width(air);
    let main: Vec<EF<SC>> = stream.exts(w_main);
    let main_next: Vec<EF<SC>> = stream.exts(w_main);
    let prep: Vec<EF<SC>> = stream.exts(w_prep);
    let prep_next: Vec<EF<SC>> = stream.exts(w_prep);
    let periodic: Vec<EF<SC>> = stream.exts(BaseAir::<S::F>::num_periodic_columns(air));
    let publics = stream.elems(BaseAir::<S::F>::num_public_values(air));
    let is_first_row: EF<SC> = stream.ext();
    let is_last_row: EF<SC> = stream.ext();
    let is_transition: EF<SC> = stream.ext();
    let (challenges, logup, logup_next) = if lookups.is_empty() {
        (Vec::new(), Vec::new(), Vec::new())
    } else {
        let alpha: EF<SC> = stream.ext();
        let beta: EF<SC> = stream.ext();
        let challenges = lookup_challenges(lookups, alpha, beta);
        let logup: Vec<EF<SC>> = stream.exts(lookups.len() + 1);
        let logup_next: Vec<EF<SC>> = stream.exts(lookups.len() + 1);
        (challenges, logup, logup_next)
    };
    let gamma: EF<SC> = stream.ext();
    let values = PointValues {
        main: &main,
        main_next: &main_next,
        prep: &prep,
        prep_next: &prep_next,
        periodic: &periodic,
        is_first_row,
        is_last_row,
        is_transition,
        lookup_challenges: &challenges,
        logup: &logup,
        logup_next: &logup_next,
    };
    quotient::fold_at::<SC, _>(air, lookups, &publics, &values, gamma)
        .as_basis_coefficients_slice()
        .to_vec()
}

/// A2's circuit digest (spec §13.2, item 4): the proof leaf sponge over
/// O6's circuit digest serialization (`Circuit::digest_input`) followed by
/// the constraint fingerprint `fingerprint` ([`constraint_fingerprint`]).
pub fn circuit_digest<S: AirSuite>(circuit: &Circuit<S>, fingerprint: &[S::F]) -> Digest<S::F> {
    let mut input = circuit.digest_input();
    input.extend_from_slice(fingerprint);
    proof_leaf_hash::<S>(&input)
}

/// The per-lookup LogUp challenges of spec §13.6 from `α_L` (`alpha`) and
/// `β_L` (`beta`), as `p3-batch-stark` lays them out: lookup `l` reads
/// `[π_{b_l}, β_L]` at positions `2l, 2l + 1`, `π_b = α_L + (b + 1)·β_L^W`
/// (`p3_lookup::Challenges`), `W` the widest tuple (at least 1) and `b_l`
/// the bus index of lookup `l` in lookup order (a global bus its index at
/// its name's first use, a local lookup a fresh index).
pub fn lookup_challenges<F: Field, EF: ExtensionField<F>>(
    lookups: &[Lookup<F>],
    alpha: EF,
    beta: EF,
) -> Vec<EF> {
    let mut global: HashMap<&str, usize> = HashMap::new();
    let mut next_bus = 0usize;
    let mut width = 1usize;
    let buses: Vec<usize> = lookups
        .iter()
        .map(|lookup| {
            width = width.max(lookup.elements.iter().map(Vec::len).max().unwrap_or(0));
            match &lookup.kind {
                Kind::Global(name) => *global.entry(name.as_str()).or_insert_with(|| {
                    next_bus += 1;
                    next_bus - 1
                }),
                Kind::Local => {
                    next_bus += 1;
                    next_bus - 1
                }
            }
        })
        .collect();
    let table = Challenges::new(alpha, beta, width, next_bus);
    buses
        .iter()
        .flat_map(|&b| [table.bus_prefix[b], beta])
        .collect()
}

/// The fingerprint `π_{b_l} − Σ_j e_j·β_L^{v−1−j}` of tuple `tuple` of
/// lookup `lookup` on row `row` of the trace, with the challenges laid out
/// by [`lookup_challenges`].
#[allow(clippy::too_many_arguments)]
pub fn fingerprint<F: Field, EF: ExtensionField<F>>(
    main: &RowMajorMatrix<F>,
    prep: Option<&RowMajorMatrix<F>>,
    periodic: &[Vec<F>],
    publics: &[F],
    lookups: &[Lookup<F>],
    challenges: &[EF],
    row: usize,
    lookup: usize,
    tuple: usize,
) -> EF {
    with_row(main, prep, periodic, publics, challenges, row, |ctx| {
        tuple_fingerprint(
            &lookups[lookup].elements[tuple],
            challenges[2 * lookup],
            challenges[2 * lookup + 1],
            ctx,
        )
    })
}

/// `prefix − Σ_j e_j·β^{v−1−j}` for the tuple `elements` on a row.
fn tuple_fingerprint<F: Field, EF: ExtensionField<F>>(
    elements: &[p3_air::symbolic::SymbolicExpression<F>],
    prefix: EF,
    beta: EF,
    ctx: &RowEvalContext<'_, F, EF>,
) -> EF {
    let combined = elements
        .iter()
        .fold(EF::ZERO, |acc, e| acc * beta + e.resolve(ctx));
    prefix - combined
}

/// `f` on the evaluation context of row `row` (and the next row, cyclically)
/// of the main and preprocessed traces.
fn with_row<F: Field, EF: ExtensionField<F>, R>(
    main: &RowMajorMatrix<F>,
    prep: Option<&RowMajorMatrix<F>>,
    periodic: &[Vec<F>],
    publics: &[F],
    challenges: &[EF],
    row: usize,
    f: impl FnOnce(&RowEvalContext<'_, F, EF>) -> R,
) -> R {
    let height = main.height();
    let next = (row + 1) % height;
    let main_rows = (
        main.row_slice(row).expect("row").to_vec(),
        main.row_slice(next).expect("row").to_vec(),
    );
    let prep_rows = prep.map(|p| {
        (
            p.row_slice(row).expect("row").to_vec(),
            p.row_slice(next).expect("row").to_vec(),
        )
    });
    let periodic_row: Vec<F> = periodic.iter().map(|c| c[row % c.len()]).collect();
    let empty: [F; 0] = [];
    let prep_pair = match &prep_rows {
        Some((a, b)) => VerticalPair::new(
            RowMajorMatrixView::new_row(&a[..]),
            RowMajorMatrixView::new_row(&b[..]),
        ),
        None => VerticalPair::new(
            RowMajorMatrixView::new(&empty[..], 0),
            RowMajorMatrixView::new(&empty[..], 0),
        ),
    };
    let ctx = RowEvalContext::new(
        VerticalPair::new(
            RowMajorMatrixView::new_row(&main_rows.0[..]),
            RowMajorMatrixView::new_row(&main_rows.1[..]),
        ),
        prep_pair,
        publics,
        &periodic_row,
        challenges,
        height,
        row,
    );
    f(&ctx)
}

/// Whether some fingerprint of some tuple of some packed lookup is zero on
/// some row of `H` (spec §13.6, *LogUp*), whatever the tuple's
/// multiplicity: the restart of §13.5, checked before the LogUp gadget
/// inverts the fingerprints.
pub fn has_zero_fingerprint<F: Field, EF: ExtensionField<F>>(
    main: &RowMajorMatrix<F>,
    prep: Option<&RowMajorMatrix<F>>,
    periodic: &[Vec<F>],
    publics: &[F],
    lookups: &[Lookup<F>],
    challenges: &[EF],
) -> bool {
    if lookups.is_empty() {
        return false;
    }
    (0..main.height()).into_par_iter().any(|row| {
        with_row(main, prep, periodic, publics, challenges, row, |ctx| {
            lookups.iter().enumerate().any(|(l, lookup)| {
                lookup.elements.iter().any(|elements| {
                    tuple_fingerprint(elements, challenges[2 * l], challenges[2 * l + 1], ctx)
                        .is_zero()
                })
            })
        })
    })
}

/// Whether `zeta` is a good out-of-domain point (spec §13.6, step 9): not
/// `0`, outside `H′` (`ζ^T ≠ 1`, `T = 2^log_t`) and outside the LDE coset
/// `K` (`(ζ/s)^{|K|} ≠ 1`, `|K| = 2^log_lde`, `s = F::GENERATOR`). Checked
/// before `TwoAdicFriPcs::open`, which inverts `ζ` and `ζ − x` for every
/// `x ∈ K`.
pub fn zeta_ok<F: TwoAdicField, EF: ExtensionField<F>>(
    zeta: EF,
    log_t: usize,
    log_lde: usize,
) -> bool {
    !zeta.is_zero()
        && zeta.exp_power_of_2(log_t) != EF::ONE
        && (zeta * F::GENERATOR.inverse()).exp_power_of_2(log_lde) != EF::ONE
}

/// Whether `alpha` lies in a proper subfield of `EF` (spec §13.5): fixed by
/// the Frobenius `x ↦ x^{p^{k/q}}` for some prime `q` dividing `k`.
pub fn alpha_in_proper_subfield<F: p3_field::PrimeField64, EF: ExtensionField<F>>(
    alpha: EF,
) -> bool {
    let k = EF::DIMENSION;
    (2..=k)
        .filter(|&q| k % q == 0 && (2..q).all(|r| q % r != 0))
        .any(|q| (0..k / q).fold(alpha, |x, _| x.exp_u64(F::ORDER_U64)) == alpha)
}
