//! A2's configuration ([`A2Config`]) and key ([`A2Key`]).
//!
//! - A configuration holds one statement (its [`StatementId`] and circuit)
//!   and an [`A2Params`]. [`A2Config::new`] derives the sizes with the
//!   calculator's `dims_for` (`pq_security::prover_a2`), so A2 and the
//!   calculator refuse exactly the same configurations (spec §13.6,
//!   *Refusals*). The packed lookups and `D_C` are those of
//!   `Circuit::constraint_shape(true)` (`A2Shape::from_circuit`).
//! - The key ([`A2Config::setup`]) is the preprocessed tree (spec §13.3,
//!   tree 1), committed by `TwoAdicFriPcs::commit` with public salts — the
//!   stream of the hedge generator seeded from the public root, the hedge
//!   stream of the statement ID and the suite name (§1.5, as prover A's
//!   verifier key) — and A2's circuit digest (§13.2: O6's serialization and
//!   the constraint fingerprint). A verifier rebuilds it from the
//!   statement, the suite and the configuration.

use core::marker::PhantomData;
use std::sync::Arc;

use p3_air::BaseAir;
use p3_commit::{ExtensionMmcs, Pcs};
use p3_dft::Radix2DitParallel;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_lookup::Lookups;
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::stack::HorizontalPair;
use p3_merkle_tree::{MerkleCap, MerkleTree};
use pq_air::AirSuite;
use pq_circuit::Circuit;
use pq_primitives::Digest;
use pq_prover::{
    Binding, BulkRng, ByteInputsError, ProofChallenger, ProofCompression, ProofLeafHasher,
    ProofRng, StatementId,
};
use pq_prover_b::BExt;
use pq_security::prover_a2::{self, A2Dims, A2Params, A2Shape, Refusal};
use rand::SeedableRng;

use crate::encode::ProofShape;
use crate::{A2FriMmcs, A2Mmcs, A2Pcs, A2Stark, quotient, transcript};

/// A Goldilocks suite's configuration: width 12, digest 4, 3 salt
/// elements; `EF` GL³ or GL⁵.
pub type GlA2Config<S, EF> = A2Config<S, EF, 12, 4, 3>;
/// A KoalaBear suite's configuration: width 24, digest 9, 5 salt elements;
/// `EF` KB⁵ or KB⁸.
pub type KbA2Config<S, EF> = A2Config<S, EF, 24, 9, 5>;

/// The prover data of an input tree: Plonky3's Merkle tree over the
/// committed matrix and its salts.
pub type TreeData<F, const D: usize> =
    MerkleTree<F, F, HorizontalPair<RowMajorMatrix<F>, RowMajorMatrix<F>>, 2, D>;

/// The cap of a tree of `D`-element digests.
pub type Cap<F, const D: usize> = MerkleCap<F, [F; D]>;

/// The preprocessed tree of a key.
pub struct PrepTree<F: Clone + Send + Sync, const D: usize> {
    /// Its cap (the transcript absorbs it, §13.6 step 3).
    pub cap: Cap<F, D>,
    /// Its prover data, opened by every proof.
    pub data: TreeData<F, D>,
    /// The preprocessed columns on `H` (the LogUp trace reads them).
    pub trace: RowMajorMatrix<F>,
    /// The preprocessed polynomials on the quotient domain.
    pub on_quotient: RowMajorMatrix<F>,
}

/// A2's key of one statement under one configuration ([`A2Config::setup`]):
/// what the prover and the verifier derive from the statement, the suite
/// and the configuration.
pub struct A2Key<F: Clone + Send + Sync, const D: usize> {
    /// The preprocessed tree, if the AIR has preprocessed columns.
    pub prep: Option<PrepTree<F, D>>,
    /// The constraint fingerprint (spec §13.2), `k` elements.
    pub fingerprint: Vec<F>,
    /// A2's circuit digest (§13.2, item 4).
    pub digest: Digest<F>,
}

impl<F: Clone + Send + Sync, const D: usize> A2Key<F, D> {
    /// The verifier's part of this key. A verifier builds it once and
    /// passes it to every [`A2Config::verify`], which recomputes nothing of
    /// it.
    pub fn verifier_key(&self) -> A2VerifierKey<F, D> {
        A2VerifierKey {
            prep_cap: self.prep.as_ref().map(|p| p.cap.clone()),
            digest: self.digest.clone(),
        }
    }
}

/// What a verifier holds of a key ([`A2Key::verifier_key`]): the
/// preprocessed tree's cap and the circuit digest, without the prover's
/// tree, traces and evaluations.
#[derive(Clone, Debug)]
pub struct A2VerifierKey<F: Clone, const D: usize> {
    /// The preprocessed tree's cap, if the AIR has preprocessed columns.
    pub prep_cap: Option<Cap<F, D>>,
    /// A2's circuit digest (§13.2, item 4).
    pub digest: Digest<F>,
}

/// The circuit a configuration holds: its own ([`Owned`]), or one shared
/// with the caller.
type HeldCircuit<S> = Arc<dyn AsRef<Circuit<S>> + Send + Sync>;

/// A circuit of the configuration's own.
struct Owned<S: AirSuite>(Circuit<S>);

impl<S: AirSuite> AsRef<Circuit<S>> for Owned<S> {
    fn as_ref(&self) -> &Circuit<S> {
        &self.0
    }
}

/// Prover A2's configuration of one statement (module documentation). `W`,
/// `D` are the suite's width and digest length and `SALT` its salt length,
/// checked when it is built; use [`GlA2Config`] or [`KbA2Config`].
pub struct A2Config<S: AirSuite, EF, const W: usize, const D: usize, const SALT: usize> {
    pub(crate) statement: StatementId,
    circuit: HeldCircuit<S>,
    pub(crate) params: A2Params,
    pub(crate) dims: A2Dims,
    pub(crate) lookups: Lookups<S::F>,
    /// One DFT for every PCS built: clones share its twiddles.
    pub(crate) dft: Radix2DitParallel<S::F>,
    /// The bulk generators of every attempt (not bound).
    pub(crate) bulk: BulkRng,
    _ef: PhantomData<fn() -> EF>,
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> A2Config<S, EF, W, D, SALT>
where
    S: AirSuite,
    EF: BExt<S::F>,
{
    /// The configuration `params` of `statement` proven with `circuit`: its
    /// sizes, or the calculator's refusal (`prover_a2::dims_for` on
    /// `A2Shape::from_circuit(&circuit)`, spec §13.6).
    ///
    /// # Errors
    ///
    /// The [`Refusal`] the calculator gives for the same circuit and
    /// parameters.
    ///
    /// # Panics
    ///
    /// At compile time if `W`, `D` or `SALT` is not the suite's; when called,
    /// for parameters the calculator accepts but whose extension is not `EF`
    /// (another type, not another configuration).
    pub fn new(
        statement: StatementId,
        circuit: Circuit<S>,
        params: A2Params,
    ) -> Result<Self, Refusal> {
        Self::new_held(statement, Arc::new(Owned(circuit)), params)
    }

    /// [`Self::new`] for a circuit shared with the caller (a case of the
    /// circuit's mutation inventory holds its circuit so; feature
    /// `test-config`).
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn new_shared(
        statement: StatementId,
        circuit: Arc<dyn AsRef<Circuit<S>> + Send + Sync>,
        params: A2Params,
    ) -> Result<Self, Refusal> {
        Self::new_held(statement, circuit, params)
    }

    fn new_held(
        statement: StatementId,
        held: HeldCircuit<S>,
        params: A2Params,
    ) -> Result<Self, Refusal> {
        const {
            assert!(
                W == S::WIDTH && D == S::DIGEST_LEN,
                "the suite's width and digest"
            );
            assert!(
                SALT == pq_prover::salt_elems::<S>(),
                "the suite's salt length"
            );
        };
        let circuit = (*held).as_ref();
        let shape = A2Shape::from_circuit(circuit);
        let dims = prover_a2::dims_for(&shape, &params)?;
        assert_eq!(
            params.ext.degree,
            EF::DIMENSION,
            "the parameters' extension is EF"
        );
        let lookups = circuit.packed_lookups(true);
        assert_eq!(
            lookups.len(),
            shape.logup.map_or(0, |l| l.lookups),
            "the calculator's LogUp packing"
        );
        Ok(Self {
            statement,
            circuit: held,
            params,
            dims,
            lookups,
            dft: Radix2DitParallel::default(),
            bulk: BulkRng::default_for::<S>(),
            _ef: PhantomData,
        })
    }

    /// The statement.
    pub fn statement(&self) -> StatementId {
        self.statement
    }

    /// The circuit.
    pub fn circuit(&self) -> &Circuit<S> {
        (*self.circuit).as_ref()
    }

    /// The parameters.
    pub fn params(&self) -> &A2Params {
        &self.params
    }

    /// The sizes the parameters derive (the calculator's).
    pub fn dims(&self) -> &A2Dims {
        &self.dims
    }

    /// The packed lookups (`Circuit::packed_lookups(true)`).
    pub fn lookups(&self) -> &Lookups<S::F> {
        &self.lookups
    }

    /// What the configuration fixes of a proof: the lengths the encoding
    /// omits (spec §13.4).
    pub fn proof_shape(&self) -> ProofShape {
        ProofShape::new(&self.dims, &self.params)
    }

    /// This configuration with the bulk generator `bulk` for every attempt
    /// (spec §1.5, *Bulk randomness*; `BulkRng::default_for` the suite by
    /// default): a prover setting, not bound.
    pub fn with_bulk_rng(mut self, bulk: BulkRng) -> Self {
        self.bulk = bulk;
        self
    }

    /// The bulk generator of the attempts.
    pub fn bulk_rng(&self) -> BulkRng {
        self.bulk
    }

    /// The public root of the key's generator: the hedge stream of
    /// `[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖ bytes_to_elems(suite)`.
    pub(crate) fn key_root(&self) -> ProofRng<S> {
        ProofRng::hedge(&Binding::statement_prefix::<S>(&self.statement))
    }

    /// A2's trees with cap height `c` and salts drawn from `rng`.
    pub(crate) fn mmcs(&self, rng: ProofRng<S>) -> A2Mmcs<S, W, D, SALT> {
        A2Mmcs::new(
            ProofLeafHasher::new(),
            ProofCompression::new(),
            self.params.cap_height,
            rng,
        )
    }

    /// Plonky3's FRI parameters of this configuration, layers committed with
    /// `mmcs`.
    pub(crate) fn fri_params<M>(&self, mmcs: M) -> FriParameters<M> {
        let p = &self.params;
        FriParameters {
            log_blowup: p.log_blowup,
            log_final_poly_len: p.log_final_len,
            max_log_arity: p.log_arity,
            num_queries: p.num_queries,
            batch_proof_of_work_bits: p.grinding.batch,
            commit_proof_of_work_bits: p.grinding.commit_per_round,
            query_proof_of_work_bits: p.grinding.query,
            mmcs,
        }
    }

    /// The PCS whose input trees draw their salts from `input_salts` and
    /// whose FRI layer trees draw theirs from `fri_salts`.
    pub(crate) fn pcs(
        &self,
        input_salts: ProofRng<S>,
        fri_salts: ProofRng<S>,
    ) -> A2Pcs<S, EF, W, D, SALT> {
        let fri: A2FriMmcs<S, EF, W, D, SALT> = ExtensionMmcs::new(self.mmcs(fri_salts));
        TwoAdicFriPcs::new(
            self.dft.clone(),
            self.mmcs(input_salts),
            self.fri_params(fri),
        )
    }

    /// The verifier's PCS. Its generators exist because the trees' type has
    /// one; a verifier never draws from them.
    pub(crate) fn verifier_pcs(&self) -> A2Pcs<S, EF, W, D, SALT> {
        let mut root = self.key_root();
        let input = ProofRng::from_rng(&mut root);
        let fri = ProofRng::from_rng(&mut root);
        self.pcs(input, fri)
    }

    /// The binding of a proof with the key `key` and the byte inputs
    /// `byte_inputs` (spec §13.2).
    ///
    /// # Errors
    ///
    /// Byte inputs that are not the statement's (count or lengths).
    pub fn binding(
        &self,
        key: &A2Key<S::F, D>,
        byte_inputs: &[&[u8]],
    ) -> Result<Vec<S::F>, ByteInputsError> {
        self.binding_of(&key.digest, byte_inputs)
    }

    /// [`Self::binding`] with the circuit digest `digest`.
    pub(crate) fn binding_of(
        &self,
        digest: &Digest<S::F>,
        byte_inputs: &[&[u8]],
    ) -> Result<Vec<S::F>, ByteInputsError> {
        transcript::binding::<S>(
            &self.statement,
            &self.params.config_list(),
            digest,
            byte_inputs,
        )
    }

    /// `H′`, the domain of every committed matrix: the subgroup of `T`
    /// points.
    pub(crate) fn h_prime(&self) -> TwoAdicMultiplicativeCoset<S::F>
    where
        S::F: TwoAdicField,
    {
        TwoAdicMultiplicativeCoset::new(S::F::ONE, self.dims.log_degree).expect("H′")
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> A2Config<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
    A2Stark<S, EF, W, D, SALT>: p3_uni_stark::StarkGenericConfig<
            Challenge = EF,
            Challenger = ProofChallenger<S, W, D>,
            Pcs = A2Pcs<S, EF, W, D, SALT>,
        >,
    A2Pcs<S, EF, W, D, SALT>: Pcs<
            EF,
            ProofChallenger<S, W, D>,
            Domain = TwoAdicMultiplicativeCoset<S::F>,
            Commitment = Cap<S::F, D>,
            ProverData = TreeData<S::F, D>,
        >,
    pq_circuit::StatementAir<S>: for<'a> p3_air::Air<
            p3_batch_stark::folder::VerifierConstraintFolderWithLookups<
                'a,
                A2Stark<S, EF, W, D, SALT>,
            >,
        >,
{
    /// The key of this configuration (module documentation): the same on
    /// every call.
    pub fn setup(&self) -> A2Key<S::F, D> {
        let fingerprint = transcript::constraint_fingerprint::<A2Stark<S, EF, W, D, SALT>, S>(
            self.circuit(),
            &self.lookups,
        );
        let digest = transcript::circuit_digest(self.circuit(), &fingerprint);
        let air = self.circuit().air();
        let prep = (BaseAir::<S::F>::preprocessed_width(air) > 0).then(|| {
            let trace = BaseAir::<S::F>::preprocessed_trace(air).expect("preprocessed columns");
            let mut coeffs = quotient::coefficients(&self.dft, trace.clone());
            let width = coeffs.width();
            coeffs
                .values
                .resize(width << self.dims.log_degree, S::F::ZERO);
            let on_quotient = quotient::on_coset(&self.dft, &coeffs, self.dims.log_quotient_domain);
            let evals = quotient::on_subgroup(&self.dft, coeffs);
            let mut root = self.key_root();
            let salts = ProofRng::from_rng(&mut root);
            let unused = ProofRng::from_rng(&mut root);
            let pcs = self.pcs(salts, unused);
            let (cap, data) =
                Pcs::<EF, ProofChallenger<S, W, D>>::commit(&pcs, [(self.h_prime(), evals)])
                    .expect("a preprocessed matrix of the configuration's height");
            PrepTree {
                cap,
                data,
                trace,
                on_quotient,
            }
        });
        A2Key {
            prep,
            fingerprint,
            digest,
        }
    }
}
