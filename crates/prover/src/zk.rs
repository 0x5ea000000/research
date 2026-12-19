//! Prover A's zero-knowledge configuration ([`ZkConfig`]): Plonky3's hiding
//! FRI PCS over hiding Merkle trees of the spec §1.5 proof hash, a
//! transcript with the O6 binding pre-absorbed, public salts for the
//! verifier key's preprocessed commitment (a verifier rebuilds the key) and
//! hedged randomness for
//! every proof (spec §1.5 *RNG hedge*).
//!
//! - A configuration holds one [`StatementId`]: the binding of every proof
//!   ([`ZkConfig::binding`]: statement ID, suite, configuration, circuit
//!   digest, byte inputs at their fixed length) and the verifier key's
//!   public root both derive from it, so they cannot name different
//!   statements.
//! - Every challenger is built by `ZkConfig::challenger` from a proof's
//!   binding: the prover's, the verifier's and the retry loop's replay
//!   alike. Byte inputs of another length are rejected before it is built.
//! - The verifier key ([`ZkConfig::setup_key`]) is the circuit's prover data
//!   under a key configuration (crate-private: it proves with public
//!   randomness), whose generators
//!   come from a public root: the hedge stream of the statement ID and the
//!   suite name (`[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖
//!   bytes_to_elems(suite)`, [`Binding::statement_prefix`]). The
//!   preprocessed commitment's salts are thus a function of the statement,
//!   the suite and the configuration alone, and a verifier rebuilds the key
//!   from them ([`ZkConfig::verify`]). The preprocessed columns hold no
//!   secret, and these salts hide nothing.
//! - Every proof attempt builds a fresh configuration whose generators are
//!   bulk generators ([`BulkRng`], the configuration's
//!   [`ZkConfig::bulk_rng`]) forked from the attempt's root
//!   ([`ProofRng::attempt_root`]): the hiding MMCS's
//!   `bulk_from_rng(root)`, the FRI MMCS's forked from it in turn (as
//!   Plonky3's clone of the MMCS would fork it), then the PCS's
//!   `bulk_from_rng(root)`. The generator is the prover's choice: no
//!   verifier reads it, and it is not bound.
//! - [`ZkConfig::prove_with`] runs the replay-and-retry loop of
//!   [`crate::retry`]; the trace is checked against the circuit's
//!   constraints first only when [`ZkConfig::checks_trace`] (debug builds by
//!   default, [`ZkConfig::with_trace_check`] otherwise): the statement-level
//!   provers ([`crate::statements`]) check the witness themselves, and a
//!   proof of an unsatisfied trace fails verification.

use core::marker::PhantomData;

use p3_batch_stark::{BatchShape, CommonData, ProverData, StarkGenericConfig};
use p3_commit::{ExtensionMmcs, HidingMmcs};
use p3_dft::Radix2DitParallel;
use p3_field::{BasedVectorSpace, ExtensionField, Field, PrimeField64, TwoAdicField};
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_uni_stark::StarkConfig;
use pq_air::AirSuite;
use pq_air::config::{LOG_BLOWUP, NUM_QUERIES, QUERY_POW_BITS, permitted_extension};
use pq_circuit::{Circuit, CircuitConfig, Proof, ProveError, VerifyError};
use pq_primitives::{Digest, Suite};
use rand::SeedableRng;

use crate::binding::{Binding, ByteInputsError, ConfigParams, StatementId, circuit_digest};
use crate::proof_hash::check_shape;
use crate::retry::{self, Challenges, ReplayConfig};
use crate::rng::{BulkRng, ProofRng, os_entropy};
use crate::{ProofChallenger, ProofCompression, ProofLeafHasher};

/// Salt elements per leaf of a hiding Merkle tree (D4, spec §1.5): 3 on
/// Goldilocks (191 bits, floored), 5 on KoalaBear (154).
pub const fn salt_elems<S: Suite>() -> usize {
    if S::F::ORDER_U64 > u32::MAX as u64 {
        3
    } else {
        5
    }
}

/// The parameters of a zero-knowledge configuration, the values of the
/// configuration list of spec §2.6 O6 but for the extension degree and the
/// salt length (fixed by the types).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkParams {
    /// `log2` of the FRI blowup.
    pub log_blowup: usize,
    /// FRI queries.
    pub num_queries: usize,
    /// Proof-of-work bits before the lookup challenges.
    pub lookup_pow_bits: usize,
    /// Proof-of-work bits before the out-of-domain point.
    pub ood_pow_bits: usize,
    /// Proof-of-work bits before the FRI batching challenge.
    pub batch_pow_bits: usize,
    /// Proof-of-work bits before each FRI folding challenge.
    pub commit_pow_bits: usize,
    /// Proof-of-work bits before the FRI queries.
    pub query_pow_bits: usize,
    /// Random codewords of the hiding PCS (at least the extension degree).
    pub num_random_codewords: usize,
    /// `log2` of the FRI folding arity (Plonky3's `max_log_arity`).
    pub max_log_arity: usize,
    /// `log2` of the FRI final-polynomial length.
    pub log_final_poly_len: usize,
    /// The Merkle cap height.
    pub cap_height: usize,
}

impl ZkParams {
    /// The like-for-like baseline (security review §4.8) of `pq_air::config`:
    /// `ρ = 1/8`, 38 queries, 16 bits of query grinding and none elsewhere,
    /// binary folding to a constant, one random codeword per extension
    /// coordinate (the minimum), the root as the cap. No security level is
    /// claimed.
    pub const fn baseline(extension_degree: usize) -> Self {
        Self {
            log_blowup: LOG_BLOWUP,
            num_queries: NUM_QUERIES,
            lookup_pow_bits: 0,
            ood_pow_bits: 0,
            batch_pow_bits: 0,
            commit_pow_bits: 0,
            query_pow_bits: QUERY_POW_BITS,
            num_random_codewords: extension_degree,
            max_log_arity: 1,
            log_final_poly_len: 0,
            cap_height: 0,
        }
    }

    /// The named minimum of a verifier of the statements: the baseline's
    /// shape (`ρ = 1/8`, binary folding to a constant, the root as the cap,
    /// 16 bits of query grinding) with the fewest queries that reach 128
    /// classical bits, composed, in the proven unique-decoding regime: 137 on
    /// Goldilocks, 135 on KoalaBear. The same for ZKTransfer, PoL and PoQ, the
    /// suites of the field and its two extensions; `pq-security`'s tests
    /// check every combination, the zero-knowledge accounting included.
    /// Other shapes, or the other regimes, take the calculator
    /// (`pq_security::assess`): a verifier that takes its parameters from
    /// elsewhere has no 128-bit claim from this crate.
    pub const fn minimum<F: PrimeField64>(extension_degree: usize) -> Self {
        Self {
            num_queries: if F::ORDER_U64 > u32::MAX as u64 {
                137
            } else {
                135
            },
            ..Self::baseline(extension_degree)
        }
    }

    /// The proof-of-work bit counts, in transcript order: lookup,
    /// out-of-domain, batch, commit, query.
    pub const fn pow_bits(&self) -> [usize; 5] {
        [
            self.lookup_pow_bits,
            self.ood_pow_bits,
            self.batch_pow_bits,
            self.commit_pow_bits,
            self.query_pow_bits,
        ]
    }

    /// Every proof-of-work bit count is at most the field's cap
    /// ([`max_pow_bits`]).
    pub fn pow_bits_fit<F: PrimeField64>(&self) -> bool {
        self.pow_bits().iter().all(|&g| g <= max_pow_bits::<F>())
    }
}

/// The least number `λ_g = ⌊(p − 1)/2^g⌋ + 1` of valid proof-of-work
/// outcomes admitted ([`max_pow_bits`]): `e^{−λ_g} ≤ 2^−128` needs `λ_g ≥
/// 128·ln 2`.
const MIN_WITNESSES: u64 = 89;

/// The largest proof-of-work bits `g` of `F` with `⌊(p − 1)/2^g⌋ + 1 ≥ 89`:
/// 24 on KoalaBear, 57 on Goldilocks (spec §1.5, *Proof of work*). The
/// witness is one element, so a transcript state has none with probability
/// about `e^{−λ_g}`: up to the cap an honest prover fails with probability
/// below `2^−128`. The security calculator has the same cap
/// (`pq_security::pow::max_pow_bits`).
pub const fn max_pow_bits<F: PrimeField64>() -> usize {
    let mut g = 0;
    while g < 63 && ((F::ORDER_U64 - 1) >> (g + 1)) + 1 >= MIN_WITNESSES {
        g += 1;
    }
    g
}

type Packing<S> = <<S as Suite>::F as Field>::Packing;

/// The hiding Merkle trees: the §1.5 leaf hash and node compression over
/// the field's packing (SIMD on targets with vector features), `SALT` salt
/// elements per leaf drawn from a [`ProofRng`].
pub type ZkMmcs<S, const W: usize, const D: usize, const SALT: usize> = MerkleTreeHidingMmcs<
    Packing<S>,
    Packing<S>,
    ProofLeafHasher<S, W, D>,
    ProofCompression<S, W, D>,
    ProofRng<S>,
    2,
    D,
    SALT,
>;

/// The FRI layers' trees: the hiding trees over the extension.
pub type ZkFriMmcs<S, EF, const W: usize, const D: usize, const SALT: usize> =
    ExtensionMmcs<<S as Suite>::F, EF, ZkMmcs<S, W, D, SALT>>;

/// Plonky3's hiding FRI PCS over [`ZkMmcs`].
pub type ZkPcs<S, EF, const W: usize, const D: usize, const SALT: usize> = HidingFriPcs<
    <S as Suite>::F,
    Radix2DitParallel<<S as Suite>::F>,
    ZkMmcs<S, W, D, SALT>,
    ZkFriMmcs<S, EF, W, D, SALT>,
    ProofRng<S>,
>;

/// The Plonky3 configuration of one proof attempt, or of the verifier key.
pub type ZkStarkConfig<S, EF, const W: usize, const D: usize, const SALT: usize> =
    StarkConfig<ZkPcs<S, EF, W, D, SALT>, EF, ProofChallenger<S, W, D>>;

/// A zero-knowledge proof.
pub type ZkProof<S, EF, const W: usize, const D: usize, const SALT: usize> =
    Proof<ZkStarkConfig<S, EF, W, D, SALT>>;

/// The prover data of a circuit under a zero-knowledge configuration; its
/// `common` part is the verifier key.
pub type ZkKey<S, EF, const W: usize, const D: usize, const SALT: usize> =
    ProverData<ZkStarkConfig<S, EF, W, D, SALT>>;

/// A Goldilocks suite's zero-knowledge configuration: width 12, digest 4,
/// 3 salt elements; `EF` GL³ or GL⁵.
pub type GlZkConfig<S, EF> = ZkConfig<S, EF, 12, 4, 3>;
/// A KoalaBear suite's zero-knowledge configuration: width 24, digest 9,
/// 5 salt elements; `EF` KB⁵ or KB⁸.
pub type KbZkConfig<S, EF> = ZkConfig<S, EF, 24, 9, 5>;

/// Why no zero-knowledge proof was produced.
#[derive(Debug)]
pub enum ZkProveError {
    /// The byte inputs are not the statement's (count or lengths).
    ByteInputs(ByteInputsError),
    /// The circuit refused the input, or Plonky3's prover failed.
    Prove(ProveError),
    /// The operating system gave no entropy.
    Entropy(String),
    /// The replay of an attempt's proof failed (a prover bug).
    Replay(String),
    /// Plonky3's prover panicked, other than on `ζ = 0` or `ζ` in the LDE
    /// coset ([`retry::ZERO_POINT_PANIC`], [`retry::LDE_COSET_PANIC`]): its
    /// message; not retried.
    Panic(String),
    /// Every attempt drew a rejected challenge or hit one of Plonky3's panics
    /// on `ζ` ([`retry::ZERO_POINT_PANIC`], [`retry::LDE_COSET_PANIC`]).
    TooManyRetries {
        /// The attempts made.
        attempts: usize,
    },
}

/// Prover A's zero-knowledge configuration of suite `S` with challenges in
/// `EF` (module documentation). `W`, `D` are the suite's width and digest
/// length and `SALT` its salt length ([`salt_elems`]), checked when it is
/// built; use [`GlZkConfig`] or [`KbZkConfig`].
pub struct ZkConfig<S: Suite, EF, const W: usize, const D: usize, const SALT: usize> {
    statement: StatementId,
    params: ZkParams,
    /// One DFT for every configuration built: clones share its twiddles.
    dft: Radix2DitParallel<S::F>,
    /// The bulk generator of every proof attempt (not bound: the verifier
    /// is independent of it).
    bulk: BulkRng,
    /// Whether a proof checks the trace against the constraints first.
    check_trace: bool,
    _ef: PhantomData<fn() -> EF>,
}

impl<S: Suite, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    EF: BasedVectorSpace<S::F>,
{
    /// The extension degree of the challenges.
    pub const EXTENSION_DEGREE: usize = EF::DIMENSION;

    /// The configuration list of the binding (spec §2.6 O6 item 3).
    pub fn config_params(&self) -> ConfigParams {
        ConfigParams {
            extension_degree: EF::DIMENSION,
            params: self.params,
            salt_elems: SALT,
        }
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    S: Suite,
    EF: BasedVectorSpace<S::F>,
    Radix2DitParallel<S::F>: Default,
{
    /// The configuration of `statement` with the parameters `params`: the
    /// verifier key's salts and the binding of every proof (spec §2.6 O6)
    /// derive from `statement`.
    ///
    /// # Panics
    ///
    /// At compile time, if `W`, `D` are not the suite's width and digest
    /// length, `SALT` not its salt length, or `EF` not a permitted extension
    /// ([`pq_air::config::permitted_extension`]: GL³ or GL⁵ on Goldilocks,
    /// KB⁵ or KB⁸ on KoalaBear; never GL², KB⁴ or KB⁶). When called, if
    /// `params` has a zero blowup, query count or folding arity (Plonky3's
    /// verifier accepts no proof of it), fewer random codewords than the
    /// extension degree, a proof-of-work bit count above the field's cap
    /// ([`ZkParams::pow_bits_fit`]: an honest prover could find no witness),
    /// or a parameter not below `p` (the binding encodes each as one
    /// element). The checks that need the circuit are
    /// [`Self::check_circuit`]'s.
    ///
    /// GL³, GL⁵, KB⁵ and KB⁸ build:
    ///
    /// ```
    /// use p3_field::extension::{
    ///     BinomialExtensionField, CubicTrinomialExtensionField, QuinticTrinomialExtensionField,
    /// };
    /// use p3_goldilocks::Goldilocks;
    /// use p3_koala_bear::KoalaBear;
    /// use pq_primitives::{GlP2, KbP2};
    /// use pq_prover::{GlZkConfig, KbZkConfig, StatementId, ZkParams};
    ///
    /// let id = StatementId::POL;
    /// GlZkConfig::<GlP2, CubicTrinomialExtensionField<Goldilocks>>::new(id, ZkParams::baseline(3));
    /// GlZkConfig::<GlP2, BinomialExtensionField<Goldilocks, 5>>::new(id, ZkParams::baseline(5));
    /// KbZkConfig::<KbP2, QuinticTrinomialExtensionField<KoalaBear>>::new(id, ZkParams::baseline(5));
    /// KbZkConfig::<KbP2, BinomialExtensionField<KoalaBear, 8>>::new(id, ZkParams::baseline(8));
    /// ```
    ///
    /// GL² does not compile:
    ///
    /// ```compile_fail
    /// use p3_field::extension::BinomialExtensionField;
    /// use p3_goldilocks::Goldilocks;
    /// use pq_primitives::GlP2;
    /// use pq_prover::{GlZkConfig, StatementId, ZkParams};
    ///
    /// GlZkConfig::<GlP2, BinomialExtensionField<Goldilocks, 2>>::new(
    ///     StatementId::POL,
    ///     ZkParams::baseline(2),
    /// );
    /// ```
    ///
    /// Nor does KB⁴:
    ///
    /// ```compile_fail
    /// use p3_field::extension::BinomialExtensionField;
    /// use p3_koala_bear::KoalaBear;
    /// use pq_primitives::KbP2;
    /// use pq_prover::{KbZkConfig, StatementId, ZkParams};
    ///
    /// KbZkConfig::<KbP2, BinomialExtensionField<KoalaBear, 4>>::new(
    ///     StatementId::POL,
    ///     ZkParams::baseline(4),
    /// );
    /// ```
    ///
    /// Nor does KB⁶, which is prover B's alone (spec §12.2), although it is
    /// large enough and implements the same field traits:
    ///
    /// ```compile_fail
    /// use pq_field::Kb6;
    /// use pq_primitives::KbP2;
    /// use pq_prover::{KbZkConfig, StatementId, ZkParams};
    ///
    /// KbZkConfig::<KbP2, Kb6>::new(StatementId::POL, ZkParams::baseline(6));
    /// ```
    pub fn new(statement: StatementId, params: ZkParams) -> Self {
        const {
            check_shape::<S, W, D>();
            assert!(
                SALT == salt_elems::<S>(),
                "SALT must be the suite's salt length"
            );
            assert!(
                permitted_extension(S::F::ORDER_U64, EF::DIMENSION),
                "the challenge extension must be GL³, GL⁵, KB⁵ or KB⁸ \
                 (never GL², KB⁴ or KB⁶)"
            );
        };
        assert!(params.log_blowup > 0, "log_blowup must be at least 1");
        assert!(params.num_queries > 0, "at least one query");
        assert!(
            params.max_log_arity > 0,
            "the folding arity must be at least 2"
        );
        assert!(
            params.num_random_codewords >= EF::DIMENSION,
            "at least one random codeword per extension coordinate"
        );
        assert!(
            params.pow_bits_fit::<S::F>(),
            "{} grinding bits exceed the field's proof-of-work cap of {}",
            params.pow_bits().into_iter().max().unwrap_or(0),
            max_pow_bits::<S::F>()
        );
        let config = Self {
            statement,
            params,
            dft: Radix2DitParallel::default(),
            bulk: BulkRng::default_for::<S>(),
            check_trace: cfg!(debug_assertions),
            _ef: PhantomData,
        };
        assert!(
            config.config_params().fits::<S::F>(),
            "every configuration value below p"
        );
        config
    }
}

impl<S: Suite, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT> {
    /// The statement.
    pub fn statement(&self) -> StatementId {
        self.statement
    }

    /// The parameters.
    pub fn params(&self) -> &ZkParams {
        &self.params
    }

    /// This configuration with the bulk generator `bulk` for every proof
    /// attempt (spec §1.5, *Bulk randomness*; [`BulkRng::default_for`] the
    /// suite by default). Proofs, verifier key and verification are those of
    /// any generator: only the prover's randomness changes.
    pub fn with_bulk_rng(mut self, bulk: BulkRng) -> Self {
        self.bulk = bulk;
        self
    }

    /// The bulk generator of the proof attempts.
    pub fn bulk_rng(&self) -> BulkRng {
        self.bulk
    }

    /// This configuration with the trace checked (`check`) or not against
    /// the circuit's constraints and buses before a proof
    /// ([`Circuit::check`], an `Err` of [`ProveError::Unsatisfied`]).
    /// Checked by default in debug builds only: the statement-level provers
    /// validate the witness before proving. Unchecked, a proof of an
    /// unsatisfied trace (a witness the statement does not accept, or a
    /// circuit or trace-builder bug) is still made and returned, and fails
    /// verification: the replay checks its openings and FRI, not the
    /// constraints at the out-of-domain point.
    pub fn with_trace_check(mut self, check: bool) -> Self {
        self.check_trace = check;
        self
    }

    /// Whether a proof checks the trace against the constraints first.
    pub fn checks_trace(&self) -> bool {
        self.check_trace
    }

    /// The transcript with `binding` observed: the constructor of every
    /// challenger of this configuration that draws a challenge (prover,
    /// verifier, replay), always given a binding of [`Self::binding`]. The
    /// one other challenger, [`Self::setup_key`]'s, is built empty: Plonky3's
    /// setup commits the preprocessed columns and reads no transcript.
    pub(crate) fn challenger(&self, binding: &Binding<S::F>) -> ProofChallenger<S, W, D> {
        ProofChallenger::new(binding.elems())
    }

    /// The hiding Merkle trees, salts drawn from `rng`.
    pub(crate) fn mmcs(&self, rng: ProofRng<S>) -> ZkMmcs<S, W, D, SALT> {
        ZkMmcs::new(
            ProofLeafHasher::new(),
            ProofCompression::new(),
            self.params.cap_height,
            rng,
        )
    }

    /// The FRI parameters of this configuration, layers committed with
    /// `mmcs` (`()` for their shape alone): the prover's own, which the
    /// security calculator's grinding check reads.
    pub fn fri_params<M>(&self, mmcs: M) -> FriParameters<M> {
        let p = &self.params;
        FriParameters {
            log_blowup: p.log_blowup,
            log_final_poly_len: p.log_final_poly_len,
            max_log_arity: p.max_log_arity,
            num_queries: p.num_queries,
            batch_proof_of_work_bits: p.batch_pow_bits,
            commit_proof_of_work_bits: p.commit_pow_bits,
            query_proof_of_work_bits: p.query_pow_bits,
            mmcs,
        }
    }

    /// The public root of the verifier key's generators (public salts, so
    /// that a verifier rebuilds the key): the hedge
    /// stream of `[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖
    /// bytes_to_elems(suite)`, the statement ID and the suite name as the
    /// binding encodes them (spec §2.6 O6, items 1–2).
    pub(crate) fn key_root(&self) -> ProofRng<S> {
        ProofRng::hedge(&Binding::statement_prefix::<S>(&self.statement))
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    S: AirSuite,
    EF: BasedVectorSpace<S::F>,
{
    /// The transcript binding of a proof of `circuit` with the byte inputs
    /// `byte_inputs` (spec §2.6 O6): this configuration's statement, suite
    /// and configuration list, the circuit's digest ([`circuit_digest`]),
    /// the byte inputs at the statement's fixed lengths (another count or
    /// length is an `Err`, before anything is built).
    pub fn binding(
        &self,
        circuit: &Circuit<S>,
        byte_inputs: &[&[u8]],
    ) -> Result<Binding<S::F>, ByteInputsError> {
        self.binding_of_digest(&circuit_digest(circuit), byte_inputs)
    }

    /// [`Self::binding`] for a circuit of digest `digest` (a
    /// [`circuit_digest`] computed once, [`crate::statements::ZkPrepared`]).
    pub(crate) fn binding_of_digest(
        &self,
        digest: &Digest<S::F>,
        byte_inputs: &[&[u8]],
    ) -> Result<Binding<S::F>, ByteInputsError> {
        Binding::new::<S>(&self.statement, &self.config_params(), digest, byte_inputs)
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    S: Suite,
    EF: BasedVectorSpace<S::F> + Clone + Send + Sync,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
{
    /// The Plonky3 configuration whose hedge generators fork from `root`,
    /// in the order of spec §1.5: the hiding MMCS's `from_rng(root)`, the FRI
    /// MMCS's forked from it (Plonky3's clone), the PCS's `from_rng(root)`;
    /// its transcript `challenger`. The verifier key's configuration.
    pub(crate) fn stark_config(
        &self,
        root: &mut ProofRng<S>,
        challenger: ProofChallenger<S, W, D>,
    ) -> ZkStarkConfig<S, EF, W, D, SALT> {
        let mmcs = self.mmcs(ProofRng::from_rng(root));
        let fri = self.fri_params(ExtensionMmcs::new(mmcs.clone()));
        self.assemble(mmcs, fri, ProofRng::from_rng(root), challenger)
    }

    /// The Plonky3 configuration of a proof attempt: its generators are this
    /// configuration's bulk generators ([`Self::bulk_rng`]) forked from the
    /// attempt's `root` in the order of spec §1.5: the hiding MMCS's
    /// `bulk_from_rng(root)`; the FRI MMCS's `bulk_from_rng` of the hiding
    /// MMCS's generator, before it draws anything (where Plonky3's clone
    /// draws its fork's seed); the PCS's `bulk_from_rng(root)`. Its
    /// transcript is `challenger`.
    pub(crate) fn attempt_stark_config(
        &self,
        root: &mut ProofRng<S>,
        challenger: ProofChallenger<S, W, D>,
    ) -> ZkStarkConfig<S, EF, W, D, SALT> {
        let mut mmcs_rng = ProofRng::bulk_from_rng(root, self.bulk);
        let fri_rng = ProofRng::bulk_from_rng(&mut mmcs_rng, self.bulk);
        let mmcs = self.mmcs(mmcs_rng);
        let fri = self.fri_params(ExtensionMmcs::new(self.mmcs(fri_rng)));
        let pcs_rng = ProofRng::bulk_from_rng(root, self.bulk);
        self.assemble(mmcs, fri, pcs_rng, challenger)
    }

    /// The Plonky3 configuration of the hiding MMCS `mmcs`, the FRI
    /// parameters `fri`, the PCS generator `pcs_rng` and the transcript
    /// `challenger`.
    fn assemble(
        &self,
        mmcs: ZkMmcs<S, W, D, SALT>,
        fri: FriParameters<ZkFriMmcs<S, EF, W, D, SALT>>,
        pcs_rng: ProofRng<S>,
        challenger: ProofChallenger<S, W, D>,
    ) -> ZkStarkConfig<S, EF, W, D, SALT> {
        let pcs = HidingFriPcs::new::<EF>(
            self.dft.clone(),
            mmcs,
            fri,
            self.params.num_random_codewords,
            pcs_rng,
        );
        StarkConfig::new(pcs, challenger)
            .with_lookup_proof_of_work_bits(self.params.lookup_pow_bits)
            .with_ood_proof_of_work_bits(self.params.ood_pow_bits)
    }

    /// A fresh configuration of the verifier key: its generators come from
    /// the public root (statement ID and suite: module documentation), so
    /// [`Circuit::setup`] under it gives the verifier key, and
    /// [`Circuit::verify`] under it, with a proof's bound `challenger`,
    /// rebuilds the key before verifying. The verifier draws nothing from
    /// the generators. Crate-private: a proof made under it would draw all
    /// its randomness from the public root and hide nothing.
    pub(crate) fn key_config(
        &self,
        challenger: ProofChallenger<S, W, D>,
    ) -> ZkStarkConfig<S, EF, W, D, SALT> {
        self.stark_config(&mut self.key_root(), challenger)
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    /// The batch STARK's transcript shape of a proof of `circuit` under this
    /// configuration, as Plonky3's verifier builds it
    /// (`batch-stark/src/verifier/mod.rs`): the AIR's widths and public
    /// count, the preprocessed commitment, one lookup instance, the hiding
    /// PCS's randomization commitment, and the lookup and out-of-domain
    /// grinding read from this configuration's own Plonky3 configuration.
    /// The security calculator's grinding check reads it.
    pub fn batch_shape(&self, circuit: &Circuit<S>) -> BatchShape {
        let config = self.key_config(ProofChallenger::new(&[]));
        let shape = circuit.shape();
        BatchShape {
            trace_widths: vec![shape.main],
            public_value_counts: vec![circuit.num_public()],
            preprocessed_widths: vec![shape.prep],
            has_preprocessed_commitment: shape.prep > 0,
            num_lookup_instances: usize::from(circuit.constraint_shape(true).lookups > 0),
            lookup_pow_bits: config.lookup_proof_of_work_bits(),
            has_randomization_commitment: config.is_zk() == 1,
            ood_pow_bits: config.ood_proof_of_work_bits(),
        }
    }

    /// The checks of this configuration that depend on the circuit's height,
    /// the refusals of the security calculator (`pq_security`) among them:
    /// the final polynomial below the committed height `2h`; the LDE coset
    /// `2h·blowup` within the field's two-adicity (so a query index has at
    /// most 24 bits on KoalaBear, spec §1.5); the salt rule of the
    /// zero-knowledge accounting, `⌊SALT·log2 p⌋ ≥ 128 + log2 L` over the
    /// `L` salted leaves of a proof's private trees (spec §1.5), which fails
    /// on KoalaBear for an LDE coset of `2^24` points. [`Self::setup_key`]
    /// and [`Self::verify`] run them before committing anything.
    ///
    /// # Errors
    ///
    /// The first refusal, in words.
    pub fn check_circuit(&self, circuit: &Circuit<S>) -> Result<(), String> {
        let p = &self.params;
        let log_trace = circuit.height().trailing_zeros() as usize + 1;
        if log_trace <= p.log_final_poly_len {
            return Err(format!(
                "the committed height 2^{log_trace} must exceed the final polynomial 2^{}",
                p.log_final_poly_len
            ));
        }
        let log_lde = log_trace.saturating_add(p.log_blowup);
        let two_adicity = S::F::TWO_ADICITY;
        if log_lde > two_adicity {
            return Err(format!(
                "the LDE coset 2^{log_lde} exceeds the two-adicity 2^{two_adicity}"
            ));
        }
        // The randomizer, main and quotient trees, the LogUp tree, then
        // every FRI layer.
        let input_trees = 3 + u64::from(!circuit.packed_lookups(true).is_empty());
        let mut leaves = input_trees << log_lde;
        let mut height = log_lde;
        for log_arity in p3_fri::fold_schedule(
            &[log_lde],
            p.log_blowup + p.log_final_poly_len,
            p.max_log_arity,
        ) {
            height -= log_arity;
            leaves += 1 << height;
        }
        let salt_bits = (SALT as f64 * (S::F::ORDER_U64 as f64).log2()).floor();
        if salt_bits < 128.0 + (leaves as f64).log2() {
            return Err(format!(
                "salt rule: {salt_bits} salt bits below 128 + log2 of {leaves} leaves"
            ));
        }
        Ok(())
    }

    /// The circuit's prover data with the public preprocessed salts (a
    /// verifier rebuilds the key);
    /// its `common` part is the verifier key, the same on every call.
    ///
    /// # Errors
    ///
    /// [`ProveError::Configuration`] for a circuit [`Self::check_circuit`]
    /// refuses, before anything is committed.
    pub fn setup_key(&self, circuit: &Circuit<S>) -> Result<ZkKey<S, EF, W, D, SALT>, ProveError> {
        self.check_circuit(circuit)
            .map_err(ProveError::Configuration)?;
        // Plonky3's setup commits the preprocessed columns with the PCS
        // alone (`ProverData::from_airs_and_degrees`): no transcript is
        // read, and no binding exists before a proof's byte inputs.
        circuit.setup(&self.key_config(ProofChallenger::new(&[])))
    }

    /// [`Self::prove_with`] with a key set up afresh.
    ///
    /// Without the trace check (the release default,
    /// [`Self::with_trace_check`]), a witness the circuit does not accept
    /// still yields a returned proof, which verification rejects: validate
    /// the witness first, as the statement provers ([`crate::statements`])
    /// do.
    pub fn prove(
        &self,
        circuit: &Circuit<S>,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<ZkProof<S, EF, W, D, SALT>, ZkProveError> {
        let key = self.setup_key(circuit).map_err(ZkProveError::Prove)?;
        self.prove_with(circuit, &key, publics, witness, byte_inputs)
    }

    /// A zero-knowledge proof that `publics` are the public values of a
    /// witness of `circuit`: the trace checked ([`Circuit::check`]) if
    /// [`Self::checks_trace`], then proven with fresh hedged randomness
    /// (operating-system entropy, the bulk generator [`Self::bulk_rng`]) until
    /// the proof's challenges are good ([`Challenges::is_good`]: `α` in no
    /// proper subfield, `ζ` not `0` and in neither the trace domain nor the
    /// LDE coset),
    /// at most [`retry::MAX_ATTEMPTS`] attempts. The transcript and the hedge
    /// start with the binding of `circuit` and `byte_inputs`
    /// ([`Self::binding`]; byte inputs not the statement's are
    /// [`ZkProveError::ByteInputs`]); the hedge absorbs `witness` as given:
    /// the circuit's witness vector (spec §1.5, item 4).
    ///
    /// Without the trace check (the release default,
    /// [`Self::with_trace_check`]), a witness the circuit does not accept
    /// still yields a returned proof, which verification rejects: validate
    /// the witness first, as the statement provers ([`crate::statements`])
    /// do.
    pub fn prove_with(
        &self,
        circuit: &Circuit<S>,
        key: &ZkKey<S, EF, W, D, SALT>,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<ZkProof<S, EF, W, D, SALT>, ZkProveError> {
        retry::prove_until_good(
            self,
            circuit,
            key,
            publics,
            witness,
            byte_inputs,
            os_entropy,
            Challenges::is_good,
        )
        .map(|(proof, _)| proof)
    }

    /// Verifies `proof` against `circuit`, `publics` and `byte_inputs` with
    /// a verifier key rebuilt from the circuit and this configuration
    /// (statement, suite, parameters), the transcript bound to them
    /// ([`Self::binding`]). Byte inputs not the statement's are
    /// [`VerifyError::ByteInputs`], before anything is absorbed; a circuit
    /// [`Self::check_circuit`] refuses is [`VerifyError::Configuration`].
    /// Malformed input is an `Err`, never a panic; a proof of the non-ZK
    /// degree is [`VerifyError::ZkMismatch`].
    pub fn verify(
        &self,
        circuit: &Circuit<S>,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), VerifyError> {
        let binding = self.binding(circuit, byte_inputs)?;
        self.check_circuit(circuit)
            .map_err(VerifyError::Configuration)?;
        circuit.verify(&self.key_config(self.challenger(&binding)), publics, proof)
    }

    /// [`Self::verify`] with the verifier key `key`: the `common` part of
    /// [`Self::setup_key`] of `circuit` under this configuration, held by the
    /// verifier, never taken from a prover (a key of other preprocessed
    /// columns or salts makes a forged proof verify).
    pub fn verify_with(
        &self,
        circuit: &Circuit<S>,
        key: &CommonData<ZkStarkConfig<S, EF, W, D, SALT>>,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), VerifyError> {
        let binding = self.binding(circuit, byte_inputs)?;
        self.verify_bound(circuit, key, publics, &binding, proof)
    }

    /// [`Self::verify_with`] with the transcript bound to `binding` as
    /// given, whatever its items: the binding-only negative tests (O6 items
    /// 1–4 changed in the transcript alone, the key and the circuit the
    /// honest ones) and [`crate::statements::ZkPrepared`] (its circuit
    /// digest computed once). Not a verifier's entry point: a verifier binds
    /// its own statement, configuration and circuit ([`Self::verify`]).
    #[doc(hidden)]
    pub fn verify_bound(
        &self,
        circuit: &Circuit<S>,
        key: &CommonData<ZkStarkConfig<S, EF, W, D, SALT>>,
        publics: &[S::F],
        binding: &Binding<S::F>,
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), VerifyError> {
        circuit.verify_with(
            &self.key_config(self.challenger(binding)),
            key,
            publics,
            proof,
        )
    }
}

#[cfg(test)]
mod tests {
    use p3_field::extension::{CubicTrinomialExtensionField, QuinticTrinomialExtensionField};
    use p3_goldilocks::Goldilocks;
    use p3_koala_bear::KoalaBear;
    use pq_circuit::CircuitBuilder;
    use pq_primitives::{GlP2, KbRpo};

    use super::*;

    /// `c = a · b` with `b`, `c` public.
    fn circuit<S: AirSuite>() -> Circuit<S> {
        let mut b = CircuitBuilder::<S>::new();
        let publics = b.public(2);
        let a = b.witness();
        let c = b.mul(a, publics[0]);
        b.assert_eq(c, publics[1]);
        b.build()
    }

    /// The verifier key's public root is the hedge stream of the binding's
    /// first two items, both from the configuration's one statement: the
    /// key and the transcript cannot name different statements.
    macro_rules! key_root_is_binding_statement {
        ($name:ident, $suite:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {
            #[test]
            fn $name() {
                type S = $suite;
                let circuit = circuit::<S>();
                let msg = [9u8; 32];
                let mut prefixes = Vec::new();
                for statement in [StatementId::POL, StatementId::ZK_TRANSFER] {
                    let zk = ZkConfig::<S, $ef, $w, $d, $salt>::new(
                        statement,
                        ZkParams::baseline(<$ef as BasedVectorSpace<<S as Suite>::F>>::DIMENSION),
                    );
                    assert_eq!(zk.statement(), statement);
                    let binding = zk.binding(&circuit, &[&msg]).expect("binding");
                    let prefix = Binding::statement_prefix::<S>(&statement);
                    assert!(binding.elems().starts_with(&prefix));
                    let mut root = zk.key_root();
                    let mut hedge = ProofRng::<S>::hedge(&binding.elems()[..prefix.len()]);
                    for _ in 0..3 * <S as Suite>::WIDTH {
                        assert_eq!(root.next_element(), hedge.next_element());
                    }
                    prefixes.push(prefix);
                }
                assert_ne!(prefixes[0], prefixes[1]);
                assert_ne!(
                    prefixes[0],
                    Binding::statement_prefix::<S>(&StatementId::POQ)
                );
            }
        };
    }

    key_root_is_binding_statement!(
        key_root_is_binding_statement_gl_p2,
        GlP2,
        CubicTrinomialExtensionField<Goldilocks>,
        12,
        4,
        3
    );
    key_root_is_binding_statement!(
        key_root_is_binding_statement_kb_rpo,
        KbRpo,
        QuinticTrinomialExtensionField<KoalaBear>,
        24,
        9,
        5
    );

    /// GL³, GL⁵, KB⁵ and KB⁸ only: GL², KB⁴, KB⁶ (prover B's alone), any
    /// other degree and any other field are refused (`ZkConfig::new` asserts
    /// it at compile time; its documentation has the `compile_fail` cases).
    #[test]
    fn permitted_extensions_only() {
        let gl = <Goldilocks as PrimeField64>::ORDER_U64;
        let kb = <KoalaBear as PrimeField64>::ORDER_U64;
        for degree in 1..=10 {
            assert_eq!(
                permitted_extension(gl, degree),
                matches!(degree, 3 | 5),
                "GL {degree}"
            );
            assert_eq!(
                permitted_extension(kb, degree),
                matches!(degree, 5 | 8),
                "KB {degree}"
            );
            // BabyBear, 2^31 − 2^27 + 1.
            assert!(!permitted_extension(0x7800_0001, degree));
        }
    }

    type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
    type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;

    /// The panic message of `ZkConfig::new` with `params` on kb-rpo, KB⁵;
    /// `None` if it builds.
    fn refused_kb(params: ZkParams) -> Option<String> {
        std::panic::catch_unwind(|| {
            ZkConfig::<KbRpo, Kb5, 24, 9, 5>::new(StatementId::POL, params);
        })
        .err()
        .map(|e| match e.downcast::<String>() {
            Ok(message) => *message,
            Err(e) => e.downcast_ref::<&str>().expect("a message").to_string(),
        })
    }

    /// A zero blowup, query count or folding arity is refused when the
    /// configuration is built: Plonky3's verifier accepts no proof of it.
    #[test]
    fn degenerate_parameters_refused() {
        let baseline = ZkParams::baseline(5);
        assert_eq!(refused_kb(baseline), None);
        for (params, message) in [
            (
                ZkParams {
                    log_blowup: 0,
                    ..baseline
                },
                "log_blowup must be at least 1",
            ),
            (
                ZkParams {
                    num_queries: 0,
                    ..baseline
                },
                "at least one query",
            ),
            (
                ZkParams {
                    max_log_arity: 0,
                    ..baseline
                },
                "the folding arity must be at least 2",
            ),
        ] {
            assert_eq!(refused_kb(params).as_deref(), Some(message));
        }
    }

    /// The checks that need the circuit's height: the final polynomial
    /// below the committed height, the LDE coset within the two-adicity and
    /// the salt rule. Their boundaries, then refused by `setup_key` before
    /// anything is committed, and by `verify`.
    #[test]
    fn circuit_height_checked_at_setup() {
        let kb = circuit::<KbRpo>();
        let gl = circuit::<GlP2>();
        let refused_kb = |params: ZkParams| {
            ZkConfig::<KbRpo, Kb5, 24, 9, 5>::new(StatementId::POL, params).check_circuit(&kb)
        };
        let refused_gl = |params: ZkParams| {
            ZkConfig::<GlP2, Gl3, 12, 4, 3>::new(StatementId::POL, params).check_circuit(&gl)
        };
        let blowup = |degree: usize, log_blowup: usize| ZkParams {
            log_blowup,
            ..ZkParams::baseline(degree)
        };
        let (log_kb, log_gl) = [kb.height(), gl.height()]
            .map(|h| h.trailing_zeros() as usize + 1)
            .into();
        // KoalaBear: 2^24 points have more than 2^26 salted leaves, against
        // ⌊5·log2 p⌋ = 154 salt bits; 2^25 have no coset.
        assert_eq!(refused_kb(blowup(5, 23 - log_kb)), Ok(()));
        let salt = refused_kb(blowup(5, 24 - log_kb)).expect_err("the salt rule");
        assert!(salt.contains("salt rule: 154 salt bits"), "{salt}");
        let domain = refused_kb(blowup(5, 25 - log_kb)).expect_err("the two-adicity");
        assert_eq!(domain, "the LDE coset 2^25 exceeds the two-adicity 2^24");
        // Goldilocks: the two-adicity alone.
        assert_eq!(refused_gl(blowup(3, 32 - log_gl)), Ok(()));
        let domain = refused_gl(blowup(3, 33 - log_gl)).expect_err("the two-adicity");
        assert_eq!(domain, "the LDE coset 2^33 exceeds the two-adicity 2^32");
        // The final polynomial.
        let last = |log_final_poly_len: usize| ZkParams {
            log_final_poly_len,
            ..ZkParams::baseline(5)
        };
        assert_eq!(refused_kb(last(log_kb - 1)), Ok(()));
        let height = refused_kb(last(log_kb)).expect_err("no fold");
        assert_eq!(
            height,
            format!("the committed height 2^{log_kb} must exceed the final polynomial 2^{log_kb}")
        );

        for params in [blowup(5, 25 - log_kb), last(log_kb)] {
            let zk = ZkConfig::<KbRpo, Kb5, 24, 9, 5>::new(StatementId::POL, params);
            assert!(matches!(
                zk.setup_key(&kb),
                Err(ProveError::Configuration(_))
            ));
        }
    }

    /// A proof-of-work bit count above the field's cap (24 on KoalaBear, 57
    /// on Goldilocks), at any site, is refused when the configuration is
    /// built: above it an honest prover may find no witness; the cap builds.
    #[test]
    fn pow_bits_checked_at_construction() {
        let with = |degree: usize, site: usize, g: usize| {
            let mut params = ZkParams::baseline(degree);
            *[
                &mut params.lookup_pow_bits,
                &mut params.ood_pow_bits,
                &mut params.batch_pow_bits,
                &mut params.commit_pow_bits,
                &mut params.query_pow_bits,
            ][site] = g;
            params
        };
        let gl = |params: ZkParams| {
            std::panic::catch_unwind(|| {
                ZkConfig::<GlP2, Gl3, 12, 4, 3>::new(StatementId::POL, params);
            })
            .is_ok()
        };
        let kb = |params: ZkParams| {
            std::panic::catch_unwind(|| {
                ZkConfig::<KbRpo, Kb5, 24, 9, 5>::new(StatementId::POL, params);
            })
            .is_ok()
        };
        for site in 0..5 {
            assert!(gl(with(3, site, 57)), "GL site {site}");
            assert!(kb(with(5, site, 24)), "KB site {site}");
            for g in [58, 63, 64, 65, 200] {
                assert!(!gl(with(3, site, g)), "GL site {site}, {g} bits");
            }
            for g in [25, 30, 31, 32, 64] {
                assert!(!kb(with(5, site, g)), "KB site {site}, {g} bits");
            }
        }
        assert_eq!(
            refused_kb(with(5, 4, 31)).as_deref(),
            Some("31 grinding bits exceed the field's proof-of-work cap of 24")
        );
    }
}
