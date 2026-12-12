//! Prover B's STARK layer (spec §12.6): a DEEP-ALI STARK over the
//! `pq-circuit` AIR, zero knowledge after Haböck–Al Kindi (ePrint
//! 2024/1037), with the low-degree test of the DEEP polynomial left to an
//! [`Iopp`].
//!
//! - [`BParams`], [`PowSites`]: the parameters every candidate shares.
//! - [`configure`]: every configuration-time check (fail closed: the
//!   extension, the blowup, the proof-of-work cap, the domains, the leakage
//!   budget, the salt rule D4, LogUp's multiplicities, the IOPP's own), and
//!   the derived sizes ([`Dims`]).
//! - [`Prepared`]: a statement circuit under one configuration, its
//!   program compiled and its preprocessed tree committed once; it proves
//!   (with the restart loop of §12.6) and verifies.
//!
//! The protocol order, the masks and the proof layout are §12.6's; this
//! module follows its numbered steps (`step n` in comments). Its files:
//! `config.rs` ([`configure`], [`Dims`]), `prove.rs` (the restart loop and
//! one attempt, steps 1–14), `deep.rs` (the out-of-domain values, the DEEP
//! weights and `f` on `K`), `verify.rs` (the verifier and the constraint
//! check at `ζ`), `proof.rs` (the proof layout and its encoding) and
//! `test_config.rs` (the test entry points, feature `test-config`).

use core::fmt;
use core::marker::PhantomData;
use std::borrow::Cow;
use std::sync::Arc;

use p3_field::{PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::{Circuit, WitnessError};
use pq_primitives::Digest;
use pq_prover::{BulkRng, ByteInputsError, StatementId, circuit_digest};

use crate::arith::quotient;
use crate::arith::{LogUpLayout, Program};
use crate::binding::{BConfig, Batching, binding};
use crate::domain::Coset;
use crate::encode::DecodeError;
use crate::field::BExt;
use crate::iopp::Iopp;
use crate::merkle::{self, Cap, MerkleError};
use crate::{ConfigError, Mat, ntt};

mod config;
mod deep;
mod proof;
mod prove;
#[cfg(feature = "test-config")]
mod test_config;
mod verify;

pub use crate::zk::retry::Restart;
pub use config::{Dims, configure};
pub use proof::Parts;
pub use prove::{Hooks, Proved, Record};
#[cfg(feature = "test-config")]
pub use test_config::IoppInputs;

use proof::PrepKey;

// ---------------------------------------------------------------------------
// Parameters.

/// The proof-of-work bits of each grinding site, in transcript order (spec
/// §12.2): `commit` applies to every commit round of the IOPP. B's own type
/// (B does not depend on `pq-security`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PowSites {
    /// Before the LogUp challenges.
    pub lookup: usize,
    /// Before `ζ`.
    pub ood: usize,
    /// Before the DEEP coefficients.
    pub batch: usize,
    /// Before each folding challenge of the IOPP.
    pub commit: usize,
    /// Before the IOPP's queries.
    pub query: usize,
}

impl PowSites {
    /// The sites with their names, in transcript order.
    pub fn sites(&self) -> [(&'static str, usize); 5] {
        [
            ("lookup", self.lookup),
            ("ood", self.ood),
            ("batch", self.batch),
            ("commit", self.commit),
            ("query", self.query),
        ]
    }
}

/// The parameters every candidate shares (spec §12.2, item 3).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BParams {
    /// `log2` of the blowup `|K| / T`.
    pub log_blowup: usize,
    /// The number of queries.
    pub num_queries: usize,
    /// The proof-of-work bits per site.
    pub pow: PowSites,
    /// How the random linear combinations draw their coefficients.
    pub batching: Batching,
    /// The Merkle cap height `c`.
    pub cap_height: usize,
    /// `SALT_ELEMS` of every private tree's leaves.
    pub salt_elems: usize,
}

// ---------------------------------------------------------------------------
// Errors.

/// Why the prover returns no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The public values do not have the circuit's count.
    Publics { expected: usize, got: usize },
    /// Byte inputs of another count or length than the statement's.
    ByteInputs(ByteInputsError),
    /// The witness does not fit the circuit.
    Witness(WitnessError),
    /// No operating-system entropy.
    Entropy(String),
    /// The trace does not satisfy the AIR: its quotient is not a polynomial
    /// of the expected degree. Nothing is proven.
    Unsatisfied,
    /// Every one of the `attempts` attempts restarted (spec §12.6).
    TooManyRetries { attempts: usize },
}

impl fmt::Display for ProveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Publics { expected, got } => {
                write!(f, "{got} public values, the circuit has {expected}")
            }
            Self::ByteInputs(e) => write!(f, "byte inputs: {e:?}"),
            Self::Witness(e) => write!(f, "witness: {e:?}"),
            Self::Entropy(e) => write!(f, "{e}"),
            Self::Unsatisfied => write!(f, "the trace does not satisfy the AIR"),
            Self::TooManyRetries { attempts } => {
                write!(f, "every one of {attempts} attempts restarted")
            }
        }
    }
}

impl std::error::Error for ProveError {}

/// Why a proof is rejected. A malformed proof is an `Err`, never a panic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The public values do not have the circuit's count.
    Publics { expected: usize, got: usize },
    /// Byte inputs of another count or length than the statement's.
    ByteInputs(ByteInputsError),
    /// The bytes are not a proof's encoding (§12.4).
    Decode(DecodeError),
    /// A proof-of-work witness fails at the named site.
    Pow(&'static str),
    /// `ζ` is in `H′` or in the LDE coset.
    Zeta,
    /// The constraints do not hold at `ζ`.
    Constraints,
    /// A multi-opening of the named input tree is rejected.
    Merkle(&'static str, MerkleError),
    /// The IOPP asked for the input values other than once.
    Input(&'static str),
    /// The IOPP rejects.
    Iopp(&'static str),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Publics { expected, got } => {
                write!(f, "{got} public values, the circuit has {expected}")
            }
            Self::ByteInputs(e) => write!(f, "byte inputs: {e:?}"),
            Self::Decode(e) => write!(f, "decoding: {e}"),
            Self::Pow(site) => write!(f, "proof of work at the {site} site"),
            Self::Zeta => write!(f, "out-of-domain point in H′ or the LDE coset"),
            Self::Constraints => write!(f, "the constraints do not hold at ζ"),
            Self::Merkle(tree, e) => write!(f, "{tree} tree: {e}"),
            Self::Input(why) => write!(f, "input openings: {why}"),
            Self::Iopp(why) => write!(f, "IOPP: {why}"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<DecodeError> for VerifyError {
    fn from(e: DecodeError) -> Self {
        Self::Decode(e)
    }
}

/// The first `rows` rows of `m` as a shared matrix: `m` itself if it has
/// exactly that many (no copy), else a copy of the prefix.
fn prefix_shared<T: Clone + Send + Sync>(m: &Arc<Mat<T>>, rows: usize) -> Arc<Mat<T>> {
    match prefix(m, rows) {
        Cow::Borrowed(_) => Arc::clone(m),
        Cow::Owned(p) => Arc::new(p),
    }
}

/// The first `rows` rows of `m` (the coset of that size, stored order).
fn prefix<T: Clone + Send + Sync>(m: &Mat<T>, rows: usize) -> Cow<'_, Mat<T>> {
    if m.width == 0 || m.values.len() == rows * m.width {
        Cow::Borrowed(m)
    } else {
        Cow::Owned(Mat::new(m.values[..rows * m.width].to_vec(), m.width))
    }
}

/// The reversal of the low `bits` bits of `x`.
fn reverse_bits(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

// ---------------------------------------------------------------------------
// The prepared statement.

/// A statement circuit under one configuration (spec §12.6): its program
/// and LogUp layout compiled, its configuration checked ([`configure`]),
/// its preprocessed tree committed (unsalted) and its circuit digest
/// computed, once.
pub struct Prepared<S: AirSuite, EF, I: Iopp<S, EF>>
where
    EF: BExt<S::F>,
{
    id: StatementId,
    circuit: Held<S>,
    params: BParams,
    iopp: I::Params,
    program: Program<S::F>,
    layout: LogUpLayout,
    dims: Dims,
    config: BConfig,
    digest: Digest<S::F>,
    bulk: BulkRng,
    prep: Option<PrepKey<S>>,
    /// The periodic columns on the quotient domain (stored order).
    periodic: Vec<Vec<S::F>>,
    _types: PhantomData<fn() -> (EF, I)>,
}

/// The circuit a [`Prepared`] holds: its own, or (test entry points,
/// feature `test-config`) one shared with the caller, such as a case of the
/// circuit's mutation inventory.
enum Held<S: AirSuite> {
    Owned(Box<Circuit<S>>),
    #[cfg(feature = "test-config")]
    Shared(std::sync::Arc<dyn AsRef<Circuit<S>> + Send + Sync>),
}

impl<S: AirSuite> Held<S> {
    fn get(&self) -> &Circuit<S> {
        match self {
            Self::Owned(c) => c,
            #[cfg(feature = "test-config")]
            Self::Shared(c) => (**c).as_ref(),
        }
    }
}

impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// `circuit` under `params` and the IOPP's `iopp` for the statement
    /// `id`: compiles the program, checks the configuration ([`configure`],
    /// fail closed) and commits the preprocessed tree.
    ///
    /// # Errors
    ///
    /// A [`ConfigError`] for a refused configuration.
    pub fn new(
        id: StatementId,
        circuit: Circuit<S>,
        params: BParams,
        iopp: I::Params,
    ) -> Result<Self, ConfigError> {
        Self::new_held(id, Held::Owned(Box::new(circuit)), params, iopp)
    }

    /// [`Self::new`] for the circuit `circuit` holds.
    fn new_held(
        id: StatementId,
        circuit: Held<S>,
        params: BParams,
        iopp: I::Params,
    ) -> Result<Self, ConfigError> {
        let program = Program::compile(circuit.get().air());
        let layout = LogUpLayout::new(&program);
        let dims = configure::<S, EF, I>(&program, &layout, &params, &iopp)?;
        let iopp_params = I::config_elems(&iopp)
            .iter()
            .map(|x| x.as_canonical_u64() as usize)
            .collect();
        let config = BConfig {
            candidate: I::candidate(),
            k: EF::DIMENSION,
            log_blowup: params.log_blowup,
            num_queries: params.num_queries,
            pow_lookup: params.pow.lookup,
            pow_ood: params.pow.ood,
            pow_batch: params.pow.batch,
            pow_commit: params.pow.commit,
            pow_query: params.pow.query,
            batching: params.batching,
            salt_elems: params.salt_elems,
            cap_height: params.cap_height,
            iopp_params,
        };
        if config.values().iter().any(|&v| v as u64 >= S::F::ORDER_U64) {
            return Err(ConfigError::Parameter {
                what: "a configuration value not below p",
            });
        }
        let digest = circuit_digest(circuit.get());
        let shift = ntt::default_shift::<S::F>();
        let prep = (program.prep().width > 0).then(|| {
            let coeffs = ntt::coeffs_from_evals(program.prep().clone());
            let evals = Arc::new(ntt::evals_on_coset(
                coeffs.clone(),
                dims.log_eval - dims.log_n,
                shift,
            ));
            let on_k = prefix_shared(&evals, dims.lde());
            let (_, tree) = merkle::commit::<S>(&[on_k], None, params.cap_height, Some(dims.arity));
            PrepKey {
                coeffs,
                evals,
                tree,
            }
        });
        let periodic = quotient::periodic_on(&program, &Coset::new(dims.log_q, shift));
        Ok(Self {
            id,
            circuit,
            params,
            iopp,
            program,
            layout,
            dims,
            config,
            digest,
            bulk: BulkRng::default_for::<S>(),
            prep,
            periodic,
            _types: PhantomData,
        })
    }

    /// This prepared statement proving with the bulk generator `bulk` (spec
    /// §12.5: a prover setting, not bound).
    pub fn with_bulk_rng(mut self, bulk: BulkRng) -> Self {
        self.bulk = bulk;
        self
    }

    /// The statement ID.
    pub fn id(&self) -> StatementId {
        self.id
    }

    /// The circuit.
    pub fn circuit(&self) -> &Circuit<S> {
        self.circuit.get()
    }

    /// The shared parameters.
    pub fn params(&self) -> &BParams {
        &self.params
    }

    /// The IOPP's parameters.
    pub fn iopp_params(&self) -> &I::Params {
        &self.iopp
    }

    /// The compiled program.
    pub fn program(&self) -> &Program<S::F> {
        &self.program
    }

    /// The LogUp layout.
    pub fn layout(&self) -> &LogUpLayout {
        &self.layout
    }

    /// The derived sizes.
    pub fn dims(&self) -> &Dims {
        &self.dims
    }

    /// The configuration list of the binding (§12.2, item 3).
    pub fn config(&self) -> &BConfig {
        &self.config
    }

    /// The circuit digest (§12.2, item 4).
    pub fn digest(&self) -> &Digest<S::F> {
        &self.digest
    }

    /// The preprocessed cap, if the AIR has preprocessed columns.
    pub fn prep_cap(&self) -> Option<&Cap<S>> {
        self.prep.as_ref().map(|p| p.tree.cap())
    }

    /// Whether the AIR has bus interactions (a LogUp trace).
    fn has_bus(&self) -> bool {
        self.layout.num_columns() > 0
    }

    /// The number of constraints, the AIR's and LogUp's.
    pub fn num_constraints(&self) -> usize {
        quotient::num_constraints(&self.program, &self.layout)
    }

    /// The openings of step 10: `(at ζ, at ζ·g)` counts.
    pub fn num_openings(&self) -> (usize, usize) {
        let p = &self.program;
        let zeta = p.prep().width + p.main_width() + self.layout.num_columns() + self.dims.chunks;
        let next = p.next_prep().len() + p.next_main().len() + usize::from(self.has_bus());
        (zeta, next)
    }

    /// The binding of the statement with `byte_inputs`.
    fn binding(&self, byte_inputs: &[&[u8]]) -> Result<Vec<S::F>, ByteInputsError> {
        binding::<S>(self.id, &self.config, &self.digest.0, byte_inputs)
    }
}
