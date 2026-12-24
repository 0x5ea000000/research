//! D's configuration, the lengths of every stage, the refusals and the named
//! parameter sets.
//!
//! [`DConfig`] is the configuration of one statement: its constraint system
//! and the system's digest with a [`DParams`]. There is no key, nothing being
//! preprocessed.
//!
//! **Unlike prover C, D refuses a configuration below 128 bits itself.**
//! [`DConfig::new`] accepts a named parameter set only ([`named_sets`]), and
//! only if the calculator ([`crate::security::assess`]) puts it at 128
//! composed bits, with zero knowledge, on this constraint system. The
//! verifier's configuration is fixed in advance, never read from a proof.

use core::fmt;
use std::borrow::Cow;
use std::sync::Arc;

use crate::circuit::blocks::Blocked;
use crate::circuit::instance::{Instance, MatrixEval};
use crate::outer::Masks;
use crate::ring_switch::MASK;
use crate::security::{Regime, assess};
use crate::transcript::{PROTOCOL, SUITE};

/// The draws of a resampled challenge before the attempt is rejected.
pub const MAX_DRAWS: usize = 8;
/// The attempts of a proof before the prover returns an error.
pub const MAX_ATTEMPTS: usize = 8;
/// The most proof-of-work bits a site may ask.
pub const MAX_POW: usize = 32;

/// One stage as configured.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StageParams {
    /// `k_i`: the oracle has `2^{k_i}` rows.
    pub log_fold: usize,
    /// `log2(1/rate)`: the domain is `2^{log_inv_rate}` times a padded row.
    pub log_inv_rate: usize,
    /// `t_i`, the query count, which is also the seed length.
    pub queries: usize,
    /// Proof-of-work bits before the stage's query indices (at most
    /// [`MAX_POW`]); the witness is in the proof even at 0.
    pub pow: usize,
}

/// The configuration: stage `i` is at index `i − 1`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DParams {
    /// The stages.
    pub stages: Vec<StageParams>,
    /// `SALT_ELEMS`: `K` elements of salt in every Merkle leaf (64 bits each).
    pub salt_elems: usize,
}

impl DParams {
    /// Two stages of rate 1/4 with 8 queries, **no security claim** (feature
    /// `test-config`).
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn test() -> Self {
        let stage = |log_fold| StageParams {
            log_fold,
            log_inv_rate: 2,
            queries: 8,
            pow: 0,
        };
        Self {
            stages: vec![stage(4), stage(2)],
            salt_elems: 3,
        }
    }

    /// The configuration list the binding absorbs: the stage count,
    /// `SALT_ELEMS`, then per stage `k_i`, `log2(1/rate_i)`, `t_i` and the
    /// proof-of-work bits.
    pub fn config_list(&self) -> Vec<u64> {
        let mut list = vec![self.stages.len() as u64, self.salt_elems as u64];
        for s in &self.stages {
            list.extend([s.log_fold, s.log_inv_rate, s.queries, s.pow].map(|x| x as u64));
        }
        list
    }
}

/// One stage's lengths. A row of stage `i` is `R_i = 2^{log_row}`
/// coefficients in the novel basis ([`crate::code`]): `t_i` seeds, `p_i` mask
/// slots, `D_i` message coordinates, then zeros. The first `used = t_i + p_i
/// + D_i` of them are the row's polynomial.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Stage {
    /// `k_i`.
    pub log_fold: usize,
    /// `t_i`: queries and seeds.
    pub queries: usize,
    /// `p_i`: mask slots, 6 `K` coordinates at stage 1, 2 `EF` elements later.
    pub slots: usize,
    /// `D_i`: a row's message coordinates.
    pub data: usize,
    /// `t_i + p_i + D_i`.
    pub used: usize,
    /// `log2 R_i`, the least with `R_i ≥ used`.
    pub log_row: usize,
    /// `log2 m_i`: the domain, which is also the tree's depth.
    pub log_domain: usize,
    /// `r_ood,i ≥ 1`, the code switch's pad (0 at the last stage).
    pub pad: usize,
    /// Proof-of-work bits before the query indices.
    pub pow: usize,
}

/// What of a constraint system the lengths and the calculator need.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Shape {
    /// `n`: each half of `z` has `2^n` bits.
    pub log_half: usize,
    /// `W`: packed elements of the witness; the ring-switching mask follows.
    pub witness_len: usize,
}

impl Shape {
    /// The shape of `instance`.
    pub fn of(instance: &Instance) -> Self {
        Self {
            log_half: instance.log_half,
            witness_len: instance.num_witness.div_ceil(64),
        }
    }

    /// The variables of `z`, and the rounds of each of the reduction's
    /// sumchecks.
    pub fn nvar(&self) -> usize {
        self.log_half + 1
    }

    /// The first oracle's message: the packed witness, the ring-switching
    /// mask, the reduction's masks.
    pub fn message_len(&self) -> usize {
        self.witness_len + MASK + Masks::len(self.nvar())
    }
}

/// The lengths of a configuration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Dims {
    /// The constraint system's.
    pub shape: Shape,
    /// The stages `1, …, n`.
    pub stages: Vec<Stage>,
    /// `SALT_ELEMS`.
    pub salt_elems: usize,
}

/// Why a configuration is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// No stage.
    NoStage,
    /// `k_i < 1`, or above 20.
    Fold,
    /// `log2(1/rate_i) < 1`: at rate 1 every word is a codeword, so a stage's
    /// openings bind nothing.
    Rate,
    /// `t_i < 1`, or above 2^16.
    Queries,
    /// A domain above 2^30 points.
    Domain,
    /// The salt rule `64·SALT_ELEMS ≥ 128 + ⌈log2 L⌉` fails, `L` the leaves of
    /// every tree of a proof.
    Salt,
    /// The witness half cannot hold the packed witness and its mask.
    Witness,
    /// Proof of work above [`MAX_POW`] bits at some site.
    Pow,
    /// Not a named parameter set of the constraint system's shape.
    NotNamed,
    /// A named set that the calculator puts below 128 bits, or whose
    /// zero-knowledge terms fail, on this constraint system.
    Insecure,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NoStage => "no stage",
            Self::Fold => "a folding parameter outside 1 to 20",
            Self::Rate => "a stage of rate 1",
            Self::Queries => "a query count outside 1 to 2^16",
            Self::Domain => "a domain above 2^30 points",
            Self::Salt => "salts below 128 bits plus the logarithm of the leaves",
            Self::Witness => "the witness half cannot hold the witness and its mask",
            Self::Pow => "a proof of work above 32 bits",
            Self::NotNamed => "not a named parameter set of this constraint system's shape",
            Self::Insecure => "below 128 bits on this constraint system",
        })
    }
}

impl std::error::Error for Refusal {}

impl Dims {
    /// The lengths of `params` on a constraint system of `shape`.
    ///
    /// # Errors
    ///
    /// A [`Refusal`], but for [`Refusal::NotNamed`] and
    /// [`Refusal::Insecure`], which are [`DConfig::new`]'s.
    pub fn new(shape: Shape, params: &DParams) -> Result<Self, Refusal> {
        if shape.log_half < 6 || shape.witness_len + MASK > 1 << (shape.log_half - 6) {
            return Err(Refusal::Witness);
        }
        Ok(Self {
            shape,
            stages: stages(shape.message_len(), params)?,
            salt_elems: params.salt_elems,
        })
    }

    /// The variables of `z`.
    pub fn nvar(&self) -> usize {
        self.shape.nvar()
    }

    /// The last stage.
    pub fn last(&self) -> &Stage {
        self.stages.last().expect("at least one stage")
    }
}

/// The stages' lengths for a first message of `message_len` coordinates.
///
/// # Errors
///
/// A [`Refusal`] of the parameters alone.
pub fn stages(message_len: usize, params: &DParams) -> Result<Vec<Stage>, Refusal> {
    if params.stages.is_empty() {
        return Err(Refusal::NoStage);
    }
    let mut out: Vec<Stage> = Vec::new();
    let mut leaves = 0u64;
    for s in &params.stages {
        if s.log_fold < 1 || s.log_fold > 20 {
            return Err(Refusal::Fold);
        }
        if s.log_inv_rate < 1 {
            return Err(Refusal::Rate);
        }
        if s.queries < 1 || s.queries > 1 << 16 {
            return Err(Refusal::Queries);
        }
        if s.pow > MAX_POW {
            return Err(Refusal::Pow);
        }
        let rows = 1usize << s.log_fold;
        // CFW26, Equation 10: the previous stage's folded row (`used`) and a
        // pad of at least one coordinate fill the new rows exactly.
        let (slots, data) = match out.last_mut() {
            None => (6, message_len.div_ceil(rows).max(1)),
            Some(prev) => {
                let data = (prev.used + 1).div_ceil(rows);
                prev.pad = rows * data - prev.used;
                (2, data)
            }
        };
        let used = s.queries + slots + data;
        let log_row = used.next_power_of_two().trailing_zeros() as usize;
        let log_domain = log_row + s.log_inv_rate;
        if log_domain > 30 {
            return Err(Refusal::Domain);
        }
        leaves += 1 << log_domain;
        out.push(Stage {
            log_fold: s.log_fold,
            queries: s.queries,
            slots,
            data,
            used,
            log_row,
            log_domain,
            pad: 0,
            pow: s.pow,
        });
    }
    if 64 * params.salt_elems < 128 + leaves.next_power_of_two().trailing_zeros() as usize {
        return Err(Refusal::Salt);
    }
    Ok(out)
}

/// A named parameter set: a configuration for every constraint system whose
/// half of `z` is `2^log_half` bits, claimed in `regime`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedSet {
    /// `statement/regime`.
    pub name: &'static str,
    /// The soundness regime of the claim.
    pub regime: Regime,
    /// `n`.
    pub log_half: usize,
    /// The parameters.
    pub params: DParams,
}

/// The named parameter sets, per regime: the choice of
/// [`crate::security::tune`] on its default grid for the tracer (half
/// `2^15`), for PoL, ZKTransfer and PoQ at the witness sizes of their block
/// layouts (halves `2^21`, `2^22` and `2^21`), and for PoL's neighbour half
/// `2^22` at the largest witness it holds. Each stage is `(k_i, log2(1/rate),
/// t_i, pow_i)`; 3 salt elements.
///
/// A set passes only in a window of witness sizes around its tuned shape,
/// since a smaller witness shortens the rows and raises the rate. In witness
/// bits: `pol/proven-udr` 1,778,945–2,080,768, `pol/proven-jb`
/// 1,897,729–2,080,768, `pol/conjectured` 2,006,273–2,020,608; `pol-22/…`
/// 4,010,945, 4,061,121 and 4,102,081 up to 4,177,920; `transfer/proven-udr`
/// 1,775,553–2,338,752, `transfer/proven-jb` 2,035,649–2,394,048,
/// `transfer/conjectured` 2,004,929–2,379,712; `poq/proven-udr` up to
/// 2,080,768, `poq/proven-jb` up to 1,819,904, `poq/conjectured`
/// 1,723,649–1,805,568. [`DConfig::new`] refuses a set outside its window as
/// [`Refusal::Insecure`].
pub fn named_sets() -> Vec<NamedSet> {
    use Regime::{Conjectured, ProvenJb, ProvenUdr};
    let set = |name, regime, log_half, stages: &[(usize, usize, usize, usize)]| NamedSet {
        name,
        regime,
        log_half,
        params: DParams {
            stages: stages
                .iter()
                .map(|&(log_fold, log_inv_rate, queries, pow)| StageParams {
                    log_fold,
                    log_inv_rate,
                    queries,
                    pow,
                })
                .collect(),
            salt_elems: 3,
        },
    };
    vec![
        set("tracer/proven-udr", ProvenUdr, 15, &[(2, 2, 147, 16)]),
        set("tracer/proven-jb", ProvenJb, 15, &[(3, 7, 30, 16)]),
        set("tracer/conjectured", Conjectured, 15, &[(4, 7, 15, 13)]),
        set("pol/proven-udr", ProvenUdr, 21, &[(5, 3, 126, 16)]),
        set("pol/proven-jb", ProvenJb, 21, &[(6, 7, 31, 14)]),
        set(
            "pol/conjectured",
            Conjectured,
            21,
            &[(5, 7, 15, 11), (3, 7, 15, 13)],
        ),
        set(
            "pol-22/proven-udr",
            ProvenUdr,
            22,
            &[(4, 3, 125, 16), (3, 3, 128, 16)],
        ),
        set(
            "pol-22/proven-jb",
            ProvenJb,
            22,
            &[(5, 6, 35, 15), (3, 6, 36, 16)],
        ),
        set(
            "pol-22/conjectured",
            Conjectured,
            22,
            &[(5, 7, 15, 11), (4, 7, 15, 14)],
        ),
        set("transfer/proven-udr", ProvenUdr, 22, &[(5, 3, 127, 16)]),
        set(
            "transfer/proven-jb",
            ProvenJb,
            22,
            &[(5, 7, 31, 16), (3, 7, 33, 14)],
        ),
        set(
            "transfer/conjectured",
            Conjectured,
            22,
            &[(5, 7, 15, 14), (3, 7, 15, 16)],
        ),
        set("poq/proven-udr", ProvenUdr, 21, &[(5, 4, 124, 16)]),
        set("poq/proven-jb", ProvenJb, 21, &[(6, 7, 34, 15)]),
        set(
            "poq/conjectured",
            Conjectured,
            21,
            &[(5, 7, 16, 16), (3, 7, 15, 11)],
        ),
    ]
}

/// The named set called `name`.
pub fn named(name: &str) -> Option<NamedSet> {
    named_sets().into_iter().find(|s| s.name == name)
}

/// The configuration of one statement: its constraint system, the system's
/// digest and the parameters.
#[derive(Clone)]
pub struct DConfig {
    pub(crate) statement: &'static str,
    pub(crate) suite: &'static str,
    pub(crate) protocol: &'static str,
    /// The constraint system: in block form if it has one, else every row.
    pub(crate) matrices: Arc<dyn MatrixEval>,
    pub(crate) num_public: usize,
    pub(crate) num_witness: usize,
    pub(crate) digest: [u8; 32],
    pub(crate) params: DParams,
    pub(crate) dims: Dims,
    /// The length of the statement's byte inputs.
    pub(crate) byte_len: usize,
}

impl DConfig {
    /// The configuration of the statement named `statement`, with the
    /// constraint system `instance` and byte inputs of `byte_len` bytes, at
    /// the named parameter set `params`.
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn new(
        statement: &'static str,
        instance: Instance,
        params: DParams,
        byte_len: usize,
    ) -> Result<Self, Refusal> {
        Self::named(Self::new_rows(statement, instance, params, byte_len)?)
    }

    /// `config`, if its parameters are a named set that holds 128 bits at its
    /// shape.
    fn named(config: Self) -> Result<Self, Refusal> {
        let shape = config.dims.shape;
        let set = named_sets()
            .into_iter()
            .find(|s| s.log_half == shape.log_half && s.params == config.params)
            .ok_or(Refusal::NotNamed)?;
        if !assess(&shape, &config.params, set.regime)?.passes_128 {
            return Err(Refusal::Insecure);
        }
        Ok(config)
    }

    /// [`Self::new`] on the constraint system `blocked` expands to.
    ///
    /// # Errors
    ///
    /// A [`Refusal`].
    pub fn new_blocked(
        statement: &'static str,
        blocked: Arc<Blocked>,
        params: DParams,
        byte_len: usize,
    ) -> Result<Self, Refusal> {
        let sizes = (blocked.log_half, blocked.num_public, blocked.num_witness);
        let digest = blocked.digest();
        Self::named(Self::build(
            statement, blocked, sizes, digest, params, byte_len,
        )?)
    }

    fn new_rows(
        statement: &'static str,
        instance: Instance,
        params: DParams,
        byte_len: usize,
    ) -> Result<Self, Refusal> {
        let sizes = (instance.log_half, instance.num_public, instance.num_witness);
        let digest = instance.digest();
        Self::build(
            statement,
            Arc::new(instance),
            sizes,
            digest,
            params,
            byte_len,
        )
    }

    /// [`Self::new`] at any well-formed parameters, **with no security
    /// claim** (feature `test-config`).
    ///
    /// # Errors
    ///
    /// A [`Refusal`] of the lengths.
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn new_unchecked(
        statement: &'static str,
        instance: Instance,
        params: DParams,
        byte_len: usize,
    ) -> Result<Self, Refusal> {
        Self::new_rows(statement, instance, params, byte_len)
    }

    fn build(
        statement: &'static str,
        matrices: Arc<dyn MatrixEval>,
        (log_half, num_public, num_witness): (usize, usize, usize),
        digest: [u8; 32],
        params: DParams,
        byte_len: usize,
    ) -> Result<Self, Refusal> {
        let shape = Shape {
            log_half,
            witness_len: num_witness.div_ceil(64),
        };
        let dims = Dims::new(shape, &params)?;
        Ok(Self {
            statement,
            suite: SUITE,
            protocol: PROTOCOL,
            digest,
            num_public,
            num_witness,
            matrices,
            params,
            dims,
            byte_len,
        })
    }

    /// The constraint system, every row.
    pub fn instance(&self) -> Cow<'_, Instance> {
        self.matrices.instance()
    }

    /// The parameters.
    pub fn params(&self) -> &DParams {
        &self.params
    }

    /// The stages' lengths.
    pub fn dims(&self) -> &Dims {
        &self.dims
    }

    /// The constraint system's digest, which the transcript binds.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// The length of the statement's byte inputs.
    pub fn byte_len(&self) -> usize {
        self.byte_len
    }
}
