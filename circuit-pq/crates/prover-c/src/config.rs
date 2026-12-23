//! C's configuration (spec §14.2's list), the lengths of every stage (spec
//! §14.6, *The stage layout*) and the refusals (*Refusals*, in its order).
//!
//! The lengths are computed here from the specification;
//! `tests/config.rs` compares them with the calculator's. Two entries of the
//! list are constants ([`D_R1CS`], [`D_S`]), so their refusals cannot arise.
//!
//! A configuration accepted here is not thereby secure: its composed level
//! depends on the soundness regime, which is no part of the configuration,
//! so the calculator (`pq-security`) reports it and nothing here checks it.
//! §14.6 forbids using a configuration below 128.00 bits; the verifier's is
//! fixed in advance, never read from a proof.
//!
//! [`CConfig`] is the configuration of one statement: its constraint system
//! and circuit digest with these parameters. There is no key, nothing being
//! preprocessed.

use core::fmt;
use core::marker::PhantomData;

use p3_field::{ExtensionField, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::{Circuit, R1cs};
use pq_primitives::{Digest, proof_leaf_hash};
use pq_prover::{BulkRng, ByteInputsError, StatementId};
use pq_prover_b::field::{BExt, permitted};
use pq_prover_b::zk::{max_pow_bits, salt_elems, salt_rule};

use crate::transcript;

/// The reduction's masking degree (spec §14.2).
pub const D_R1CS: usize = 6;
/// A stage's masking degree (spec §14.2): a stage's masks are
/// `D_S − 1 = 2` elements of `EF` per row.
pub const D_S: usize = 3;
/// The draws of a resampled challenge before the attempt is rejected (spec
/// §14.6, *Restarts*).
pub const MAX_DRAWS: usize = 8;
/// The attempts of a proof before the prover returns an error (spec §14.6,
/// *Restarts*).
pub const MAX_ATTEMPTS: usize = 8;

/// Proof-of-work bits per grinding site (spec §14.2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PowSites {
    /// Before the reduction's zerocheck randomness.
    pub zero: usize,
    /// Before each out-of-domain point.
    pub ood: usize,
    /// Before each batching challenge.
    pub batch: usize,
    /// Before each set of query indices.
    pub query: usize,
    /// Before each fold challenge `γ_{i,j}`, of every stage.
    pub fold: usize,
}

/// The configuration of §14.2 but its constants; stage `i` is at index
/// `i − 1` of each list.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CParams {
    /// `a_1`, the auxiliary block of a stage-1 row.
    pub aux: usize,
    /// `k_i`, the folding parameters.
    pub foldings: Vec<usize>,
    /// `log2 m_i`, the evaluation domains.
    pub log_domains: Vec<usize>,
    /// `t_i`, the query counts, which are also the seed lengths.
    pub queries: Vec<usize>,
    /// The proof-of-work bits.
    pub pow: PowSites,
    /// The Merkle cap height `c`.
    pub cap_height: usize,
    /// `SALT_ELEMS`.
    pub salt_elems: usize,
}

impl CParams {
    /// The configuration list of §14.2, item 3, over an extension of degree
    /// `k`: `12 + 3·n` integers, without the count that prefixes it in the
    /// binding.
    pub fn config_list(&self, k: usize) -> Vec<usize> {
        let PowSites {
            zero,
            ood,
            batch,
            query,
            fold,
        } = self.pow;
        let mut list = vec![k, D_R1CS, D_S, self.foldings.len(), self.aux];
        list.extend([self.salt_elems, self.cap_height]);
        list.extend([zero, ood, batch, query, fold]);
        for part in [&self.foldings, &self.log_domains, &self.queries] {
            list.extend(part);
        }
        list
    }
}

/// The lengths of one row's parts, in elements of the stage's alphabet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RowLayout {
    /// `ℓ_i`, the main block.
    pub main: usize,
    /// `a_i`, the auxiliary block.
    pub aux: usize,
    /// `p_i`, the mask slots.
    pub mask: usize,
    /// `t_i`, the seed.
    pub seed: usize,
}

impl RowLayout {
    /// `deg_i = ℓ_i + a_i + p_i + t_i`, the row's degree bound (saturating:
    /// [`Dims::new`] refuses it then).
    pub fn degree(&self) -> usize {
        self.main
            .saturating_add(self.aux)
            .saturating_add(self.mask)
            .saturating_add(self.seed)
    }
}

/// One stage (spec §14.6, *The stage layout*).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Stage {
    /// `k_i`: the oracle has `2^{k_i}` rows.
    pub log_fold: usize,
    /// A row's lengths.
    pub row: RowLayout,
    /// `r_ood,i`, the code switch's pad (0 at the last stage).
    pub pad: usize,
    /// `log2 m_i`.
    pub log_domain: usize,
    /// `min(c, log2 m_i)`, the height of the tree's cap.
    pub cap_height: usize,
}

/// The lengths of a configuration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Dims {
    /// `log2 ℓ`.
    pub log_witness: usize,
    /// The stages, in order (at least one).
    pub stages: Vec<Stage>,
    /// The proof-of-work bits.
    pub pow: PowSites,
    /// `SALT_ELEMS`.
    pub salt_elems: usize,
    /// `L = m_1 + … + m_n`, every leaf of a proof's trees.
    pub private_leaves: u64,
}

/// Why a configuration is refused (spec §14.6, *Refusals*). Stages count
/// from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A value of the configuration list is not below `p`.
    ConfigValue { value: usize },
    /// The extension is not GL³, GL⁵, KB⁵, KB⁶ or KB⁸.
    Extension { degree: usize },
    /// No stage, or lists of different lengths.
    Stages {
        foldings: usize,
        log_domains: usize,
        queries: usize,
    },
    /// `k_i < 1`.
    Folding { stage: usize },
    /// `k_1 + … + k_n > log_witness`.
    FoldingSum { sum: usize, log_witness: usize },
    /// `t_i < 1`.
    Queries { stage: usize },
    /// Salts of another length than the field's `SALT_ELEMS`.
    Salt { salt_elems: usize, expected: usize },
    /// A site's proof of work above the field's cap.
    Grinding {
        site: &'static str,
        bits: usize,
        cap: usize,
    },
    /// The auxiliary block does not hold the reduction's masks.
    AuxBlock { block: usize, needed: usize },
    /// `r_ood,i < 1`.
    OodPad { stage: usize },
    /// `m_i < deg_i`.
    Degree {
        stage: usize,
        log_domain: usize,
        degree: usize,
    },
    /// `log2 m_i` beyond the two-adicity of `F` (24 on KoalaBear, which is
    /// also the limit of a query index's bits there).
    Domain {
        stage: usize,
        log_domain: usize,
        limit: usize,
    },
    /// The salt rule fails for `leaves` leaves.
    SaltRule { salt_elems: usize, leaves: u64 },
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ConfigValue { value } => write!(f, "the value {value} is not below p"),
            Self::Extension { degree } => write!(
                f,
                "extension of degree {degree}: only GL³, GL⁵, KB⁵, KB⁶ and KB⁸ are permitted"
            ),
            Self::Stages {
                foldings,
                log_domains,
                queries,
            } => write!(
                f,
                "{foldings} folding parameters, {log_domains} domains, {queries} query counts: \
                 one of each per stage, and at least one stage"
            ),
            Self::Folding { stage } => write!(f, "stage {stage} does not fold"),
            Self::FoldingSum { sum, log_witness } => {
                write!(f, "foldings of {sum} variables in all, of {log_witness}")
            }
            Self::Queries { stage } => write!(f, "stage {stage} has no query"),
            Self::Salt {
                salt_elems,
                expected,
            } => write!(f, "salts of {salt_elems} elements, not {expected}"),
            Self::Grinding { site, bits, cap } => {
                write!(f, "{bits} proof-of-work bits at {site}, above {cap}")
            }
            Self::AuxBlock { block, needed } => write!(
                f,
                "an auxiliary block of {block} coordinates for masks of {needed}"
            ),
            Self::OodPad { stage } => write!(f, "stage {stage} has no out-of-domain pad"),
            Self::Degree {
                stage,
                log_domain,
                degree,
            } => write!(
                f,
                "stage {stage}: 2^{log_domain} points for a row of {degree} coefficients"
            ),
            Self::Domain {
                stage,
                log_domain,
                limit,
            } => write!(
                f,
                "stage {stage}: a domain of 2^{log_domain}, beyond 2^{limit}"
            ),
            Self::SaltRule { salt_elems, leaves } => write!(
                f,
                "salts of {salt_elems} elements are too short for {leaves} leaves"
            ),
        }
    }
}

impl std::error::Error for Refusal {}

/// `2^e`, `usize::MAX` when it does not fit.
fn pow2(e: usize) -> usize {
    u32::try_from(e)
        .ok()
        .and_then(|e| 1usize.checked_shl(e))
        .unwrap_or(usize::MAX)
}

impl Dims {
    /// The lengths of `params` for `ℓ = 2^log_witness`, over the challenge
    /// field `EF`. Lengths saturate instead of overflowing, and a saturated
    /// one is refused.
    ///
    /// # Errors
    ///
    /// The first refusal of §14.6's list that `params` meets. The security
    /// level is not on that list and is not checked (module documentation).
    pub fn new<F, EF>(log_witness: usize, params: &CParams) -> Result<Self, Refusal>
    where
        F: TwoAdicField + PrimeField64,
        EF: ExtensionField<F>,
    {
        let k = EF::DIMENSION;
        let CParams {
            aux,
            foldings,
            log_domains,
            queries,
            pow,
            cap_height,
            salt_elems: salt,
        } = params;
        let n = foldings.len();
        let sites = [
            ("pow_zero", pow.zero),
            ("pow_ood", pow.ood),
            ("pow_batch", pow.batch),
            ("pow_query", pow.query),
            ("pow_fold", pow.fold),
        ];

        for value in params.config_list(k) {
            if value as u64 >= F::ORDER_U64 {
                return Err(Refusal::ConfigValue { value });
            }
        }
        permitted::<F, EF>().map_err(|_| Refusal::Extension { degree: k })?;
        if n < 1 || log_domains.len() != n || queries.len() != n {
            return Err(Refusal::Stages {
                foldings: n,
                log_domains: log_domains.len(),
                queries: queries.len(),
            });
        }
        if let Some(i) = foldings.iter().position(|&k| k < 1) {
            return Err(Refusal::Folding { stage: i + 1 });
        }
        let sum = foldings.iter().fold(0usize, |a, &k| a.saturating_add(k));
        if sum > log_witness {
            return Err(Refusal::FoldingSum { sum, log_witness });
        }
        if let Some(i) = queries.iter().position(|&t| t < 1) {
            return Err(Refusal::Queries { stage: i + 1 });
        }
        let expected = salt_elems::<F>();
        if *salt != expected {
            return Err(Refusal::Salt {
                salt_elems: *salt,
                expected,
            });
        }
        let cap = max_pow_bits::<F>();
        if let Some(&(site, bits)) = sites.iter().find(|(_, bits)| *bits > cap) {
            return Err(Refusal::Grinding { site, bits, cap });
        }
        // k·(3 + 5·(log_witness + 2)), the reduction's masks in base
        // coordinates.
        let needed = log_witness
            .saturating_add(2)
            .saturating_mul(D_R1CS - 1)
            .saturating_add(3)
            .saturating_mul(k);
        let block = pow2(foldings[0]).saturating_mul(*aux);
        if block < needed {
            return Err(Refusal::AuxBlock { block, needed });
        }

        let mut stages = Vec::with_capacity(n);
        let mut left = log_witness;
        let mut aux = *aux;
        for i in 0..n {
            left -= foldings[i];
            let row = RowLayout {
                main: pow2(left),
                aux,
                mask: if i == 0 { (D_S - 1) * k } else { D_S - 1 },
                seed: queries[i],
            };
            let pad = match foldings.get(i + 1) {
                None => 0,
                Some(&next) => {
                    // a_i + p_i + t_i + r_ood,i = 2^{k_{i+1}}·a_{i+1}.
                    let filled = row.aux.saturating_add(row.mask).saturating_add(row.seed);
                    let rows = pow2(next);
                    aux = filled.saturating_add(1).div_ceil(rows);
                    let pad = aux.saturating_mul(rows).saturating_sub(filled);
                    if pad < 1 {
                        return Err(Refusal::OodPad { stage: i + 1 });
                    }
                    pad
                }
            };
            stages.push(Stage {
                log_fold: foldings[i],
                row,
                pad,
                log_domain: log_domains[i],
                cap_height: (*cap_height).min(log_domains[i]),
            });
        }
        for (i, s) in stages.iter().enumerate() {
            if pow2(s.log_domain) < s.row.degree() {
                return Err(Refusal::Degree {
                    stage: i + 1,
                    log_domain: s.log_domain,
                    degree: s.row.degree(),
                });
            }
        }
        for (i, s) in stages.iter().enumerate() {
            if s.log_domain > F::TWO_ADICITY {
                return Err(Refusal::Domain {
                    stage: i + 1,
                    log_domain: s.log_domain,
                    limit: F::TWO_ADICITY,
                });
            }
        }
        let private_leaves = stages
            .iter()
            .fold(0u64, |a, s| a.saturating_add(1 << s.log_domain));
        salt_rule::<F>(*salt, private_leaves).map_err(|_| Refusal::SaltRule {
            salt_elems: *salt,
            leaves: private_leaves,
        })?;
        Ok(Self {
            log_witness,
            stages,
            pow: *pow,
            salt_elems: *salt,
            private_leaves,
        })
    }

    /// Stage `n`.
    pub fn last(&self) -> &Stage {
        &self.stages[self.stages.len() - 1]
    }
}

/// Prover C's configuration of one statement: its constraint system in the
/// suite `S` and the parameters, over the challenge field `EF`. The prover
/// and the verifier each build it from the statement's circuit.
pub struct CConfig<S: AirSuite, EF> {
    statement: StatementId,
    pub(crate) r1cs: R1cs<S::F>,
    params: CParams,
    pub(crate) dims: Dims,
    digest: Digest<S::F>,
    /// The bulk generators of every attempt (not bound).
    pub(crate) bulk: BulkRng,
    _ef: PhantomData<fn() -> EF>,
}

impl<S, EF> CConfig<S, EF>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    /// The configuration `params` of `statement` proven with `circuit`.
    ///
    /// # Errors
    ///
    /// The first refusal of §14.6's list that `params` meets
    /// ([`Dims::new`]). The security level is not checked (module
    /// documentation).
    pub fn new(
        statement: StatementId,
        circuit: &Circuit<S>,
        params: CParams,
    ) -> Result<Self, Refusal> {
        let r1cs = circuit.r1cs();
        let dims = Dims::new::<S::F, EF>(r1cs.log_witness(), &params)?;
        Ok(Self {
            statement,
            digest: proof_leaf_hash::<S>(&r1cs.digest_input()),
            r1cs,
            params,
            dims,
            bulk: BulkRng::default_for::<S>(),
            _ef: PhantomData,
        })
    }

    /// The statement.
    pub fn statement(&self) -> StatementId {
        self.statement
    }

    /// The parameters.
    pub fn params(&self) -> &CParams {
        &self.params
    }

    /// The lengths the parameters give.
    pub fn dims(&self) -> &Dims {
        &self.dims
    }

    /// C's circuit digest (spec §14.2, item 4): the proof leaf sponge over
    /// the constraint system's serialization ([`R1cs::digest_input`]).
    pub fn circuit_digest(&self) -> &Digest<S::F> {
        &self.digest
    }

    /// This configuration with the bulk generator `bulk` for every attempt
    /// (spec §1.5, *Bulk randomness*; `BulkRng::default_for` the suite by
    /// default): a prover setting, not bound.
    #[must_use]
    pub fn with_bulk_rng(mut self, bulk: BulkRng) -> Self {
        self.bulk = bulk;
        self
    }

    /// The bulk generator of the attempts.
    pub fn bulk_rng(&self) -> BulkRng {
        self.bulk
    }

    /// The binding of a proof with the byte inputs `byte_inputs` (spec
    /// §14.2).
    ///
    /// # Errors
    ///
    /// Byte inputs that are not the statement's (count or lengths).
    pub fn binding(&self, byte_inputs: &[&[u8]]) -> Result<Vec<S::F>, ByteInputsError> {
        transcript::binding::<S>(
            &self.statement,
            &self.params.config_list(EF::DIMENSION),
            &self.digest,
            byte_inputs,
        )
    }
}
