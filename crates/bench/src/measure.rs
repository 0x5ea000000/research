//! One row proven in zero knowledge, verified and measured ([`measure()`]).
//!
//! Each proof is made by prover A's replay-and-retry loop
//! (`pq_prover::retry::prove_until_good`, operating-system entropy,
//! `Challenges::is_good`) with the bulk generator asked for
//! (`ZkConfig::with_bulk_rng`) and without the trace check of debug builds
//! (the product prove path), its attempt count giving the retries. With more
//! than one proof, one warm-up proof comes first, not recorded. Verified
//! with the verifier key held by the verifier (`ZkConfig::verify_with`,
//! timed); and the first proof again with a key rebuilt from the circuit by a
//! configuration built afresh (`ZkConfig::verify`). The instance is the test
//! vector of seed [`pq_statements::vectors::SEED`] of the statement.
//!
//! A panic or an error of Plonky3's setup, prover or verifier is returned as
//! an `Err` (the row is then unbuildable), never propagated.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;

use p3_field::extension::{
    BinomialExtensionField, CubicTrinomialExtensionField, QuinticTrinomialExtensionField,
};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_air::AirSuite;
use pq_circuit::statements::encoding::{
    pol_public_values, pol_witness, poq_public_values, poq_witness, transfer_public_values,
    transfer_witness,
};
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover::retry::{Challenges, prove_until_good};
use pq_prover::{BulkRng, ZkConfig, ZkParams, os_entropy};
use pq_security::{Columns, Instance};
use pq_statements::vectors::{SEED, generate};
use serde::{Deserialize, Serialize};

use crate::rows::{Row, circuit_of};
use crate::spec::{CircuitKind, Spec, Statement, SuiteExt};

/// Index of the main trace in [`Breakdown`]'s per-matrix arrays.
pub const MAIN: usize = 0;
/// Index of the preprocessed trace.
pub const PREP: usize = 1;
/// Index of the LogUp permutation trace.
pub const PERM: usize = 2;
/// Index of the quotient chunks.
pub const QUOTIENT: usize = 3;
/// Index of the randomness of zero knowledge: the randomizer polynomial and
/// the random codewords appended to every private matrix.
pub const RANDOM: usize = 4;
/// The matrices' names, by index.
pub const MATRICES: [&str; 5] = ["main", "preprocessed", "permutation", "quotient", "random"];

/// Where the bytes of a proof go (`postcard` bytes of each part).
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Breakdown {
    /// The commitments: main, permutation, quotient and randomizer caps.
    pub commitments: f64,
    /// Out-of-domain openings per matrix (at `ζ`, and `ζ·g` where read).
    /// [`RANDOM`]: the randomizer's, and the random codewords' openings of
    /// the hiding PCS.
    pub ood: [f64; 5],
    /// The opened rows at the queries, per matrix, every query. Each private
    /// matrix's row carries the random codewords' columns, counted under
    /// [`RANDOM`] with the randomizer's rows.
    pub query_values: [f64; 5],
    /// The salts of the opened input rows, every query and matrix.
    pub input_salts: f64,
    /// The pruned Merkle multi-proofs of the input commitments.
    pub input_merkle: f64,
    /// Digests in those multi-proofs.
    pub input_digests: f64,
    /// The FRI layer commitments (prover B with STIR: its round trees'
    /// caps).
    pub fri_commits: f64,
    /// The FRI sibling values, every query and layer (STIR: the opened
    /// round-tree leaves).
    pub fri_siblings: f64,
    /// The FRI layers' salts (STIR: the round trees').
    pub fri_salts: f64,
    /// The FRI layers' pruned Merkle multi-proofs (STIR: the round trees').
    pub fri_merkle: f64,
    /// Digests in those multi-proofs.
    pub fri_digests: f64,
    /// STIR's out-of-domain replies, every round (0 for A and FRI).
    #[serde(default)]
    pub iopp_ood: f64,
    /// The final polynomial.
    pub final_poly: f64,
    /// The proof-of-work witnesses.
    pub pow: f64,
    /// The rest: container lengths, the LogUp terminal, the degree bits.
    pub other: f64,
    /// The whole proof.
    pub total: f64,
}

impl Breakdown {
    /// The parts, summed with `other`, give `total`.
    pub fn counted(&self) -> f64 {
        self.commitments
            + self.ood.iter().sum::<f64>()
            + self.query_values.iter().sum::<f64>()
            + self.input_salts
            + self.input_merkle
            + self.fri_commits
            + self.fri_siblings
            + self.fri_salts
            + self.fri_merkle
            + self.iopp_ood
            + self.final_poly
            + self.pow
    }

    /// The mean of `parts`.
    pub fn mean(parts: &[Self]) -> Self {
        let n = parts.len().max(1) as f64;
        let mut m = Self::default();
        for p in parts {
            m.commitments += p.commitments / n;
            for i in 0..5 {
                m.ood[i] += p.ood[i] / n;
                m.query_values[i] += p.query_values[i] / n;
            }
            m.input_salts += p.input_salts / n;
            m.input_merkle += p.input_merkle / n;
            m.input_digests += p.input_digests / n;
            m.fri_commits += p.fri_commits / n;
            m.fri_siblings += p.fri_siblings / n;
            m.fri_salts += p.fri_salts / n;
            m.fri_merkle += p.fri_merkle / n;
            m.fri_digests += p.fri_digests / n;
            m.iopp_ood += p.iopp_ood / n;
            m.final_poly += p.final_poly / n;
            m.pow += p.pow / n;
            m.other += p.other / n;
            m.total += p.total / n;
        }
        m
    }
}

/// One proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProofStats {
    /// `postcard::to_allocvec(&proof).len()`.
    pub bytes: usize,
    /// The prover's wall time, the retry loop's replays included.
    pub prove_ms: f64,
    /// Attempts of the retry loop (1: no retry).
    pub attempts: usize,
    /// Where its bytes go.
    pub breakdown: Breakdown,
}

/// One row's measurement in one process.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Measured {
    /// The verifier key's setup (the preprocessed commitment), ms.
    pub setup_ms: f64,
    /// Every proof.
    pub proofs: Vec<ProofStats>,
    /// Every proof's verification with the held key, ms.
    pub verify_ms: Vec<f64>,
    /// The first proof verified with a key rebuilt from the circuit.
    pub fresh_key_ok: bool,
    /// The process's peak resident set (`getrusage` `ru_maxrss`), KiB.
    pub max_rss_kib: u64,
    /// Prover C: the verifier's reading of the whole constraint system, timed
    /// apart after each verification on a separate copy of the same
    /// constraint system, ms ([`crate::measure_c`]); `verify_ms −
    /// verify_read_ms` estimates the rest of the verification, it is not a
    /// measured split. Empty for the other provers.
    #[serde(default)]
    pub verify_read_ms: Vec<f64>,
    /// Prover C: every verifier's configuration built from the circuit, ms,
    /// not in `verify_ms` ([`crate::measure_c`]); empty for the other
    /// provers.
    #[serde(default)]
    pub verify_config_ms: Vec<f64>,
    /// Prover C: every proof's bytes by part; empty for the other provers.
    #[serde(default)]
    pub c_parts: Vec<crate::measure_c::CParts>,
}

pub(crate) fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn bytes<T: Serialize + ?Sized>(x: &T) -> usize {
    postcard::to_allocvec(x).expect("serialization").len()
}

/// The process's peak resident set, KiB (`getrusage(RUSAGE_SELF)`).
pub fn max_rss_kib() -> u64 {
    // SAFETY: `getrusage` writes one `rusage` into the zeroed value it is
    // given and reads nothing else.
    let usage = unsafe {
        let mut usage: libc::rusage = core::mem::zeroed();
        libc::getrusage(libc::RUSAGE_SELF, &mut usage);
        usage
    };
    u64::try_from(usage.ru_maxrss).unwrap_or(0)
}

pub(crate) fn caught<T>(what: &str, f: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|payload| {
        let msg = payload
            .downcast_ref::<&str>()
            .map(|s| (*s).to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "a panic".into());
        format!("{what} panicked: {msg}")
    })
}

/// The widths the opening rounds of a zero-knowledge proof have, in order
/// (randomizer, main, quotient chunks, preprocessed, permutation), each with
/// its matrix and its random-codeword columns.
fn rounds(instance: &Instance, degree: usize, r: usize) -> Vec<(usize, Vec<usize>, usize)> {
    let Columns::Committed { main, prep, .. } = instance.columns else {
        unreachable!("a circuit's instance has its columns")
    };
    let mut rounds = vec![
        (RANDOM, vec![degree + r], degree + r),
        (MAIN, vec![main + r], r),
        (QUOTIENT, vec![degree + r; instance.quotient_chunks], r),
    ];
    if prep > 0 {
        rounds.push((PREP, vec![prep], 0));
    }
    if let Some(l) = instance.lookups {
        rounds.push((PERM, vec![(l.columns + 1) * degree + r], r));
    }
    rounds
}

/// The public values, the witness and the byte inputs of `statement`'s test
/// vector (seed [`SEED`]).
#[allow(clippy::type_complexity)]
pub(crate) fn vector_io<S: AirSuite>(
    statement: Statement,
) -> Result<(Vec<S::F>, Vec<S::F>, Vec<Vec<u8>>), String> {
    let v = generate::<S>(SEED);
    Ok(match statement.circuit() {
        CircuitKind::Transfer => {
            let c = &v.transfer;
            (
                transfer_public_values::<S>(&c.public, &c.outputs).map_err(|e| format!("{e:?}"))?,
                transfer_witness::<S>(&c.witness),
                vec![c.public.msg.to_vec()],
            )
        }
        CircuitKind::Pol => {
            let c = &v.pol;
            (
                pol_public_values::<S>(&c.public, &c.outputs).map_err(|e| format!("{e:?}"))?,
                pol_witness::<S>(&c.witness),
                vec![c.public.msg.to_vec()],
            )
        }
        CircuitKind::Poq => {
            let c = &v.poq[statement.poq_index().expect("a PoQ role")];
            (
                poq_public_values::<S>(&c.public, &c.outputs).map_err(|e| format!("{e:?}"))?,
                poq_witness::<S>(&c.witness),
                vec![c.public.k_part_one.to_vec(), c.public.k_part_two.to_vec()],
            )
        }
    })
}

macro_rules! measure_typed {
    ($name:ident, $suite:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {
        fn $name(
            statement: Statement,
            params: ZkParams,
            reps: usize,
            bulk: BulkRng,
        ) -> Result<Measured, String> {
            type S = $suite;
            type F = <S as pq_primitives::Suite>::F;
            type Config = ZkConfig<S, $ef, $w, $d, $salt>;
            let circuit = circuit_of::<S>(statement.circuit());
            let (publics, witness, inputs) = vector_io::<S>(statement)?;
            let byte_inputs: Vec<&[u8]> = inputs.iter().map(Vec::as_slice).collect();
            let instance = Instance::from_circuit(&circuit, true);
            let degree = Config::EXTENSION_DEGREE;
            let e = core::mem::size_of::<F>();
            let r = params.num_random_codewords;

            let config = Config::new(statement.id(), params)
                .with_bulk_rng(bulk)
                .with_trace_check(false);
            let t = Instant::now();
            let key = caught("setup", || config.setup_key(&circuit))?
                .map_err(|e| format!("setup: {e:?}"))?;
            let mut out = Measured {
                setup_ms: ms(t),
                ..Measured::default()
            };
            if reps > 1 {
                caught("prove (warm-up)", || {
                    prove_until_good(
                        &config,
                        &circuit,
                        &key,
                        &publics,
                        &witness,
                        &byte_inputs,
                        os_entropy,
                        Challenges::is_good,
                    )
                })?
                .map_err(|e| format!("prove (warm-up): {e:?}"))?;
            }
            for rep in 0..reps {
                let t = Instant::now();
                let (proof, attempts) = caught("prove", || {
                    prove_until_good(
                        &config,
                        &circuit,
                        &key,
                        &publics,
                        &witness,
                        &byte_inputs,
                        os_entropy,
                        Challenges::is_good,
                    )
                })?
                .map_err(|e| format!("prove: {e:?}"))?;
                let prove_ms = ms(t);
                let t = Instant::now();
                caught("verify", || {
                    config.verify_with(&circuit, &key.common, &publics, &byte_inputs, &proof)
                })?
                .map_err(|e| format!("verify: {e:?}"))?;
                out.verify_ms.push(ms(t));
                if rep == 0 {
                    let fresh = Config::new(statement.id(), params);
                    caught("verify with a fresh key", || {
                        fresh.verify(&circuit, &publics, &byte_inputs, &proof)
                    })?
                    .map_err(|e| format!("verify with a fresh key: {e:?}"))?;
                    out.fresh_key_ok = true;
                }

                // Where the bytes go.
                let mut b = Breakdown {
                    total: bytes(&proof) as f64,
                    commitments: bytes(&proof.commitments) as f64,
                    ..Breakdown::default()
                };
                let inst = &proof.opened_values.instances[0];
                let base = &inst.base_opened_values;
                let (random_openings, fri) = &proof.opening_proof;
                b.ood[MAIN] = (bytes(&base.trace_local) + bytes(&base.trace_next)) as f64;
                // Serialized by its parent as the two vectors.
                b.ood[PREP] = base
                    .preprocessed
                    .as_ref()
                    .map_or(0, |p| bytes(&p.local) + bytes(&p.next)) as f64;
                b.ood[PERM] =
                    (bytes(&inst.permutation_local) + bytes(&inst.permutation_next)) as f64;
                b.ood[QUOTIENT] = bytes(&base.quotient_chunks) as f64;
                b.ood[RANDOM] = (bytes(&base.random) + bytes(random_openings)) as f64;
                let expected = rounds(&instance, degree, r);
                if fri.input_openings.len() != expected.len() {
                    return Err(format!(
                        "{} opening rounds, {} expected",
                        fri.input_openings.len(),
                        expected.len()
                    ));
                }
                for (opening, (class, widths, random_cols)) in
                    fri.input_openings.iter().zip(&expected)
                {
                    let mut own = 0;
                    let mut random = 0;
                    for query in &opening.opened_values {
                        let got: Vec<usize> = query.iter().map(Vec::len).collect();
                        if &got != widths {
                            return Err(format!(
                                "{} round: widths {got:?}, {widths:?} expected",
                                crate::measure::MATRICES[*class]
                            ));
                        }
                        for row in query {
                            own += (row.len() - random_cols) * e;
                            random += random_cols * e;
                        }
                    }
                    b.query_values[*class] += own as f64;
                    b.query_values[RANDOM] += random as f64;
                    b.input_salts += bytes(&opening.opening_proof.0) as f64;
                    b.input_merkle += bytes(&opening.opening_proof.1) as f64;
                    b.input_digests += opening.opening_proof.1.sibling_hashes.len() as f64;
                }
                b.fri_commits = bytes(&fri.commit_phase_commits) as f64;
                for step in &fri.commit_phase_openings {
                    b.fri_siblings += bytes(&step.sibling_values) as f64;
                    b.fri_salts += bytes(&step.opening_proof.0) as f64;
                    b.fri_merkle += bytes(&step.opening_proof.1) as f64;
                    b.fri_digests += step.opening_proof.1.sibling_hashes.len() as f64;
                }
                b.final_poly = bytes(&fri.final_poly) as f64;
                b.pow = (bytes(&fri.batch_pow_witness)
                    + bytes(&fri.commit_pow_witnesses)
                    + bytes(&fri.query_pow_witness)
                    + bytes(&proof.lookup_pow_witness)
                    + bytes(&proof.ood_pow_witness)) as f64;
                b.other = b.total - b.counted();
                if b.other < 0.0 {
                    return Err(format!("the parts exceed the proof by {} bytes", -b.other));
                }
                out.proofs.push(ProofStats {
                    bytes: b.total as usize,
                    prove_ms,
                    attempts,
                    breakdown: b,
                });
            }
            out.max_rss_kib = max_rss_kib();
            Ok(out)
        }
    };
}

type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
type Gl5 = BinomialExtensionField<Goldilocks, 5>;
type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;
type Kb8 = BinomialExtensionField<KoalaBear, 8>;

measure_typed!(gl_p2_gl3, GlP2, Gl3, 12, 4, 3);
measure_typed!(gl_p2_gl5, GlP2, Gl5, 12, 4, 3);
measure_typed!(gl_rpo_gl3, GlRpo, Gl3, 12, 4, 3);
measure_typed!(gl_rpo_gl5, GlRpo, Gl5, 12, 4, 3);
measure_typed!(kb_p2_kb5, KbP2, Kb5, 24, 9, 5);
measure_typed!(kb_p2_kb8, KbP2, Kb8, 24, 9, 5);
measure_typed!(kb_rpo_kb5, KbRpo, Kb5, 24, 9, 5);
measure_typed!(kb_rpo_kb8, KbRpo, Kb8, 24, 9, 5);
measure_typed!(gl_rpo_p2_gl3, GlRpoP2, Gl3, 12, 4, 3);
measure_typed!(gl_rpo_p2_gl5, GlRpoP2, Gl5, 12, 4, 3);
measure_typed!(kb_rpo_p2_kb5, KbRpoP2, Kb5, 24, 9, 5);
measure_typed!(kb_rpo_p2_kb8, KbRpoP2, Kb8, 24, 9, 5);

/// Proves `row` `reps` times in this process with the bulk generator `bulk`
/// and measures it (module documentation). `Err` for a row without a
/// configuration, and for any failure of Plonky3's setup, prover or
/// verifiers (the row is then unbuildable).
pub fn measure(row: &Row, reps: usize, bulk: BulkRng) -> Result<Measured, String> {
    let params = row
        .params()
        .ok_or_else(|| "no configuration to prove".to_string())?;
    measure_params(&row.spec, params, reps, bulk)
}

/// [`measure()`] of `spec`'s statement and suite with `params`; `Err` for
/// KB⁶, which prover A does not take.
pub fn measure_params(
    spec: &Spec,
    params: ZkParams,
    reps: usize,
    bulk: BulkRng,
) -> Result<Measured, String> {
    let st = spec.statement;
    match spec.suite_ext {
        SuiteExt::GlP2Gl3 => gl_p2_gl3(st, params, reps, bulk),
        SuiteExt::GlP2Gl5 => gl_p2_gl5(st, params, reps, bulk),
        SuiteExt::GlRpoGl3 => gl_rpo_gl3(st, params, reps, bulk),
        SuiteExt::GlRpoGl5 => gl_rpo_gl5(st, params, reps, bulk),
        SuiteExt::KbP2Kb5 => kb_p2_kb5(st, params, reps, bulk),
        SuiteExt::KbP2Kb8 => kb_p2_kb8(st, params, reps, bulk),
        SuiteExt::KbRpoKb5 => kb_rpo_kb5(st, params, reps, bulk),
        SuiteExt::KbRpoKb8 => kb_rpo_kb8(st, params, reps, bulk),
        SuiteExt::GlRpoP2Gl3 => gl_rpo_p2_gl3(st, params, reps, bulk),
        SuiteExt::GlRpoP2Gl5 => gl_rpo_p2_gl5(st, params, reps, bulk),
        SuiteExt::KbRpoP2Kb5 => kb_rpo_p2_kb5(st, params, reps, bulk),
        SuiteExt::KbRpoP2Kb8 => kb_rpo_p2_kb8(st, params, reps, bulk),
        SuiteExt::KbP2Kb6 | SuiteExt::KbRpoKb6 | SuiteExt::KbRpoP2Kb6 => {
            Err("prover A does not take KB⁶".into())
        }
    }
}
