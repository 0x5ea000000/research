//! One row of prover C proven in zero knowledge, verified and measured
//! ([`measure()`]), as prover A2's ([`crate::measure_a2`]) but for the
//! verification time, split in two.
//!
//! Each proof is made by C's public prove path (`CConfig::prove_with_entropy`
//! with operating-system entropy, its restarts inside) with the bulk
//! generator asked for, its attempt count giving the retries. With more than
//! one proof, one warm-up proof comes first, not recorded. The setup time is
//! the circuit's construction and C's configuration (`CConfig::new`: the
//! constraint system derived from the circuit, its digest, the lengths).
//! The instance is the statement's test vector, as prover A's.
//!
//! **Verification.** C's verifier reads the whole constraint system, so each
//! proof is verified by a configuration built afresh from the circuit, and
//! the time is split: the reading of the constraint system
//! (`CConfig::new` on the statement's circuit, built beforehand:
//! `Measured::verify_read_ms`) and the rest (`CConfig::verify`:
//! `Measured::verify_ms`).
//!
//! The byte breakdown ([`parts`]) decodes the proof (spec §14.4) into the
//! parts of the size model (`pq_security::prover_c_size::CProofSize`): the
//! caps, the proof-of-work witnesses, the reduction's messages, the stages'
//! messages, the base case's disclosure, the opened leaves' columns, their
//! salts and the sibling digests; the rest, the multi-openings' LEB128
//! counts, is `other`.
//!
//! A row whose level [`crate::rows_c::check_level`] refuses is never proven.
//! A panic or an error of C's configuration, prover or verifier is returned
//! as an `Err` (the row is then unbuildable), never propagated.

use std::time::Instant;

use p3_field::{BasedVectorSpace, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover::{BulkRng, os_entropy};
use pq_prover_b::encode::elem_bytes;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_b::merkle::MultiOpening;
use pq_prover_c::config::PowSites;
use pq_prover_c::{CConfig, CProof};
use pq_security::prover_c::{CDims, CParams};
use serde::{Deserialize, Serialize};

use crate::measure::{Breakdown, Measured, ProofStats, caught, max_rss_kib, ms, vector_io};
use crate::rows::circuit_of;
use crate::rows_c::CRow;
use crate::spec::{Statement, SuiteExt};

/// Where the bytes of a proof of C go, as the size model's parts
/// (`CProofSize`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct CParts {
    /// The stages' Merkle caps.
    pub caps: f64,
    /// The `3n + 1` proof-of-work witnesses.
    pub pow: f64,
    /// The reduction's messages: `µ̃`, the round polynomials, `v_A`, `v_B`,
    /// `v_C`.
    pub reduction: f64,
    /// The stages' messages: `µ̃_i`, their round polynomials, the
    /// out-of-domain answers and `µ_⋆`.
    pub stage_messages: f64,
    /// The base case's disclosure.
    pub disclosure: f64,
    /// The opened leaves' columns.
    pub values: f64,
    /// Their salts.
    pub salts: f64,
    /// The sibling digests.
    pub merkle: f64,
    /// Digests in those multi-openings.
    pub merkle_digests: f64,
    /// The rest: the multi-openings' LEB128 counts.
    pub other: f64,
    /// The whole proof.
    pub total: f64,
}

impl CParts {
    /// The parts, without `other`.
    pub fn counted(&self) -> f64 {
        self.caps
            + self.pow
            + self.reduction
            + self.stage_messages
            + self.disclosure
            + self.values
            + self.salts
            + self.merkle
    }

    /// The mean of `parts`.
    pub fn mean(parts: &[Self]) -> Self {
        let n = parts.len().max(1) as f64;
        let mut m = Self::default();
        for p in parts {
            m.caps += p.caps / n;
            m.pow += p.pow / n;
            m.reduction += p.reduction / n;
            m.stage_messages += p.stage_messages / n;
            m.disclosure += p.disclosure / n;
            m.values += p.values / n;
            m.salts += p.salts / n;
            m.merkle += p.merkle / n;
            m.merkle_digests += p.merkle_digests / n;
            m.other += p.other / n;
            m.total += p.total / n;
        }
        m
    }
}

/// Where the `total` bytes of the decoded proof `proof` go (module
/// documentation).
///
/// # Errors
///
/// Parts larger than the proof (a fault of this function).
pub fn parts<S, EF>(proof: &CProof<S, EF>, total: usize) -> Result<CParts, String>
where
    S: AirSuite<F: TwoAdicField>,
    EF: BExt<S::F>,
{
    let e = elem_bytes::<S::F>() as f64;
    let ee = <EF as BasedVectorSpace<S::F>>::DIMENSION as f64 * e;
    let digest = S::DIGEST_LEN as f64 * e;
    let mut p = CParts {
        total: total as f64,
        ..CParts::default()
    };
    let mut opening = |o: &MultiOpening<S>| {
        p.values += o.rows.iter().map(Vec::len).sum::<usize>() as f64 * e;
        p.salts += o.salts.iter().map(Vec::len).sum::<usize>() as f64 * e;
        p.merkle += o.siblings.len() as f64 * digest;
        p.merkle_digests += o.siblings.len() as f64;
    };
    let iopp = &proof.iopp;
    for s in &iopp.switches {
        opening(&s.opening);
    }
    let base = &iopp.last.base;
    opening(&base.opening);
    let caps = proof.cap.len() + iopp.switches.iter().map(|s| s.cap.len()).sum::<usize>();
    p.caps = caps as f64 * digest;
    // The reduction's two witnesses, three per code switch, two at the base
    // case: 3n + 1.
    p.pow = (2 + 3 * iopp.switches.len() + 2) as f64 * e;
    let r = &proof.reduction;
    p.reduction =
        (1 + r.rounds.iter().map(|c| c.len()).sum::<usize>() + r.values.len()) as f64 * ee;
    let sumcheck = |m: &pq_prover_c::stage::SumcheckMessages<EF>| {
        (1 + m.rounds.iter().map(|c| c.len()).sum::<usize>()) as f64 * ee
    };
    for s in &iopp.switches {
        // The sumcheck's messages and the out-of-domain answer y_i.
        p.stage_messages += sumcheck(&s.sumcheck) + ee;
    }
    // The last sumcheck's messages and µ_⋆.
    p.stage_messages += sumcheck(&iopp.last.sumcheck) + ee;
    let d = &base.disclosure;
    p.disclosure = (d.main.len() + d.aux.len() + d.mask.len() + d.seed.len()) as f64 * ee;
    p.other = p.total - p.counted();
    if p.other < 0.0 {
        return Err(format!("the parts exceed the proof by {} bytes", -p.other));
    }
    Ok(p)
}

/// C's configuration of the calculator's `params`, with the lengths `dims`
/// derives (`a_1` and the domains, which C's configuration lists and the
/// calculator derives).
pub fn prover_params(params: &CParams, dims: &CDims) -> pq_prover_c::CParams {
    pq_prover_c::CParams {
        aux: dims.stages.first().map_or(0, |s| s.aux),
        foldings: params.foldings.clone(),
        log_domains: dims.stages.iter().map(|s| s.log_domain).collect(),
        queries: params.queries.clone(),
        pow: PowSites {
            zero: params.pow.zero,
            ood: params.pow.ood,
            batch: params.pow.batch,
            query: params.pow.query,
        },
        cap_height: params.cap_height,
        salt_elems: params.salt,
    }
}

/// Proves `statement` `reps` times with C's configuration `params` in the
/// suite `S` over `EF` (module documentation).
fn measure_typed<S, EF>(
    statement: Statement,
    params: &pq_prover_c::CParams,
    reps: usize,
    bulk: BulkRng,
) -> Result<Measured, String>
where
    S: AirSuite<F: TwoAdicField + Ord>,
    EF: BExt<S::F>,
{
    let (publics, witness, inputs) = vector_io::<S>(statement)?;
    let byte_inputs: Vec<&[u8]> = inputs.iter().map(Vec::as_slice).collect();
    let t = Instant::now();
    let (circuit, config) = caught("setup", || {
        let circuit = circuit_of::<S>(statement.circuit());
        CConfig::<S, EF>::new(statement.id(), &circuit, params.clone())
            .map(|config| (circuit, config.with_bulk_rng(bulk)))
            .map_err(|e| format!("configuration: {e}"))
    })??;
    let mut out = Measured {
        setup_ms: ms(t),
        ..Measured::default()
    };
    let prove = |what: &str| {
        caught(what, || {
            config.prove_with_entropy(&publics, &witness, &byte_inputs, os_entropy)
        })?
        .map_err(|e| format!("{what}: {e}"))
    };
    if reps > 1 {
        prove("prove (warm-up)")?;
    }
    for _ in 0..reps {
        let t = Instant::now();
        let proven = prove("prove")?;
        let prove_ms = ms(t);
        let proof = &proven.bytes;
        // The verifier's own configuration, read from the circuit, then the
        // verification.
        let t = Instant::now();
        let fresh = caught("read the constraint system", || {
            CConfig::<S, EF>::new(statement.id(), &circuit, params.clone())
        })?
        .map_err(|e| format!("configuration: {e}"))?;
        out.verify_read_ms.push(ms(t));
        let t = Instant::now();
        caught("verify", || fresh.verify(&publics, &byte_inputs, proof))?
            .map_err(|e| format!("verify: {e}"))?;
        out.verify_ms.push(ms(t));
        out.fresh_key_ok = true;
        let decoded = CProof::<S, EF>::from_bytes(config.dims(), proof)
            .map_err(|e| format!("decode: {e:?}"))?;
        out.c_parts.push(parts(&decoded, proof.len())?);
        out.proofs.push(ProofStats {
            bytes: proof.len(),
            prove_ms,
            attempts: proven.attempts,
            breakdown: Breakdown {
                total: proof.len() as f64,
                ..Breakdown::default()
            },
        });
    }
    out.max_rss_kib = max_rss_kib();
    Ok(out)
}

/// Proves `row` `reps` times in this process with the bulk generator `bulk`
/// and measures it (module documentation). `Err` for a row without a
/// configuration or below 128.00 bits ([`CRow::check_level`]), and for any
/// failure of C's configuration, prover or verifier (the row is then
/// unbuildable).
pub fn measure(row: &CRow, reps: usize, bulk: BulkRng) -> Result<Measured, String> {
    row.check_level().map_err(|e| format!("refused: {e}"))?;
    let (Some(params), Some(dims)) = (&row.params, &row.dims) else {
        return Err("no configuration to prove".into());
    };
    let p = prover_params(params, dims);
    let st = row.spec.statement;
    match row.spec.suite_ext {
        SuiteExt::GlP2Gl3 => measure_typed::<GlP2, Gl3>(st, &p, reps, bulk),
        SuiteExt::GlP2Gl5 => measure_typed::<GlP2, Gl5>(st, &p, reps, bulk),
        SuiteExt::GlRpoGl3 => measure_typed::<GlRpo, Gl3>(st, &p, reps, bulk),
        SuiteExt::GlRpoGl5 => measure_typed::<GlRpo, Gl5>(st, &p, reps, bulk),
        SuiteExt::KbP2Kb5 => measure_typed::<KbP2, Kb5>(st, &p, reps, bulk),
        SuiteExt::KbP2Kb6 => measure_typed::<KbP2, Kb6>(st, &p, reps, bulk),
        SuiteExt::KbP2Kb8 => measure_typed::<KbP2, Kb8>(st, &p, reps, bulk),
        SuiteExt::KbRpoKb5 => measure_typed::<KbRpo, Kb5>(st, &p, reps, bulk),
        SuiteExt::KbRpoKb6 => measure_typed::<KbRpo, Kb6>(st, &p, reps, bulk),
        SuiteExt::KbRpoKb8 => measure_typed::<KbRpo, Kb8>(st, &p, reps, bulk),
        SuiteExt::GlRpoP2Gl3 => measure_typed::<GlRpoP2, Gl3>(st, &p, reps, bulk),
        SuiteExt::GlRpoP2Gl5 => measure_typed::<GlRpoP2, Gl5>(st, &p, reps, bulk),
        SuiteExt::KbRpoP2Kb5 => measure_typed::<KbRpoP2, Kb5>(st, &p, reps, bulk),
        SuiteExt::KbRpoP2Kb6 => measure_typed::<KbRpoP2, Kb6>(st, &p, reps, bulk),
        SuiteExt::KbRpoP2Kb8 => measure_typed::<KbRpoP2, Kb8>(st, &p, reps, bulk),
    }
}
