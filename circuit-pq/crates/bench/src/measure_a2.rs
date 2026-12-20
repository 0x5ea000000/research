//! One A2 row proven in zero knowledge, verified and measured
//! ([`measure()`]), as prover A's ([`crate::measure`](mod@crate::measure)) but
//! for what the timers cover (below).
//!
//! Each proof is made by A2's public prove path (`A2Config::prove_with_entropy`
//! with operating-system entropy, its restart loop inside) with the bulk
//! generator asked for, its attempt count giving the retries. With more than
//! one proof, one warm-up proof comes first, not recorded. Each proof is
//! verified with the key held by the verifier (timed); the first proof again
//! by a configuration built afresh from the circuit, with its own key. The
//! setup time is the circuit's construction, the configuration and the key
//! (the preprocessed tree, the constraint fingerprint and the circuit
//! digest). The instance is the statement's test vector, as prover A's.
//!
//! What the timers cover: the prove time includes the proof's encoding, the
//! verification time its decoding and the setup time the circuit's
//! construction, as prover B's. Prover A's leave all three out (its proof is
//! serialized outside them), and include its circuit digest, hashed within
//! each prove and each verify, which A2 and B compute at setup. Prover B's
//! prove time also includes the statement's native check, which A's and
//! A2's leave out.
//!
//! The byte breakdown ([`breakdown`]) decodes the proof (spec §13.4) into
//! prover A's parts ([`Breakdown`]): the main, LogUp and quotient caps
//! (`commitments`); the values opened at `ζ` and `ζ·g` per tree (`ood`) and
//! the rows opened at the queries (`query_values`), the randomizer's `k`
//! columns of the quotient tree under `RANDOM`; the input trees' salts and
//! sibling digests; FRI's layer caps, sibling values, salts and sibling
//! digests; the final polynomial; every proof-of-work witness; and, in
//! `other`, the multi-openings' LEB128 counts.
//!
//! A panic or an error of A2's configuration, prover or verifier is returned
//! as an `Err` (the row is then unbuildable), never propagated.

use std::time::Instant;

use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};
use pq_prover::{BulkRng, os_entropy};
use pq_prover_a2::decode::decode;
use pq_prover_a2::encode::A2Proof;
use pq_prover_a2::{A2Config, A2Dims, GlA2Config, KbA2Config};
use pq_prover_b::encode::elem_bytes;
use pq_prover_b::field::{Gl3, Gl5, Kb5, Kb8};
use pq_security::prover_a2::A2Params;

use crate::measure::{
    Breakdown, MAIN, Measured, PERM, PREP, ProofStats, QUOTIENT, RANDOM, caught, max_rss_kib, ms,
    vector_io,
};
use crate::rows::circuit_of;
use crate::rows_a2::A2Row;
use crate::spec::{Statement, SuiteExt};

/// Where the `total` bytes of the decoded proof `proof` go (module
/// documentation), with the sizes `dims` of its configuration.
///
/// # Errors
///
/// Parts larger than the proof (a fault of this function).
pub fn breakdown<S: AirSuite, EF, const D: usize>(
    proof: &A2Proof<S::F, EF, D>,
    dims: &A2Dims,
    total: usize,
) -> Result<Breakdown, String> {
    let e = elem_bytes::<S::F>() as f64;
    let ee = dims.ext.degree as f64 * e;
    let digest = D as f64 * e;
    let chunk_cols = dims.chunks * dims.ext.degree;
    let mut b = Breakdown {
        total: total as f64,
        ..Breakdown::default()
    };
    // Each opened tree's matrix and the columns of it that are its own; the
    // quotient tree's others are the randomizer's.
    let mut trees = Vec::with_capacity(4);
    if dims.prep_width > 0 {
        trees.push((PREP, dims.prep_width));
    }
    trees.push((MAIN, dims.main_width));
    if dims.logup_width > 0 {
        trees.push((PERM, dims.logup_width));
    }
    trees.push((QUOTIENT, chunk_cols));

    let caps = proof.main_cap.len()
        + proof.logup_cap.as_ref().map_or(0, Vec::len)
        + proof.quotient_cap.len();
    b.commitments = caps as f64 * digest;
    for (&(class, own), points) in trees.iter().zip(&proof.opened) {
        for values in points {
            b.ood[class] += own as f64 * ee;
            b.ood[RANDOM] += (values.len() - own) as f64 * ee;
        }
    }
    let elems = |v: &[Vec<S::F>]| v.iter().map(Vec::len).sum::<usize>() as f64 * e;
    for (&(class, own), o) in trees.iter().zip(&proof.input_openings) {
        for row in &o.rows {
            b.query_values[class] += own as f64 * e;
            b.query_values[RANDOM] += (row.len() - own) as f64 * e;
        }
        b.input_salts += elems(&o.salts);
        b.input_merkle += o.siblings.len() as f64 * digest;
        b.input_digests += o.siblings.len() as f64;
    }
    for cap in &proof.layer_caps {
        b.fri_commits += cap.len() as f64 * digest;
    }
    for o in &proof.layer_openings {
        b.fri_siblings += o.values.iter().map(Vec::len).sum::<usize>() as f64 * ee;
        b.fri_salts += elems(&o.salts);
        b.fri_merkle += o.siblings.len() as f64 * digest;
        b.fri_digests += o.siblings.len() as f64;
    }
    b.final_poly = proof.final_poly.len() as f64 * ee;
    // The lookup, out-of-domain, batch and query witnesses, and one per round.
    b.pow = (4 + proof.commit_witnesses.len()) as f64 * e;
    b.other = b.total - b.counted();
    if b.other < 0.0 {
        return Err(format!("the parts exceed the proof by {} bytes", -b.other));
    }
    Ok(b)
}

macro_rules! measure_typed {
    ($name:ident, $cfg:ident, $suite:ty, $ef:ty, $d:literal) => {
        fn $name(
            statement: Statement,
            params: &A2Params,
            reps: usize,
            bulk: BulkRng,
        ) -> Result<Measured, String> {
            type S = $suite;
            let (publics, witness, inputs) = vector_io::<S>(statement)?;
            let byte_inputs: Vec<&[u8]> = inputs.iter().map(Vec::as_slice).collect();
            let configured = || -> Result<$cfg<S, $ef>, String> {
                A2Config::new(
                    statement.id(),
                    circuit_of::<S>(statement.circuit()),
                    *params,
                )
                .map_err(|e| format!("configuration: {e}"))
            };
            let t = Instant::now();
            let (config, key) = caught("setup", || {
                configured().map(|config| {
                    let config = config.with_bulk_rng(bulk);
                    let key = config.setup();
                    (config, key)
                })
            })??;
            let mut out = Measured {
                setup_ms: ms(t),
                ..Measured::default()
            };
            let held = key.verifier_key();
            let prove = |what: &str| {
                caught(what, || {
                    config.prove_with_entropy(&key, &publics, &witness, &byte_inputs, os_entropy)
                })?
                .map_err(|e| format!("{what}: {e}"))
            };
            if reps > 1 {
                prove("prove (warm-up)")?;
            }
            for rep in 0..reps {
                let t = Instant::now();
                let proven = prove("prove")?;
                let prove_ms = ms(t);
                let proof = &proven.bytes;
                let t = Instant::now();
                caught("verify", || {
                    config.verify(&held, &publics, &byte_inputs, proof)
                })?
                .map_err(|e| format!("verify: {e}"))?;
                out.verify_ms.push(ms(t));
                if rep == 0 {
                    caught("verify with a fresh key", || {
                        let fresh = configured()?;
                        let key = fresh.setup().verifier_key();
                        fresh
                            .verify(&key, &publics, &byte_inputs, proof)
                            .map_err(|e| e.to_string())
                    })?
                    .map_err(|e| format!("verify with a fresh key: {e}"))?;
                    out.fresh_key_ok = true;
                }
                let decoded = decode::<S, $ef, $d>(proof, &config.proof_shape())
                    .map_err(|e| format!("decode: {e}"))?;
                out.proofs.push(ProofStats {
                    bytes: proof.len(),
                    prove_ms,
                    attempts: proven.attempts,
                    breakdown: breakdown::<S, $ef, $d>(&decoded, config.dims(), proof.len())?,
                });
            }
            out.max_rss_kib = max_rss_kib();
            Ok(out)
        }
    };
}

measure_typed!(gl_p2_gl3, GlA2Config, GlP2, Gl3, 4);
measure_typed!(gl_p2_gl5, GlA2Config, GlP2, Gl5, 4);
measure_typed!(gl_rpo_gl3, GlA2Config, GlRpo, Gl3, 4);
measure_typed!(gl_rpo_gl5, GlA2Config, GlRpo, Gl5, 4);
measure_typed!(kb_p2_kb5, KbA2Config, KbP2, Kb5, 9);
measure_typed!(kb_p2_kb8, KbA2Config, KbP2, Kb8, 9);
measure_typed!(kb_rpo_kb5, KbA2Config, KbRpo, Kb5, 9);
measure_typed!(kb_rpo_kb8, KbA2Config, KbRpo, Kb8, 9);
measure_typed!(gl_rpo_p2_gl3, GlA2Config, GlRpoP2, Gl3, 4);
measure_typed!(gl_rpo_p2_gl5, GlA2Config, GlRpoP2, Gl5, 4);
measure_typed!(kb_rpo_p2_kb5, KbA2Config, KbRpoP2, Kb5, 9);
measure_typed!(kb_rpo_p2_kb8, KbA2Config, KbRpoP2, Kb8, 9);

/// Proves `row` `reps` times in this process with the bulk generator `bulk`
/// and measures it (module documentation). `Err` for a row without a
/// configuration, and for any failure of A2's configuration, prover or
/// verifiers (the row is then unbuildable).
pub fn measure(row: &A2Row, reps: usize, bulk: BulkRng) -> Result<Measured, String> {
    let params = row
        .params
        .as_ref()
        .ok_or_else(|| "no configuration to prove".to_string())?;
    let typed = match row.spec.suite_ext {
        SuiteExt::GlP2Gl3 => gl_p2_gl3,
        SuiteExt::GlP2Gl5 => gl_p2_gl5,
        SuiteExt::GlRpoGl3 => gl_rpo_gl3,
        SuiteExt::GlRpoGl5 => gl_rpo_gl5,
        SuiteExt::KbP2Kb5 => kb_p2_kb5,
        SuiteExt::KbP2Kb8 => kb_p2_kb8,
        SuiteExt::KbRpoKb5 => kb_rpo_kb5,
        SuiteExt::KbRpoKb8 => kb_rpo_kb8,
        SuiteExt::GlRpoP2Gl3 => gl_rpo_p2_gl3,
        SuiteExt::GlRpoP2Gl5 => gl_rpo_p2_gl5,
        SuiteExt::KbRpoP2Kb5 => kb_rpo_p2_kb5,
        SuiteExt::KbRpoP2Kb8 => kb_rpo_p2_kb8,
        SuiteExt::KbP2Kb6 | SuiteExt::KbRpoKb6 | SuiteExt::KbRpoP2Kb6 => {
            return Err("prover A2 does not take KB⁶".into());
        }
    };
    typed(row.spec.statement, params, reps, bulk)
}
