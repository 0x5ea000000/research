//! One prover-B row proven in zero knowledge, verified and measured
//! ([`measure()`]), as prover A's ([`crate::measure`](mod@crate::measure)).
//!
//! Each proof is made by B's public prove path (its restart loop inside,
//! operating-system entropy) with the bulk generator asked for
//! (`with_bulk_rng`). With more than one proof, one warm-up proof comes
//! first, not recorded. Each proof is verified by the statement that made it
//! (timed); the first proof again by the statement prepared afresh from the
//! circuit and the configuration, its preprocessed commitment and circuit
//! digest rebuilt (the "fresh key"). The setup time is the statement's
//! preparation (the program, the configuration checks, the preprocessed
//! tree). The instance is the test vector of seed
//! [`pq_statements::vectors::SEED`] of the statement. A proof is the
//! statement's prove path (its native check, then B's prover) through
//! `Prepared::prove_counted`, which also returns the attempts the restart
//! loop took (the CSV's `retries` are those beyond the first).
//!
//! The byte breakdown decodes the proof (spec §12.4, §12.6, §12.7) into A's
//! parts ([`Breakdown`]): the input caps (`commitments`); the openings at `ζ`
//! and `ζ·g` per matrix (`ood`; B opens no randomizer value there); the
//! opened input leaves per matrix (`query_values`, the randomizer's columns
//! of round 1 under `RANDOM`), their salts and sibling digests; FRI's layer
//! caps, opened leaves (`fri_siblings`), salts and siblings; the final
//! polynomial; every proof-of-work witness; and, in `other`, the
//! multi-openings' LEB128 counts.
//!
//! A panic or an error of B's configuration, prover or verifier is returned
//! as an `Err` (the row is then unbuildable), never propagated.

use core::convert::Infallible;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;

use p3_field::{BasedVectorSpace, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::statements::encoding::{pol_witness, poq_witness, transfer_witness};
use pq_circuit::statements::pol::pol_instance;
use pq_circuit::statements::poq::poq_instance;
use pq_circuit::statements::transfer::transfer_instance;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
use pq_prover::BulkRng;
use pq_prover_b::encode::{Reader, elem_bytes};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb8};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::merkle::MultiOpening;
use pq_prover_b::stark::BParams;
use pq_prover_b::{BPol, BPoq, BTransfer, Fri, Iopp, Prepared};
use pq_statements::vectors::{PolCase, PoqCase, SEED, TransferCase, generate};

use crate::measure::{Breakdown, MAIN, Measured, PERM, PREP, ProofStats, QUOTIENT, RANDOM};
use crate::rows_b::BRow;
use crate::spec::{CircuitKind, Statement, SuiteExt};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn caught<T>(what: &str, f: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|payload| {
        let msg = payload
            .downcast_ref::<&str>()
            .map(|s| (*s).to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "a panic".into());
        format!("{what} panicked: {msg}")
    })
}

/// The bytes of a multi-opening's leaves, salts and siblings (base elements
/// of `e` bytes, digests of `digest` bytes), and its sibling count.
fn opening_bytes<S: pq_primitives::Suite>(
    o: &MultiOpening<S>,
    e: f64,
    digest: f64,
) -> (f64, f64, f64, f64) {
    let values: usize = o.rows.iter().map(Vec::len).sum();
    let salts: usize = o.salts.iter().map(Vec::len).sum();
    (
        values as f64 * e,
        salts as f64 * e,
        o.siblings.len() as f64 * digest,
        o.siblings.len() as f64,
    )
}

/// Where the bytes of `proof` go (module documentation): `proof` decoded
/// with `p`'s configuration.
///
/// # Errors
///
/// A proof that does not decode.
pub fn breakdown<S, EF>(p: &Prepared<S, EF, Fri>, proof: &[u8]) -> Result<Breakdown, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let err = |e: pq_prover_b::encode::DecodeError| format!("decode: {e:?}");
    let d = p.dims();
    let params = p.params();
    let e = elem_bytes::<S::F>() as f64;
    let k = <EF as BasedVectorSpace<S::F>>::DIMENSION;
    let ee = k as f64 * e;
    let digest = S::DIGEST_LEN as f64 * e;
    let program = p.program();
    let prep_w = program.prep().width;
    let main_w = program.main_width();
    let aux = p.layout().num_columns();
    let has_bus = aux > 0;
    let mut b = Breakdown {
        total: proof.len() as f64,
        ..Breakdown::default()
    };
    let mut r = Reader::<S>::new(proof);
    let cap = (1usize << d.cap_height) as f64;
    let read_cap = |r: &mut Reader<'_, S>| -> Result<(), String> {
        for _ in 0..1usize << d.cap_height {
            r.digest().map_err(err)?;
        }
        Ok(())
    };
    read_cap(&mut r)?;
    r.elem().map_err(err)?;
    let mut caps = 2.0;
    if has_bus {
        read_cap(&mut r)?;
        caps += 1.0;
    }
    read_cap(&mut r)?;
    r.elem().map_err(err)?;
    b.commitments = caps * cap * digest;
    let (nz, nn) = p.num_openings();
    let next_prep = program.next_prep().len();
    let next_main = program.next_main().len();
    if nz != prep_w + main_w + aux + d.chunks || nn != next_prep + next_main + usize::from(has_bus)
    {
        return Err(format!("openings ({nz}, {nn}) of another layout"));
    }
    for _ in 0..nz + nn {
        r.ext::<EF>().map_err(err)?;
    }
    b.ood[PREP] = (prep_w + next_prep) as f64 * ee;
    b.ood[MAIN] = (main_w + next_main) as f64 * ee;
    b.ood[PERM] = (aux + usize::from(has_bus)) as f64 * ee;
    b.ood[QUOTIENT] = d.chunks as f64 * ee;
    r.elem().map_err(err)?;
    // Lookup, ood and batch witnesses.
    b.pow = 3.0 * e;
    let fri =
        <Fri as Iopp<S, EF>>::decode(params, p.iopp_params(), d.log_t, &mut r).map_err(err)?;
    for round in &fri.rounds {
        b.fri_commits += round.cap.as_ref().map_or(0, Vec::len) as f64 * digest;
        b.pow += e;
    }
    b.final_poly = fri.final_coeffs.len() as f64 * ee;
    b.pow += e;
    for o in &fri.openings {
        let (values, salts, merkle, siblings) = opening_bytes(o, e, digest);
        b.fri_siblings += values;
        b.fri_salts += salts;
        b.fri_merkle += merkle;
        b.fri_digests += siblings;
    }
    let max_leaves = params.num_queries;
    let max_siblings = max_leaves * (d.log_leaves() - d.cap_height);
    let salt = params.salt_elems;
    let a = d.arity;
    let mut input =
        |r: &mut Reader<'_, S>, widths: &[(usize, usize)], salt: usize| -> Result<(), String> {
            let len = a * widths.iter().map(|w| w.1).sum::<usize>();
            let o = r
                .opening(len, salt, max_leaves, max_siblings)
                .map_err(err)?;
            let (_, salts, merkle, siblings) = opening_bytes(&o, e, digest);
            let leaves = o.rows.len() as f64;
            for &(class, w) in widths {
                b.query_values[class] += leaves * (a * w) as f64 * e;
            }
            b.input_salts += salts;
            b.input_merkle += merkle;
            b.input_digests += siblings;
            Ok(())
        };
    if p.prep_cap().is_some() {
        input(&mut r, &[(PREP, prep_w)], 0)?;
    }
    input(&mut r, &[(MAIN, main_w), (RANDOM, k)], salt)?;
    if has_bus {
        input(&mut r, &[(PERM, k * aux)], salt)?;
    }
    input(&mut r, &[(QUOTIENT, k * d.chunks)], salt)?;
    r.finish().map_err(err)?;
    b.other = b.total - b.counted();
    if b.other < 0.0 {
        return Err(format!("the parts exceed the proof by {} bytes", -b.other));
    }
    Ok(b)
}

/// A statement with its test vector: its prove and verify, for the
/// measurement.
trait Proves<S: AirSuite, EF: BExt<S::F>>
where
    S::F: TwoAdicField + Ord,
{
    fn prepared(&self) -> &Prepared<S, EF, Fri>;
    /// A proof and the attempts it took.
    fn prove_one(&self) -> Result<(Vec<u8>, usize), String>;
    fn verify_one(&self, proof: &[u8]) -> Result<(), String>;
}

macro_rules! proves {
    ($ty:ident, $case:ident, $instance:ident, $witness:ident, |$p:ident| $bytes:expr) => {
        impl<S, EF> Proves<S, EF> for ($ty<S, EF>, $case<S::F>)
        where
            S: AirSuite,
            S::F: TwoAdicField + Ord,
            EF: BExt<S::F>,
        {
            fn prepared(&self) -> &Prepared<S, EF, Fri> {
                self.0.prepared()
            }

            /// The statement wrapper's prove path (its native
            /// check, then B's prover), counting the attempts.
            fn prove_one(&self) -> Result<(Vec<u8>, usize), String> {
                let $p = &self.1.public;
                let (publics, _) = $instance::<S, Infallible>($p, &self.1.witness)
                    .map_err(|e| format!("prove: {e:?}"))?;
                self.0
                    .prepared()
                    .prove_counted(&publics, &$witness::<S>(&self.1.witness), &$bytes)
                    .map_err(|e| format!("prove: {e}"))
            }

            fn verify_one(&self, proof: &[u8]) -> Result<(), String> {
                self.0
                    .verify(&self.1.public, &self.1.outputs, proof)
                    .map_err(|e| format!("verify: {e}"))
            }
        }
    };
}

proves!(
    BTransfer,
    TransferCase,
    transfer_instance,
    transfer_witness,
    |p| [p.msg.as_slice()]
);
proves!(BPol, PolCase, pol_instance, pol_witness, |p| [p
    .msg
    .as_slice()]);
proves!(BPoq, PoqCase, poq_instance, poq_witness, |p| [
    p.k_part_one.as_slice(),
    p.k_part_two.as_slice()
]);

/// Proves and measures with `make` building the statement (`bulk` set by
/// the caller), `fresh` building it afresh for the fresh-key check.
fn run<S, EF, T>(
    make: impl Fn() -> Result<T, String>,
    fresh: impl Fn() -> Result<T, String>,
    reps: usize,
) -> Result<Measured, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    T: Proves<S, EF>,
{
    let t = Instant::now();
    let statement = caught("setup", &make)??;
    let mut out = Measured {
        setup_ms: ms(t),
        ..Measured::default()
    };
    if reps > 1 {
        caught("prove (warm-up)", || statement.prove_one())??;
    }
    for rep in 0..reps {
        let t = Instant::now();
        let (proof, attempts) = caught("prove", || statement.prove_one())??;
        let prove_ms = ms(t);
        let t = Instant::now();
        caught("verify", || statement.verify_one(&proof))??;
        out.verify_ms.push(ms(t));
        if rep == 0 {
            let again = caught("a fresh key", &fresh)??;
            caught("verify with a fresh key", || again.verify_one(&proof))?
                .map_err(|e| format!("with a fresh key: {e}"))?;
            out.fresh_key_ok = true;
        }
        let breakdown = breakdown(statement.prepared(), &proof)?;
        out.proofs.push(ProofStats {
            bytes: proof.len(),
            prove_ms,
            attempts,
            breakdown,
        });
    }
    out.max_rss_kib = crate::measure::max_rss_kib();
    Ok(out)
}

fn measure_typed<S, EF>(
    statement: Statement,
    params: &BParams,
    fri: FriParams,
    reps: usize,
    bulk: BulkRng,
) -> Result<Measured, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let v = generate::<S>(SEED);
    let cfg = |e: pq_prover_b::ConfigError| format!("configuration: {e}");
    match statement.circuit() {
        CircuitKind::Transfer => {
            let c = || v.transfer.clone();
            run::<S, EF, _>(
                || {
                    BTransfer::<S, EF>::new(params.clone(), fri)
                        .map(|s| (s.with_bulk_rng(bulk), c()))
                        .map_err(cfg)
                },
                || {
                    BTransfer::<S, EF>::new(params.clone(), fri)
                        .map(|s| (s, c()))
                        .map_err(cfg)
                },
                reps,
            )
        }
        CircuitKind::Pol => {
            let c = || v.pol.clone();
            run::<S, EF, _>(
                || {
                    BPol::<S, EF>::new(params.clone(), fri)
                        .map(|s| (s.with_bulk_rng(bulk), c()))
                        .map_err(cfg)
                },
                || {
                    BPol::<S, EF>::new(params.clone(), fri)
                        .map(|s| (s, c()))
                        .map_err(cfg)
                },
                reps,
            )
        }
        CircuitKind::Poq => {
            let i = statement.poq_index().expect("a PoQ role");
            let c = || v.poq[i].clone();
            run::<S, EF, _>(
                || {
                    BPoq::<S, EF>::new(params.clone(), fri)
                        .map(|s| (s.with_bulk_rng(bulk), c()))
                        .map_err(cfg)
                },
                || {
                    BPoq::<S, EF>::new(params.clone(), fri)
                        .map(|s| (s, c()))
                        .map_err(cfg)
                },
                reps,
            )
        }
    }
}

/// Proves `row` `reps` times in this process with the bulk generator `bulk`
/// and measures it (module documentation). `Err` for a row without a
/// configuration, and for any failure of B's configuration, prover or
/// verifiers (the row is then unbuildable).
pub fn measure(row: &BRow, reps: usize, bulk: BulkRng) -> Result<Measured, String> {
    let (Some(params), Some(fri)) = (&row.params, row.fri) else {
        return Err("no configuration to prove".into());
    };
    let st = row.spec.statement;
    match row.spec.suite_ext {
        SuiteExt::GlP2Gl3 => measure_typed::<GlP2, Gl3>(st, params, fri, reps, bulk),
        SuiteExt::GlP2Gl5 => measure_typed::<GlP2, Gl5>(st, params, fri, reps, bulk),
        SuiteExt::GlRpoGl3 => measure_typed::<GlRpo, Gl3>(st, params, fri, reps, bulk),
        SuiteExt::GlRpoGl5 => measure_typed::<GlRpo, Gl5>(st, params, fri, reps, bulk),
        SuiteExt::KbP2Kb5 => measure_typed::<KbP2, Kb5>(st, params, fri, reps, bulk),
        SuiteExt::KbP2Kb8 => measure_typed::<KbP2, Kb8>(st, params, fri, reps, bulk),
        SuiteExt::KbRpoKb5 => measure_typed::<KbRpo, Kb5>(st, params, fri, reps, bulk),
        SuiteExt::KbRpoKb8 => measure_typed::<KbRpo, Kb8>(st, params, fri, reps, bulk),
    }
}
