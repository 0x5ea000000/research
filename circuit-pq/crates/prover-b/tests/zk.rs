//! Prover B's zero-knowledge machinery (spec §12.6, after Haböck–Al Kindi,
//! ePrint 2024/1037), with the direct low-degree test of `tests/common`.
//!
//! - `two_proofs_share_no_salt_or_mask` (fresh randomness per proof): two proofs of one witness
//!   share no salt, no mask, no randomizer value and no commitment; the
//!   masks drawn are the ones in the committed polynomials.
//! - `randomizer_is_extension_valued`: `R_EF` has a nonzero coordinate
//!   in every basis direction, for 100 seeds, and it is in the DEEP
//!   polynomial: `f`'s coefficient of `X^{T−1}` is `R_EF`'s (every other
//!   term has degree `< T − 1`), with every coordinate nonzero.
//! - `retry_on_forced_zeta`, `retry_on_forced_logup_zero` (the restart
//!   loop): `ζ` forced into `H′` or the LDE coset, or the LogUp
//!   challenge forced onto a fingerprint (the real `ZeroDenominator` path),
//!   on the first `n` attempts: the prover retries with fresh randomness,
//!   the proof verifies and carries none of the rejected values; at
//!   `n = 7` the eighth attempt succeeds, at `n = 8` it is
//!   `Err(TooManyRetries)`, no panic.
//! - `budget_refused_when_queries_exceed_mask`, `salt_rule_refused_at_kb_2_24`
//!   (failing closed): the leakage budget and the D4 salt rule fail closed,
//!   at configuration time, at their exact boundaries.
//! - `revealed_values_are_uniform` (release, ignored by default): over 4 000
//!   proofs each of two witnesses of the gate circuit, the opened values at
//!   `ζ` and at the queries are uniform and indistinguishable (χ²).
//! - `revealed_pairs_are_uniform` (release, ignored by default): the same
//!   for the pair of each main column's values at an opened input point `x`
//!   and at `x·g` (the quotient at `x` reads the trace at `x·g`, so the
//!   trace mask must make the pair uniform, not only each value).
//! - `stir_transcript_is_a_function_of_the_codeword`: with STIR as the
//!   IOPP, the STIR proof inside each of two STARK proofs of different
//!   witnesses is the one STIR's prover gives, run alone, on the attempt's
//!   DEEP codeword as STIR reads it (its first `T` points of `K`, the
//!   prefix the STARK layer computes), its transcript at the IOPP's start
//!   and the IOPP
//!   generator rebuilt from its seed: nothing else of the attempt (trace,
//!   masks, the other generators) enters it; replacing any one of the three
//!   inputs by the other attempt's changes the proof.
//! - `stir_revealed_values_are_uniform` (release, ignored by default): over
//!   4 000 STIR proofs each of two witnesses of the gate circuit, the
//!   openings at `ζ`, the input openings (STIR's round-1 shift leaves),
//!   round 1's out-of-domain replies and its opened `g_1` values are uniform
//!   and indistinguishable (χ²).
//! - `whir_transcript_is_a_function_of_the_codeword`: the same as STIR's
//!   with WHIR as the IOPP, whose captured codeword is `f` on the first `T`
//!   points of `K` (WHIR's `codeword_len`).
//! - `whir_revealed_values_are_uniform` (release, ignored by default): over
//!   4 000 WHIR proofs each of two witnesses of the gate circuit, the
//!   openings at `ζ`, the input openings (iteration 1's shift leaves),
//!   iteration 1's out-of-domain reply and first sumcheck values, the first
//!   opened leaf of `f_1`'s tree and the final polynomial's first
//!   coefficient are uniform and indistinguishable (χ²).

mod common;

use common::{
    Direct, entropy, gate, gate_circuit, hash, log_degree_of, params, stir_fit_first, whir_fit,
};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
use pq_prover::{BulkRng, ProofRng};
use pq_prover_b::arith::{LogUpLayout, Program};
use pq_prover_b::field::{BExt, Gl3, Kb5, Kb6};
use pq_prover_b::iopp::whir::{Whir, WhirParams};
use pq_prover_b::stark::{BParams, Hooks, Prepared, ProveError, Restart, configure};
use pq_prover_b::zk::retry::MAX_ATTEMPTS;
use pq_prover_b::zk::salt_rule;
use pq_prover_b::{Batching, ConfigError, Iopp, Stir, StirParams, Transcript, ntt};

fn prepare<S: AirSuite, EF: BExt<S::F>>(
    inst: &common::Instance<S>,
    batching: Batching,
) -> Prepared<S, EF, Direct>
where
    S::F: TwoAdicField + Ord,
{
    Prepared::new(inst.id, (inst.circuit)(), params::<S>(batching, 16), ()).expect("configuration")
}

fn no_shared_salt_or_mask<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = hash::<S>();
    let prepared = prepare::<S, EF>(&inst, Batching::Powers);
    let prove = |i| {
        prepared
            .prove_with_hooks(
                &inst.publics,
                &inst.witness,
                &[],
                entropy(i),
                &Hooks::default(),
            )
            .expect("prove")
    };
    let (pa, ra) = prove(1);
    let (pb, rb) = prove(2);
    let (a, b) = (
        prepared.parts(&pa).expect("parts"),
        prepared.parts(&pb).expect("parts"),
    );
    // Salts: every opened salt of the private trees, in both proofs.
    let salts = |p: &pq_prover_b::stark::Parts<S, EF, common::DirectProof<S::F, EF>>| {
        let mut v: Vec<Vec<S::F>> = Vec::new();
        for o in [Some(&p.round1), p.aux.as_ref(), Some(&p.quotient)]
            .into_iter()
            .flatten()
        {
            assert_eq!(o.salts.len(), o.rows.len(), "one salt per leaf");
            v.extend(o.salts.iter().cloned());
        }
        v
    };
    let (sa, sb) = (salts(&a), salts(&b));
    assert!(!sa.is_empty());
    for s in &sa {
        assert!(!sb.contains(s), "{}: a salt shared by two proofs", S::NAME);
    }
    // No salt repeats within one proof either.
    let mut sorted = sa.clone();
    sorted.sort_by_key(|s| s.iter().map(|x| x.as_canonical_u64()).collect::<Vec<_>>());
    sorted.dedup();
    let distinct_leaves: usize = [Some(&a.round1), a.aux.as_ref(), Some(&a.quotient)]
        .into_iter()
        .flatten()
        .map(|o| o.rows.len())
        .sum();
    assert_eq!(sorted.len(), distinct_leaves);
    // The masks are in the committed polynomials: `ŵ`'s coefficients from
    // `X^{|H|}` on are `r`'s, `q̂_0`'s from `X^{k̂}` on are `t_0`'s.
    for r in [&ra, &rb] {
        assert_eq!(r.trace_mask, r.trace_mask_applied);
        assert_eq!(r.quotient_mask, r.quotient_mask_applied);
    }
    // Masks and the randomizer: fresh in each proof.
    assert!(!ra.trace_mask.is_empty() && !ra.quotient_mask.is_empty());
    assert_ne!(ra.trace_mask, rb.trace_mask);
    assert_ne!(ra.quotient_mask, rb.quotient_mask);
    assert_ne!(ra.randomizer, rb.randomizer);
    for (x, y) in ra.trace_mask.iter().zip(&rb.trace_mask) {
        assert_ne!(x, y, "{}: a trace-mask coefficient repeats", S::NAME);
    }
    // Commitments and the values at ζ.
    assert_ne!(a.caps, b.caps);
    assert_ne!(a.zeta_values, b.zeta_values);
}

fn randomizer_extension_valued<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let prepared = prepare::<S, EF>(&inst, Batching::Powers);
    let w = prepared.program().main_width();
    let k = EF::DIMENSION;
    for seed in 0..100 {
        let proof = prepared
            .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(1000 + seed))
            .expect("prove");
        let parts = prepared.parts(&proof).expect("parts");
        // The round-1 leaf: the main row, then the randomizer's k columns.
        let values: Vec<EF> = parts
            .round1
            .rows
            .iter()
            .map(|row| {
                assert_eq!(row.len(), w + k);
                EF::from_basis_coefficients_slice(&row[w..]).expect("k coordinates")
            })
            .collect();
        for i in 0..k {
            assert!(
                values
                    .iter()
                    .any(|v| !v.as_basis_coefficients_slice()[i].is_zero()),
                "{} seed {seed}: R_EF has no coordinate {i}",
                S::NAME
            );
        }
        // The DEEP polynomial's top coefficient is R_EF's.
        let top = *parts.iopp.coeffs.last().expect("coefficients");
        assert_eq!(parts.iopp.coeffs.len(), prepared.dims().t());
        for i in 0..k {
            assert!(
                !top.as_basis_coefficients_slice()[i].is_zero(),
                "{} seed {seed}: f's top coefficient has no coordinate {i}",
                S::NAME
            );
        }
    }
}

/// Whether `z` is in `H′` (order `2^log_t`) or in the LDE coset
/// (`shift · ⟨ω⟩` of order `2^log_lde`).
fn bad_zeta<S: AirSuite, EF: BExt<S::F>>(z: EF, log_t: usize, log_lde: usize) -> bool
where
    S::F: TwoAdicField,
{
    let shift = ntt::default_shift::<S::F>();
    z.exp_power_of_2(log_t) == EF::ONE || (z * shift.inverse()).exp_power_of_2(log_lde) == EF::ONE
}

fn retry<S: AirSuite, EF: BExt<S::F>>(zeta: bool)
where
    S::F: TwoAdicField + Ord,
{
    assert_eq!(MAX_ATTEMPTS, 8);
    let inst = if zeta { gate::<S>(3) } else { hash::<S>() };
    let prepared = prepare::<S, EF>(&inst, Batching::Independent);
    let dims = prepared.dims().clone();
    for n in [1, 3, 7] {
        let hooks = if zeta {
            Hooks {
                bad_zeta: n,
                ..Hooks::default()
            }
        } else {
            Hooks {
                logup_zero: n,
                ..Hooks::default()
            }
        };
        let (proof, record) = prepared
            .prove_with_hooks(&inst.publics, &inst.witness, &[], entropy(9), &hooks)
            .expect("prove after retries");
        assert_eq!(record.attempts, n + 1, "{} n = {n}", S::NAME);
        assert_eq!(record.restarts.len(), n);
        let reason = if zeta {
            Restart::Zeta
        } else {
            Restart::LogUpZero
        };
        assert!(record.restarts.iter().all(|r| *r == reason));
        prepared
            .verify(&inst.publics, &[], &proof)
            .expect("a retried proof verifies");
        // The released ζ is none of the rejected ones, and good.
        assert!(!bad_zeta::<S, EF>(record.zeta, dims.log_t, dims.log_lde));
        if zeta {
            assert_eq!(record.rejected_zetas.len(), n);
            for z in &record.rejected_zetas {
                assert!(bad_zeta::<S, EF>(*z, dims.log_t, dims.log_lde));
                assert_ne!(*z, record.zeta);
            }
        }
        // The proof is the one of attempt n's fresh randomness: not the
        // proof of attempt 0 with the forced value.
        let first = prepared
            .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(9))
            .expect("prove");
        assert_ne!(first, proof);
    }
    let hooks = if zeta {
        Hooks {
            bad_zeta: 8,
            ..Hooks::default()
        }
    } else {
        Hooks {
            logup_zero: 8,
            ..Hooks::default()
        }
    };
    assert!(matches!(
        prepared.prove_with_hooks(&inst.publics, &inst.witness, &[], entropy(9), &hooks),
        Err(ProveError::TooManyRetries { attempts: 8 })
    ));
}

fn budget<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    // The gate circuit has N = 256 rows: the trace mask has at most N
    // coefficients and must cover 2·(k + q) functionals (k at ζ, q at the
    // queries, each also at its g-translate).
    let n = gate_circuit::<S>().height();
    assert_eq!(n, 256);
    let k = EF::DIMENSION;
    let q_max = n / 2 - k;
    for (q, ok) in [(q_max, true), (q_max + 1, false)] {
        let p = params::<S>(Batching::Powers, q);
        let r = Prepared::<S, EF, Direct>::new(common::GATE, gate_circuit::<S>(), p, ());
        if ok {
            let prepared = r.expect("within the budget");
            assert_eq!(prepared.dims().trace_mask, n);
            assert_eq!(prepared.dims().quotient_mask, 1 + q);
        } else {
            assert!(
                matches!(r, Err(ConfigError::LeakageBudget { needed, available, .. })
                    if needed == 2 * (k + q) && available == n),
                "{} q = {q}",
                S::NAME
            );
        }
    }
    // The blowup does not change the budget.
    let mut p = params::<S>(Batching::Powers, q_max + 1);
    p.log_blowup = 3;
    assert!(matches!(
        Prepared::<S, EF, Direct>::new(common::GATE, gate_circuit::<S>(), p, ()),
        Err(ConfigError::LeakageBudget { .. })
    ));
}

#[test]
fn salt_rule_refused_at_kb_2_24() {
    type S = KbP2;
    type EF = Kb5;
    let circuit = gate_circuit::<S>();
    let program = Program::compile(circuit.air());
    let layout = LogUpLayout::new(&program);
    // N = 2^8, the tested degree 2^9: blowup 2^15 puts the LDE at 2^24, the
    // two-adicity of KoalaBear.
    let mut p = params::<S>(Batching::Powers, 16);
    p.log_blowup = 15;
    // Five salt elements: ⌊5·log2 p⌋ = 154 ≥ 128 + log2(3·2^24) = 153.58
    // (the round-1, LogUp and quotient trees; the direct test has no tree).
    let dims = configure::<S, EF, Direct>(&program, &layout, &p, &()).expect("5 elements");
    assert_eq!(dims.log_lde, 24);
    assert_eq!(dims.private_leaves, 3 << 24);
    // Four: 123 bits, refused, at configuration time.
    p.salt_elems = 4;
    assert!(matches!(
        Prepared::<S, EF, Direct>::new(common::GATE, gate_circuit::<S>(), p.clone(), ()),
        Err(ConfigError::Salt { salt_bits: 123, .. })
    ));
    // The rule's boundary at five elements: 2^26 leaves pass, one more not.
    assert!(salt_rule::<p3_koala_bear::KoalaBear>(5, 1 << 26).is_ok());
    assert!(matches!(
        salt_rule::<p3_koala_bear::KoalaBear>(5, (1 << 26) + 1),
        Err(ConfigError::Salt { salt_bits: 154, .. })
    ));
    // Goldilocks: three elements (191 bits, floored) pass, two (127 bits) never do.
    assert!(salt_rule::<p3_goldilocks::Goldilocks>(3, 1 << 30).is_ok());
    assert!(salt_rule::<p3_goldilocks::Goldilocks>(2, 1).is_err());
    // Beyond the two-adicity: refused, not a panic.
    p.salt_elems = 5;
    p.log_blowup = 16;
    assert!(matches!(
        Prepared::<S, EF, Direct>::new(common::GATE, gate_circuit::<S>(), p, ()),
        Err(ConfigError::Domain { .. })
    ));
}

/// χ² statistic of `counts` against the uniform distribution.
fn chi2_uniform(counts: &[u64]) -> f64 {
    let total: u64 = counts.iter().sum();
    let e = total as f64 / counts.len() as f64;
    counts.iter().map(|&c| (c as f64 - e).powi(2) / e).sum()
}

/// Two-sample χ² statistic (equal sample sizes).
fn chi2_two(a: &[u64], b: &[u64]) -> f64 {
    a.iter()
        .zip(b)
        .filter(|(x, y)| **x + **y > 0)
        .map(|(&x, &y)| (x as f64 - y as f64).powi(2) / (x + y) as f64)
        .sum()
}

fn uniform<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    const PROOFS: u64 = 4000;
    const BUCKETS: usize = 16;
    // χ² with 15 degrees of freedom: P[χ² > 37.70] = 0.001.
    const CRITICAL: f64 = 37.70;
    let (a, b) = (gate::<S>(3), gate::<S>(5));
    let prepared = prepare::<S, EF>(&a, Batching::Powers);
    let dims = prepared.dims().clone();
    let w = prepared.program().main_width();
    // Step 10's order: preprocessed, main, LogUp, then the chunks.
    let chunks_at = prepared.program().prep().width + w + prepared.layout().num_columns();
    let bucket = |x: S::F| (x.as_canonical_u64() % BUCKETS as u64) as usize;
    // For each witness, per main column: the low 4 bits of (coordinate 0
    // of) its value at ζ and at the first opened point, and of the same
    // values minus the unmasked column's (`ŵ − w = Z_H·r`, zero without
    // masks); and the first quotient chunk's, at ζ and at that point.
    const KINDS: [&str; 4] = ["ζ", "query", "ζ, ŵ − w", "query, ŵ − w"];
    let histograms = |inst: &common::Instance<S>, seed: u64| {
        let trace = (inst.circuit)()
            .trace(&inst.publics, &inst.witness)
            .expect("trace");
        let coeffs = ntt::coeffs_from_evals(trace.main.clone());
        let column =
            |c: usize| -> Vec<S::F> { coeffs.values.iter().skip(c).step_by(w).copied().collect() };
        let columns: Vec<Vec<S::F>> = (0..w).map(column).collect();
        let mut h = vec![vec![vec![0u64; BUCKETS]; w]; KINDS.len()];
        let mut chunk = vec![vec![0u64; BUCKETS]; 2];
        for i in 0..PROOFS {
            let (proof, record) = prepared
                .prove_with_hooks(
                    &inst.publics,
                    &inst.witness,
                    &[],
                    entropy(seed + i),
                    &Hooks::default(),
                )
                .expect("prove");
            let parts = prepared.parts(&proof).expect("parts");
            let x = common::lde_point::<S::F>(dims.log_lde, record.positions[0]);
            for c in 0..w {
                let at_zeta = parts.main_at_zeta[c];
                let at_x = parts.round1.rows[0][c];
                let w_zeta: EF = columns[c]
                    .iter()
                    .rev()
                    .fold(EF::ZERO, |acc, &v| acc * record.zeta + v);
                let w_x: S::F = columns[c]
                    .iter()
                    .rev()
                    .fold(S::F::ZERO, |acc, &v| acc * x + v);
                h[0][c][bucket(at_zeta.as_basis_coefficients_slice()[0])] += 1;
                h[1][c][bucket(at_x)] += 1;
                h[2][c][bucket((at_zeta - w_zeta).as_basis_coefficients_slice()[0])] += 1;
                h[3][c][bucket(at_x - w_x)] += 1;
            }
            let q0 = parts.zeta_values[chunks_at];
            chunk[0][bucket(q0.as_basis_coefficients_slice()[0])] += 1;
            chunk[1][bucket(parts.quotient.rows[0][0])] += 1;
        }
        (h, chunk)
    };
    let (ha, ca) = histograms(&a, 1 << 32);
    let (hb, cb) = histograms(&b, 2 << 32);
    let check = |what: String, x: &[u64], y: &[u64]| {
        let (ua, ub, two) = (chi2_uniform(x), chi2_uniform(y), chi2_two(x, y));
        println!(
            "{} {what}: χ² {ua:.1} / {ub:.1} uniform, {two:.1} between",
            S::NAME
        );
        assert!(
            ua < CRITICAL && ub < CRITICAL,
            "{} {what}: not uniform",
            S::NAME
        );
        assert!(two < CRITICAL, "{} {what}: the witnesses differ", S::NAME);
    };
    for (kind, name) in KINDS.iter().enumerate() {
        for c in 0..w {
            check(format!("column {c} at {name}"), &ha[kind][c], &hb[kind][c]);
        }
    }
    check("quotient chunk 0 at ζ".into(), &ca[0], &cb[0]);
    check("quotient chunk 0 at query".into(), &ca[1], &cb[1]);
}

/// The pair `(ŵ(x), ŵ(x·g))` of every main column, `x` the first opened
/// input point: the low two bits of each, one of 16 joint cells, over 4 000
/// proofs of each of two witnesses; uniform and the same for both (χ²).
fn uniform_pairs<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    const PROOFS: u64 = 4000;
    const CELLS: usize = 16;
    // χ² with 15 degrees of freedom: P[χ² > 37.70] = 0.001.
    const CRITICAL: f64 = 37.70;
    let (a, b) = (gate::<S>(3), gate::<S>(5));
    let prepared = prepare::<S, EF>(&a, Batching::Powers);
    let w = prepared.program().main_width();
    let cell =
        |x: S::F, y: S::F| ((x.as_canonical_u64() % 4) * 4 + y.as_canonical_u64() % 4) as usize;
    let histograms = |inst: &common::Instance<S>, seed: u64| {
        let mut h = vec![vec![0u64; CELLS]; w];
        for i in 0..PROOFS {
            let (proof, record) = prepared
                .prove_with_hooks(
                    &inst.publics,
                    &inst.witness,
                    &[],
                    entropy(seed + i),
                    &Hooks::default(),
                )
                .expect("prove");
            let parts = prepared.parts(&proof).expect("parts");
            assert_eq!(record.next_of_first.len(), w, "ŵ at x·g, every main column");
            for c in 0..w {
                h[c][cell(parts.round1.rows[0][c], record.next_of_first[c])] += 1;
            }
        }
        h
    };
    let ha = histograms(&a, 3 << 32);
    let hb = histograms(&b, 4 << 32);
    for c in 0..w {
        let (ua, ub, two) = (
            chi2_uniform(&ha[c]),
            chi2_uniform(&hb[c]),
            chi2_two(&ha[c], &hb[c]),
        );
        println!(
            "{} column {c} at (x, x·g): χ² {ua:.1} / {ub:.1} uniform, {two:.1} between",
            S::NAME
        );
        assert!(
            ua < CRITICAL && ub < CRITICAL,
            "{} column {c}: the pair is not uniform",
            S::NAME
        );
        assert!(
            two < CRITICAL,
            "{} column {c}: the witnesses differ",
            S::NAME
        );
    }
}

/// The gate circuit prepared with STIR and the bulk generator `bulk`,
/// with its `BParams` and `StirParams`: a first fold of 2, then later folds
/// of 4 down to a final polynomial of 8 coefficients (on the gate circuit's
/// degree `2^9`, folds of 4, 4 and 2: three rounds), one out-of-domain
/// sample, 8 queries for each of `t_0, …, t_3` (`t_0·k_0 = 16` input
/// points, within the masks' budget), powers batching and 1 bit of
/// commit-site grinding.
fn prepare_stir<S: AirSuite, EF: BExt<S::F>>(
    bulk: BulkRng,
) -> (Prepared<S, EF, Stir>, BParams, StirParams)
where
    S::F: TwoAdicField + Ord,
{
    let mut b = params::<S>(Batching::Powers, 8);
    b.pow.commit = 1;
    let log_degree = log_degree_of(&gate_circuit::<S>());
    let p = stir_fit_first(&mut b, log_degree, 1, 2, 3, 1, 8);
    assert_eq!(p.ood_samples, 1);
    let prepared = Prepared::new(common::GATE, gate_circuit::<S>(), b.clone(), p.clone())
        .expect("configuration")
        .with_bulk_rng(bulk);
    (prepared, b, p)
}

/// The STIR proof in a STARK proof equals STIR's prover run alone on the
/// attempt's captured inputs, for two witnesses of the gate circuit with
/// different traces, on both bulk generators; each input matters.
fn stir_replay<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (a, b) = (gate::<S>(3), gate::<S>(5));
    let trace = |inst: &common::Instance<S>| {
        (inst.circuit)()
            .trace(&inst.publics, &inst.witness)
            .expect("trace")
            .main
            .values
    };
    assert_ne!(trace(&a), trace(&b), "the witnesses' traces differ");
    for bulk in [BulkRng::CounterPoseidon2, BulkRng::ChaCha12] {
        let (prepared, bp, sp) = prepare_stir::<S, EF>(bulk);
        let log_degree = prepared.dims().log_t;
        let run = |inst: &common::Instance<S>, seed: u64| {
            let (proof, record) = prepared
                .prove_with_hooks(
                    &inst.publics,
                    &inst.witness,
                    &[],
                    entropy(seed),
                    &Hooks::default(),
                )
                .expect("prove");
            prepared.verify(&inst.publics, &[], &proof).expect("verify");
            let parts = prepared.parts(&proof).expect("parts");
            let inputs = record.iopp.expect("the IOPP's inputs are captured");
            (parts.iopp, record.positions, inputs)
        };
        // STIR's prover alone: a codeword, a transcript, a fresh generator.
        let replay = |codeword: &[EF], transcript: &Transcript<S>, seed: [u8; 32]| {
            let mut transcript = transcript.clone();
            let mut salts = ProofRng::<S>::bulk_from_seed(seed, bulk);
            <Stir as Iopp<S, EF>>::prove(
                &bp,
                &sp,
                codeword,
                log_degree,
                &mut transcript,
                &mut salts,
            )
        };
        let (pa, pos_a, ia) = run(&a, 11);
        let (pb, pos_b, ib) = run(&b, 12);
        // The captured codeword is what STIR reads: f on the first T points.
        for inputs in [&ia, &ib] {
            assert_eq!(
                inputs.codeword.len(),
                1 << log_degree,
                "{}: f on T points",
                S::NAME
            );
        }
        assert!(pa != pb, "{}: the two STIR proofs differ", S::NAME);
        assert_ne!(ia.codeword, ib.codeword);
        assert_ne!(ia.salt_seed, ib.salt_seed);
        for (proof, positions, inputs) in [(&pa, &pos_a, &ia), (&pb, &pos_b, &ib)] {
            let (again, idx) = replay(&inputs.codeword, &inputs.transcript, inputs.salt_seed);
            assert!(
                again == *proof,
                "{} {bulk:?}: the STIR proof is not a function of the captured inputs",
                S::NAME
            );
            assert_eq!(common::sorted(idx), *positions, "{}: positions", S::NAME);
        }
        // Each input enters: replacing one by the other attempt's changes
        // the proof.
        let (ca, ta, sa) = (&ia.codeword, &ia.transcript, ia.salt_seed);
        let (cb, tb, sb) = (&ib.codeword, &ib.transcript, ib.salt_seed);
        assert!(replay(cb, ta, sa).0 != pa, "{}: the codeword", S::NAME);
        assert!(replay(ca, tb, sa).0 != pa, "{}: the transcript", S::NAME);
        assert!(replay(ca, ta, sb).0 != pa, "{}: the salts", S::NAME);
    }
}

/// Over 4 000 STIR proofs each of two witnesses of the gate circuit: the
/// low 4 bits of (coordinate 0 of) each main column's value at `ζ` and at
/// the first point of the first opened input leaf, the first quotient
/// chunk's at both, round 1's out-of-domain reply `β_{1,1}`, and each value
/// of the first opened leaf of `g_1`'s tree; uniform and the same for both
/// witnesses (χ²).
fn stir_uniform<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    const PROOFS: u64 = 4000;
    const BUCKETS: usize = 16;
    // χ² with 15 degrees of freedom: P[χ² > 37.70] = 0.001.
    const CRITICAL: f64 = 37.70;
    let (a, b) = (gate::<S>(3), gate::<S>(5));
    let (prepared, _, sp) = prepare_stir::<S, EF>(BulkRng::default_for::<S>());
    let w = prepared.program().main_width();
    let k = EF::DIMENSION;
    let k1 = 1usize << sp.log_folding;
    let chunks_at = prepared.program().prep().width + w + prepared.layout().num_columns();
    let bucket = |x: S::F| (x.as_canonical_u64() % BUCKETS as u64) as usize;
    let coord0 = |x: EF| x.as_basis_coefficients_slice()[0];
    // Kinds: per main column at ζ and at the input point (2·w), the chunk
    // at ζ and at the input point, β_{1,1}, the k_1 values of g_1's leaf.
    let names: Vec<String> = (0..w)
        .map(|c| format!("column {c} at ζ"))
        .chain((0..w).map(|c| format!("column {c} at the input point")))
        .chain([
            "quotient chunk 0 at ζ".into(),
            "quotient chunk 0 at the input point".into(),
        ])
        .chain(["β_{1,1}".into()])
        .chain((0..k1).map(|u| format!("g_1 leaf value {u}")))
        .collect();
    let histograms = |inst: &common::Instance<S>, seed: u64| {
        let mut h = vec![vec![0u64; BUCKETS]; names.len()];
        for i in 0..PROOFS {
            let proof = prepared
                .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(seed + i))
                .expect("prove");
            let parts = prepared.parts(&proof).expect("parts");
            let input = &parts.round1.rows[0];
            let g1 = &parts.iopp.openings[0].rows[0];
            assert_eq!(g1.len(), k1 * k, "g_1's leaf: k_1 values");
            let mut values: Vec<S::F> = Vec::with_capacity(names.len());
            values.extend(parts.main_at_zeta.iter().map(|&v| coord0(v)));
            values.extend(&input[..w]);
            values.push(coord0(parts.zeta_values[chunks_at]));
            values.push(parts.quotient.rows[0][0]);
            values.push(coord0(parts.iopp.rounds[0].ood_answers[0]));
            values.extend(g1.iter().step_by(k));
            for (hist, &v) in h.iter_mut().zip(&values) {
                hist[bucket(v)] += 1;
            }
        }
        h
    };
    let ha = histograms(&a, 5 << 32);
    let hb = histograms(&b, 6 << 32);
    for (name, (x, y)) in names.iter().zip(ha.iter().zip(&hb)) {
        let (ua, ub, two) = (chi2_uniform(x), chi2_uniform(y), chi2_two(x, y));
        println!(
            "{} STIR {name}: χ² {ua:.1} / {ub:.1} uniform, {two:.1} between",
            S::NAME
        );
        assert!(
            ua < CRITICAL && ub < CRITICAL,
            "{} STIR {name}: not uniform",
            S::NAME
        );
        assert!(
            two < CRITICAL,
            "{} STIR {name}: the witnesses differ",
            S::NAME
        );
    }
}

/// A prepared WHIR statement of the gate circuit on the bulk generator
/// `bulk`, with its `BParams` and `WhirParams`: a first fold of 2, then
/// later folds of 4 down to a final polynomial of 8 coefficients (on the
/// gate circuit's degree `2^9`, folds of 2, 4, 4 and 2: three iterations),
/// one out-of-domain sample, 8 queries for each of `t_0, …, t_3` (`t_0·2^{k_0}
/// = 16` input points, within the masks' budget), powers batching and 1 bit
/// of commit-site grinding.
fn prepare_whir<S: AirSuite, EF: BExt<S::F>>(
    bulk: BulkRng,
) -> (Prepared<S, EF, Whir>, BParams, WhirParams)
where
    S::F: TwoAdicField + Ord,
{
    let mut b = params::<S>(Batching::Powers, 8);
    b.pow.commit = 1;
    let log_degree = log_degree_of(&gate_circuit::<S>());
    let p = whir_fit(&mut b, log_degree, 1, 2, 3, 1, 8);
    assert_eq!((p.ood_samples, p.round_queries.len()), (1, 4), "{p:?}");
    let prepared = Prepared::new(common::GATE, gate_circuit::<S>(), b.clone(), p.clone())
        .expect("configuration")
        .with_bulk_rng(bulk);
    (prepared, b, p)
}

/// The WHIR proof in a STARK proof equals WHIR's prover run alone on the
/// attempt's captured inputs, as `stir_replay`.
fn whir_replay<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (a, b) = (gate::<S>(3), gate::<S>(5));
    for bulk in [BulkRng::CounterPoseidon2, BulkRng::ChaCha12] {
        let (prepared, bp, wp) = prepare_whir::<S, EF>(bulk);
        let dims = prepared.dims();
        let log_degree = dims.log_t;
        let run = |inst: &common::Instance<S>, seed: u64| {
            let (proof, record) = prepared
                .prove_with_hooks(
                    &inst.publics,
                    &inst.witness,
                    &[],
                    entropy(seed),
                    &Hooks::default(),
                )
                .expect("prove");
            prepared.verify(&inst.publics, &[], &proof).expect("verify");
            let parts = prepared.parts(&proof).expect("parts");
            let inputs = record.iopp.expect("the IOPP's inputs are captured");
            (parts.iopp, record.positions, inputs)
        };
        let replay = |codeword: &[EF], transcript: &Transcript<S>, seed: [u8; 32]| {
            let mut transcript = transcript.clone();
            let mut salts = ProofRng::<S>::bulk_from_seed(seed, bulk);
            <Whir as Iopp<S, EF>>::prove(
                &bp,
                &wp,
                codeword,
                log_degree,
                &mut transcript,
                &mut salts,
            )
        };
        let (pa, pos_a, ia) = run(&a, 11);
        let (pb, pos_b, ib) = run(&b, 12);
        // The captured codeword is what WHIR reads: f on the first T points.
        for inputs in [&ia, &ib] {
            assert_eq!(
                inputs.codeword.len(),
                1 << log_degree,
                "{}: f on T points",
                S::NAME
            );
        }
        assert!(pa != pb, "{}: the two WHIR proofs differ", S::NAME);
        assert_ne!(ia.codeword, ib.codeword);
        assert_ne!(ia.salt_seed, ib.salt_seed);
        for (proof, positions, inputs) in [(&pa, &pos_a, &ia), (&pb, &pos_b, &ib)] {
            let (again, idx) = replay(&inputs.codeword, &inputs.transcript, inputs.salt_seed);
            assert!(
                again == *proof,
                "{} {bulk:?}: the WHIR proof is not a function of the captured inputs",
                S::NAME
            );
            assert_eq!(common::sorted(idx), *positions, "{}: positions", S::NAME);
        }
        let (ca, ta, sa) = (&ia.codeword, &ia.transcript, ia.salt_seed);
        let (cb, tb, sb) = (&ib.codeword, &ib.transcript, ib.salt_seed);
        assert!(replay(cb, ta, sa).0 != pa, "{}: the codeword", S::NAME);
        assert!(replay(ca, tb, sa).0 != pa, "{}: the transcript", S::NAME);
        assert!(replay(ca, ta, sb).0 != pa, "{}: the salts", S::NAME);
    }
}

/// Over 4 000 WHIR proofs each of two witnesses of the gate circuit: the
/// low 4 bits of (coordinate 0 of) each main column's value at `ζ` and at
/// the first point of the first opened input leaf, the first quotient
/// chunk's at both, iteration 1's out-of-domain reply `y_{1,1}`, its first
/// sumcheck values `ĥ_{1,1}(0)` and `ĥ_{1,1}(2)`, each value of the first
/// opened leaf of `f_1`'s tree and the final polynomial's first coefficient;
/// uniform and the same for both witnesses (χ²).
fn whir_uniform<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    const PROOFS: u64 = 4000;
    const BUCKETS: usize = 16;
    // χ² with 15 degrees of freedom: P[χ² > 37.70] = 0.001.
    const CRITICAL: f64 = 37.70;
    let (a, b) = (gate::<S>(3), gate::<S>(5));
    let (prepared, _, wp) = prepare_whir::<S, EF>(BulkRng::default_for::<S>());
    let w = prepared.program().main_width();
    let k = EF::DIMENSION;
    let k1 = 1usize << wp.log_folding;
    let chunks_at = prepared.program().prep().width + w + prepared.layout().num_columns();
    let bucket = |x: S::F| (x.as_canonical_u64() % BUCKETS as u64) as usize;
    let coord0 = |x: EF| x.as_basis_coefficients_slice()[0];
    let names: Vec<String> = (0..w)
        .map(|c| format!("column {c} at ζ"))
        .chain((0..w).map(|c| format!("column {c} at the input point")))
        .chain([
            "quotient chunk 0 at ζ".into(),
            "quotient chunk 0 at the input point".into(),
            "y_{1,1}".into(),
            "ĥ_{1,1}(0)".into(),
            "ĥ_{1,1}(2)".into(),
        ])
        .chain((0..k1).map(|u| format!("f_1 leaf value {u}")))
        .chain(["final polynomial coefficient 0".into()])
        .collect();
    let histograms = |inst: &common::Instance<S>, seed: u64| {
        let mut h = vec![vec![0u64; BUCKETS]; names.len()];
        for i in 0..PROOFS {
            let proof = prepared
                .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(seed + i))
                .expect("prove");
            let parts = prepared.parts(&proof).expect("parts");
            let input = &parts.round1.rows[0];
            let round = &parts.iopp.rounds[0];
            let f1 = &parts.iopp.openings[0].rows[0];
            assert_eq!(f1.len(), k1 * k, "f_1's leaf: 2^{{k_1}} values");
            let mut values: Vec<S::F> = Vec::with_capacity(names.len());
            values.extend(parts.main_at_zeta.iter().map(|&v| coord0(v)));
            values.extend(&input[..w]);
            values.push(coord0(parts.zeta_values[chunks_at]));
            values.push(parts.quotient.rows[0][0]);
            values.push(coord0(round.ood_answers[0]));
            values.push(coord0(round.sumcheck[0][0]));
            values.push(coord0(round.sumcheck[0][1]));
            values.extend(f1.iter().step_by(k));
            values.push(coord0(parts.iopp.final_poly[0]));
            for (hist, &v) in h.iter_mut().zip(&values) {
                hist[bucket(v)] += 1;
            }
        }
        h
    };
    let ha = histograms(&a, 7 << 32);
    let hb = histograms(&b, 8 << 32);
    for (name, (x, y)) in names.iter().zip(ha.iter().zip(&hb)) {
        let (ua, ub, two) = (chi2_uniform(x), chi2_uniform(y), chi2_two(x, y));
        println!(
            "{} WHIR {name}: χ² {ua:.1} / {ub:.1} uniform, {two:.1} between",
            S::NAME
        );
        assert!(
            ua < CRITICAL && ub < CRITICAL,
            "{} WHIR {name}: not uniform",
            S::NAME
        );
        assert!(
            two < CRITICAL,
            "{} WHIR {name}: the witnesses differ",
            S::NAME
        );
    }
}

macro_rules! suite {
    ($m:ident, $s:ty, $ef:ty) => {
        mod $m {
            use super::*;

            #[test]
            fn two_proofs_share_no_salt_or_mask() {
                no_shared_salt_or_mask::<$s, $ef>();
            }

            #[test]
            fn randomizer_is_extension_valued() {
                randomizer_extension_valued::<$s, $ef>();
            }

            #[test]
            fn retry_on_forced_zeta() {
                retry::<$s, $ef>(true);
            }

            #[test]
            fn retry_on_forced_logup_zero() {
                retry::<$s, $ef>(false);
            }

            #[test]
            fn budget_refused_when_queries_exceed_mask() {
                budget::<$s, $ef>();
            }

            #[test]
            fn stir_transcript_is_a_function_of_the_codeword() {
                stir_replay::<$s, $ef>();
            }

            #[test]
            fn whir_transcript_is_a_function_of_the_codeword() {
                whir_replay::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3);
suite!(gl_rpo, GlRpo, Gl3);
suite!(kb_p2, KbP2, Kb5);
suite!(kb_p2_kb6, KbP2, Kb6);
suite!(kb_rpo, KbRpo, Kb5);

#[test]
#[ignore = "release: 24 000 proofs; run once per change of the ZK layer"]
fn revealed_values_are_uniform() {
    uniform::<GlP2, Gl3>();
    uniform::<KbP2, Kb5>();
    uniform::<KbP2, Kb6>();
}

#[test]
#[ignore = "release: 24 000 proofs; run once per change of the ZK layer"]
fn revealed_pairs_are_uniform() {
    uniform_pairs::<GlP2, Gl3>();
    uniform_pairs::<KbP2, Kb5>();
    uniform_pairs::<KbP2, Kb6>();
}

#[test]
#[ignore = "release: 24 000 STIR proofs; run once per change of the ZK layer or of STIR"]
fn stir_revealed_values_are_uniform() {
    stir_uniform::<GlP2, Gl3>();
    stir_uniform::<KbP2, Kb5>();
    stir_uniform::<KbP2, Kb6>();
}

#[test]
#[ignore = "release: 24 000 WHIR proofs; run once per change of the ZK layer or of WHIR"]
fn whir_revealed_values_are_uniform() {
    whir_uniform::<GlP2, Gl3>();
    whir_uniform::<KbP2, Kb5>();
    whir_uniform::<KbP2, Kb6>();
}
