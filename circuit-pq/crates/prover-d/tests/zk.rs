//! Zero knowledge, through the public entry points.
//!
//! - The sumcheck masks have full rank over the real field `EF`: the linear
//!   map from a mask tuple to the messages the verifier sees (`µ̃` and the
//!   sent coefficients of every round) has rank `1 + d·k`, so those messages
//!   are uniform over the consistent transcripts. A Libra-style mask (a sum
//!   of univariate polynomials) is the control that must fail: in
//!   characteristic 2 its rounds vanish.
//! - Revealed values are uniform and the same for two witnesses (χ², ignored
//!   by default: run with `--ignored`).

use pq_prover_d::DProof;
use pq_prover_d::circuit::tracer::Tracer;
use pq_prover_d::field::{EF, Field, K, PrimeCharacteristicRing};
use pq_prover_d::mask::{Mask, MaskRounds, sent};
use pq_prover_d::rng;
use rand::SeedableRng;
use rand::rngs::StdRng;

/// The rank of `rows` over `EF`.
fn rank(mut rows: Vec<Vec<EF>>) -> usize {
    let cols = rows.first().map_or(0, Vec::len);
    let mut r = 0;
    for c in 0..cols {
        let Some(p) = (r..rows.len()).find(|&i| !rows[i][c].is_zero()) else {
            continue;
        };
        rows.swap(r, p);
        let inv = rows[r][c].inverse();
        let pivot: Vec<EF> = rows[r].iter().map(|&x| x * inv).collect();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != r && !row[c].is_zero() {
                let f = row[c];
                row.iter_mut().zip(&pivot).for_each(|(x, &p)| *x += f * p);
            }
        }
        rows[r] = pivot;
        r += 1;
    }
    r
}

/// The messages of the mask `sigma` (`k` variables, `e` terms) as the
/// prover's code sends them, at the challenges `gamma`.
fn messages(sigma: Vec<Vec<EF>>, gamma: &[EF]) -> Vec<EF> {
    let m = Mask { sigma };
    let mut out = vec![m.sum()];
    let mut r = MaskRounds::new(&m);
    for &g in gamma {
        out.extend(sent(&r.round()));
        r.fold(g);
    }
    out
}

/// The rank of the map from the tuple to the messages: one row per unit
/// tuple.
fn cfw_rank(k: usize, e: usize, rng: &mut StdRng) -> usize {
    let gamma = rng::efs(rng, k);
    let rows = (0..(k + 1) * e)
        .map(|unit| {
            let sigma = (0..=k)
                .map(|j| (0..e).map(|t| EF::from_bool(j * e + t == unit)).collect())
                .collect();
            messages(sigma, &gamma)
        })
        .collect();
    rank(rows)
}

/// The same for Libra's `Σ_u g_u(X_u)`, `g_u` of degree `d`, from its
/// definition: `µ̃` and each round polynomial at `d + 1` points (which fix it).
fn libra_rank(k: usize, d: usize, rng: &mut StdRng) -> usize {
    let gamma = rng::efs(rng, k);
    let pts: Vec<EF> = [EF::ZERO, EF::ONE]
        .into_iter()
        .chain(rng::efs(rng, d - 1))
        .collect();
    let bit = |a: usize, i: usize, n: usize| EF::from_bool(a >> (n - 1 - i) & 1 == 1);
    let rows = (0..k * (d + 1))
        .map(|unit| {
            let (u, e) = (unit / (d + 1), unit % (d + 1));
            let g = |x: &[EF]| (0..e).fold(EF::ONE, |a, _| a * x[u]);
            let mut row = vec![
                (0..1usize << k)
                    .map(|a| g(&(0..k).map(|i| bit(a, i, k)).collect::<Vec<_>>()))
                    .sum(),
            ];
            for j in 0..k {
                for &x in &pts {
                    let rest = k - j - 1;
                    row.push(
                        (0..1usize << rest)
                            .map(|a| {
                                let p: Vec<EF> = gamma[..j]
                                    .iter()
                                    .copied()
                                    .chain([x])
                                    .chain((0..rest).map(|i| bit(a, i, rest)))
                                    .collect();
                                g(&p)
                            })
                            .sum(),
                    );
                }
            }
            row
        })
        .collect();
    rank(rows)
}

#[test]
fn product_masks_have_full_rank_and_libra_does_not() {
    let mut rng = StdRng::seed_from_u64(3);
    // Stage and inner masks: degree 2, `E = 2`.
    for k in 1..=8 {
        assert_eq!(cfw_rank(k, 2, &mut rng), 1 + 2 * k, "stage mask, k = {k}");
    }
    // Outer mask: degree 5, `E = 5`, up to the tracer's 16 variables.
    for k in [1, 2, 3, 5, 8, 16] {
        assert_eq!(cfw_rank(k, 5, &mut rng), 1 + 5 * k, "outer mask, k = {k}");
    }
    // The control: Libra's mask leaks over a binary field.
    for k in 2..=6 {
        let r = libra_rank(k, 2, &mut rng);
        eprintln!("Libra, k = {k}: rank {r} of {}", 1 + 2 * k);
        assert!(
            r < 1 + 2 * k,
            "Libra-style mask unexpectedly full rank at k = {k}"
        );
    }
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

/// The values a verifier sees, one per name: the low coordinate of each.
fn revealed(p: &DProof) -> Vec<K> {
    let r = &p.reduction;
    let io = &p.iopp;
    let c0 = |x: EF| x.coefficients()[0];
    let leaf1 = &io.switches[0].opening.leaves[0];
    let leaf2 = &io.last.base.opening.leaves[0];
    vec![
        c0(r.outer_mask_sum),
        c0(r.outer[0][0]),
        c0(r.outer[r.outer.len() - 1][4]),
        c0(r.values[0]),
        c0(r.values[2]),
        c0(r.inner_mask_sum),
        c0(r.inner[0][0]),
        c0(r.inner[r.inner.len() - 1][1]),
        c0(p.columns[0]),
        c0(p.columns[63]),
        c0(io.switches[0].sumcheck.mask_sum),
        c0(io.switches[0].sumcheck.rounds[0][0]),
        c0(io.switches[0].sumcheck.rounds[3][1]),
        c0(io.switches[0].answer),
        leaf1[0],
        leaf1[15],
        leaf1[16],
        c0(io.last.sumcheck.mask_sum),
        c0(io.last.sumcheck.rounds[1][1]),
        c0(io.last.base.masked_value),
        c0(io.last.base.disclosure[0]),
        c0(io.last.base.disclosure[io.last.base.disclosure.len() - 1]),
        leaf2[0],
        leaf2[12],
    ]
}

const NAMES: [&str; 24] = [
    "µ̃",
    "outer round 1 h_0",
    "outer last round h_5",
    "v_A",
    "v_C",
    "µ̃_in",
    "inner round 1 h_0",
    "inner last round h_2",
    "ŝ_0",
    "ŝ_63",
    "µ̃_1",
    "stage 1 round 1 h_0",
    "stage 1 round 4 h_2",
    "y_1",
    "oracle 1 opened row 0",
    "oracle 1 opened row 15",
    "oracle 1 salt",
    "µ̃_2",
    "stage 2 round 2 h_2",
    "μ_⋆",
    "disclosed first",
    "disclosed last",
    "oracle 2 opened row 0 (coordinate 0)",
    "oracle 2 salt",
];

/// 1,000 proofs of each of two witnesses (blocks `[1; 64]` and `[2; 64]`):
/// the low 4 bits of each revealed value in 16 buckets, uniform for each
/// witness and the same for both (χ², 15 degrees of freedom, critical value
/// 44.26 at p = 10⁻⁴, so that the 72 tests together rarely fail by chance).
/// Prover B and C use 4,000 proofs; 1,000 keep the test near a minute.
#[test]
#[ignore = "release: 2 000 proofs; run once per change of the ZK layer"]
fn revealed_values_are_uniform() {
    const PROOFS: u64 = 1000;
    const THREADS: u64 = 4;
    const CRITICAL: f64 = 44.26;
    let tracer = Tracer::new_unchecked(pq_prover_d::config::DParams::test()).unwrap();
    let config = &tracer.config;
    let histograms = |block: [u8; 64]| {
        let hash = *blake3::hash(&block).as_bytes();
        let (publics, witness) = Tracer::assignment(&hash, &block);
        let per: Vec<Vec<Vec<u64>>> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..THREADS)
                .map(|th| {
                    let (publics, witness) = (&publics, &witness);
                    s.spawn(move || {
                        let mut h = vec![vec![0u64; 16]; NAMES.len()];
                        for i in (th..PROOFS).step_by(THREADS as usize) {
                            let mut e = [0u8; 32];
                            e[..8].copy_from_slice(&i.to_le_bytes());
                            e[8] = block[0];
                            let bytes = config
                                .prove_with_entropy(publics, witness, &[0; 32], || Ok(e))
                                .unwrap()
                                .bytes;
                            let p = DProof::from_bytes(config.dims(), &bytes).unwrap();
                            for (hist, v) in h.iter_mut().zip(revealed(&p)) {
                                hist[(v.to_bits() & 15) as usize] += 1;
                            }
                        }
                        h
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        (0..NAMES.len())
            .map(|n| {
                (0..16)
                    .map(|b| per.iter().map(|h| h[n][b]).sum())
                    .collect::<Vec<u64>>()
            })
            .collect::<Vec<_>>()
    };
    let (ha, hb) = (histograms([1; 64]), histograms([2; 64]));
    let mut bad = Vec::new();
    for (name, (x, y)) in NAMES.iter().zip(ha.iter().zip(&hb)) {
        let (ua, ub, two) = (chi2_uniform(x), chi2_uniform(y), chi2_two(x, y));
        println!("{name}: χ² {ua:.1} / {ub:.1} uniform, {two:.1} between");
        if ua >= CRITICAL || ub >= CRITICAL || two >= CRITICAL {
            bad.push(*name);
        }
    }
    assert!(bad.is_empty(), "not uniform or witness-dependent: {bad:?}");
}
