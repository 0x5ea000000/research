//! A2's zero knowledge (spec §13.6, *Zero knowledge*), on the six suites.
//! That the masks, the randomizer and the salts come from their own
//! generators, fresh in each proof, is in `tests/prove.rs`.
//!
//! - `fri_is_a_function_of_the_batched_codeword`: everything FRI sends (its
//!   caps, witnesses, final polynomial and layer openings) is what Plonky3's
//!   `prove_fri` sends, run alone on three inputs: the batched codeword `f`,
//!   computed here from its definition (the committed rows and the opened
//!   values), the transcript at the opening, rebuilt from the proof, and the
//!   generator of the layers' salts (fork 6). Nothing else of the attempt
//!   enters it, and each of the three does.
//! - `unmasked_trace_shows_the_trace`: a prover that draws zero masks for
//!   the main trace. Its proof verifies (the masks are no soundness matter)
//!   and opens rows of the trace's own low-degree extension; an honest
//!   proof opens none.
//! - `masks_differ_between_proofs`: two proofs of one statement and witness
//!   with different entropy. Their challenges differ, so their openings
//!   would differ without any mask: the test compares the random parts
//!   alone (`Z_H·r` in a main or LogUp column, `X^k̂·t_i − t_{i−1}` in
//!   quotient chunk `i`, the whole of a randomizer column), both at the
//!   points that either proof opens. They differ in every column at every
//!   such point, and no coefficient of a mask or of the randomizer is the
//!   same in the two; with the same entropy, and on the main trace of two
//!   provers without masks there, they are equal.
//! - `opened_values_are_uniform` (release, ignored by default): over 4 000
//!   proofs each of two witnesses of the gate circuit, the opened values,
//!   FRI's first sibling value and the final polynomial are uniform and do
//!   not tell the witnesses apart (χ²). The same statistic catches a prover
//!   without masks on the main trace.

mod common;

use std::collections::BTreeSet;
use std::marker::PhantomData;

use common::{Gl3, Instance, Kb5, entropy, for_each_suite, gate, hash, params};
use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{ExtensionMmcs, OpenedValues};
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_fri::prover::prove_fri;
use p3_fri::{
    FriParameters, PcsProverTranscript, PcsShape, TwoAdicFriFolding, TwoAdicFriFoldingForMmcs,
};
use p3_matrix::Matrix;
use p3_matrix::bitrev::BitReversibleMatrix;
use p3_matrix::dense::RowMajorMatrix;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover::{ProofChallenger, ProofCompression, ProofLeafHasher, ProofRng};
use pq_prover_a2::decode::decode;
use pq_prover_a2::encode::{A2Proof, LayerOpening};
use pq_prover_a2::testing::{Cheat, Draws, Faults};
use pq_prover_a2::{A2Config, A2Mmcs, GlA2Config, KbA2Config, quotient};

/// The reversal of the low `bits` bits of `i`.
fn reversed(i: usize, bits: usize) -> usize {
    (0..bits).fold(0, |acc, b| acc | ((i >> b) & 1) << (bits - 1 - b))
}

/// χ² of `counts` against the uniform distribution.
fn chi2_uniform(counts: &[u64]) -> f64 {
    let e = counts.iter().sum::<u64>() as f64 / counts.len() as f64;
    counts.iter().map(|&c| (c as f64 - e).powi(2) / e).sum()
}

/// Two-sample χ² (equal sample sizes).
fn chi2_two(a: &[u64], b: &[u64]) -> f64 {
    a.iter()
        .zip(b)
        .filter(|(x, y)| **x + **y > 0)
        .map(|(&x, &y)| (x as f64 - y as f64).powi(2) / (x + y) as f64)
        .sum()
}

/// What FRI sends, but for the input openings.
#[derive(Debug, PartialEq)]
struct FriMessages<F, EF, const D: usize> {
    batch_witness: F,
    layer_caps: Vec<Vec<[F; D]>>,
    commit_witnesses: Vec<F>,
    final_poly: Vec<EF>,
    query_witness: F,
    layer_openings: Vec<LayerOpening<F, EF, D>>,
}

macro_rules! suite_tests {
    ($m:ident, $s:ident, $cfg:ident, $d:literal, $ef:ty, $ef2:ty, $s2:ident) => {
        mod $m {
            use super::*;

            type S = $s;
            type F = <S as Suite>::F;
            type EF = $ef;
            const W: usize = <S as Suite>::WIDTH;
            const SALT: usize = pq_prover::salt_elems::<S>();
            type Cfg = $cfg<S, EF>;
            type Mmcs = A2Mmcs<S, W, $d, SALT>;
            type Duplex = ProofChallenger<S, W, $d>;

            /// A released first attempt, with what a replay reads.
            struct Run {
                proof: A2Proof<F, EF, $d>,
                bytes: Vec<u8>,
                draws: Draws<F>,
                /// The duplex at the opening, rebuilt from the proof.
                before: Duplex,
                zeta: EF,
            }

            fn config(inst: &Instance<S>) -> Cfg {
                A2Config::new(inst.id, (inst.circuit)(), params::<S, EF>()).expect("accepted")
            }

            fn run(
                cfg: &Cfg,
                key: &pq_prover_a2::A2Key<F, $d>,
                inst: &Instance<S>,
                seed: u64,
                cheat: Option<Cheat>,
            ) -> Run {
                let faults = Faults {
                    cheat,
                    ..Faults::default()
                };
                let (proven, mut draws) = cfg
                    .prove_traced(
                        key,
                        &inst.publics,
                        &inst.witness,
                        &[],
                        entropy(seed),
                        &faults,
                    )
                    .expect("prove");
                assert_eq!(proven.attempts, 1);
                let proof = decode::<S, EF, $d>(&proven.bytes, &cfg.proof_shape()).expect("decode");

                // The transcript of §13.6, steps 1–8, on the proof's messages.
                let grinding = &cfg.params().grinding;
                let mut duplex = Duplex::new(&cfg.binding(key, &[]).expect("binding"));
                for &x in &inst.publics {
                    duplex.observe(x);
                }
                if let Some(prep) = &key.prep {
                    duplex.observe(&prep.cap);
                }
                let absorb = |duplex: &mut Duplex, cap: &[[F; $d]]| {
                    cap.iter().for_each(|&root| duplex.observe(root));
                };
                absorb(&mut duplex, &proof.main_cap);
                assert!(duplex.check_witness(grinding.lookup, proof.lookup_witness));
                if let Some(cap) = &proof.logup_cap {
                    let _: [EF; 2] = [
                        duplex.sample_algebra_element(),
                        duplex.sample_algebra_element(),
                    ];
                    absorb(&mut duplex, cap);
                }
                let _: EF = duplex.sample_algebra_element();
                absorb(&mut duplex, &proof.quotient_cap);
                assert!(duplex.check_witness(grinding.ood, proof.ood_witness));
                let zeta = duplex.sample_algebra_element();
                Run {
                    proof,
                    bytes: proven.bytes,
                    draws: draws.remove(0),
                    before: duplex,
                    zeta,
                }
            }

            /// The opened values as Plonky3 groups them: one matrix a tree.
            fn opened(run: &Run) -> OpenedValues<EF> {
                run.proof.opened.iter().map(|t| vec![t.clone()]).collect()
            }

            /// FRI's parameters with the layers' salts drawn from `salts`.
            fn fri_params(
                cfg: &Cfg,
                salts: ProofRng<S>,
            ) -> FriParameters<ExtensionMmcs<F, EF, Mmcs>> {
                let p = cfg.params();
                FriParameters {
                    log_blowup: p.log_blowup,
                    log_final_poly_len: p.log_final_len,
                    max_log_arity: p.log_arity,
                    num_queries: p.num_queries,
                    batch_proof_of_work_bits: p.grinding.batch,
                    commit_proof_of_work_bits: p.grinding.commit_per_round,
                    query_proof_of_work_bits: p.grinding.query,
                    mmcs: ExtensionMmcs::new(mmcs(cfg, salts)),
                }
            }

            fn mmcs(cfg: &Cfg, salts: ProofRng<S>) -> Mmcs {
                Mmcs::new(
                    ProofLeafHasher::new(),
                    ProofCompression::new(),
                    cfg.params().cap_height,
                    salts,
                )
            }

            fn no_salts() -> ProofRng<S> {
                ProofRng::hedge(&[])
            }

            /// `f = Σ_n α^n·(c_n(ζ_n) − c_n(X))/(ζ_n − X)` on `K`, in the
            /// committed (bit-reversed) order, from the committed rows and
            /// the opened values; `α` from the transcript `before`.
            fn codeword(cfg: &Cfg, run: &Run) -> Vec<EF> {
                let opened = opened(run);
                let shape = PcsShape::from_opened_values(&fri_params(cfg, no_salts()), &opened);
                let mut duplex = run.before.clone();
                let mut t = PcsProverTranscript::<_, F, EF>::new(&mut duplex, shape);
                t.claimed_openings(&opened);
                let (alpha, _) = t.batch_phase();
                t.abort();
                drop(t);

                let dims = cfg.dims();
                let next = run.zeta * F::two_adic_generator(dims.log_h);
                let omega = F::two_adic_generator(dims.log_lde);
                assert_eq!(run.draws.committed.len(), run.proof.opened.len());
                (0..1usize << dims.log_lde)
                    .map(|row| {
                        let x = F::GENERATOR * omega.exp_u64(reversed(row, dims.log_lde) as u64);
                        let mut weight = EF::ONE;
                        let mut sum = EF::ZERO;
                        for (matrix, points) in run.draws.committed.iter().zip(&run.proof.opened) {
                            let cells = matrix.row_slice(row).expect("a row");
                            for (point, values) in [run.zeta, next].into_iter().zip(points) {
                                let inverse = (point - x).inverse();
                                for (&at_point, &at_x) in values.iter().zip(cells.iter()) {
                                    sum += weight * (at_point - at_x) * inverse;
                                    weight *= alpha;
                                }
                            }
                        }
                        sum
                    })
                    .collect()
            }

            /// `prove_fri` alone on the codeword `f`, the transcript `before`
            /// the opening and the generator `salts`.
            fn fri(
                cfg: &Cfg,
                f: Vec<EF>,
                before: &Duplex,
                opened: &OpenedValues<EF>,
                salts: ProofRng<S>,
            ) -> FriMessages<F, EF, $d> {
                let params = fri_params(cfg, salts);
                let mut duplex = before.clone();
                let shape = PcsShape::from_opened_values(&params, opened);
                let mut t = PcsProverTranscript::<_, F, EF>::new(&mut duplex, shape);
                t.claimed_openings(opened);
                let batch_witness = t.batch_phase().1.unwrap_or(F::ZERO);
                let folding: TwoAdicFriFoldingForMmcs<F, Mmcs> = TwoAdicFriFolding(PhantomData);
                let proof = t
                    .delegate(|duplex| {
                        prove_fri(
                            &folding,
                            &params,
                            vec![f],
                            duplex,
                            cfg.dims().log_lde,
                            &[],
                            &mmcs(cfg, no_salts()),
                            batch_witness,
                        )
                    })
                    .expect("FRI");
                t.finish();
                FriMessages {
                    batch_witness,
                    layer_caps: proof
                        .commit_phase_commits
                        .iter()
                        .map(|cap| cap.roots().to_vec())
                        .collect(),
                    commit_witnesses: proof.commit_pow_witnesses,
                    final_poly: proof.final_poly,
                    query_witness: proof.query_pow_witness,
                    layer_openings: proof
                        .commit_phase_openings
                        .into_iter()
                        .map(|step| LayerOpening {
                            values: step.sibling_values,
                            salts: step.opening_proof.0.into_iter().flatten().collect(),
                            siblings: step.opening_proof.1.sibling_hashes,
                        })
                        .collect(),
                }
            }

            fn sent(proof: &A2Proof<F, EF, $d>) -> FriMessages<F, EF, $d> {
                FriMessages {
                    batch_witness: proof.batch_witness,
                    layer_caps: proof.layer_caps.clone(),
                    commit_witnesses: proof.commit_witnesses.clone(),
                    final_poly: proof.final_poly.clone(),
                    query_witness: proof.query_witness,
                    layer_openings: proof.layer_openings.clone(),
                }
            }

            #[test]
            fn fri_is_a_function_of_the_batched_codeword() {
                let (a, b) = (gate::<S>(3), gate::<S>(5));
                let cfg = config(&a);
                let key = cfg.setup();
                // Fork 6 of the first attempt.
                let layer_salts = |inst: &Instance<S>, seed: u64| {
                    let binding = cfg.binding(&key, &[]).expect("binding");
                    let e = entropy(seed)().expect("entropy");
                    let mut root =
                        ProofRng::<S>::attempt_root(&binding, 0, &inst.publics, &inst.witness, &e);
                    let mut fork = || ProofRng::bulk_from_rng(&mut root, cfg.bulk_rng());
                    for _ in 0..5 {
                        fork();
                    }
                    fork()
                };
                let (ra, rb) = (run(&cfg, &key, &a, 1, None), run(&cfg, &key, &b, 2, None));
                let (fa, fb) = (codeword(&cfg, &ra), codeword(&cfg, &rb));
                let (oa, ob) = (opened(&ra), opened(&rb));
                let alone = fri(&cfg, fa.clone(), &ra.before, &oa, layer_salts(&a, 1));
                assert!(alone == sent(&ra.proof), "{}: the first witness", S::NAME);
                let alone = fri(&cfg, fb.clone(), &rb.before, &ob, layer_salts(&b, 2));
                assert!(alone == sent(&rb.proof), "{}: the second witness", S::NAME);
                for (what, other) in [
                    (
                        "codeword",
                        fri(&cfg, fb, &ra.before, &oa, layer_salts(&a, 1)),
                    ),
                    (
                        "transcript",
                        fri(&cfg, fa.clone(), &rb.before, &oa, layer_salts(&a, 1)),
                    ),
                    ("salts", fri(&cfg, fa, &ra.before, &oa, layer_salts(&b, 2))),
                ] {
                    assert!(other != sent(&ra.proof), "{}: another {what}", S::NAME);
                }
            }

            /// The unmasked main trace's rows on `K`, in the committed order.
            fn unmasked_rows(cfg: &Cfg, inst: &Instance<S>) -> RowMajorMatrix<F> {
                let dft = Default::default();
                let trace = (inst.circuit)()
                    .trace(&inst.publics, &inst.witness)
                    .expect("trace");
                let coefficients = quotient::coefficients(&dft, trace.main);
                let log_lde = cfg.dims().log_lde;
                let rows = quotient::on_coset(&dft, &coefficients, log_lde);
                let width = rows.width();
                let values = (0..1 << log_lde)
                    .flat_map(|r| {
                        rows.row_slice(reversed(r, log_lde))
                            .expect("a row")
                            .to_vec()
                    })
                    .collect();
                RowMajorMatrix::new(values, width)
            }

            /// The position of the main tree among the opened trees.
            fn main_tree(run: &Run) -> usize {
                run.proof.opened.len() - 2 - usize::from(run.proof.logup_cap.is_some())
            }

            #[test]
            fn unmasked_trace_shows_the_trace() {
                let inst = hash::<S>();
                let cfg = config(&inst);
                let key = cfg.setup();
                let raw = unmasked_rows(&cfg, &inst);
                let shown = |run: &Run| {
                    let rows = &run.proof.input_openings[main_tree(run)].rows;
                    let shown = rows
                        .iter()
                        .filter(|row| raw.row_slices().any(|r| r == &row[..]))
                        .count();
                    (shown, rows.len())
                };
                let honest = run(&cfg, &key, &inst, 1, None);
                assert_eq!(shown(&honest).0, 0, "{}: an unmasked row", S::NAME);
                let unmasked = run(&cfg, &key, &inst, 1, Some(Cheat::UnmaskedTrace));
                let (rows, queries) = shown(&unmasked);
                assert_eq!(rows, queries, "{}: every row is the trace's", S::NAME);
                cfg.verify(&key.verifier_key(), &inst.publics, &[], &unmasked.bytes)
                    .expect("the masks are no soundness matter");
            }

            /// A private tree's polynomials (coefficients, `T` rows) and what
            /// the masks and the randomizer contribute to them.
            struct Parts {
                committed: RowMajorMatrix<F>,
                random: RowMajorMatrix<F>,
                /// The coefficients drawn, per column: of its mask, or the
                /// whole randomizer column.
                drawn: Vec<Vec<F>>,
            }

            /// The main, LogUp and quotient trees' parts, read off the
            /// committed rows: `r` is the coefficients of `w + Z_H·r` from
            /// `X^|H|` on, `t_i` those of chunk `i < d − 1` from `X^k̂` on.
            fn parts(cfg: &Cfg, run: &Run) -> Vec<Parts> {
                let dims = cfg.dims();
                let chunks = dims.chunks * <EF as BasedVectorSpace<F>>::DIMENSION;
                let trees = &run.draws.committed[main_tree(run)..];
                trees
                    .iter()
                    .enumerate()
                    .map(|(tree, rows)| {
                        let w = rows.width();
                        let rows = rows.clone().bit_reverse_rows().to_row_major_matrix();
                        let mut committed =
                            Radix2DitParallel::default().coset_idft_batch(rows, F::GENERATOR);
                        committed.values.truncate(w << dims.log_degree);
                        let c = &committed.values;
                        let mut random = F::zero_vec(c.len());
                        let mut drawn = vec![Vec::new(); w];
                        // Coefficient `from + j` of column `col` is the mask's
                        // `j`-th, subtracted from coefficient `j` of column
                        // `col + shift`.
                        let mut masks = |from: usize, degree, columns, shift| {
                            for j in 0..degree {
                                for col in 0..columns {
                                    let mask = c[(from + j) * w + col];
                                    drawn[col].push(mask);
                                    random[(from + j) * w + col] += mask;
                                    random[j * w + col + shift] -= mask;
                                }
                            }
                        };
                        if tree + 1 < trees.len() {
                            masks(1 << dims.log_h, dims.trace_mask, w, 0);
                        } else {
                            let k = w - chunks;
                            masks(dims.chunk_span, dims.quotient_mask, chunks - k, k);
                            for (to, from) in random.chunks_mut(w).zip(c.chunks(w)) {
                                to[chunks..].copy_from_slice(&from[chunks..]);
                                for col in chunks..w {
                                    drawn[col].push(from[col]);
                                }
                            }
                        }
                        Parts {
                            random: RowMajorMatrix::new(random, w),
                            committed,
                            drawn,
                        }
                    })
                    .collect()
            }

            /// The columns, named, whose random part is the same in `a` and
            /// in `b` at a point that `a` opens, or that drew the same
            /// coefficient at the same place in both. Checks that `a`'s
            /// opened values are its committed polynomials' at these points.
            fn repeated(cfg: &Cfg, a: &Run, b: &Run) -> BTreeSet<(&'static str, usize)> {
                let dims = cfg.dims();
                let dft = Default::default();
                let on_lde = |m| quotient::on_coset(&dft, m, dims.log_lde);
                let chunks = dims.chunks * <EF as BasedVectorSpace<F>>::DIMENSION;
                let (pa, pb) = (parts(cfg, a), parts(cfg, b));
                let names = ["main", "LogUp", "quotient"];
                assert_eq!(pa.len(), names.len());
                let main = main_tree(a);
                // The queries, as rows of the committed order: the
                // randomizer tells the quotient tree's rows apart.
                let last = a.proof.opened.len() - 1;
                let queries: Vec<usize> = a.proof.input_openings[last]
                    .rows
                    .iter()
                    .map(|row| {
                        a.draws.committed[last]
                            .row_slices()
                            .position(|r| r == &row[..])
                            .expect("a committed row")
                    })
                    .collect();
                let next = a.zeta * F::two_adic_generator(dims.log_h);
                let mut repeated = BTreeSet::new();
                for (tree, (pa, pb)) in pa.iter().zip(&pb).enumerate() {
                    let name = |col: usize| match names[tree] {
                        "quotient" if col >= chunks => ("randomizer", col - chunks),
                        name => (name, col),
                    };
                    for (col, (x, y)) in pa.drawn.iter().zip(&pb.drawn).enumerate() {
                        assert_eq!(x.len(), y.len());
                        if x.iter().zip(y).any(|(x, y)| x == y) {
                            repeated.insert(name(col));
                        }
                    }
                    let mut compare = |x: &[EF], y: &[EF]| {
                        assert_eq!(x.len(), y.len());
                        repeated.extend((0..x.len()).filter(|&col| x[col] == y[col]).map(name));
                    };
                    let opened = &a.proof.opened[main + tree];
                    assert_eq!(opened.len(), if main + tree == last { 1 } else { 2 });
                    for (values, point) in opened.iter().zip([a.zeta, next]) {
                        let powers: Vec<EF> = point.powers().take(1 << dims.log_degree).collect();
                        assert!(*values == pa.committed.columnwise_dot_product(&powers));
                        compare(
                            &pa.random.columnwise_dot_product(&powers),
                            &pb.random.columnwise_dot_product(&powers),
                        );
                    }
                    let rows = &a.proof.input_openings[main + tree].rows;
                    let [committed, ra, rb] = [&pa.committed, &pa.random, &pb.random].map(on_lde);
                    for (row, &query) in rows.iter().zip(&queries) {
                        let at = |m: &RowMajorMatrix<F>| -> Vec<EF> {
                            let row = m.row_slice(reversed(query, dims.log_lde)).expect("a row");
                            row.iter().map(|&v| EF::from(v)).collect()
                        };
                        let row: Vec<EF> = row.iter().map(|&v| EF::from(v)).collect();
                        assert!(row == at(&committed));
                        compare(&at(&ra), &at(&rb));
                    }
                }
                repeated
            }

            /// The hash circuit has two quotient chunks, hence one mask
            /// `t_0` and no middle chunk, which would hold two.
            #[test]
            fn masks_differ_between_proofs() {
                let inst = hash::<S>();
                let cfg = config(&inst);
                let key = cfg.setup();
                let dims = cfg.dims();
                let k = <EF as BasedVectorSpace<F>>::DIMENSION;
                assert!(
                    dims.logup_width > 0 && dims.chunks > 1,
                    "every kind of mask"
                );
                let columns = |name, n: usize| (0..n).map(move |col| (name, col));
                let main: BTreeSet<_> = columns("main", dims.main_width).collect();

                let a = run(&cfg, &key, &inst, 1, None);
                let b = run(&cfg, &key, &inst, 2, None);
                for (x, y) in [(&a, &b), (&b, &a)] {
                    let same = repeated(&cfg, x, y);
                    assert!(same.is_empty(), "{}: repeated: {same:?}", S::NAME);
                }

                // The same entropy: the same proof, every column repeated.
                let again = run(&cfg, &key, &inst, 1, None);
                assert!(a.proof == again.proof && a.bytes == again.bytes);
                let mut all = main.clone();
                all.extend(columns("LogUp", dims.logup_width));
                all.extend(columns("quotient", dims.chunks * k));
                all.extend(columns("randomizer", k));
                assert!(repeated(&cfg, &a, &again) == all, "{}: all", S::NAME);

                // Different entropy, the same (zero) masks on the main trace:
                // its columns alone repeat, though the openings are at other
                // points.
                let cheat = Some(Cheat::UnmaskedTrace);
                let a = run(&cfg, &key, &inst, 1, cheat);
                let b = run(&cfg, &key, &inst, 2, cheat);
                assert_ne!(a.zeta, b.zeta);
                assert!(repeated(&cfg, &a, &b) == main, "{}: main", S::NAME);
            }

            #[test]
            #[ignore = "8 000 proofs a suite: release builds, run on demand"]
            fn opened_values_are_uniform() {
                const PROOFS: u64 = 4000;
                const BUCKETS: usize = 16;
                // χ² with 15 degrees of freedom: P[χ² > 56.5] = 10⁻⁶, for the
                // few thousand statistics of the six suites together.
                const CRITICAL: f64 = 56.5;
                let k = <EF as BasedVectorSpace<F>>::DIMENSION;
                let (a, b) = (gate::<S>(3), gate::<S>(5));
                let cfg = config(&a);
                let key = cfg.setup();
                let w = cfg.dims().main_width;
                let randomizer = cfg.dims().chunks * k;
                let bucket = |x: F| (x.as_canonical_u64() % BUCKETS as u64) as usize;
                let first = |x: EF| x.as_basis_coefficients_slice()[0];
                let names: Vec<String> = ["at ζ", "at a query", "at a query, less the trace's"]
                    .iter()
                    .flat_map(|at| (0..w).map(move |c| format!("column {c} {at}")))
                    .chain(
                        [
                            "chunk 0 at ζ",
                            "chunk 0 at a query",
                            "the randomizer at ζ",
                            "the randomizer at a query",
                            "FRI's first sibling value",
                            "the final polynomial's first coefficient",
                        ]
                        .map(String::from),
                    )
                    .collect();
                // The low 4 bits of (coordinate 0 of) each value.
                let histograms = |inst: &Instance<S>, seed: u64, proofs, cheat| {
                    let raw = unmasked_rows(&cfg, inst);
                    let mut h = vec![vec![0u64; BUCKETS]; names.len()];
                    for i in 0..proofs {
                        let run = run(&cfg, &key, inst, seed + i, cheat);
                        let (main, p) = (main_tree(&run), &run.proof);
                        let last = p.opened.len() - 1;
                        let row = &p.input_openings[main].rows[0];
                        let index = run.draws.committed[main]
                            .row_slices()
                            .position(|r| r == &row[..])
                            .expect("a committed row");
                        let raw = raw.row_slice(index).expect("a row");
                        let quotient = &p.input_openings[last].rows[0];
                        let at_zeta = &p.opened[last][0];
                        let mut values: Vec<F> =
                            p.opened[main][0].iter().map(|&v| first(v)).collect();
                        values.extend(row);
                        values.extend(row.iter().zip(raw.iter()).map(|(&x, &y)| x - y));
                        values.extend([
                            first(at_zeta[0]),
                            quotient[0],
                            first(at_zeta[randomizer]),
                            quotient[randomizer],
                            first(p.layer_openings[0].values[0][0]),
                            first(p.final_poly[0]),
                        ]);
                        assert_eq!(values.len(), names.len());
                        for (hist, &v) in h.iter_mut().zip(&values) {
                            hist[bucket(v)] += 1;
                        }
                    }
                    h
                };
                let ha = histograms(&a, 1 << 32, PROOFS, None);
                let hb = histograms(&b, 2 << 32, PROOFS, None);
                let mut largest = 0f64;
                for (name, (x, y)) in names.iter().zip(ha.iter().zip(&hb)) {
                    let (ua, ub, two) = (chi2_uniform(x), chi2_uniform(y), chi2_two(x, y));
                    largest = largest.max(ua).max(ub).max(two);
                    assert!(
                        ua < CRITICAL && ub < CRITICAL,
                        "{} {name}: not uniform, χ² {ua:.1} / {ub:.1}",
                        S::NAME
                    );
                    assert!(
                        two < CRITICAL,
                        "{} {name}: the witnesses differ, χ² {two:.1}",
                        S::NAME
                    );
                }
                println!(
                    "{}: {} statistics, the largest χ² {largest:.1}",
                    S::NAME,
                    3 * names.len()
                );
                // The control: without masks, the main columns less the
                // trace's are zero.
                let h = histograms(&a, 3 << 32, 200, Some(Cheat::UnmaskedTrace));
                for c in 0..w {
                    assert!(chi2_uniform(&h[2 * w + c]) > CRITICAL);
                }
            }
        }
    };
}

for_each_suite!(suite_tests);
