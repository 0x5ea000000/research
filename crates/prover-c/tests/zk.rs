//! Zero knowledge of prover C (spec §14.6, *Zero knowledge*, and *What is
//! CFW's and what is C's own*): a simulator that never sees a witness,
//! the distributions of the messages it writes against the prover's, and the
//! freshness of what an attempt draws.
//!
//! Every test here fixes the honest verifier's randomness
//! (`CConfig::prove_programmed`, `simulate`, `verify_programmed`), which is
//! what honest-verifier zero knowledge is stated for: a message's
//! distribution is then the prover's randomness alone, and a mask set to
//! zero leaves a message that the witness and the challenges decide, which a
//! distribution over the entropy catches. Every proof of every test, real or
//! simulated, is put to the real verifier on those challenges.
//!
//! - `real_and_simulated_agree`: per class of message, the histograms of a
//!   few hundred real proofs and of as many simulated ones are uniform and
//!   agree (χ²); and the affine hulls of all the messages of the two sets
//!   are the same, which no χ² of single coordinates can see.
//! - `two_witnesses_agree`: the same two instruments on two witnesses of one
//!   public input.
//! - `fresh_between_proofs_and_attempts`: no mask, seed, pad, base-case row
//!   or salt is drawn twice between the stages of one attempt, between an
//!   attempt and its restart, or between two proofs.
//! - `a_zeroed_class_is_caught`: with one class of the prover's randomness
//!   set to zero, one at a time, which of the instruments above fails. It
//!   prints the table and is the evidence that the tests can fail.
//!
//! What these tests do **not** show (spec §14.6, *What is CFW's and what is
//! C's own*): Theorem 12.2's proof is a sketch, the base-field first oracle
//! and the non-interactive compilation stay proof obligations, and so does
//! the hiding of a salted Merkle tree — the caps and the sibling digests are
//! left out of every comparison here, the simulator committing uniform
//! leaves where the prover commits a codeword's.
//!
//! The parameters are taken by hand and grind nowhere; no security claim is
//! made on them.

mod common;

use std::collections::HashMap;

use common::{params, random, rng};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::{Circuit, CircuitBuilder};
use pq_primitives::{GlP2, KbP2, Suite};
use pq_prover::{ProofRng, StatementId};
use pq_prover_b::field::{BExt, Gl3, Kb5};
use pq_prover_b::merkle::MultiOpening;
use pq_prover_c::config::{Dims, PowSites};
use pq_prover_c::mask::StageMask;
use pq_prover_c::rng::{Forks, draw};
use pq_prover_c::testing::{Faults, MASK_CLASSES, MaskClass};
use pq_prover_c::{CConfig, CParams, CProof};
use rand::rngs::StdRng;

/// The statement of the test circuit: no byte input.
const STATEMENT: StatementId = StatementId::new("logos-pq/test/pair/v1", &[]);

/// The buckets of a histogram: the low four bits of a base element.
const BUCKETS: usize = 16;

/// χ² with 15 degrees of freedom: `P[χ² > 68.03] = 10⁻⁸`, for a histogram
/// against the uniform distribution and for two histograms of equal size
/// against each other. Every comparison of this file uses this one threshold
/// and there are fewer than 1 000 of them, so its false-alarm probability is
/// below `10⁻⁵`; and since every seed here is fixed, no run differs from
/// another.
const CRITICAL: f64 = 68.03;

/// Proofs beyond the hull's dimension: the hull of a few hundred proofs is
/// then the whole affine space the messages reach, with probability at least
/// `1 − |F|^{-32}`.
const SPARE: usize = 32;

/// `x·y = p_0` and `x + y = p_1`, with a byte check on `x`: `(3, 4)` and
/// `(4, 3)` are two witnesses of one public input, and they differ in every
/// variable, the byte check's bits included.
fn pair_circuit<S: AirSuite>() -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let x = b.witness();
    let y = b.witness();
    let product = b.mul(x, y);
    b.assert_eq(product, publics[0]);
    let sum = b.add(x, y);
    b.assert_eq(sum, publics[1]);
    b.range_byte(x);
    b.build()
}

/// Parameters that grind nowhere, so that a test can give every challenge in
/// advance: a proof of work is a function of the duplex's state, which those
/// challenges replace.
fn zk_params<F: PrimeField64>(
    k: usize,
    log_witness: usize,
    foldings: &[usize],
    queries: &[usize],
    log_blowup: usize,
) -> CParams {
    let mut p = params::<F>(k, log_witness, foldings, queries, log_blowup);
    p.pow = PowSites::default();
    p.cap_height = 1;
    p
}

/// One instance to measure: the configuration, the public values, two
/// witnesses of them, and the honest verifier's randomness.
struct Case<S: AirSuite, EF> {
    name: String,
    cfg: CConfig<S, EF>,
    publics: Vec<S::F>,
    witnesses: [Vec<S::F>; 2],
    /// The challenges, every sample of the transcript in draw order.
    challenges: Vec<S::F>,
    /// The leaves those challenges open, stage by stage.
    leaves: Vec<Vec<usize>>,
}

impl<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>> Case<S, EF> {
    /// `stages` stages, the first folding every variable but
    /// `log_witness − foldings[0]`, with the queries `queries`.
    fn new(foldings: &[usize], queries: &[usize], log_blowup: usize) -> Self {
        let circuit = pair_circuit::<S>();
        let log_witness = circuit.r1cs().log_witness();
        let params = zk_params::<S::F>(EF::DIMENSION, log_witness, foldings, queries, log_blowup);
        let cfg = CConfig::<S, EF>::new(STATEMENT, &circuit, params).expect("legal");
        let f = S::F::from_u64;
        let (challenges, leaves) = challenges::<S, EF>(cfg.dims(), &mut rng(1));
        Self {
            name: format!("{} {:?}", S::NAME, foldings),
            cfg,
            publics: vec![f(12), f(7)],
            witnesses: [vec![f(3), f(4)], vec![f(4), f(3)]],
            challenges,
            leaves,
        }
    }

    /// A query count three above what a row of the first oracle holds besides
    /// its seed (`2k + a_1`, the main block being the witness, which the case
    /// fixes): only then can the affine hull of one row's opened values fall
    /// when its seed goes.
    fn first_queries(log_witness: usize, fold: usize, k: usize) -> usize {
        let aux = (k * (5 * log_witness + 13)).div_ceil(1 << fold);
        2 * k + aux + 3
    }

    fn dims(&self) -> &Dims {
        self.cfg.dims()
    }

    /// A real proof of `witness`, with the faults `faults`, and the verifier's
    /// verdict on it.
    fn prove(&self, witness: &[S::F], seed: u64, i: u64, faults: &Faults) -> Vec<u8> {
        let proven = self
            .cfg
            .prove_programmed(
                &self.publics,
                witness,
                &[],
                entropy(seed, i),
                &self.challenges,
                faults,
            )
            .expect("proves");
        assert_eq!(proven.attempts, 1, "{}: one attempt", self.name);
        self.accept(&proven.bytes);
        proven.bytes
    }

    /// A simulated proof, and the verifier's verdict on it.
    fn simulate(&self, seed: u64, i: u64) -> Vec<u8> {
        let bytes = self
            .cfg
            .simulate(&self.publics, &self.challenges, seed_bytes(seed, i));
        self.accept(&bytes);
        bytes
    }

    /// The real verifier accepts, on the challenges it was given.
    fn accept(&self, bytes: &[u8]) {
        assert_eq!(
            self.cfg
                .verify_programmed(&self.publics, &[], bytes, &self.challenges),
            Ok(()),
            "{}: the verifier rejects",
            self.name
        );
    }

    /// The proof's messages, and a check that the challenges opened the
    /// leaves they were meant to: if they did not, the stream's order is not
    /// the protocol's.
    fn decode(&self, bytes: &[u8]) -> CProof<S, EF> {
        let proof = CProof::<S, EF>::from_bytes(self.dims(), bytes).expect("decodes");
        for (opening, leaves) in openings(&proof).iter().zip(&self.leaves) {
            assert_eq!(
                opening.rows.len(),
                leaves.len(),
                "{}: the query indices are not where the stream puts them",
                self.name
            );
        }
        proof
    }
}

/// The seed of one proof: the run's seed and the proof's index.
fn seed_bytes(seed: u64, i: u64) -> [u8; 32] {
    let mut e = [0x5a; 32];
    e[..8].copy_from_slice(&seed.to_le_bytes());
    e[8..16].copy_from_slice(&i.to_le_bytes());
    e
}

/// The entropy of one proof.
fn entropy(seed: u64, i: u64) -> impl FnMut() -> Result<[u8; 32], String> {
    let e = seed_bytes(seed, i);
    move || Ok(e)
}

/// The challenges of one proof, in the order §14.6 draws them, every one
/// uniform but the query indices, which are `0, 1, …` so that each stage
/// opens that many distinct points: what one row's opened values reach is
/// then of full rank only through its seed. A fixed honest-verifier
/// randomness is what zero knowledge is stated for; the prover, the simulator
/// and the verifier are given this one. The stream ends with slack, so that
/// a challenge drawn again (§14.6, *Restarts*) never runs it out.
fn challenges<S: Suite, EF: BExt<S::F>>(
    dims: &Dims,
    rng: &mut StdRng,
) -> (Vec<S::F>, Vec<Vec<usize>>) {
    let k = EF::DIMENSION;
    let mut out: Vec<S::F> = Vec::new();
    let mut uniform = |out: &mut Vec<S::F>, n: usize| {
        out.extend(random::<S::F, S::F>(rng, n));
    };
    // ε, β_1 … β_nvar, the rounds' α, then ρ.
    let nvar = dims.log_witness + 1;
    uniform(&mut out, k * (2 * nvar + 2));
    let mut leaves = Vec::new();
    for (i, stage) in dims.stages.iter().enumerate() {
        let last = i + 1 == dims.stages.len();
        // ε_i, then the folding challenges.
        uniform(&mut out, k * (1 + stage.log_fold));
        if last {
            // γ_⋆.
            uniform(&mut out, k);
        } else {
            // z_i and β_i.
            uniform(&mut out, k * (1 + stage.pad));
        }
        let t = stage.row.seed;
        assert!(t <= 1 << stage.log_domain, "as many points as queries");
        out.extend((0..t).map(S::F::from_usize));
        leaves.push((0..t).collect());
        if !last {
            // ρ_i.
            uniform(&mut out, k);
        }
    }
    uniform(&mut out, 64 * k);
    (out, leaves)
}

/// The multi-openings of a proof, stage by stage.
fn openings<S: Suite, EF>(proof: &CProof<S, EF>) -> Vec<&MultiOpening<S>> {
    proof
        .iopp
        .switches
        .iter()
        .map(|s| &s.opening)
        .chain([&proof.iopp.last.base.opening])
        .collect()
}

/// The base coordinates of extension elements, in order.
fn coordinates<F: Field, EF: BasedVectorSpace<F>>(xs: &[EF]) -> Vec<F> {
    xs.iter()
        .flat_map(|x| x.as_basis_coefficients_slice().to_vec())
        .collect()
}

/// The field-valued messages of a proof by class, in the order of §14.6
/// (*Protocol order*). The caps and the sibling digests are left out: what
/// they tell of the leaves nobody opens is the salted tree's to hide, an
/// proof §14.6 owes, and the simulator commits uniform leaves.
fn classes<S: Suite, EF: BExt<S::F>>(proof: &CProof<S, EF>) -> Vec<(&'static str, Vec<S::F>)> {
    let r = &proof.reduction;
    let stages = &proof.iopp;
    let base = &stages.last.base;
    let sums: Vec<EF> = stages
        .switches
        .iter()
        .map(|s| s.sumcheck.mask_sum)
        .chain([stages.last.sumcheck.mask_sum])
        .collect();
    let rounds: Vec<EF> = stages
        .switches
        .iter()
        .map(|s| &s.sumcheck)
        .chain([&stages.last.sumcheck])
        .flat_map(|s| s.rounds.as_flattened().to_vec())
        .collect();
    let answers: Vec<EF> = stages.switches.iter().map(|s| s.answer).collect();
    let d = &base.disclosure;
    let openings = openings(proof);
    vec![
        ("µ̃", coordinates(&[r.mask_sum])),
        ("round coefficients", coordinates(r.rounds.as_flattened())),
        ("v_M", coordinates(&r.values)),
        ("stage µ̃_i", coordinates(&sums)),
        ("stage round coefficients", coordinates(&rounds)),
        ("y_i", coordinates(&answers)),
        (
            "opened columns",
            openings.iter().flat_map(|o| o.rows.concat()).collect(),
        ),
        (
            "salts",
            openings.iter().flat_map(|o| o.salts.concat()).collect(),
        ),
        ("μ_⋆", coordinates(&[base.masked_value])),
        ("f*", coordinates(&d.main)),
        ("v*", coordinates(&d.aux)),
        ("s*", coordinates(&d.mask)),
        ("r*", coordinates(&d.seed)),
    ]
}

/// The messages whose affine hull the tests compare: every class, but of an
/// opened column only its first value — row `0`'s at that point, which is
/// what its seed makes uniform — and of a tree only the first leaf's salt, so
/// that a few hundred proofs reach the hull.
fn hull_vector<S: Suite, EF: BExt<S::F>>(proof: &CProof<S, EF>) -> Vec<S::F> {
    let mut out = Vec::new();
    for (name, values) in classes(proof) {
        match name {
            "opened columns" | "salts" => {}
            _ => out.extend(values),
        }
    }
    for opening in openings(proof) {
        out.extend(opening.rows.iter().map(|r| r[0]));
        if let Some(salt) = opening.salts.first() {
            out.extend(salt.first().copied());
        }
    }
    out
}

/// The histogram of the low four bits of `xs`.
fn histogram<F: PrimeField64>(xs: &[F]) -> Vec<u64> {
    let mut out = vec![0u64; BUCKETS];
    for x in xs {
        out[(x.as_canonical_u64() % BUCKETS as u64) as usize] += 1;
    }
    out
}

/// χ² of `counts` against the uniform distribution.
fn chi2_uniform(counts: &[u64]) -> f64 {
    let total: u64 = counts.iter().sum();
    let e = total as f64 / counts.len() as f64;
    counts.iter().map(|&c| (c as f64 - e).powi(2) / e).sum()
}

/// The two-sample χ² of two histograms of equal size.
fn chi2_two(a: &[u64], b: &[u64]) -> f64 {
    a.iter()
        .zip(b)
        .filter(|(x, y)| **x + **y > 0)
        .map(|(&x, &y)| (x as f64 - y as f64).powi(2) / (x + y) as f64)
        .sum()
}

/// The rank over the base field of `rows`, by elimination.
fn rank<F: Field>(mut rows: Vec<Vec<F>>) -> usize {
    let width = rows.first().map_or(0, Vec::len);
    let mut rank = 0;
    for col in 0..width {
        let Some(pivot) = (rank..rows.len()).find(|&r| !rows[r][col].is_zero()) else {
            continue;
        };
        rows.swap(rank, pivot);
        let factor = rows[rank][col].inverse();
        rows[rank][col..].iter_mut().for_each(|x| *x *= factor);
        let (head, tail) = rows.split_at_mut(rank + 1);
        let pivot = &head[rank];
        for row in tail {
            let factor = row[col];
            if !factor.is_zero() {
                for (x, &p) in row[col..].iter_mut().zip(&pivot[col..]) {
                    *x -= factor * p;
                }
            }
        }
        rank += 1;
    }
    rank
}

/// The dimensions of the affine hulls of `a`, of `b` and of the two
/// together: the hulls are the same set exactly when the three agree.
fn hulls<F: Field>(a: &[Vec<F>], b: &[Vec<F>]) -> [usize; 3] {
    let shifted = |rows: &[Vec<F>], from: &[F]| -> Vec<Vec<F>> {
        rows.iter()
            .map(|r| r.iter().zip(from).map(|(&x, &y)| x - y).collect())
            .collect()
    };
    let (first, second) = (&a[0], &b[0]);
    let both = [shifted(a, first), shifted(b, first)].concat();
    [
        rank(shifted(a, first)),
        rank(shifted(b, second)),
        rank(both),
    ]
}

/// What one comparison of two sets of proofs found: the classes whose
/// histograms are not uniform or do not agree, and whether the affine hulls
/// are the same.
#[derive(Debug, Default)]
struct Verdict {
    /// The classes whose χ² is above the threshold, with the statistic.
    failed: Vec<(String, f64)>,
    /// The hulls' dimensions, and whether they agree.
    hulls: [usize; 3],
}

impl Verdict {
    fn agrees(&self) -> bool {
        self.failed.is_empty() && self.hulls[0] == self.hulls[1] && self.hulls[1] == self.hulls[2]
    }

    fn report(&self, what: &str) -> String {
        let hull = if self.hulls[0] == self.hulls[1] && self.hulls[1] == self.hulls[2] {
            format!("hull {}", self.hulls[0])
        } else {
            format!("hulls {:?}", self.hulls)
        };
        let classes: Vec<String> = self
            .failed
            .iter()
            .map(|(c, x)| format!("{c} {x:.0}"))
            .collect();
        format!(
            "{what}: {hull}, χ² over the threshold: [{}]",
            classes.join(", ")
        )
    }
}

/// Compares two sets of proofs of one case: every class's histogram against
/// the uniform distribution and against the other set's, and the affine hull
/// of all the messages.
fn compare<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>(
    case: &Case<S, EF>,
    left: &[Vec<u8>],
    right: &[Vec<u8>],
) -> Verdict {
    assert_eq!(left.len(), right.len(), "equal sample sizes");
    let mut histograms: [HashMap<&str, Vec<u64>>; 2] = [HashMap::new(), HashMap::new()];
    let mut vectors: [Vec<Vec<S::F>>; 2] = [Vec::new(), Vec::new()];
    for (side, proofs) in [left, right].iter().enumerate() {
        for bytes in *proofs {
            let proof = case.decode(bytes);
            for (name, values) in classes(&proof) {
                let counts = histograms[side]
                    .entry(name)
                    .or_insert_with(|| vec![0; BUCKETS]);
                for (c, n) in counts.iter_mut().zip(histogram(&values)) {
                    *c += n;
                }
            }
            vectors[side].push(hull_vector(&proof));
        }
    }
    let mut verdict = Verdict {
        hulls: hulls(&vectors[0], &vectors[1]),
        ..Verdict::default()
    };
    let mut names: Vec<&str> = histograms[0].keys().copied().collect();
    names.sort_unstable();
    for name in names {
        let (a, b) = (&histograms[0][name], &histograms[1][name]);
        if a.iter().sum::<u64>() == 0 {
            continue;
        }
        for (what, x) in [
            ("left", chi2_uniform(a)),
            ("right", chi2_uniform(b)),
            ("between", chi2_two(a, b)),
        ] {
            if x > CRITICAL {
                verdict.failed.push((format!("{name} ({what})"), x));
            }
        }
    }
    verdict
}

/// The cases: one stage that folds every variable, and two stages. The query
/// count of the first is what the seeds' rank asks for.
fn cases<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>() -> Vec<Case<S, EF>> {
    let log_witness = pair_circuit::<S>().r1cs().log_witness();
    let k = EF::DIMENSION;
    let t = Case::<S, EF>::first_queries(log_witness, log_witness, k);
    vec![
        Case::new(&[log_witness], &[t], 0),
        Case::new(&[2, 2], &[4, 3], 1),
    ]
}

/// The proofs of one run: `count` real ones of `witness` and `count`
/// simulated ones.
fn runs<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>(
    case: &Case<S, EF>,
    witness: &[S::F],
    faults: &Faults,
    count: usize,
) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let real = (0..count as u64)
        .map(|i| case.prove(witness, 1, i, faults))
        .collect();
    let simulated = (0..count as u64).map(|i| case.simulate(2, i)).collect();
    (real, simulated)
}

/// The sample size of a case: the hull's dimension and a little more.
fn samples<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>(case: &Case<S, EF>) -> usize {
    let bytes = case.simulate(99, 0);
    hull_vector(&case.decode(&bytes)).len() + SPARE
}

fn real_and_simulated<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>() {
    for case in cases::<S, EF>() {
        let count = samples(&case);
        let (real, simulated) = runs(&case, &case.witnesses[0], &Faults::default(), count);
        // Both need the challenges they were given: neither is a Fiat–Shamir
        // transcript, and that the compiled argument is zero knowledge is the
        // obligation the compilation owes, not something these tests show.
        for bytes in [&real[0], &simulated[0]] {
            assert!(
                case.cfg.verify(&case.publics, &[], bytes).is_err(),
                "{}: the duplex draws the challenges it was given",
                case.name
            );
        }
        let verdict = compare(&case, &real, &simulated);
        println!(
            "{}: {count} proofs each, {}",
            case.name,
            verdict.report("real against simulated")
        );
        assert!(
            verdict.agrees(),
            "{}: {}",
            case.name,
            verdict.report("real against simulated")
        );
    }
}

/// The messages of the prover and of the simulator have one distribution,
/// class by class and jointly.
#[test]
fn real_and_simulated_agree() {
    real_and_simulated::<GlP2, Gl3>();
    real_and_simulated::<KbP2, Kb5>();
}

fn two_witnesses<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>() {
    for case in cases::<S, EF>() {
        let count = samples(&case);
        let proofs: Vec<Vec<Vec<u8>>> = case
            .witnesses
            .iter()
            .map(|w| {
                (0..count as u64)
                    .map(|i| case.prove(w, 1, i, &Faults::default()))
                    .collect()
            })
            .collect();
        let verdict = compare(&case, &proofs[0], &proofs[1]);
        println!(
            "{}: {count} proofs each, {}",
            case.name,
            verdict.report("two witnesses")
        );
        assert!(
            verdict.agrees(),
            "{}: {}",
            case.name,
            verdict.report("two witnesses")
        );
    }
}

/// Two witnesses of one public input give one distribution.
#[test]
fn two_witnesses_agree() {
    two_witnesses::<GlP2, Gl3>();
    two_witnesses::<KbP2, Kb5>();
}

/// With one class of the prover's randomness set to zero, which instrument
/// catches it: the evidence that these tests can fail. A class no instrument
/// catches is reported as such.
fn zeroed_classes<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>() -> Vec<MaskClass> {
    let mut caught: HashMap<MaskClass, bool> = MASK_CLASSES.iter().map(|&c| (c, false)).collect();
    for case in cases::<S, EF>() {
        let count = samples(&case);
        // The simulator draws no mask of the prover's, so one set of
        // simulated proofs serves every class.
        let simulated: Vec<Vec<u8>> = (0..count as u64).map(|i| case.simulate(2, i)).collect();
        for class in MASK_CLASSES {
            if class == MaskClass::Pads && case.dims().stages.len() == 1 {
                continue;
            }
            let faults = Faults {
                zeroed: Some(class),
                ..Faults::default()
            };
            let real: Vec<Vec<u8>> = (0..count as u64)
                .map(|i| case.prove(&case.witnesses[0], 1, i, &faults))
                .collect();
            let against_simulated = compare(&case, &real, &simulated);
            // The second witness is asked for only when that comparison let
            // the loss through.
            let between_witnesses = against_simulated.agrees().then(|| {
                let other: Vec<Vec<u8>> = (0..count as u64)
                    .map(|i| case.prove(&case.witnesses[1], 1, i, &faults))
                    .collect();
                compare(&case, &real, &other)
            });
            let also = between_witnesses.as_ref().map_or_else(String::new, |v| {
                format!(" | {}", v.report("between witnesses"))
            });
            println!(
                "{}: {class:?} zeroed: {}{also}",
                case.name,
                against_simulated.report("against simulated"),
            );
            if !between_witnesses.is_some_and(|v| v.agrees()) {
                caught.insert(class, true);
            }
        }
    }
    let mut uncaught: Vec<MaskClass> = MASK_CLASSES
        .iter()
        .copied()
        .filter(|c| !caught[c])
        .collect();
    uncaught.sort_unstable_by_key(|c| format!("{c:?}"));
    uncaught
}

/// What an attempt draws (spec §14.5, §14.6, *Randomness*), recomputed from
/// its root: every value by class, one entry per element of the extension,
/// per row's seed, per pad coordinate, per coordinate of the base-case row
/// and per leaf's salt; and, apart, each stage's mask tuple, stage 1's seeds
/// and the first tree's salts, which are put to the prover's own messages.
struct Drawn<S: Suite, EF> {
    all: Values<S>,
    sigma: Vec<StageMask<EF>>,
    seeds: Vec<S::F>,
    salts: Vec<Vec<S::F>>,
}

/// Values drawn, each with the class it belongs to.
type Values<S> = Vec<(&'static str, Vec<<S as Suite>::F>)>;

fn drawn<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>(
    case: &Case<S, EF>,
    witness: &[S::F],
    attempt: u64,
    e: [u8; 32],
) -> Drawn<S, EF> {
    let (dims, k) = (case.dims(), EF::DIMENSION);
    let binding = case.cfg.binding(&[]).expect("lengths");
    let mut root = ProofRng::<S>::attempt_root(&binding, attempt, &case.publics, witness, &e);
    let mut forks = Forks::new(&mut root, case.cfg.bulk_rng(), dims.stages.len());
    let mut all: Values<S> = Vec::new();
    let take = |all: &mut Values<S>,
                what: &'static str,
                rng: &mut ProofRng<S>,
                count: usize,
                by: usize|
     -> Vec<S::F> {
        let drawn: Vec<S::F> = draw(rng, count * by);
        all.extend(drawn.chunks(by).map(|c| (what, c.to_vec())));
        drawn
    };
    take(
        &mut all,
        "reduction masks",
        &mut forks.reduction,
        3 + 5 * (dims.log_witness + 2),
        k,
    );
    let mut sigma = Vec::with_capacity(dims.stages.len());
    let mut seeds = Vec::new();
    for (i, stage) in dims.stages.iter().enumerate() {
        let rng = &mut forks.stages[i];
        let flat = take(&mut all, "stage masks", rng, 2 * (stage.log_fold + 1), k);
        let pairs: Vec<EF> = flat
            .chunks_exact(k)
            .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
            .collect();
        sigma.push(StageMask::new(
            pairs.chunks(2).map(|c| [c[0], c[1]]).collect(),
        ));
        let coordinates = if i == 0 { 1 } else { k };
        let drawn = take(
            &mut all,
            "seeds",
            rng,
            1 << stage.log_fold,
            stage.row.seed * coordinates,
        );
        if i == 0 {
            seeds = drawn;
        }
    }
    for (rng, stage) in forks.pads.iter_mut().zip(&dims.stages) {
        take(&mut all, "pads", rng, stage.pad, k);
    }
    take(
        &mut all,
        "base-case row",
        &mut forks.base_case,
        dims.last().row.degree(),
        k,
    );
    let mut salts = Vec::new();
    for (i, stage) in dims.stages.iter().enumerate() {
        let drawn = take(
            &mut all,
            "salts",
            &mut forks.salts,
            1 << stage.log_domain,
            dims.salt_elems,
        );
        if i == 0 {
            salts = drawn
                .chunks(dims.salt_elems)
                .map(<[S::F]>::to_vec)
                .collect();
        }
    }
    Drawn {
        all,
        sigma,
        seeds,
        salts,
    }
}

fn fresh_values<S: AirSuite<F: TwoAdicField + Ord>, EF: BExt<S::F>>() {
    let case = &cases::<S, EF>()[1];
    let entropies = [[0x11; 32], [0x22; 32]];
    let drawings: Vec<Drawn<S, EF>> = [(0, 0), (1, 0), (0, 1)]
        .iter()
        .map(|&(attempt, e)| drawn(case, &case.witnesses[0], attempt, entropies[e]))
        .collect();
    let runs: Vec<&Values<S>> = drawings.iter().map(|d| &d.all).collect();

    // The enumeration above is the prover's own, not a second guess at it:
    // what the released attempt committed in its first oracle is what fork 2
    // gives, and every stage's `µ̃_i` is the sum of the mask tuple fork `i + 1`
    // gives.
    let (proven, record) = case
        .cfg
        .prove_traced(
            &case.publics,
            &case.witnesses[0],
            &[],
            move || Ok(entropies[0]),
            &Faults::default(),
        )
        .expect("proves");
    let first = &drawings[0];
    assert_eq!(
        record[0].mask,
        first.sigma[0].base_slots::<S::F>(),
        "{}",
        case.name
    );
    assert_eq!(record[0].seeds, first.seeds, "{}", case.name);
    assert_eq!(record[0].salts, first.salts, "{}", case.name);
    let proof = CProof::<S, EF>::from_bytes(case.dims(), &proven.bytes).expect("decodes");
    let sums: Vec<EF> = proof
        .iopp
        .switches
        .iter()
        .map(|s| s.sumcheck.mask_sum)
        .chain([proof.iopp.last.sumcheck.mask_sum])
        .collect();
    for (i, (sent, mask)) in sums.iter().zip(&first.sigma).enumerate() {
        assert_eq!(*sent, mask.sum(), "{}: stage {}'s mask", case.name, i + 1);
    }

    // Within one attempt: no two values are the same, whatever their class,
    // so nothing is shared between the stages, the pads, the base-case row
    // and the salts.
    for (run, what) in runs.iter().zip(["attempt 0", "attempt 1", "another proof"]) {
        let mut seen: HashMap<&Vec<S::F>, &str> = HashMap::new();
        for (class, value) in run.iter() {
            if let Some(other) = seen.insert(value, class) {
                panic!("{}: {what}: {class} is also {other}", case.name);
            }
        }
        assert_eq!(seen.len(), run.len());
    }
    // Between an attempt and its restart, and between two proofs: nothing in
    // common.
    let earlier: HashMap<&Vec<S::F>, &str> = runs[0].iter().map(|(c, v)| (v, *c)).collect();
    for (run, what) in runs[1..].iter().zip(["a restart", "another proof"]) {
        for (class, value) in run.iter() {
            assert!(
                !earlier.contains_key(value),
                "{}: {what} draws the {class} of the first",
                case.name
            );
        }
    }
    // On Goldilocks, where `p` is large enough that the birthday bound over
    // the values drawn here is below `2^{-40}`, no single coordinate repeats
    // either.
    if S::F::ORDER_U64 > u64::from(u32::MAX) {
        let mut coordinates: HashMap<u64, &str> = HashMap::new();
        for run in &runs {
            for (class, value) in run.iter() {
                for x in value {
                    if let Some(other) = coordinates.insert(x.as_canonical_u64(), class) {
                        panic!("{}: one coordinate in {class} and {other}", case.name);
                    }
                }
            }
        }
        println!(
            "{}: {} coordinates, all distinct",
            case.name,
            coordinates.len()
        );
    }
}

/// Nothing an attempt draws is drawn twice: not between its stages, not
/// between it and its restart, not between two proofs (spec §14.5).
#[test]
fn fresh_between_proofs_and_attempts() {
    fresh_values::<GlP2, Gl3>();
    fresh_values::<KbP2, Kb5>();
}

/// Every class of the prover's one-time randomness, set to zero one at a
/// time: the table of what catches it, printed case by case.
///
/// Every class but the code switch's pad is caught, in one of the cases or
/// in both. The pad is not, and the test says so rather than pretending
/// otherwise: `y_i = ev(f_{i+1}, z_i) + z_i^{ℓ_i}·ev((v̄_i, s̄_i, r̄_i), z_i) +
/// ⟨β_i, pad_i⟩` stays uniform without it, the folded row carrying
/// randomness of its own, and the pad's part in ePrint 2026/391 is to make
/// `y_i` independent of the oracle it commits in the hybrid of Lemma 9.4 —
/// which no distribution of released proofs separates. The seeds are caught
/// only where a stage opens more points than a row has coordinates besides
/// its seed, the first case; where it opens fewer, the auxiliary block (the
/// reduction's masks) randomizes the row's values on its own.
#[test]
fn a_zeroed_class_is_caught() {
    let uncaught = zeroed_classes::<GlP2, Gl3>();
    assert_eq!(
        uncaught,
        [MaskClass::Pads],
        "the classes no instrument catches"
    );
}
