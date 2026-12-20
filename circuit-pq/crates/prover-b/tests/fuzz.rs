//! A fuzzer over prover B's proof bytes, FRI (spec §12.7), STIR (spec §12.8)
//! and WHIR (spec §12.9; §12.4 for all): every mutant of an honest proof is
//! rejected, and the verifier never panics.
//!
//! For ZKTransfer, PoL and PoQ on each suite, kb-rpo also over KB⁶ (PoQ in
//! its core role only: its three roles are one circuit, so one role covers
//! its proof's layout), an honest proof is cut into its fields in the order of the
//! encoding (the caps, the proof-of-work witnesses, the values at `ζ` and
//! `ζ·g`; the IOPP's: FRI's caps, witnesses, final polynomial and layer
//! openings, or STIR's first witness, round caps, out-of-domain replies,
//! round witnesses, final polynomial, query witness and round openings, or
//! WHIR's round-0 witnesses, round caps, out-of-domain replies, round
//! witnesses, sumcheck values, sumcheck witnesses, final polynomial, query
//! witness and round openings; then the input trees' multi-openings), and
//! verified after:
//!
//! - **single-bit flips**: per field, 20 000 distinct flipped bits (every
//!   bit of a field of fewer bits);
//! - **structural mutations**: truncation (at every field boundary and at
//!   random lengths), appended bytes, a LEB128 length duplicated or changed
//!   by one, two multi-openings swapped (and two leaves of one), two of the
//!   IOPP's round caps swapped, one of STIR's or WHIR's round messages
//!   dropped, an element set to `p` or to the largest
//!   integer of its width (each fixed-width element of the fixed fields, a
//!   sample of the openings'), and each coordinate of the final polynomial
//!   (and of STIR's and WHIR's replies, and WHIR's sumcheck values) set to
//!   `p`.
//!
//! Every mutant must be rejected (`Err`) without a panic; the counts are
//! printed. Release builds, ignored by default:
//! `cargo test --release -p pq-prover-b --test fuzz -- --ignored --nocapture`.

mod common;

use std::collections::BTreeSet;
use std::marker::PhantomData;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use common::{Instance, entropy, fri, log_degree_of, params, statements, stir_fit_first, whir_fit};
use p3_field::{PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover_b::encode::{Writer, elem_bytes};
use pq_prover_b::field::{BExt, Gl3, Kb5, Kb6};
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::fri::{FriParams, FriProof};
use pq_prover_b::iopp::stir::{Stir, StirParams, StirProof};
use pq_prover_b::iopp::whir::{Whir, WhirParams, WhirProof};
use pq_prover_b::merkle::{Cap, MultiOpening};
use pq_prover_b::stark::{BParams, Prepared};
use pq_prover_b::{Batching, Fri};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};
use rayon::prelude::*;

/// Distinct single-bit flips per (field, statement).
const FLIPS: usize = 20_000;
/// Random truncation lengths per statement.
const TRUNCATIONS: usize = 2_000;
/// Elements set to `p` (and to the width's maximum) per opening field.
const OPENING_ELEMS: usize = 500;

/// A proof field: its name and byte ranges.
struct Field {
    name: String,
    ranges: Vec<Range<usize>>,
}

impl Field {
    fn bytes(&self) -> usize {
        self.ranges.iter().map(|r| r.len()).sum()
    }

    /// The byte of index `i` of the field's concatenated ranges.
    fn byte(&self, mut i: usize) -> usize {
        for r in &self.ranges {
            if i < r.len() {
                return r.start + i;
            }
            i -= r.len();
        }
        unreachable!("a byte of the field")
    }
}

/// A multi-opening's encoding: the whole, its two LEB128 counts and its
/// leaves.
struct OpeningLayout {
    whole: Range<usize>,
    lengths: [Range<usize>; 2],
    leaves: Vec<Range<usize>>,
}

/// The layout of a proof (spec §12.4): its fields, in order, and its
/// multi-openings.
struct Layout {
    fields: Vec<Field>,
    openings: Vec<OpeningLayout>,
    /// Every fixed-width element outside the multi-openings.
    elems: Vec<usize>,
    /// The IOPP's round caps.
    caps: Vec<Range<usize>>,
    /// The IOPP's round messages (STIR's and WHIR's), each whole.
    rounds: Vec<Range<usize>>,
}

/// Adds `range` to the field `name`, the field created if new.
fn add(fields: &mut Vec<Field>, name: &str, range: Range<usize>) {
    if !fields.iter().any(|f| f.name == name) {
        fields.push(Field {
            name: name.to_owned(),
            ranges: Vec::new(),
        });
    }
    let field = fields
        .iter_mut()
        .find(|f| f.name == name)
        .expect("the field");
    field.ranges.push(range);
}

fn leb_len(mut n: usize) -> usize {
    let mut bytes = 1;
    while n >= 0x80 {
        n >>= 7;
        bytes += 1;
    }
    bytes
}

/// A proof being cut into its fields, in the order of the encoding.
struct Cursor<S: Suite> {
    at: usize,
    lay: Layout,
    _suite: PhantomData<S>,
}

impl<S: Suite> Cursor<S>
where
    S::F: PrimeField64,
{
    fn new() -> Self {
        Self {
            at: 0,
            lay: Layout {
                fields: Vec::new(),
                openings: Vec::new(),
                elems: Vec::new(),
                caps: Vec::new(),
                rounds: Vec::new(),
            },
            _suite: PhantomData,
        }
    }

    /// The bytes of one element.
    fn eb() -> usize {
        elem_bytes::<S::F>()
    }

    /// The next `len` bytes, fixed-width elements, as part of field `name`.
    fn take(&mut self, name: &str, len: usize) -> Range<usize> {
        let r = self.at..self.at + len;
        self.lay.elems.extend(r.clone().step_by(Self::eb()));
        add(&mut self.lay.fields, name, r.clone());
        self.at += len;
        r
    }

    /// `n` extension elements of degree `k`.
    fn exts(&mut self, name: &str, n: usize, k: usize) {
        if n > 0 {
            self.take(name, n * k * Self::eb());
        }
    }

    /// One element.
    fn elem(&mut self, name: &str) {
        self.take(name, Self::eb());
    }

    /// A cap, as part of field `name`; `round` marks one of the IOPP's
    /// round caps.
    fn cap(&mut self, name: &str, cap: &Cap<S>, round: bool) {
        let r = self.take(name, cap.len() * S::DIGEST_LEN * Self::eb());
        if round {
            self.lay.caps.push(r);
        }
    }

    /// A multi-opening, as part of field `name`.
    fn opening(&mut self, name: &str, o: &MultiOpening<S>) {
        let eb = Self::eb();
        let start = self.at;
        let l1 = leb_len(o.rows.len());
        let mut leaves = Vec::new();
        let mut pos = start + l1;
        for (i, row) in o.rows.iter().enumerate() {
            let len = (row.len() + o.salts.get(i).map_or(0, Vec::len)) * eb;
            leaves.push(pos..pos + len);
            pos += len;
        }
        let l2 = leb_len(o.siblings.len());
        let end = pos + l2 + o.siblings.len() * S::DIGEST_LEN * eb;
        let mut w = Writer::<S>::new();
        w.opening(o);
        assert_eq!(w.finish().len(), end - start, "{name}: encoded length");
        add(&mut self.lay.fields, name, start..end);
        self.lay.openings.push(OpeningLayout {
            whole: start..end,
            lengths: [start..start + l1, pos..pos + l2],
            leaves,
        });
        self.at = end;
    }
}

/// A candidate under the fuzzer: its configuration and its proof's
/// layout.
trait Fuzzed<S: AirSuite, EF: BExt<S::F>>: Iopp<S, EF>
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    /// The candidate's name in the counts.
    const NAME: &'static str;

    /// The fields whose every coordinate is also set to `p`.
    const TO_P: &'static [&'static str];

    /// The configuration of the honest proofs for the tested degree
    /// `2^log_degree`.
    fn config(log_degree: usize) -> (BParams, Self::Params);

    /// Cuts the IOPP's proof into its fields.
    fn lay_out(proof: &Self::Proof, c: &mut Cursor<S>);
}

/// FRI: blowup 2, 16 queries, independent batching, binary folds to 8
/// coefficients, input coset leaves off.
impl<S: AirSuite, EF: BExt<S::F>> Fuzzed<S, EF> for Fri
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    const NAME: &'static str = "FRI";
    const TO_P: &'static [&'static str] = &["FRI final polynomial"];

    fn config(_: usize) -> (BParams, FriParams) {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        (b, fri(1, 3, false))
    }

    fn lay_out(fri: &FriProof<S, EF>, c: &mut Cursor<S>) {
        for round in &fri.rounds {
            if let Some(cap) = &round.cap {
                c.cap("FRI caps", cap, true);
            }
            c.elem("FRI commit pows");
        }
        c.exts(
            "FRI final polynomial",
            fri.final_coeffs.len(),
            EF::DIMENSION,
        );
        c.elem("FRI query pow");
        for o in &fri.openings {
            c.opening("FRI openings", o);
        }
    }
}

/// STIR: blowup 2, 16 queries per round, independent batching, a first
/// fold of 2, later folds of 8 to 8 coefficients, one out-of-domain
/// sample (`stir_fit_first`: three to four rounds).
impl<S: AirSuite, EF: BExt<S::F>> Fuzzed<S, EF> for Stir
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    const NAME: &'static str = "STIR";
    const TO_P: &'static [&'static str] = &["STIR replies", "STIR final polynomial"];

    fn config(log_degree: usize) -> (BParams, StirParams) {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        let p = stir_fit_first(&mut b, log_degree, 1, 3, 3, 1, 16);
        assert!(p.round_queries.len() >= 3 && p.ood_samples == 1, "{p:?}");
        (b, p)
    }

    fn lay_out(stir: &StirProof<S, EF>, c: &mut Cursor<S>) {
        let k = EF::DIMENSION;
        c.elem("STIR first commit witness");
        for round in &stir.rounds {
            let start = c.at;
            c.cap("STIR caps", &round.cap, true);
            c.exts("STIR replies", round.ood_answers.len(), k);
            c.elem("STIR commit witnesses");
            c.lay.rounds.push(start..c.at);
        }
        c.exts("STIR final polynomial", stir.final_poly.len(), k);
        c.elem("STIR query witness");
        for o in &stir.openings {
            c.opening("STIR openings", o);
        }
    }
}

/// WHIR: blowup 2, 16 queries per round, independent batching, a first
/// fold of 2, later folds of 8 to 8 coefficients, one out-of-domain sample
/// (`whir_fit`: three to four folds).
impl<S: AirSuite, EF: BExt<S::F>> Fuzzed<S, EF> for Whir
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    const NAME: &'static str = "WHIR";
    const TO_P: &'static [&'static str] = &[
        "WHIR replies",
        "WHIR sumcheck values",
        "WHIR final polynomial",
    ];

    fn config(log_degree: usize) -> (BParams, WhirParams) {
        let mut b = params::<S>(Batching::Independent, 16);
        b.pow.commit = 1;
        let p = whir_fit(&mut b, log_degree, 1, 3, 3, 1, 16);
        assert!(p.round_queries.len() >= 3 && p.ood_samples == 1, "{p:?}");
        (b, p)
    }

    fn lay_out(whir: &WhirProof<S, EF>, c: &mut Cursor<S>) {
        let k = EF::DIMENSION;
        for _ in &whir.fold0_pows {
            c.elem("WHIR round-0 commit witnesses");
        }
        for round in &whir.rounds {
            let start = c.at;
            c.cap("WHIR caps", &round.cap, true);
            c.exts("WHIR replies", round.ood_answers.len(), k);
            c.elem("WHIR commit witnesses");
            for _ in &round.sumcheck {
                c.exts("WHIR sumcheck values", 2, k);
                c.elem("WHIR sumcheck witnesses");
            }
            c.lay.rounds.push(start..c.at);
        }
        c.exts("WHIR final polynomial", whir.final_poly.len(), k);
        c.elem("WHIR query witness");
        for o in &whir.openings {
            c.opening("WHIR openings", o);
        }
    }
}

/// Cuts `proof` into its fields.
fn layout<S: AirSuite, EF: BExt<S::F>, I: Fuzzed<S, EF>>(
    prepared: &Prepared<S, EF, I>,
    proof: &[u8],
) -> Layout
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    let parts = prepared.parts(proof).expect("an honest proof decodes");
    let k = EF::DIMENSION;
    let mut c = Cursor::<S>::new();
    let has_aux = parts.caps.len() == 3;
    c.cap("round-1 cap", &parts.caps[0], false);
    c.elem("lookup pow");
    if has_aux {
        c.cap("LogUp cap", &parts.caps[1], false);
    }
    c.cap(
        "quotient cap",
        parts.caps.last().expect("a quotient cap"),
        false,
    );
    c.elem("ood pow");
    c.exts("values", parts.zeta_values.len(), k);
    c.elem("batch pow");
    I::lay_out(&parts.iopp, &mut c);
    if let Some(o) = &parts.prep {
        c.opening("preprocessed opening", o);
    }
    c.opening("round-1 opening", &parts.round1);
    if let Some(o) = &parts.aux {
        c.opening("LogUp opening", o);
    }
    c.opening("quotient opening", &parts.quotient);
    assert_eq!(c.at, proof.len(), "the layout covers the proof");
    c.lay
}

/// Mutant counts.
#[derive(Default)]
struct Counts {
    mutants: AtomicUsize,
    accepted: AtomicUsize,
    panicked: AtomicUsize,
}

impl Counts {
    /// Verifies each mutant `mutate(i)` for `i` in `0..n`, in parallel.
    fn run(
        &self,
        n: usize,
        mutate: impl Fn(usize) -> Vec<u8> + Sync,
        verify: impl Fn(&[u8]) -> bool + Sync,
    ) {
        (0..n).into_par_iter().for_each(|i| {
            let mutant = mutate(i);
            self.mutants.fetch_add(1, Ordering::Relaxed);
            match catch_unwind(AssertUnwindSafe(|| verify(&mutant))) {
                Ok(true) => {
                    self.accepted.fetch_add(1, Ordering::Relaxed);
                }
                Ok(false) => {}
                Err(_) => {
                    self.panicked.fetch_add(1, Ordering::Relaxed);
                }
            }
        });
    }

    fn get(&self) -> (usize, usize, usize) {
        (
            self.mutants.load(Ordering::Relaxed),
            self.accepted.load(Ordering::Relaxed),
            self.panicked.load(Ordering::Relaxed),
        )
    }
}

/// `n` distinct values of `0..max` (all of them if `max ≤ n`), sorted.
fn sample(rng: &mut StdRng, max: usize, n: usize) -> Vec<usize> {
    if max <= n {
        return (0..max).collect();
    }
    let mut set = BTreeSet::new();
    while set.len() < n {
        set.insert(rng.random_range(0..max));
    }
    set.into_iter().collect()
}

/// The fuzz totals of the candidate `I` on one suite: `(mutants,
/// accepted, panicked)`.
fn fuzz<S: AirSuite, EF: BExt<S::F>, I: Fuzzed<S, EF>>() -> (usize, usize, usize)
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    let eb = elem_bytes::<S::F>();
    let mut rng = StdRng::seed_from_u64(0x00f0_220f);
    let mut totals = (0, 0, 0);
    let insts: Vec<Instance<S>> = statements::<S>().into_iter().take(3).collect();
    for inst in insts {
        let t = Instant::now();
        let (b, p) = I::config(log_degree_of(&(inst.circuit)()));
        let prepared =
            Prepared::<S, EF, I>::new(inst.id, (inst.circuit)(), b, p).expect("configuration");
        let bytes = inst.byte_inputs();
        let proof = prepared
            .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(1))
            .expect("prove");
        let verify = |m: &[u8]| prepared.verify(&inst.publics, &bytes, m).is_ok();
        assert!(verify(&proof), "the honest proof");
        let lay = layout(&prepared, &proof);
        let mut rows: Vec<(String, (usize, usize, usize))> = Vec::new();

        // Single-bit flips, per field.
        for f in &lay.fields {
            let bits = sample(&mut rng, f.bytes() * 8, FLIPS);
            let c = Counts::default();
            c.run(
                bits.len(),
                |i| {
                    let mut m = proof.clone();
                    m[f.byte(bits[i] / 8)] ^= 1 << (bits[i] % 8);
                    m
                },
                verify,
            );
            rows.push((format!("flip {}", f.name), c.get()));
        }

        // Truncation: at every field boundary, and at random lengths.
        let mut cuts: BTreeSet<usize> = lay
            .fields
            .iter()
            .flat_map(|f| f.ranges.iter().flat_map(|r| [r.start, r.end]))
            .chain(
                lay.openings
                    .iter()
                    .flat_map(|o| o.leaves.iter().map(|r| r.start)),
            )
            .filter(|&c| c < proof.len())
            .collect();
        cuts.extend(sample(&mut rng, proof.len(), TRUNCATIONS));
        let cuts: Vec<usize> = cuts.into_iter().collect();
        let c = Counts::default();
        c.run(cuts.len(), |i| proof[..cuts[i]].to_vec(), verify);
        rows.push(("truncate".to_owned(), c.get()));

        // Appended bytes.
        let tails: Vec<Vec<u8>> = vec![
            vec![0],
            vec![1],
            vec![0xff],
            vec![0; eb],
            (0..64).map(|i| i as u8).collect(),
            proof.clone(),
        ];
        let c = Counts::default();
        c.run(
            tails.len(),
            |i| [proof.as_slice(), &tails[i]].concat(),
            verify,
        );
        rows.push(("append".to_owned(), c.get()));

        // A LEB128 length duplicated, or changed by one.
        let lengths: Vec<Range<usize>> = lay
            .openings
            .iter()
            .flat_map(|o| o.lengths.iter().cloned())
            .collect();
        let c = Counts::default();
        c.run(
            lengths.len() * 3,
            |i| {
                let r = lengths[i / 3].clone();
                let mut m = proof.clone();
                match i % 3 {
                    0 => {
                        let dup = proof[r.clone()].to_vec();
                        m.splice(r.end..r.end, dup);
                    }
                    1 => m[r.start] = m[r.start].wrapping_add(1),
                    _ => m[r.start] = m[r.start].wrapping_sub(1),
                }
                m
            },
            verify,
        );
        rows.push(("length duplicated or ±1".to_owned(), c.get()));

        // Two multi-openings swapped; two leaves of one swapped.
        let mut swaps: Vec<(Range<usize>, Range<usize>)> = Vec::new();
        for i in 0..lay.openings.len() {
            for j in i + 1..lay.openings.len() {
                swaps.push((lay.openings[i].whole.clone(), lay.openings[j].whole.clone()));
            }
            let leaves = &lay.openings[i].leaves;
            if leaves.len() >= 2 {
                swaps.push((leaves[0].clone(), leaves[leaves.len() - 1].clone()));
                swaps.push((leaves[0].clone(), leaves[1].clone()));
            }
        }
        let c = Counts::default();
        c.run(
            swaps.len(),
            |i| {
                let (a, b) = &swaps[i];
                [
                    &proof[..a.start],
                    &proof[b.clone()],
                    &proof[a.end..b.start],
                    &proof[a.clone()],
                    &proof[b.end..],
                ]
                .concat()
            },
            verify,
        );
        rows.push((format!("swap ({} openings)", lay.openings.len()), c.get()));

        // An element set to p, or to its width's maximum: every element of
        // the fixed fields, a sample of each opening's.
        let mut positions = lay.elems.clone();
        for o in &lay.openings {
            let inner: Vec<usize> = o
                .leaves
                .iter()
                .flat_map(|r| r.clone().step_by(eb))
                .chain((o.lengths[1].end..o.whole.end).step_by(eb))
                .collect();
            for i in sample(&mut rng, inner.len(), OPENING_ELEMS) {
                positions.push(inner[i]);
            }
        }
        let p_bytes = S::F::ORDER_U64.to_le_bytes();
        let c = Counts::default();
        c.run(
            positions.len() * 2,
            |i| {
                let at = positions[i / 2];
                let mut m = proof.clone();
                if i % 2 == 0 {
                    m[at..at + eb].copy_from_slice(&p_bytes[..eb]);
                } else {
                    m[at..at + eb].fill(0xff);
                }
                m
            },
            verify,
        );
        rows.push(("element = p or max".to_owned(), c.get()));

        // Two of the IOPP's round caps swapped (those of equal length).
        let cap_swaps: Vec<(Range<usize>, Range<usize>)> = (0..lay.caps.len())
            .flat_map(|i| (i + 1..lay.caps.len()).map(move |j| (i, j)))
            .map(|(i, j)| (lay.caps[i].clone(), lay.caps[j].clone()))
            .filter(|(a, b)| a.len() == b.len() && proof[a.clone()] != proof[b.clone()])
            .collect();
        assert!(!cap_swaps.is_empty(), "two round caps of equal length");
        let c = Counts::default();
        c.run(
            cap_swaps.len(),
            |i| {
                let (a, b) = &cap_swaps[i];
                let mut m = proof.clone();
                m[a.clone()].copy_from_slice(&proof[b.clone()]);
                m[b.clone()].copy_from_slice(&proof[a.clone()]);
                m
            },
            verify,
        );
        rows.push((
            format!("swap round caps ({} caps)", lay.caps.len()),
            c.get(),
        ));

        // Each round message dropped whole.
        let c = Counts::default();
        c.run(
            lay.rounds.len(),
            |i| {
                let r = &lay.rounds[i];
                [&proof[..r.start], &proof[r.end..]].concat()
            },
            verify,
        );
        rows.push((
            format!("drop a round ({} rounds)", lay.rounds.len()),
            c.get(),
        ));

        // Each coordinate of the final polynomial (and of STIR's and WHIR's
        // replies, and WHIR's sumcheck values) set to p.
        let to_p: Vec<usize> = lay
            .fields
            .iter()
            .filter(|f| I::TO_P.contains(&f.name.as_str()))
            .flat_map(|f| f.ranges.iter().flat_map(|r| r.clone().step_by(eb)))
            .collect();
        assert!(!to_p.is_empty(), "a final polynomial");
        let c = Counts::default();
        c.run(
            to_p.len(),
            |i| {
                let mut m = proof.clone();
                m[to_p[i]..to_p[i] + eb].copy_from_slice(&p_bytes[..eb]);
                m
            },
            verify,
        );
        rows.push((I::TO_P.join(" or ") + " = p", c.get()));

        let mut sum = (0, 0, 0);
        for (name, (n, a, pn)) in &rows {
            println!(
                "{} {} {}: {name}: {n} mutants, {a} accepted, {pn} panics",
                I::NAME,
                S::NAME,
                inst.name
            );
            sum = (sum.0 + n, sum.1 + a, sum.2 + pn);
        }
        println!(
            "{} {} {} ({} bytes): {} mutants, {} accepted, {} panics, {:.1} s",
            I::NAME,
            S::NAME,
            inst.name,
            proof.len(),
            sum.0,
            sum.1,
            sum.2,
            t.elapsed().as_secs_f64()
        );
        totals = (totals.0 + sum.0, totals.1 + sum.1, totals.2 + sum.2);
    }
    println!(
        "{} {}: {} mutants, {} accepted, {} panics",
        I::NAME,
        S::NAME,
        totals.0,
        totals.1,
        totals.2
    );
    totals
}

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty) => {
        mod $module {
            use super::*;

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn every_mutant_rejected_without_panic() {
                let (_, accepted, panicked) = fuzz::<$s, $ef, Fri>();
                assert_eq!((accepted, panicked), (0, 0), "FRI {}", stringify!($s));
            }

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn stir_every_mutant_rejected_without_panic() {
                let (_, accepted, panicked) = fuzz::<$s, $ef, Stir>();
                assert_eq!((accepted, panicked), (0, 0), "STIR {}", stringify!($s));
            }

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn whir_every_mutant_rejected_without_panic() {
                let (_, accepted, panicked) = fuzz::<$s, $ef, Whir>();
                assert_eq!((accepted, panicked), (0, 0), "WHIR {}", stringify!($s));
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3);
suite!(gl_rpo, GlRpo, Gl3);
suite!(kb_p2, KbP2, Kb5);
suite!(kb_rpo, KbRpo, Kb5);
suite!(kb_rpo_kb6, KbRpo, Kb6);
