//! A fuzzer over A2's proof bytes (spec §13.4): every mutant of an honest
//! proof is rejected, where its place in the proof says it must be, and the
//! verifier never panics.
//!
//! An honest proof, made without proof of work, is cut into its fields in
//! the order of the encoding and verified after:
//!
//! - **single-bit flips**, a sample per field. A flip either leaves an
//!   element that is not canonical (a decoding error) or fails the check
//!   that reads the field ([`Class::allows`]);
//! - **structural mutations**: truncation, appended bytes, a sibling count
//!   duplicated or changed by one, two openings swapped (as a changed
//!   sibling count: every later item moves), two leaves of one opening or
//!   two caps swapped (the check that reads the first of the two), an
//!   element set to `p` or to the largest integer of its width;
//! - **random bytes** of random lengths.
//!
//! `mutants_rejected` runs a small sample on the hash circuit;
//! `every_mutant_rejected_without_panic` a large one on ZKTransfer, PoL and
//! PoQ (one role: the roles are one circuit), in release builds on demand:
//! `cargo test --release -p pq-prover-a2 --test fuzz -- --ignored
//! --nocapture`.

mod common;

use std::collections::BTreeSet;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};

use common::{
    Gl3, Gl5, Instance, Kb5, Kb8, entropy, for_each_suite, hash, params_without_grinding,
    statements,
};
use p3_field::{BasedVectorSpace, PrimeField64};
use p3_maybe_rayon::prelude::*;
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, Suite};
use pq_prover_a2::decode::decode;
use pq_prover_a2::encode::{A2Proof, ProofShape};
use pq_prover_a2::{A2Config, GlA2Config, KbA2Config, VerifyError};
use pq_prover_b::encode::{DecodeError, elem_bytes};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

/// The check that reads a field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    /// The caps before `ζ`: the constraints at `ζ`, every challenge being
    /// another one.
    Transcript,
    /// The opened values: the constraints at `ζ`, or, for a value in none,
    /// the input openings at other query indices.
    Opened,
    /// A witness at a site of 0 bits: only `0` passes.
    Witness(&'static str),
    /// FRI's caps and final polynomial: other query indices.
    Queries,
    /// The input trees' rows, salts and siblings.
    InputOpening,
    /// FRI's sibling values: the folds end elsewhere.
    Fold,
    /// FRI's layer salts and siblings.
    LayerOpening,
    /// A sibling count: the items after it move. They seldom decode (most
    /// misplaced bytes are still canonical elements on Goldilocks, but the
    /// later counts must then add up to the proof's length); if they do, an
    /// opening fails.
    Count,
}

impl Class {
    /// Whether a mutant of the field that decodes may be rejected with `e`.
    fn allows(self, e: &VerifyError) -> bool {
        match (self, e) {
            (_, VerifyError::Decode(_)) => true,
            (Self::Transcript | Self::Opened, VerifyError::Constraints) => true,
            (Self::Opened | Self::Queries | Self::InputOpening, VerifyError::InputOpening(_)) => {
                true
            }
            (Self::Witness(site), VerifyError::Pow(got)) => *got == site,
            (Self::Fold, VerifyError::FinalPoly) => true,
            (Self::LayerOpening, VerifyError::LayerOpening(_)) => true,
            (
                Self::Count,
                VerifyError::InputOpening(_)
                | VerifyError::FinalPoly
                | VerifyError::LayerOpening(_),
            ) => true,
            _ => false,
        }
    }
}

/// The classes of the swaps: two openings, two leaves of an input tree or of
/// a layer, two caps, the first before `ζ` or a layer's.
const SWAPPED: [Class; 5] = [
    Class::Count,
    Class::InputOpening,
    Class::Fold,
    Class::Transcript,
    Class::Queries,
];

/// A field of the proof: its name, the check that reads it, its bytes.
struct Field {
    name: String,
    class: Class,
    ranges: Vec<Range<usize>>,
}

impl Field {
    fn len(&self) -> usize {
        self.ranges.iter().map(Range::len).sum()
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

/// An opening's encoding: the whole, its leaves, its sibling count.
struct OpeningLayout {
    whole: Range<usize>,
    /// The check that reads the leaves' contents.
    class: Class,
    leaves: Vec<Range<usize>>,
    count: Range<usize>,
}

/// A proof cut into its fields.
#[derive(Default)]
struct Layout {
    at: usize,
    fields: Vec<Field>,
    openings: Vec<OpeningLayout>,
    caps: Vec<(Class, Range<usize>)>,
}

impl Layout {
    /// The next `len` bytes, as part of field `name`.
    fn take(&mut self, name: &str, class: Class, len: usize) -> Range<usize> {
        let r = self.at..self.at + len;
        self.at = r.end;
        match self.fields.iter_mut().find(|f| f.name == name) {
            Some(f) => {
                assert_eq!(f.class, class);
                f.ranges.push(r.clone());
            }
            None => self.fields.push(Field {
                name: name.to_owned(),
                class,
                ranges: vec![r.clone()],
            }),
        }
        r
    }

    /// An opening of `q` leaves, `contents` bytes and a salt of `salt` each.
    #[allow(clippy::too_many_arguments)]
    fn opening(
        &mut self,
        name: &str,
        classes: [Class; 2],
        q: usize,
        contents: usize,
        salt: usize,
        siblings: usize,
        digest: usize,
    ) {
        let start = self.at;
        let leaves = (0..q)
            .map(|_| {
                let a = self.take(&format!("{name} leaves"), classes[0], contents);
                let b = self.take(&format!("{name} salts"), classes[1], salt);
                a.start..b.end
            })
            .collect();
        let mut count_len = 1;
        let mut n = siblings;
        while n >= 0x80 {
            n >>= 7;
            count_len += 1;
        }
        let count = self.take("sibling counts", Class::Count, count_len);
        self.take(&format!("{name} siblings"), classes[1], siblings * digest);
        self.openings.push(OpeningLayout {
            whole: start..self.at,
            class: classes[0],
            leaves,
            count,
        });
    }

    /// The layout of `proof` at the shape `shape`.
    fn of<F: PrimeField64, EF: BasedVectorSpace<F>, const D: usize>(
        proof: &A2Proof<F, EF, D>,
        shape: &ProofShape,
    ) -> Self {
        let eb = elem_bytes::<F>();
        let ext = EF::DIMENSION * eb;
        let digest = D * eb;
        let (q, salt) = (shape.num_queries, shape.salt_elems * eb);
        let cap = shape.input_cap * digest;
        let mut l = Self::default();
        let r = l.take("main cap", Class::Transcript, cap);
        l.caps.push((Class::Transcript, r));
        l.take("lookup witness", Class::Witness("lookup"), eb);
        if shape.logup {
            let r = l.take("LogUp cap", Class::Transcript, cap);
            l.caps.push((Class::Transcript, r));
        }
        let r = l.take("quotient cap", Class::Transcript, cap);
        l.caps.push((Class::Transcript, r));
        l.take("out-of-domain witness", Class::Witness("ood"), eb);
        for t in &shape.trees {
            l.take("opened values", Class::Opened, t.points * t.width * ext);
        }
        l.take("batch witness", Class::Witness("batch"), eb);
        for layer in &shape.layers {
            let r = l.take("layer caps", Class::Queries, layer.cap * digest);
            l.caps.push((Class::Queries, r));
            l.take("commit witnesses", Class::Witness("commit"), eb);
        }
        l.take("final polynomial", Class::Queries, shape.final_len * ext);
        l.take("query witness", Class::Witness("query"), eb);
        for (t, o) in shape.trees.iter().zip(&proof.input_openings) {
            l.opening(
                "input",
                [Class::InputOpening; 2],
                q,
                t.width * eb,
                salt,
                o.siblings.len(),
                digest,
            );
        }
        for (layer, o) in shape.layers.iter().zip(&proof.layer_openings) {
            l.opening(
                "layer",
                [Class::Fold, Class::LayerOpening],
                q,
                ((1 << layer.log_arity) - 1) * ext,
                salt,
                o.siblings.len(),
                digest,
            );
        }
        l
    }
}

/// How many mutants to make.
#[derive(Clone, Copy)]
struct Effort {
    /// Distinct single-bit flips per field.
    flips: usize,
    /// Truncation lengths.
    truncations: usize,
    /// Elements set to `p` and to the width's maximum.
    elements: usize,
    /// Random byte strings.
    random: usize,
}

/// `n` distinct values of `0..max` (all of them if `max ≤ n`).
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

/// `proof` with the bytes of `a` and `b` (`a` before `b`) exchanged.
fn swapped(proof: &[u8], a: &Range<usize>, b: &Range<usize>) -> Vec<u8> {
    [
        &proof[..a.start],
        &proof[b.clone()],
        &proof[a.end..b.start],
        &proof[a.clone()],
        &proof[b.end..],
    ]
    .concat()
}

/// Verifies every mutant `mutate(i)`, `i < n`, in parallel: each must be
/// rejected with an error `allowed` accepts, without a panic.
fn run(
    what: &str,
    n: usize,
    mutate: impl Fn(usize) -> Vec<u8> + Sync,
    verify: &(impl Fn(&[u8]) -> Result<(), VerifyError> + Sync),
    allowed: impl Fn(&VerifyError) -> bool + Sync,
) -> usize {
    let failures: Vec<String> = (0..n)
        .into_par_iter()
        .filter_map(|i| {
            let mutant = mutate(i);
            match catch_unwind(AssertUnwindSafe(|| verify(&mutant))) {
                Ok(Err(e)) if allowed(&e) => None,
                Ok(Err(e)) => Some(format!("mutant {i}: rejected with {e:?}")),
                Ok(Ok(())) => Some(format!("mutant {i}: accepted")),
                Err(_) => Some(format!("mutant {i}: the verifier panicked")),
            }
        })
        .collect();
    assert!(
        failures.is_empty(),
        "{what}: {} of {n}: {:?}",
        failures.len(),
        &failures[..failures.len().min(5)]
    );
    println!("{what}: {n} mutants rejected");
    n
}

/// Every mutation of `proof`; the number of mutants.
fn fuzz<F: PrimeField64>(
    name: &str,
    proof: &[u8],
    layout: &Layout,
    effort: Effort,
    verify: impl Fn(&[u8]) -> Result<(), VerifyError> + Sync,
) -> usize {
    assert_eq!(layout.at, proof.len(), "the layout covers the proof");
    let eb = elem_bytes::<F>();
    let mut rng = StdRng::seed_from_u64(0xa2);
    let mut total = 0;
    let decoding = |e: &VerifyError| matches!(e, VerifyError::Decode(_));
    let exactly = |want: DecodeError| move |e: &VerifyError| matches!(e, VerifyError::Decode(got) if *got == want);

    for f in &layout.fields {
        let bits = sample(&mut rng, f.len() * 8, effort.flips);
        total += run(
            &format!("{name}: flip in {}", f.name),
            bits.len(),
            |i| {
                let mut m = proof.to_vec();
                m[f.byte(bits[i] / 8)] ^= 1 << (bits[i] % 8);
                m
            },
            &verify,
            |e| f.class.allows(e),
        );
    }

    // Truncated at a random length and at every field's ends.
    let mut cuts: BTreeSet<usize> = layout
        .fields
        .iter()
        .flat_map(|f| &f.ranges)
        .map(|r| r.start)
        .filter(|&cut| cut < proof.len())
        .collect();
    cuts.extend(sample(&mut rng, proof.len(), effort.truncations));
    let cuts: Vec<usize> = cuts.into_iter().collect();
    total += run(
        &format!("{name}: truncated"),
        cuts.len(),
        |i| proof[..cuts[i]].to_vec(),
        &verify,
        exactly(DecodeError::Eof),
    );
    let tails = [
        vec![0],
        vec![0xff],
        vec![0; eb],
        vec![1; 64],
        proof.to_vec(),
    ];
    total += run(
        &format!("{name}: padded"),
        tails.len(),
        |i| [proof, &tails[i]].concat(),
        &verify,
        exactly(DecodeError::TrailingBytes),
    );

    // Each sibling count duplicated, one more, one less.
    total += run(
        &format!("{name}: sibling count"),
        layout.openings.len() * 3,
        |i| {
            let r = layout.openings[i / 3].count.clone();
            let mut m = proof.to_vec();
            match i % 3 {
                0 => {
                    let count = proof[r.clone()].to_vec();
                    m.splice(r.end..r.end, count);
                }
                1 => m[r.start] = m[r.start].wrapping_add(1),
                _ => m[r.start] = m[r.start].wrapping_sub(1),
            }
            m
        },
        &verify,
        |e| Class::Count.allows(e),
    );

    // Two openings swapped, two leaves of one, two caps.
    let mut swaps: Vec<(Class, Range<usize>, Range<usize>)> = Vec::new();
    for (i, a) in layout.openings.iter().enumerate() {
        for b in &layout.openings[i + 1..] {
            swaps.push((Class::Count, a.whole.clone(), b.whole.clone()));
        }
        for (j, leaf) in a.leaves.iter().enumerate().skip(1) {
            swaps.push((a.class, a.leaves[j - 1].clone(), leaf.clone()));
        }
    }
    for (i, (class, a)) in layout.caps.iter().enumerate() {
        for (_, b) in &layout.caps[i + 1..] {
            assert_eq!(a.len(), b.len(), "one cap height: nothing else moves");
            swaps.push((*class, a.clone(), b.clone()));
        }
    }
    // Two queries of one leaf open it alike: not a mutation.
    swaps.retain(|(_, a, b)| proof[a.clone()] != proof[b.clone()]);
    for class in SWAPPED {
        let swaps: Vec<_> = swaps.iter().filter(|(c, ..)| *c == class).collect();
        total += run(
            &format!("{name}: swapped, {class:?}"),
            swaps.len(),
            |i| swapped(proof, &swaps[i].1, &swaps[i].2),
            &verify,
            |e| class.allows(e),
        );
    }

    // An element set to p, or to its width's maximum.
    let elements: Vec<usize> = layout
        .fields
        .iter()
        .filter(|f| f.class != Class::Count)
        .flat_map(|f| f.ranges.iter().flat_map(|r| r.clone().step_by(eb)))
        .collect();
    let picked = sample(&mut rng, elements.len(), effort.elements);
    total += run(
        &format!("{name}: element not below p"),
        picked.len() * 2,
        |i| {
            let at = elements[picked[i / 2]];
            let mut m = proof.to_vec();
            if i % 2 == 0 {
                m[at..at + eb].copy_from_slice(&F::ORDER_U64.to_le_bytes()[..eb]);
            } else {
                m[at..at + eb].fill(0xff);
            }
            m
        },
        &verify,
        exactly(DecodeError::NonCanonical),
    );

    // Random bytes.
    let seeds: Vec<(usize, u64)> = (0..effort.random)
        .map(|_| (rng.random_range(0..2 * proof.len()), rng.random()))
        .collect();
    total += run(
        &format!("{name}: random bytes"),
        seeds.len(),
        |i| {
            let mut rng = StdRng::seed_from_u64(seeds[i].1);
            (0..seeds[i].0).map(|_| rng.random()).collect()
        },
        &verify,
        decoding,
    );
    total
}

macro_rules! suite_tests {
    ($m:ident, $s:ident, $cfg:ident, $d:literal, $ef:ty, $ef2:ty, $s2:ident) => {
        mod $m {
            use super::*;

            type S = $s;

            #[test]
            fn mutants_rejected() {
                let effort = Effort {
                    flips: 48,
                    truncations: 64,
                    elements: 64,
                    random: 32,
                };
                $cfg::<S, $ef>::fuzz(&hash::<S>(), effort);
                $cfg::<S, $ef2>::fuzz(&hash::<S>(), effort);
            }

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn every_mutant_rejected_without_panic() {
                let effort = Effort {
                    flips: 4_000,
                    truncations: 2_000,
                    elements: 4_000,
                    random: 1_000,
                };
                let mut total = 0;
                for inst in statements::<S>().iter().take(3) {
                    total += $cfg::<S, $ef>::fuzz(inst, effort);
                }
                println!("{}: {total} mutants rejected", S::NAME);
            }
        }

        impl_fuzzed!($s, $cfg, $d, $ef);
        impl_fuzzed!($s, $cfg, $d, $ef2);
    };
}

/// A configuration type under the fuzzer.
trait Fuzzed<S: AirSuite> {
    /// Fuzzes an honest proof of `inst`; the number of mutants.
    fn fuzz(inst: &Instance<S>, effort: Effort) -> usize;
}

macro_rules! impl_fuzzed {
    ($s:ident, $cfg:ident, $d:literal, $ef:ty) => {
        impl Fuzzed<$s> for $cfg<$s, $ef> {
            fn fuzz(inst: &Instance<$s>, effort: Effort) -> usize {
                type F = <$s as Suite>::F;
                let cfg: Self = A2Config::new(
                    inst.id,
                    (inst.circuit)(),
                    params_without_grinding::<$s, $ef>(),
                )
                .expect("accepted");
                let key = cfg.setup();
                let bytes = inst.byte_inputs();
                let proof = cfg
                    .prove_with_entropy(&key, &inst.publics, &inst.witness, &bytes, entropy(21))
                    .expect("prove")
                    .bytes;
                let key = key.verifier_key();
                let verify = |m: &[u8]| cfg.verify(&key, &inst.publics, &bytes, m);
                verify(&proof).expect("the honest proof");
                let shape = cfg.proof_shape();
                let parts = decode::<$s, $ef, $d>(&proof, &shape).expect("decode");
                let layout = Layout::of::<F, $ef, $d>(&parts, &shape);
                let name = format!(
                    "{} {} k = {}",
                    <$s>::NAME,
                    inst.name,
                    <$ef as BasedVectorSpace<F>>::DIMENSION
                );
                fuzz::<F>(&name, &proof, &layout, effort, verify)
            }
        }
    };
}

for_each_suite!(suite_tests);
