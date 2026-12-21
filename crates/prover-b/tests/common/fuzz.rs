//! The proof-byte fuzzer of provers B and C (each one's `tests/fuzz.rs`): a
//! proof cut into its fields ([`Cursor`], [`Layout`]), and its mutants
//! verified and counted ([`fuzz_proof`]). What it needs of a prover is the
//! layout and the verdict.

use std::collections::BTreeSet;
use std::marker::PhantomData;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use p3_field::PrimeField64;
use pq_primitives::Suite;
use pq_prover_b::encode::{Writer, elem_bytes};
use pq_prover_b::merkle::{Cap, MultiOpening};
use rand::RngExt;
use rand::rngs::StdRng;
use rayon::prelude::*;

/// How many mutants to make of one proof, where a count is chosen.
#[derive(Clone, Copy)]
pub struct Effort {
    /// Distinct single-bit flips per field.
    pub flips: usize,
    /// Random truncation lengths.
    pub truncations: usize,
    /// Elements set to `p` (and to the width's maximum) per multi-opening.
    pub opening_elems: usize,
}

/// `(mutants, accepted, panicked)`.
pub type Totals = (usize, usize, usize);

/// A proof field: its name and byte ranges.
pub struct Field {
    pub name: String,
    pub ranges: Vec<Range<usize>>,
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
pub struct OpeningLayout {
    pub whole: Range<usize>,
    pub lengths: [Range<usize>; 2],
    pub leaves: Vec<Range<usize>>,
}

/// The layout of a proof (spec §12.4): its fields, in order, and its
/// multi-openings.
pub struct Layout {
    pub fields: Vec<Field>,
    pub openings: Vec<OpeningLayout>,
    /// Every fixed-width element outside the multi-openings.
    pub elems: Vec<usize>,
    /// The IOPP's round caps.
    pub caps: Vec<Range<usize>>,
    /// The IOPP's round messages (STIR's and WHIR's), each whole.
    pub rounds: Vec<Range<usize>>,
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
pub struct Cursor<S: Suite> {
    pub at: usize,
    pub lay: Layout,
    _suite: PhantomData<S>,
}

impl<S: Suite> Cursor<S>
where
    S::F: PrimeField64,
{
    pub fn new() -> Self {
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
    pub fn exts(&mut self, name: &str, n: usize, k: usize) {
        if n > 0 {
            self.take(name, n * k * Self::eb());
        }
    }

    /// One element.
    pub fn elem(&mut self, name: &str) {
        self.take(name, Self::eb());
    }

    /// A cap, as part of field `name`; `round` marks one of the IOPP's
    /// round caps.
    pub fn cap(&mut self, name: &str, cap: &Cap<S>, round: bool) {
        let r = self.take(name, cap.len() * S::DIGEST_LEN * Self::eb());
        if round {
            self.lay.caps.push(r);
        }
    }

    /// A multi-opening, as part of field `name`.
    pub fn opening(&mut self, name: &str, o: &MultiOpening<S>) {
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

/// Verifies every mutant of `proof`, of layout `lay`, and prints the counts of
/// each mutation; `verify` is whether a proof is accepted, `to_p` the fields
/// whose every coordinate is also set to `p`, `what` the proof's name.
pub fn fuzz_proof<S: Suite>(
    what: &str,
    proof: &[u8],
    lay: &Layout,
    to_p: &[&str],
    effort: Effort,
    rng: &mut StdRng,
    verify: impl Fn(&[u8]) -> bool + Sync,
) -> Totals
where
    S::F: PrimeField64,
{
    assert!(verify(proof), "the honest proof");
    let t = Instant::now();
    let verify = &verify;
    let eb = elem_bytes::<S::F>();
    let mut rows: Vec<(String, (usize, usize, usize))> = Vec::new();

    // Single-bit flips, per field.
    for f in &lay.fields {
        let bits = sample(rng, f.bytes() * 8, effort.flips);
        let c = Counts::default();
        c.run(
            bits.len(),
            |i| {
                let mut m = proof.to_vec();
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
    cuts.extend(sample(rng, proof.len(), effort.truncations));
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
        proof.to_vec(),
    ];
    let c = Counts::default();
    c.run(tails.len(), |i| [proof, &tails[i]].concat(), verify);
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
            let mut m = proof.to_vec();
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
        for i in sample(rng, inner.len(), effort.opening_elems) {
            positions.push(inner[i]);
        }
    }
    let p_bytes = S::F::ORDER_U64.to_le_bytes();
    let c = Counts::default();
    c.run(
        positions.len() * 2,
        |i| {
            let at = positions[i / 2];
            let mut m = proof.to_vec();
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
            let mut m = proof.to_vec();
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

    // Each coordinate of the fields `to_p` set to p.
    let coordinates: Vec<usize> = lay
        .fields
        .iter()
        .filter(|f| to_p.contains(&f.name.as_str()))
        .flat_map(|f| f.ranges.iter().flat_map(|r| r.clone().step_by(eb)))
        .collect();
    assert!(!coordinates.is_empty(), "a field of `to_p`");
    let c = Counts::default();
    c.run(
        coordinates.len(),
        |i| {
            let mut m = proof.to_vec();
            m[coordinates[i]..coordinates[i] + eb].copy_from_slice(&p_bytes[..eb]);
            m
        },
        verify,
    );
    rows.push((to_p.join(" or ") + " = p", c.get()));

    let mut sum = (0, 0, 0);
    for (name, (n, a, pn)) in &rows {
        println!("{what}: {name}: {n} mutants, {a} accepted, {pn} panics");
        sum = (sum.0 + n, sum.1 + a, sum.2 + pn);
    }
    println!(
        "{what} ({} bytes): {} mutants, {} accepted, {} panics, {:.1} s",
        proof.len(),
        sum.0,
        sum.1,
        sum.2,
        t.elapsed().as_secs_f64()
    );
    sum
}
