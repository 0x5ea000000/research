//! Block-repeated matrices: a statement's BLAKE3 compressions (175 in PoL) as
//! copies of two block matrices (`blake3`, the generic compression, and `merkle-node`,
//! the swap and compression of one Merkle level), so that the verifier
//! evaluates `Ã, B̃, C̃` at a point without reading every non-zero.
//!
//! **Layout.** A copy's rows fill an aligned block of `2^{log_rows}` rows.
//! Its columns are *groups*, each a power of two of variables at an aligned
//! position of `z`: its own variables, split into the binary decomposition
//! of their count (largest first, so a copy wastes no column), then the
//! external groups it reads (the previous level's output, the selector, the
//! constant). The own groups of one size are stacked over a type's copies;
//! the rest of the witness follows. Rows outside every block are the glue,
//! placed after the blocks' rows. With `row = rb·2^{log_rows} + i` and a
//! column of group `g` at `blk_g·2^{l_g} + j`,
//!
//! `M̃(x, y) = gluẽ(x, y) + Σ_copies eq(x_hi, rb)·Σ_g eq(y_hi_g, blk_g)·B_g(x_lo, y_lo_g)`,
//!
//! `B_g` the block's own multilinear extension restricted to group `g`. The
//! verifier reads each block's non-zeros once, the copies through two
//! short `eq` products each, and the glue's non-zeros one product each.
//!
//! **Soundness of the representation.** [`Blocked::from_r1cs`] reads every
//! copy's rows as (group, offset) entries and refuses unless they equal the
//! first copy's; the instance ([`Blocked::expand`]) is the expansion of the
//! blocks and the glue, and its digest is what the transcript binds. So the
//! matrices the verifier evaluates are the bound ones by construction.

use core::ops::Range;
use std::borrow::Cow;
use std::collections::HashMap;

use rayon::prelude::*;

use crate::circuit::gadgets::block_output;
use crate::circuit::instance::{Instance, MatrixEval, assignment, digest};
use crate::circuit::r1cs::{BlockRec, R1cs, bytes_bits};
use crate::code::{SplitEq, eq_table};
use crate::field::{EF, Field, PAR_MIN, PrimeCharacteristicRing, add_scaled};
use crate::ring_switch::MASK;

/// A column inside a block: (group, offset).
type Entry = (u32, u32);

/// One block type with its copies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockType {
    /// The type's name.
    pub name: &'static str,
    /// A copy fills `2^{log_rows}` rows.
    pub log_rows: usize,
    /// `log2` of each group's size: the own groups, then the external ones
    /// (the constant last).
    pub groups: Vec<usize>,
    /// The own groups, the first ones.
    pub own: usize,
    /// Per local row, its entries in `A`, `B`, `C`.
    pub rows: Vec<[Vec<Entry>; 3]>,
    /// Per local row, the variable that it fixes ([`R1cs::definitions`]).
    defs: Vec<Option<Entry>>,
    /// Per copy, its row block and each group's block (`z` index `>> l_g`).
    pub copies: Vec<(u32, Vec<u32>)>,
}

/// A constraint system's matrices as repeated blocks and glue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Blocked {
    /// `n`: each half of `z` has `2^n` bits.
    pub log_half: usize,
    /// The public values.
    pub num_public: usize,
    /// The witness bits.
    pub num_witness: usize,
    /// Rows used, blocks and glue (the rest are zero).
    pub num_rows: usize,
    /// The block types.
    pub types: Vec<BlockType>,
    /// The rows outside every block: (row, the `z` indices of `A`, `B`, `C`).
    pub glue: Vec<(u32, [Vec<u32>; 3])>,
    plan: Plan,
}

/// The order in which [`Blocked::witness`] computes the assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Plan {
    /// The `z` index of every free witness input, in [`R1cs::inputs`]' order.
    inputs: Vec<u32>,
    /// Per glue row, the `z` index that it fixes.
    glue: Vec<Option<u32>>,
    /// The copies in the circuit's order: the glue rows before it, its type,
    /// its number.
    copies: Vec<(usize, usize, usize)>,
}

/// A block type while laying out: its name, records, own group sizes
/// (log2, largest first), `log_rows`, and each copy's row block.
type TypeLayout = (&'static str, Vec<BlockRec>, Vec<usize>, usize, Vec<u32>);

/// Where every variable and row goes. Needs no stored constraint, so the
/// prover's witness generation uses it too.
pub struct Layout {
    /// `n`: each half of `z` has `2^n` bits.
    pub log_half: usize,
    /// The witness bits.
    pub num_witness: usize,
    /// `z` index of every variable.
    pub z: Vec<u32>,
    types: Vec<TypeLayout>,
    /// The first glue row: the constraints outside every block follow in order.
    glue_start: usize,
    /// Rows used, blocks and glue.
    pub num_rows: usize,
}

fn log2_ceil(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}

impl Layout {
    /// The layout of `cs`.
    ///
    /// # Panics
    ///
    /// If the copies of a type differ in size.
    pub fn of(cs: &R1cs) -> Layout {
        let n = cs.assignment().len();
        let mut types: Vec<TypeLayout> = Vec::new();
        for rec in &cs.blocks {
            match types.iter_mut().find(|t| t.0 == rec.ty) {
                Some(t) => t.1.push(rec.clone()),
                None => types.push((rec.ty, vec![rec.clone()], Vec::new(), 0, Vec::new())),
            }
        }
        for t in &mut types {
            let own = t.1[0].vars.len();
            let rows = t.1[0].rows.len();
            assert!(
                t.1.iter()
                    .all(|r| r.vars.len() == own && r.rows.len() == rows),
                "copies of {} differ in size",
                t.0
            );
            t.2 = (0..usize::BITS as usize)
                .rev()
                .filter(|b| own >> b & 1 == 1)
                .collect();
            t.3 = log2_ceil(rows.max(1));
        }
        // Columns: the own groups stacked by size, largest first, so every
        // region starts aligned to its size; then the other witness variables.
        let mut pos = vec![u32::MAX; n];
        let mut regions: Vec<(usize, usize, usize)> = Vec::new(); // (log size, type, group)
        for (ti, t) in types.iter().enumerate() {
            regions.extend(t.2.iter().enumerate().map(|(g, &l)| (l, ti, g)));
        }
        regions.sort_by_key(|r| core::cmp::Reverse(r.0));
        let mut offset = 0usize;
        for &(l, ti, g) in &regions {
            let t = &types[ti];
            let start: usize = t.2[..g].iter().map(|&b| 1usize << b).sum();
            for (c, rec) in t.1.iter().enumerate() {
                for j in 0..1usize << l {
                    pos[rec.vars.start as usize + start + j] = (offset + (c << l) + j) as u32;
                }
            }
            offset += t.1.len() << l;
        }
        let mut is_public = vec![false; n];
        cs.public_vars()
            .iter()
            .for_each(|&v| is_public[v as usize] = true);
        for v in 1..n {
            if !is_public[v] && pos[v] == u32::MAX {
                pos[v] = offset as u32;
                offset += 1;
            }
        }
        let num_witness = offset;
        assert_eq!(num_witness, cs.num_witness());
        // Rows: each type's copies in aligned blocks, largest blocks first.
        let mut order: Vec<usize> = (0..types.len()).collect();
        order.sort_by_key(|&ti| core::cmp::Reverse(types[ti].3));
        let mut row = 0usize;
        for ti in order {
            let t = &mut types[ti];
            t.4 = (0..t.1.len()).map(|c| ((row >> t.3) + c) as u32).collect();
            row += t.1.len() << t.3;
        }
        let in_blocks: usize = types.iter().map(|t| t.1.len() * t.1[0].rows.len()).sum();
        let num_rows = row + cs.num_constraints() - in_blocks;
        let need = (64 * (num_witness.div_ceil(64) + MASK))
            .max(1 + cs.num_public())
            .max(num_rows.div_ceil(2))
            .max(1);
        let log_half = log2_ceil(need).max(6);
        let mut z = vec![0u32; n];
        for (j, &v) in cs.public_vars().iter().enumerate() {
            z[v as usize] = 1 + j as u32;
        }
        for v in 1..n {
            if !is_public[v] {
                z[v] = (1 << log_half) + pos[v];
            }
        }
        Layout {
            log_half,
            num_witness,
            z,
            types,
            glue_start: row,
            num_rows,
        }
    }

    /// The witness bits in column order.
    pub fn witness(&self, cs: &R1cs) -> Vec<bool> {
        let half = 1u32 << self.log_half;
        let mut w = vec![false; self.num_witness];
        for (v, &val) in cs.assignment().iter().enumerate() {
            if self.z[v] >= half {
                w[(self.z[v] - half) as usize] = val;
            }
        }
        w
    }
}

/// `eq(p, idx)`, `idx`'s bits against `p`, the first coordinate the most
/// significant.
fn eq_at(p: &[EF], idx: u32) -> EF {
    let n = p.len();
    p.iter().enumerate().fold(EF::ONE, |acc, (k, &x)| {
        acc * if idx >> (n - 1 - k) & 1 == 1 {
            x
        } else {
            EF::ONE + x
        }
    })
}

/// The XOR of the bits of `z` at `cols`.
fn xor_bits(z: &[bool], cols: &[u32]) -> bool {
    cols.iter().fold(false, |acc, &c| acc ^ z[c as usize])
}

/// Copies whose values one [`Lanes`] holds.
const LANES: usize = 256;

/// A bit of each of [`LANES`] copies.
type Lanes = [u64; LANES / 64];

/// The first of `ids` if they are consecutive: the copies then fill one run,
/// which is split among threads.
fn run(mut ids: impl Iterator<Item = u32>) -> Option<usize> {
    let first = ids.next()?;
    let consecutive = ids.enumerate().all(|(c, id)| id == first + 1 + c as u32);
    consecutive.then_some(first as usize)
}

/// The XOR of the `values` of `entries`.
#[inline(always)]
fn parity(values: &[Lanes], entries: &[Entry], at: impl Fn(&Entry) -> usize) -> Lanes {
    let mut acc = Lanes::default();
    for e in entries {
        acc.iter_mut()
            .zip(&values[at(e)])
            .for_each(|(a, &x)| *a ^= x);
    }
    acc
}

impl BlockType {
    /// The offset of each group in a copy's variables laid end to end, and
    /// their number.
    fn starts(&self) -> (Vec<usize>, usize) {
        let mut at = 0;
        let starts = self
            .groups
            .iter()
            .map(|&l| {
                at += 1 << l;
                at - (1 << l)
            })
            .collect();
        (starts, at)
    }

    /// The values in `z` of the variables of at most [`LANES`] `copies`.
    fn load(&self, z: &[bool], copies: &[(u32, Vec<u32>)]) -> Vec<Lanes> {
        let (starts, vars) = self.starts();
        let mut values = vec![Lanes::default(); vars];
        for (g, (&start, &l)) in starts.iter().zip(&self.groups).enumerate() {
            let group = values[start..start + (1 << l)].par_chunks_mut(512);
            group.enumerate().for_each(|(k, values)| {
                for (c, (_, blocks)) in copies.iter().enumerate() {
                    let from = ((blocks[g] as usize) << l) + 512 * k;
                    for (v, &bit) in values.iter_mut().zip(&z[from..]) {
                        v[c / 64] |= u64::from(bit) << (c % 64);
                    }
                }
            });
        }
        values
    }

    /// The own variables of every copy, from the inputs and outputs of the
    /// copies in `z`: the rows in order, [`LANES`] copies at a time.
    fn solve(&self, z: &mut [bool]) {
        let (starts, _) = self.starts();
        let at = |&(g, j): &Entry| starts[g as usize] + j as usize;
        for copies in self.copies.chunks(LANES) {
            let mut values = self.load(z, copies);
            for (row, def) in self.rows.iter().zip(&self.defs) {
                let Some(def) = def else { continue };
                let [a, b, c] = row.each_ref().map(|entries| parity(&values, entries, at));
                // What the row is off by, its variable included.
                let v = &mut values[at(def)];
                *v = core::array::from_fn(|i| v[i] ^ (a[i] & b[i]) ^ c[i]);
            }
            for (g, (&start, &l)) in starts.iter().zip(&self.groups).enumerate().take(self.own) {
                let first = run(copies.iter().map(|c| c.1[g])).expect("consecutive own groups");
                let groups = z[first << l..][..copies.len() << l].par_chunks_mut(1 << l);
                groups.enumerate().for_each(|(c, bits)| {
                    for (bit, v) in bits.iter_mut().zip(&values[start..]) {
                        *bit = v[c / 64] >> (c % 64) & 1 == 1;
                    }
                });
            }
        }
    }

    /// Adds every copy's rows of `[Az, Bz, Cz]` to `out`, [`LANES`] copies at
    /// a time.
    fn products(&self, z: &[bool], out: &mut [Vec<bool>; 3]) {
        let (starts, _) = self.starts();
        let at = |&(g, j): &Entry| starts[g as usize] + j as usize;
        let first = run(self.copies.iter().map(|c| c.0)).expect("copies in consecutive row blocks");
        for (batch, copies) in self.copies.chunks(LANES).enumerate() {
            let values = self.load(z, copies);
            let rows: Vec<[Lanes; 3]> = self
                .rows
                .par_iter()
                .with_min_len(256)
                .map(|row| row.each_ref().map(|entries| parity(&values, entries, at)))
                .collect();
            let from = (first + batch * LANES) << self.log_rows;
            for (m, out) in out.iter_mut().enumerate() {
                let copies =
                    out[from..][..copies.len() << self.log_rows].par_chunks_mut(1 << self.log_rows);
                copies.enumerate().for_each(|(c, out)| {
                    for (out, row) in out.iter_mut().zip(&rows) {
                        *out = row[m][c / 64] >> (c % 64) & 1 == 1;
                    }
                });
            }
        }
    }
}

impl Blocked {
    /// The blocked form of a circuit built with `store`, its public values
    /// and its witness (column order). Panics if a copy's rows differ from
    /// its type's first copy, an external group is not placed as a group, or
    /// the inputs do not determine the assignment ([`R1cs::definitions`]).
    pub fn from_r1cs(cs: &R1cs) -> (Blocked, Vec<bool>, Vec<bool>) {
        let lay = Layout::of(cs);
        let st = cs.constraints();
        let free = [cs.public_vars(), cs.inputs()].concat();
        let defs = cs.definitions(&free).expect("the inputs fix the rest");
        let mut in_block = vec![false; st.len()];
        let mut types = Vec::new();
        for (name, recs, own, log_rows, row_blocks) in &lay.types {
            let sizes: Vec<usize> = own.iter().map(|&b| 1usize << b).collect();
            let starts: Vec<usize> = (0..own.len()).map(|g| sizes[..g].iter().sum()).collect();
            type Rows = (Vec<[Vec<Entry>; 3]>, Vec<Option<Entry>>);
            let mut pattern: Option<Rows> = None;
            let mut groups = own.clone();
            let mut copies = Vec::new();
            for (c, rec) in recs.iter().enumerate() {
                let mut ext: Vec<Vec<u32>> = rec.groups.clone();
                ext.push(vec![0]);
                let ext_logs: Vec<usize> = ext
                    .iter()
                    .map(|g| {
                        assert!(
                            g.len().is_power_of_two(),
                            "{name}: a group of {} variables",
                            g.len()
                        );
                        g.len().trailing_zeros() as usize
                    })
                    .collect();
                if c == 0 {
                    groups.extend(&ext_logs);
                } else {
                    assert_eq!(
                        groups[own.len()..],
                        ext_logs[..],
                        "{name}: copy {c} has other external groups"
                    );
                }
                let mut ext_of: HashMap<u32, Entry> = HashMap::new();
                for (g, vars) in ext.iter().enumerate() {
                    for (j, &v) in vars.iter().enumerate() {
                        ext_of.insert(v, ((own.len() + g) as u32, j as u32));
                    }
                }
                let entry = |v: u32| -> Entry {
                    if rec.vars.contains(&v) {
                        let l = (v - rec.vars.start) as usize;
                        let g = starts.iter().rposition(|&s| s <= l).unwrap();
                        (g as u32, (l - starts[g]) as u32)
                    } else {
                        *ext_of.get(&v).unwrap_or_else(|| {
                            panic!("{name}: copy {c} reads variable {v} outside its groups")
                        })
                    }
                };
                let rows: Vec<[Vec<Entry>; 3]> = rec
                    .rows
                    .clone()
                    .map(|r| {
                        in_block[r] = true;
                        core::array::from_fn(|m| {
                            let mut e: Vec<Entry> = st[r][m].iter().map(|&v| entry(v)).collect();
                            e.sort_unstable();
                            e
                        })
                    })
                    .collect();
                let fixes = defs[rec.rows.clone()].iter().map(|v| v.map(entry));
                let rows = (rows, fixes.collect());
                match &pattern {
                    None => pattern = Some(rows),
                    Some(p) => assert!(*p == rows, "{name}: copy {c} differs from copy 0"),
                }
                // Group blocks: own groups from their first variable, external
                // ones checked contiguous and aligned.
                let mut blocks: Vec<u32> = (0..own.len())
                    .map(|g| lay.z[rec.vars.start as usize + starts[g]] >> own[g])
                    .collect();
                for (g, vars) in ext.iter().enumerate() {
                    let l = ext_logs[g];
                    let base = lay.z[vars[0] as usize];
                    assert!(
                        base.is_multiple_of(1 << l)
                            && vars
                                .iter()
                                .enumerate()
                                .all(|(j, &v)| lay.z[v as usize] == base + j as u32),
                        "{name}: copy {c}'s external group {g} is not an aligned run of columns"
                    );
                    blocks.push(base >> l);
                }
                copies.push((row_blocks[c], blocks));
            }
            let (rows, defs) = pattern.unwrap_or_default();
            types.push(BlockType {
                name,
                log_rows: *log_rows,
                groups,
                own: own.len(),
                rows,
                defs,
                copies,
            });
        }
        let map = |lc: &Vec<u32>| -> Vec<u32> {
            let mut c: Vec<u32> = lc.iter().map(|&v| lay.z[v as usize]).collect();
            c.sort_unstable();
            c
        };
        let glue: Vec<(u32, [Vec<u32>; 3])> = st
            .iter()
            .enumerate()
            .filter(|(r, _)| !in_block[*r])
            .enumerate()
            .map(|(k, (_, abc))| {
                (
                    (lay.glue_start + k) as u32,
                    core::array::from_fn(|m| map(&abc[m])),
                )
            })
            .collect();
        let z = |v: u32| lay.z[v as usize];
        let mut in_blocks = 0;
        let mut seen = vec![0; types.len()];
        let plan = Plan {
            inputs: cs.inputs().iter().map(|&v| z(v)).collect(),
            glue: (defs.iter().zip(&in_block))
                .filter(|(_, block)| !**block)
                .map(|(v, _)| v.map(z))
                .collect(),
            copies: (cs.blocks.iter())
                .map(|rec| {
                    let t = types.iter().position(|t: &BlockType| t.name == rec.ty);
                    let t = t.expect("a type per copy");
                    let before = rec.rows.start - in_blocks;
                    in_blocks += rec.rows.len();
                    seen[t] += 1;
                    (before, t, seen[t] - 1)
                })
                .collect(),
        };
        let publics = cs
            .public_vars()
            .iter()
            .map(|&v| cs.assignment()[v as usize])
            .collect();
        let witness = lay.witness(cs);
        let b = Blocked {
            log_half: lay.log_half,
            num_public: cs.num_public(),
            num_witness: lay.num_witness,
            num_rows: lay.num_rows,
            types,
            glue,
            plan,
        };
        (b, publics, witness)
    }

    /// The witness (column order) that the circuit computes from the public
    /// values and the free witness inputs, both in the order of their
    /// allocation, satisfying or not. Each copy's output comes from the hash
    /// itself (`block_output`), the glue rows give the inputs of the next
    /// ones, and the copies' other variables are solved together at the end.
    ///
    /// # Panics
    ///
    /// If `publics` or `inputs` do not have the circuit's length.
    pub fn witness(&self, publics: &[bool], inputs: &[bool]) -> Vec<bool> {
        let plan = &self.plan;
        assert_eq!(
            (publics.len(), inputs.len()),
            (self.num_public, plan.inputs.len()),
            "the statement's shape"
        );
        let mut z = assignment(self.log_half, publics, &[]);
        for (&at, &bit) in plan.inputs.iter().zip(inputs) {
            z[at as usize] = bit;
        }
        let glue = |z: &mut [bool], rows: Range<usize>| {
            for ((_, abc), def) in self.glue[rows.clone()].iter().zip(&plan.glue[rows]) {
                if let Some(v) = def {
                    let [a, b, c] = abc.each_ref().map(|cols| xor_bits(z, cols));
                    z[*v as usize] ^= a & b ^ c;
                }
            }
        };
        let mut done = 0;
        for &(before, t, copy) in &plan.copies {
            glue(&mut z, done..before);
            done = before;
            let t = &self.types[t];
            let range = |g: usize| {
                let l = t.groups[g];
                let from = (t.copies[copy].1[g] as usize) << l;
                from..from + (1 << l)
            };
            // The last external group is the constant.
            let groups: Vec<&[bool]> = (t.own..t.groups.len() - 1).map(|g| &z[range(g)]).collect();
            let out = bytes_bits(&block_output(t.name, &z[range(0)], &groups));
            z[range(0)][..256].copy_from_slice(&out);
        }
        glue(&mut z, done..self.glue.len());
        self.types.iter().for_each(|t| t.solve(&mut z));
        let half = 1 << self.log_half;
        z[half..half + self.num_witness].to_vec()
    }

    /// Every row: the copies expanded, then the glue.
    fn rows(&self) -> impl Iterator<Item = [Vec<u32>; 3]> {
        let mut copies: Vec<_> = (self.types.iter())
            .flat_map(|t| {
                t.copies
                    .iter()
                    .map(move |(rb, blocks)| (rb << t.log_rows, t, blocks))
            })
            .collect();
        copies.sort_unstable_by_key(|c| c.0);
        let blocks = copies.into_iter().flat_map(|(_, t, blocks)| {
            (0..1 << t.log_rows).map(move |i| match t.rows.get(i) {
                None => Default::default(),
                Some(row) => row.each_ref().map(|entries| {
                    let column = |&(g, j): &Entry| (blocks[g as usize] << t.groups[g as usize]) | j;
                    let mut c: Vec<u32> = entries.iter().map(column).collect();
                    c.sort_unstable();
                    c
                }),
            })
        });
        blocks.chain(self.glue.iter().map(|(_, abc)| abc.clone()))
    }

    /// The instance these matrices are, every row expanded.
    pub fn expand(&self) -> Instance {
        Instance {
            log_half: self.log_half,
            num_public: self.num_public,
            num_witness: self.num_witness,
            rows: self.rows().collect(),
        }
    }

    /// The digest of [`Self::expand`], one row at a time.
    pub fn digest(&self) -> [u8; 32] {
        let dims = [self.log_half, self.num_public, self.num_witness];
        digest(dims, self.num_rows, self.rows())
    }

    /// Per type and matrix, `B_g(x_lo, y_lo_g)` for every group `g`.
    fn block_evals(t: &BlockType, x_lo: &[EF], y: &[EF]) -> [Vec<EF>; 3] {
        let ex = eq_table(x_lo);
        let nvar = y.len();
        let mut ey: HashMap<usize, Vec<EF>> = HashMap::new();
        for &l in &t.groups {
            ey.entry(l).or_insert_with(|| eq_table(&y[nvar - l..]));
        }
        let tabs: Vec<&Vec<EF>> = t.groups.iter().map(|l| &ey[l]).collect();
        let mut out: [Vec<EF>; 3] = core::array::from_fn(|_| vec![EF::ZERO; t.groups.len()]);
        let mut s = vec![EF::ZERO; t.groups.len()];
        for (i, r) in t.rows.iter().enumerate() {
            for (m, entries) in r.iter().enumerate() {
                if entries.is_empty() {
                    continue;
                }
                for &(g, j) in entries {
                    s[g as usize] += tabs[g as usize][j as usize];
                }
                for (o, x) in out[m].iter_mut().zip(s.iter_mut()) {
                    if !x.is_zero() {
                        *o += ex[i] * *x;
                        *x = EF::ZERO;
                    }
                }
            }
        }
        out
    }
}

impl MatrixEval for Blocked {
    fn eval(&self, x: &[EF], y: &[EF]) -> [EF; 3] {
        let nvar = x.len();
        let mut out = [EF::ZERO; 3];
        let (ex, ey) = (SplitEq::new(x, nvar / 2), SplitEq::new(y, nvar / 2));
        for (row, abc) in &self.glue {
            let wx = ex.at(*row as usize);
            for (o, cols) in out.iter_mut().zip(abc) {
                if !cols.is_empty() {
                    let s: EF = cols.iter().map(|&c| ey.at(c as usize)).sum();
                    *o += wx * s;
                }
            }
        }
        for t in &self.types {
            let b = Self::block_evals(t, &x[nvar - t.log_rows..], y);
            for (rb, blocks) in &t.copies {
                let wx = eq_at(&x[..nvar - t.log_rows], *rb);
                let wy: Vec<EF> = blocks
                    .iter()
                    .zip(&t.groups)
                    .map(|(&blk, &l)| eq_at(&y[..nvar - l], blk))
                    .collect();
                for (o, bm) in out.iter_mut().zip(&b) {
                    let s: EF = wy.iter().zip(bm).map(|(&w, &v)| w * v).sum();
                    *o += wx * s;
                }
            }
        }
        out
    }

    /// `τ = Σ_M ρ^M·Mᵀ·eq(α, ·)`: per type, the block's transpose against
    /// `eq(α_lo, ·)` once, then each copy's columns scaled by `eq(α_hi, rb)`.
    fn tau(&self, alpha: &[EF], rho: EF) -> Vec<EF> {
        let nvar = alpha.len();
        let w = [EF::ONE, rho, rho * rho];
        let mut tau = EF::zero_vec(1 << nvar);
        let ex = SplitEq::new(alpha, nvar / 2);
        for (row, abc) in &self.glue {
            let wx = ex.at(*row as usize);
            for (k, cols) in abc.iter().enumerate() {
                let v = w[k] * wx;
                cols.iter().for_each(|&c| tau[c as usize] += v);
            }
        }
        for t in &self.types {
            let e = eq_table(&alpha[nvar - t.log_rows..]);
            let mut v: Vec<Vec<EF>> = t.groups.iter().map(|&l| vec![EF::ZERO; 1 << l]).collect();
            for (i, r) in t.rows.iter().enumerate() {
                for (k, entries) in r.iter().enumerate() {
                    let x = w[k] * e[i];
                    entries
                        .iter()
                        .for_each(|&(g, j)| v[g as usize][j as usize] += x);
                }
            }
            let weights: Vec<EF> = t
                .copies
                .iter()
                .map(|(rb, _)| eq_at(&alpha[..nvar - t.log_rows], *rb))
                .collect();
            for (g, (&l, v)) in t.groups.iter().zip(&v).enumerate() {
                let blocks = t.copies.iter().map(|(_, blocks)| blocks[g]);
                if let Some(first) = run(blocks.clone()) {
                    tau[first << l..][..t.copies.len() << l]
                        .par_chunks_mut(1 << l)
                        .zip(&weights)
                        .with_min_len(PAR_MIN >> l.min(12))
                        .for_each(|(tau, &w)| add_scaled(tau, w, v));
                } else {
                    for (b, &w) in blocks.zip(&weights) {
                        add_scaled(&mut tau[(b as usize) << l..][..1 << l], w, v);
                    }
                }
            }
        }
        tau
    }

    fn products(&self, z: &[bool]) -> [Vec<bool>; 3] {
        let mut out: [Vec<bool>; 3] = core::array::from_fn(|_| vec![false; 2 << self.log_half]);
        self.types.iter().for_each(|t| t.products(z, &mut out));
        for (row, abc) in &self.glue {
            for (out, cols) in out.iter_mut().zip(abc) {
                out[*row as usize] = xor_bits(z, cols);
            }
        }
        out
    }

    fn instance(&self) -> Cow<'_, Instance> {
        Cow::Owned(self.expand())
    }
}
