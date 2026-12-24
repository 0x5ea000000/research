//! Rank-1 constraint system over GF(2), built together with its assignment.
//!
//! A variable is a bit; variable 0 is the constant 1. A linear combination
//! ([`Lc`]) is a set of variables, its value their XOR, so XOR and rotations
//! are free. A constraint is `<A,z>·<B,z> = <C,z>`; every product (AND) costs
//! one. Over GF(2) every variable is a bit, so no booleanity constraint exists.
//!
//! Gadgets compute every new variable's value when they allocate it, and every
//! constraint is checked on the assignment when it is added: the assignment is
//! final at that point (no variable is ever reassigned), so this is the
//! satisfaction check of the full assignment. With `store`, the constraints are
//! also kept so that [`R1cs::check`] can re-run it on a modified assignment.

use std::collections::BTreeMap;

/// Sorted, distinct variable indices; the value is their XOR. Variable 0 is 1.
pub type Lc = Vec<u32>;
/// A bit vector, least significant bit first.
pub type Bits = Vec<Lc>;

/// The empty combination, 0.
pub fn zero() -> Lc {
    Vec::new()
}
/// The constant 1.
pub fn one() -> Lc {
    vec![0]
}
/// The constant `b`.
pub fn constant(b: bool) -> Lc {
    if b { one() } else { zero() }
}

/// `a ⊕ b`: the symmetric difference of two sorted sets.
pub fn xor(a: &Lc, b: &Lc) -> Lc {
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::with_capacity(a.len() + b.len());
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// `a·b` when it is linear: a constant factor, `a = b` (`x² = x` over GF(2))
/// or `a = b ⊕ 1` (`x(x+1) = 0`). Otherwise `None`: it needs a constraint.
pub fn linear_product(a: &Lc, b: &Lc) -> Option<Lc> {
    if a.is_empty() || b.is_empty() {
        Some(zero())
    } else if a[..] == [0] {
        Some(b.clone())
    } else if b[..] == [0] || a == b {
        Some(a.clone())
    } else if xor(a, b)[..] == [0] {
        Some(zero())
    } else {
        None
    }
}

/// The longest linear combination that [`R1cs::compact`] keeps as it is.
pub const MAX_LC: usize = 32;

/// Counts of one gadget scope.
#[derive(Clone, Debug, Default)]
pub struct Stat {
    /// Times the scope was entered.
    pub calls: usize,
    /// Its constraints.
    pub constraints: usize,
    /// Witness variables allocated in the scope (public inputs excluded).
    pub vars: usize,
    /// Non-zero entries of A, B and C.
    pub nnz: usize,
    /// Constraints per call → number of calls with that cost.
    pub per_call: BTreeMap<usize, usize>,
}

/// A constraint system under construction, with its assignment.
pub struct R1cs {
    vals: Vec<bool>,
    public: usize,
    /// Indices of the public-input variables, in allocation order.
    public_vars: Vec<u32>,
    scope: &'static str,
    /// The counts per scope.
    pub stats: BTreeMap<&'static str, Stat>,
    constraints: usize,
    /// (scope, index) of every violated constraint.
    violations: Vec<(&'static str, usize)>,
    stored: Option<Vec<[Lc; 3]>>,
    /// Rows added by [`R1cs::compact`] (included in every count).
    pub compactions: usize,
    /// Variables allocated in the scope `witness`: the statement's free
    /// witness inputs, in allocation order.
    inputs: Vec<u32>,
    /// The recorded copies of repeated blocks ([`crate::circuit::blocks`]).
    pub blocks: Vec<BlockRec>,
}

/// One copy of a repeated block: its own variables and rows (both
/// contiguous), and the external variable groups its rows read besides the
/// constant. Copies of a type must agree row for row once every variable is
/// read as (group, offset) ([`crate::circuit::blocks`] checks it).
#[derive(Clone, Debug)]
pub struct BlockRec {
    /// The block's type.
    pub ty: &'static str,
    /// Its variables.
    pub vars: core::ops::Range<u32>,
    /// Its rows.
    pub rows: core::ops::Range<usize>,
    /// Each a power of two of variables, placed contiguously by the layout.
    pub groups: Vec<Vec<u32>>,
}

impl R1cs {
    /// An empty system; `store` keeps its constraints.
    pub fn new(store: bool) -> Self {
        Self {
            vals: vec![true],
            public: 0,
            public_vars: Vec::new(),
            scope: "other",
            stats: BTreeMap::new(),
            constraints: 0,
            violations: Vec::new(),
            stored: store.then(Vec::new),
            compactions: 0,
            inputs: Vec::new(),
            blocks: Vec::new(),
        }
    }

    fn stat(&mut self) -> &mut Stat {
        self.stats.entry(self.scope).or_default()
    }

    /// A new witness variable with value `v`.
    pub fn alloc(&mut self, v: bool) -> Lc {
        self.vals.push(v);
        if self.scope == "witness" {
            self.inputs.push((self.vals.len() - 1) as u32);
        }
        self.stat().vars += 1;
        vec![(self.vals.len() - 1) as u32]
    }

    /// A new public-input variable with value `v`.
    pub fn input(&mut self, v: bool) -> Lc {
        self.vals.push(v);
        self.public += 1;
        self.public_vars.push((self.vals.len() - 1) as u32);
        vec![(self.vals.len() - 1) as u32]
    }

    /// The value of `a`.
    pub fn eval(&self, a: &Lc) -> bool {
        eval_on(&self.vals, a)
    }

    /// The constraint `a·b = c`.
    pub fn enforce(&mut self, a: Lc, b: Lc, c: Lc) {
        let nnz = a.len() + b.len() + c.len();
        if (self.eval(&a) & self.eval(&b)) != self.eval(&c) {
            self.violations.push((self.scope, self.constraints));
        }
        self.constraints += 1;
        let s = self.stat();
        s.constraints += 1;
        s.nnz += nnz;
        if let Some(st) = &mut self.stored {
            st.push([a, b, c]);
        }
    }

    /// `a·b`, as a new variable and one constraint unless it is linear.
    pub fn and(&mut self, a: &Lc, b: &Lc) -> Lc {
        if let Some(p) = linear_product(a, b) {
            return p;
        }
        let p = self.alloc(self.eval(a) & self.eval(b));
        self.enforce(a.clone(), b.clone(), p.clone());
        p
    }

    /// `a = b`: one linear row `(a ⊕ b)·1 = 0`, none if identical.
    pub fn assert_eq(&mut self, a: &Lc, b: &Lc) {
        let d = xor(a, b);
        if !d.is_empty() {
            self.enforce(d, one(), zero());
        }
    }

    /// `lc` itself if it has at most [`MAX_LC`] terms, else a new variable
    /// equal to it, by one linear row. Keeps linear combinations (and the
    /// matrices' density) bounded.
    pub fn compact(&mut self, lc: Lc) -> Lc {
        if lc.len() <= MAX_LC {
            return lc;
        }
        let v = self.alloc(self.eval(&lc));
        self.enforce(xor(&lc, &v), one(), zero());
        self.compactions += 1;
        v
    }

    /// `a = b`, bit by bit.
    pub fn assert_eq_bits(&mut self, a: &[Lc], b: &[Lc]) {
        assert_eq!(a.len(), b.len());
        for (x, y) in a.iter().zip(b) {
            self.assert_eq(x, y);
        }
    }

    /// Runs `f` with its constraints and variables counted under `name`
    /// (nested scopes count under the innermost).
    pub fn scope<T>(&mut self, name: &'static str, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.scope, name);
        let before = self.stat().constraints;
        self.stat().calls += 1;
        let out = f(self);
        let s = self.stat();
        let cost = s.constraints - before;
        *s.per_call.entry(cost).or_default() += 1;
        self.scope = outer;
        out
    }

    /// `(next variable, next row)`, for recording a block.
    pub fn mark(&self) -> (u32, usize) {
        (self.vals.len() as u32, self.constraints)
    }

    /// Sets a variable allocated ahead of its value. Only before any row
    /// reads it: rows are checked when added.
    pub fn set(&mut self, v: &Lc, val: bool) {
        assert_eq!(v.len(), 1);
        self.vals[v[0] as usize] = val;
    }

    /// The free witness inputs (variables allocated in scope `witness`).
    pub fn inputs(&self) -> &[u32] {
        &self.inputs
    }

    /// The constraints.
    pub fn num_constraints(&self) -> usize {
        self.constraints
    }
    /// The public inputs.
    pub fn num_public(&self) -> usize {
        self.public
    }
    /// Witness variables: all but the constant and the public inputs.
    pub fn num_witness(&self) -> usize {
        self.vals.len() - 1 - self.public
    }
    /// Every variable's value.
    pub fn assignment(&self) -> &[bool] {
        &self.vals
    }
    /// The public inputs' variables, in allocation order.
    pub fn public_vars(&self) -> &[u32] {
        &self.public_vars
    }
    /// The stored constraints `[a, b, c]`. Panics unless built with `store`.
    pub fn constraints(&self) -> &[[Lc; 3]] {
        self.stored.as_ref().expect("built without store")
    }
    /// Whether every constraint held when it was added.
    pub fn is_satisfied(&self) -> bool {
        self.violations.is_empty()
    }
    /// Scope of the first violated constraint, if any.
    pub fn first_violation(&self) -> Option<&'static str> {
        self.violations.first().map(|v| v.0)
    }

    /// Re-checks the stored constraints on `z`; `Err(i)` is the first violated
    /// constraint. Panics unless built with `store`.
    pub fn check(&self, z: &[bool]) -> Result<(), usize> {
        assert!(z.len() == self.vals.len() && z[0], "assignment shape");
        let st = self.stored.as_ref().expect("built without store");
        match st
            .iter()
            .position(|[a, b, c]| (eval_on(z, a) & eval_on(z, b)) != eval_on(z, c))
        {
            Some(i) => Err(i),
            None => Ok(()),
        }
    }
}

/// The outcome of [`R1cs::uniqueness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Uniqueness {
    /// Rows that fix a variable.
    pub defs: usize,
    /// Rows that fix nothing: pure checks on fixed variables.
    pub checks: usize,
    /// Free variables (the constant excluded) that no row reads.
    pub unused_free: Vec<u32>,
}

impl R1cs {
    /// Per row the variable it fixes, if any: a structural proof that the
    /// free variables (`free`: public inputs and witness inputs) determine
    /// every other variable, so that for each value of them at most one
    /// assignment satisfies the system. Walking the rows in order, a row with
    /// `A` or `B` the constant 1 is linear and may leave at most one unfixed
    /// variable in `A ⊕ C` (or `B ⊕ C`); any other row needs `A` and `B`
    /// over fixed variables and at most one unfixed variable in `C`. A row
    /// with one unfixed variable fixes it; every variable must end fixed.
    /// `Err` names the first row or variable that breaks this. Panics unless
    /// built with `store`.
    pub fn definitions(&self, free: &[u32]) -> Result<Vec<Option<u32>>, String> {
        let n = self.vals.len();
        let mut fixed = vec![false; n];
        fixed[0] = true;
        for &v in free {
            fixed[v as usize] = true;
        }
        let mut defs = Vec::with_capacity(self.constraints);
        for (k, [a, b, c]) in self.constraints().iter().enumerate() {
            let rest = if a[..] == [0] {
                xor(b, c)
            } else if b[..] == [0] {
                xor(a, c)
            } else {
                if let Some(v) = a.iter().chain(b).find(|&&v| !fixed[v as usize]) {
                    return Err(format!("row {k}: A or B reads unfixed variable {v}"));
                }
                c.clone()
            };
            let unfixed: Vec<u32> = rest.into_iter().filter(|&v| !fixed[v as usize]).collect();
            if unfixed.len() > 1 {
                return Err(format!(
                    "row {k} leaves {} variables unfixed: {:?}",
                    unfixed.len(),
                    &unfixed[..unfixed.len().min(8)]
                ));
            }
            let def = unfixed.first().copied();
            if let Some(v) = def {
                fixed[v as usize] = true;
            }
            defs.push(def);
        }
        match (0..n).find(|&v| !fixed[v]) {
            Some(v) => Err(format!(
                "variable {v} is in no defining row ({} such)",
                fixed.iter().filter(|f| !**f).count()
            )),
            None => Ok(defs),
        }
    }

    /// The counts of [`Self::definitions`], with its errors.
    pub fn uniqueness(&self, free: &[u32]) -> Result<Uniqueness, String> {
        let defs = self.definitions(free)?.iter().flatten().count();
        let mut used = vec![false; self.vals.len()];
        for &v in self.constraints().iter().flatten().flatten() {
            used[v as usize] = true;
        }
        let mut unused_free: Vec<u32> = free.to_vec();
        unused_free.retain(|&v| !used[v as usize]);
        unused_free.sort_unstable();
        Ok(Uniqueness {
            defs,
            checks: self.constraints - defs,
            unused_free,
        })
    }
}

fn eval_on(z: &[bool], a: &Lc) -> bool {
    a.iter().fold(false, |acc, &i| acc ^ z[i as usize])
}

// ---- bit-vector gadgets ----

impl R1cs {
    /// New witness variables with values `bits`.
    pub fn alloc_bits(&mut self, bits: impl IntoIterator<Item = bool>) -> Bits {
        bits.into_iter().map(|b| self.alloc(b)).collect()
    }
    /// New public inputs with values `bits`.
    pub fn input_bits(&mut self, bits: impl IntoIterator<Item = bool>) -> Bits {
        bits.into_iter().map(|b| self.input(b)).collect()
    }

    /// `x + y mod 2^n`, ripple carry. The new variable at bit `i ≥ 1` is the
    /// sum bit `s_i`; the carry is linear, `c_i = s_i ⊕ x_i ⊕ y_i`, and one
    /// constraint per bit fixes it: `(x_i ⊕ c_i)(y_i ⊕ c_i) = c_{i+1} ⊕ c_i`
    /// (majority over GF(2)). `s_0 = x_0 ⊕ y_0` needs nothing. Linear carries
    /// (constant inputs) cost nothing. At most `n − 1` constraints.
    pub fn add(&mut self, x: &[Lc], y: &[Lc]) -> Bits {
        assert_eq!(x.len(), y.len());
        let mut s = Vec::with_capacity(x.len());
        let (mut c, mut cv) = (zero(), false);
        for i in 0..x.len() {
            if i > 0 {
                let (xv, yv) = (self.eval(&x[i - 1]), self.eval(&y[i - 1]));
                let nv = (xv & yv) | (cv & (xv ^ yv));
                let a = xor(&x[i - 1], &c);
                let b = xor(&y[i - 1], &c);
                c = match linear_product(&a, &b) {
                    Some(p) => xor(&p, &c),
                    None => {
                        let si = self.alloc(self.eval(&x[i]) ^ self.eval(&y[i]) ^ nv);
                        let cn = xor(&xor(&si, &x[i]), &y[i]);
                        self.enforce(a, b, xor(&cn, &c));
                        cn
                    }
                };
                cv = nv;
            }
            let si = xor(&xor(&x[i], &y[i]), &c);
            s.push(self.compact(si));
        }
        s
    }

    /// `x + y + m mod 2^n` by a carry-save step (`t = maj(x, y, m)`, one AND per
    /// bit) and one ripple add of `x ⊕ y ⊕ m` and `2t`: `2n − 3` constraints at
    /// most, against `2n − 2` for two ripple adds. `m = 0` is a single add.
    pub fn add3(&mut self, x: &[Lc], y: &[Lc], m: &[Lc]) -> Bits {
        if m.iter().all(|b| b.is_empty()) {
            return self.add(x, y);
        }
        let n = x.len();
        let mut t2 = vec![zero()];
        for i in 0..n - 1 {
            let p = self.and(&xor(&x[i], &m[i]), &xor(&y[i], &m[i]));
            t2.push(xor(&p, &m[i]));
        }
        let u: Bits = (0..n).map(|i| xor(&xor(&x[i], &y[i]), &m[i])).collect();
        self.add(&u, &t2)
    }

    /// `x · v mod 2^n` (`n = x.len()`), schoolbook: the partial products
    /// `v_i·x_j` (`i + j < n`, one AND each) summed row by row with ripple
    /// adds.
    pub fn mul_trunc(&mut self, x: &[Lc], v: &[Lc]) -> Bits {
        let n = x.len();
        let mut acc: Option<Bits> = None;
        for (i, vi) in v.iter().enumerate().take(n) {
            let row: Bits = (0..n)
                .map(|j| {
                    if j < i {
                        zero()
                    } else {
                        self.and(vi, &x[j - i])
                    }
                })
                .collect();
            acc = Some(match acc {
                None => row,
                Some(a) => self.add(&a, &row),
            });
        }
        acc.unwrap_or_else(|| vec![zero(); n])
    }

    /// `[a < b]` for unsigned integers (LSB first): the borrow out of `a − b`.
    pub fn lt(&mut self, a: &[Lc], b: &[Lc]) -> Lc {
        self.sub(a, b).1
    }

    /// `(a − b mod 2^n, [a < b])`. Each borrow is a variable,
    /// `(¬a_i ⊕ β_i)(b_i ⊕ β_i) = β_{i+1} ⊕ β_i`; the difference bits
    /// `a_i ⊕ b_i ⊕ β_i` are linear.
    pub fn sub(&mut self, a: &[Lc], b: &[Lc]) -> (Bits, Lc) {
        assert_eq!(a.len(), b.len());
        let (mut br, mut bv) = (zero(), false);
        let mut d = Vec::with_capacity(a.len());
        for i in 0..a.len() {
            d.push(xor(&xor(&a[i], &b[i]), &br));
            let na = xor(&a[i], &one());
            let (nav, b_v) = (!self.eval(&a[i]), self.eval(&b[i]));
            let nv = (nav & b_v) | (bv & (nav ^ b_v));
            let pa = xor(&na, &br);
            let pb = xor(&b[i], &br);
            br = match linear_product(&pa, &pb) {
                Some(p) => xor(&p, &br),
                None => {
                    let nb = self.alloc(nv);
                    self.enforce(pa, pb, xor(&nb, &br));
                    nb
                }
            };
            bv = nv;
        }
        (d, br)
    }

    /// `[x ≠ 0]`: an OR chain, one variable and constraint per bit after the
    /// first, `o_i · x_i = o_{i+1} ⊕ o_i ⊕ x_i`.
    pub fn nonzero(&mut self, x: &[Lc]) -> Lc {
        let mut o = x[0].clone();
        for xi in &x[1..] {
            let ov = self.eval(&o) | self.eval(xi);
            o = match linear_product(&o, xi) {
                Some(p) => xor(&xor(&o, xi), &p),
                None => {
                    let on = self.alloc(ov);
                    self.enforce(o.clone(), xi.clone(), xor(&xor(&on, &o), xi));
                    on
                }
            };
        }
        o
    }

    /// `(sel ? b : a, sel ? a : b)`: one AND per bit.
    pub fn swap(&mut self, sel: &Lc, a: &[Lc], b: &[Lc]) -> (Bits, Bits) {
        let mut l = Vec::with_capacity(a.len());
        let mut r = Vec::with_capacity(a.len());
        for (ai, bi) in a.iter().zip(b) {
            let d = xor(ai, bi);
            let p = self.and(sel, &d);
            let li = xor(ai, &p);
            r.push(xor(&d, &li));
            l.push(li);
        }
        (l, r)
    }

    /// The values of `x`.
    pub fn value_bits(&self, x: &[Lc]) -> Vec<bool> {
        x.iter().map(|b| self.eval(b)).collect()
    }
}

/// Bits of bytes, byte order kept, least significant bit of each byte first:
/// bit `8k + j` is bit `j` of byte `k`. For little-endian words and integers
/// this is the integer's bits, least significant first.
pub fn bytes_bits(bytes: &[u8]) -> Vec<bool> {
    bytes
        .iter()
        .flat_map(|&b| (0..8).map(move |j| (b >> j) & 1 == 1))
        .collect()
}

/// The inverse of [`bytes_bits`].
pub fn bits_bytes(bits: &[bool]) -> Vec<u8> {
    bits.chunks(8)
        .map(|c| {
            c.iter()
                .enumerate()
                .fold(0u8, |a, (j, &b)| a | ((b as u8) << j))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::{RngExt, SeedableRng};

    fn word(cs: &mut R1cs, v: u64, n: usize) -> Bits {
        cs.alloc_bits((0..n).map(|i| (v >> i) & 1 == 1))
    }
    fn val(cs: &R1cs, x: &[Lc]) -> u64 {
        cs.value_bits(x)
            .iter()
            .enumerate()
            .fold(0, |a, (i, &b)| a | ((b as u64) << i))
    }

    #[test]
    fn arithmetic_matches_integers() {
        let mut rng = StdRng::seed_from_u64(1);
        let mut cs = R1cs::new(true);
        for _ in 0..200 {
            let (x, y, m) = (
                rng.random::<u32>() as u64,
                rng.random::<u32>() as u64,
                rng.random::<u32>() as u64,
            );
            let (bx, by, bm) = (
                word(&mut cs, x, 32),
                word(&mut cs, y, 32),
                word(&mut cs, m, 32),
            );
            let s = cs.add(&bx, &by);
            assert_eq!(val(&cs, &s), (x + y) & 0xffff_ffff);
            let s3 = cs.add3(&bx, &by, &bm);
            assert_eq!(val(&cs, &s3), (x + y + m) & 0xffff_ffff);
            let p = cs.mul_trunc(&bx, &by[..16]);
            assert_eq!(val(&cs, &p), (x * (y & 0xffff)) & 0xffff_ffff);
            let (lt, eq, nz) = (cs.lt(&bx, &by), cs.lt(&bx, &bx), cs.nonzero(&bx));
            assert_eq!(cs.eval(&lt), x < y);
            let (d, br) = cs.sub(&bx, &by);
            assert_eq!(
                (val(&cs, &d), cs.eval(&br)),
                ((x.wrapping_sub(y)) & 0xffff_ffff, x < y)
            );
            assert!(!cs.eval(&eq));
            assert_eq!(cs.eval(&nz), x != 0);
        }
        let z = word(&mut cs, 0, 32);
        let nz = cs.nonzero(&z);
        assert!(!cs.eval(&nz));
        assert!(cs.is_satisfied());
        assert_eq!(cs.check(cs.assignment()), Ok(()));
    }

    /// [`R1cs::uniqueness`] accepts the gadgets with their inputs free, and
    /// catches a variable no row fixes and a row that leaves two unfixed.
    #[test]
    fn uniqueness_checker_and_controls() {
        let mut cs = R1cs::new(true);
        let (x, y, m) = (
            word(&mut cs, 5, 32),
            word(&mut cs, 9, 32),
            word(&mut cs, 3, 32),
        );
        let s = cs.add3(&x, &y, &m);
        let p = cs.mul_trunc(&s, &y[..8]);
        let lt = cs.lt(&p, &x);
        let nz = cs.nonzero(&s);
        cs.swap(&lt, &x, &y);
        let out = cs.input_bits([cs.eval(&nz)]);
        cs.assert_eq(&nz, &out[0]);
        let free: Vec<u32> = (1..=96).chain(cs.public_vars().iter().copied()).collect();
        let u = cs.uniqueness(&free).unwrap();
        assert_eq!((u.checks, u.unused_free.len()), (1, 0));
        // A variable in no row.
        let mut free_bit = R1cs::new(true);
        let a = word(&mut free_bit, 1, 2);
        free_bit.alloc(true);
        assert!(
            free_bit
                .uniqueness(&[a[0][0], a[1][0]])
                .unwrap_err()
                .contains("no defining row")
        );
        // (x0 ⊕ 1)·p = 0 leaves p free when x0 = 1: a nonlinear row whose B is unfixed.
        let mut weak = R1cs::new(true);
        let b = word(&mut weak, 3, 2);
        let p = weak.alloc(true);
        weak.enforce(xor(&b[0], &one()), p, Vec::new());
        assert!(
            weak.uniqueness(&[b[0][0], b[1][0]])
                .unwrap_err()
                .contains("unfixed variable")
        );
        // A linear row with two unknowns.
        let mut two = R1cs::new(true);
        let (u0, u1) = (two.alloc(false), two.alloc(false));
        two.assert_eq(&u0, &u1);
        assert!(
            two.uniqueness(&[])
                .unwrap_err()
                .contains("2 variables unfixed")
        );
    }

    #[test]
    fn add_costs_one_constraint_per_carry() {
        let mut cs = R1cs::new(false);
        let (x, y, m) = (
            word(&mut cs, 1, 32),
            word(&mut cs, 2, 32),
            word(&mut cs, 3, 32),
        );
        let c0 = cs.num_constraints();
        cs.add(&x, &y);
        assert_eq!(cs.num_constraints() - c0, 31);
        let c1 = cs.num_constraints();
        cs.add3(&x, &y, &m);
        assert_eq!(cs.num_constraints() - c1, 61);
    }
}
