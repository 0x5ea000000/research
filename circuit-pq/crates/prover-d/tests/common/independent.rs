//! An independent verifier of prover D, for any statement's constraint
//! system, written from the protocol as documented (`spec/prover-d.md`).
//!
//! It calls none of the crate's verifier, decoder, transcript, sumcheck,
//! mask, ring-switching, IOPP or Merkle code. It uses only these primitives:
//! - the fields `K`, `EF` (arithmetic and their 8- and 24-byte encodings);
//! - the code's `basis_at` (the novel basis at a point) and `point` (domain
//!   point `q`);
//! - BLAKE3 (the `blake3` crate);
//! - the data types `Instance` (the statement's matrices and dimensions)
//!   and `DParams` (the configuration), read as plain data.
//!
//! The matrices are read through every non-zero (no block form), with a
//! cache keyed by the point, so that mutated proofs that leave `α` and `r`
//! unchanged do not pay for it again.

use std::collections::HashMap;
use std::ops::Range;
use std::sync::Mutex;

use pq_prover_d::circuit::instance::Instance;
use pq_prover_d::code::{basis_at, point};
use pq_prover_d::config::DParams;
use pq_prover_d::field::{EF, K, PrimeCharacteristicRing, from_bytes, to_bytes};

const TRANSCRIPT_CONTEXT: &str = "logos prover-d v1 transcript";
const DIGEST_CONTEXT: &str = "logos prover-d v0 r1cs digest";
const LEAF_CONTEXT: &str = "logos prover-d v0 merkle leaf";
const NODE_CONTEXT: &str = "logos prover-d v0 merkle node";
const SUITE: &str = "bin-blake3";
const PROTOCOL: &str = "logos-pq/prover-d/v1";
const MASK: usize = 256;
const MAX_DRAWS: usize = 8;
const OUTER_E: usize = 5;

/// Why a proof is refused, in terms both verifiers can give.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reason {
    Shape,
    Truncated,
    Trailing,
    Count,
    Resample,
    /// Stage (from 1).
    Pow(usize),
    /// Stage (from 1) and what failed.
    Merkle(usize, MerkleFail),
    Claim,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MerkleFail {
    Shape,
    Siblings,
    Root,
}

/// A stage's lengths.
#[derive(Clone, Copy, Debug)]
pub struct Dim {
    pub k: usize,
    pub t: usize,
    pub slots: usize,
    pub data: usize,
    pub used: usize,
    pub log_row: usize,
    pub log_m: usize,
    pub pad: usize,
    pub pow: usize,
}

/// The stage lengths of a first message of `data_len` coordinates.
pub fn dims(data_len: usize, params: &DParams) -> Vec<Dim> {
    let mut out: Vec<Dim> = Vec::new();
    for s in &params.stages {
        let rows = 1 << s.log_fold;
        let (slots, data) = match out.last_mut() {
            None => (6, data_len.div_ceil(rows).max(1)),
            Some(prev) => {
                let data = (prev.used + 1).div_ceil(rows);
                prev.pad = rows * data - prev.used;
                (2, data)
            }
        };
        let used = s.queries + slots + data;
        let log_row = used.next_power_of_two().trailing_zeros() as usize;
        out.push(Dim {
            k: s.log_fold,
            t: s.queries,
            slots,
            data,
            used,
            log_row,
            log_m: log_row + s.log_inv_rate,
            pad: 0,
            pow: s.pow,
        });
    }
    out
}

// ---------------------------------------------------------------------------
// The proof and its decoder.

pub struct Opening {
    pub leaves: Vec<Vec<K>>,
    pub siblings: Vec<[u8; 32]>,
}

pub enum End {
    Switch {
        root: [u8; 32],
        y: EF,
        nonce: u64,
        opening: Opening,
    },
    Last {
        mu: EF,
        disclosed: Vec<EF>,
        nonce: u64,
        opening: Opening,
    },
}

pub struct StageMsg {
    pub mu: EF,
    pub rounds: Vec<[EF; 2]>,
    pub end: End,
}

pub struct Proof {
    pub root: [u8; 32],
    pub mu_outer: EF,
    pub outer: Vec<[EF; 5]>,
    pub values: [EF; 3],
    pub mu_inner: EF,
    pub inner: Vec<[EF; 2]>,
    pub s_hat: Vec<EF>,
    pub stages: Vec<StageMsg>,
}

/// One encoded field: its kind (the name without indices), its name and
/// its bytes.
#[derive(Clone, Debug)]
pub struct Field {
    pub kind: String,
    pub name: String,
    pub range: Range<usize>,
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    fields: Vec<Field>,
}

impl Reader<'_> {
    fn take(
        &mut self,
        n: usize,
        kind: &str,
        name: impl FnOnce() -> String,
    ) -> Result<&[u8], Reason> {
        if self.bytes.len() - self.at < n {
            return Err(Reason::Truncated);
        }
        let range = self.at..self.at + n;
        self.at += n;
        self.fields.push(Field {
            kind: kind.into(),
            name: name(),
            range: range.clone(),
        });
        Ok(&self.bytes[range])
    }
    fn ef(&mut self, kind: &str, name: impl FnOnce() -> String) -> Result<EF, Reason> {
        Ok(from_bytes(self.take(24, kind, name)?.try_into().unwrap()))
    }
    fn efs<const N: usize>(&mut self, kind: &str, name: &str) -> Result<[EF; N], Reason> {
        let mut out = [EF::ZERO; N];
        for (c, o) in out.iter_mut().enumerate() {
            *o = self.ef(kind, || format!("{name}[{c}]"))?;
        }
        Ok(out)
    }
    fn hash(&mut self, kind: &str, name: impl FnOnce() -> String) -> Result<[u8; 32], Reason> {
        Ok(self.take(32, kind, name)?.try_into().unwrap())
    }
    fn u64(&mut self, kind: &str, name: impl FnOnce() -> String) -> Result<u64, Reason> {
        Ok(u64::from_le_bytes(
            self.take(8, kind, name)?.try_into().unwrap(),
        ))
    }
    fn count(
        &mut self,
        lo: usize,
        hi: usize,
        kind: &str,
        name: impl FnOnce() -> String,
    ) -> Result<usize, Reason> {
        let n = u32::from_le_bytes(self.take(4, kind, name)?.try_into().unwrap()) as usize;
        if n < lo || n > hi {
            Err(Reason::Count)
        } else {
            Ok(n)
        }
    }
    /// `proof.rs`: leaf count in `[1, t]`, the leaves, sibling count in `[0,
    /// t·log m]`, the siblings.
    fn opening(&mut self, s: usize, d: &Dim, leaf_len: usize) -> Result<Opening, Reason> {
        let n = self.count(1, d.t, "leaf_count", || format!("stage{s}.leaf_count"))?;
        let mut leaves = Vec::with_capacity(n);
        for q in 0..n {
            let b = self.take(8 * leaf_len, "leaf", || format!("stage{s}.leaf[{q}]"))?;
            leaves.push(
                b.chunks_exact(8)
                    .map(|c| K::new(u64::from_le_bytes(c.try_into().unwrap())))
                    .collect(),
            );
        }
        let m = self.count(0, d.t * d.log_m, "sibling_count", || {
            format!("stage{s}.sibling_count")
        })?;
        let siblings = (0..m)
            .map(|j| self.hash("sibling", || format!("stage{s}.sibling[{j}]")))
            .collect::<Result<_, _>>()?;
        Ok(Opening { leaves, siblings })
    }
}

/// The proof `bytes` encode, and its fields in order.
pub fn decode(
    nvar: usize,
    dims: &[Dim],
    salt: usize,
    bytes: &[u8],
) -> Result<(Proof, Vec<Field>), Reason> {
    let mut r = Reader {
        bytes,
        at: 0,
        fields: Vec::new(),
    };
    let root = r.hash("root", || "root".into())?;
    let mu_outer = r.ef("mu_outer", || "mu_outer".into())?;
    let outer = (0..nvar)
        .map(|j| r.efs::<5>("outer", &format!("outer[{j}]")))
        .collect::<Result<_, _>>()?;
    let values = r.efs::<3>("values", "values")?;
    let mu_inner = r.ef("mu_inner", || "mu_inner".into())?;
    let inner = (0..nvar)
        .map(|j| r.efs::<2>("inner", &format!("inner[{j}]")))
        .collect::<Result<_, _>>()?;
    let s_hat = (0..64)
        .map(|v| r.ef("s_hat", || format!("s_hat[{v}]")))
        .collect::<Result<_, _>>()?;
    let mut stages = Vec::new();
    for (i, d) in dims.iter().enumerate() {
        let s = i + 1;
        let mu = r.ef("stage_mu", || format!("stage{s}.mu"))?;
        let rounds = (0..d.k)
            .map(|j| r.efs::<2>("stage_round", &format!("stage{s}.round[{j}]")))
            .collect::<Result<_, _>>()?;
        let leaf_len = ((if i == 0 { 1 } else { 3 }) << d.k) + salt;
        let end = if i + 1 < dims.len() {
            let root = r.hash("next_root", || format!("stage{s}.next_root"))?;
            let y = r.ef("ood", || format!("stage{s}.ood"))?;
            let nonce = r.u64("nonce", || format!("stage{s}.nonce"))?;
            End::Switch {
                root,
                y,
                nonce,
                opening: r.opening(s, d, leaf_len)?,
            }
        } else {
            let mu = r.ef("mu_star", || format!("stage{s}.mu_star"))?;
            let disclosed = (0..d.used)
                .map(|j| r.ef("disclosed", || format!("stage{s}.disclosed[{j}]")))
                .collect::<Result<_, _>>()?;
            let nonce = r.u64("nonce", || format!("stage{s}.nonce"))?;
            End::Last {
                mu,
                disclosed,
                nonce,
                opening: r.opening(s, d, leaf_len)?,
            }
        };
        stages.push(StageMsg { mu, rounds, end });
    }
    if r.at != bytes.len() {
        return Err(Reason::Trailing);
    }
    Ok((
        Proof {
            root,
            mu_outer,
            outer,
            values,
            mu_inner,
            inner,
            s_hat,
            stages,
        },
        r.fields,
    ))
}

// ---------------------------------------------------------------------------
// The transcript (`transcript.rs` docs).

struct Ts(blake3::Hasher);

impl Ts {
    fn absorb(&mut self, b: &[u8]) {
        self.0.update(&[0]);
        self.0.update(&(b.len() as u64).to_le_bytes());
        self.0.update(b);
    }
    fn absorb_efs(&mut self, xs: &[EF]) {
        self.absorb(&xs.iter().flat_map(|&x| to_bytes(x)).collect::<Vec<_>>());
    }
    fn squeeze(&mut self, n: usize) -> Vec<u8> {
        self.0.update(&[1]);
        let mut out = vec![0; n];
        self.0.finalize_xof().fill(&mut out);
        out
    }
    fn ef(&mut self) -> EF {
        from_bytes(self.squeeze(24).as_slice().try_into().unwrap())
    }
    fn ef_where(&mut self, ok: impl Fn(EF) -> bool) -> Option<EF> {
        (0..MAX_DRAWS).map(|_| self.ef()).find(|&x| ok(x))
    }
    fn pow(&mut self, nonce: u64, bits: usize) -> bool {
        self.absorb(&nonce.to_le_bytes());
        let b = self.squeeze(32);
        (0..bits).all(|i| b[i / 8] >> (7 - i % 8) & 1 == 0)
    }
    fn indices(&mut self, n: usize, bits: usize) -> Vec<usize> {
        let b = self.squeeze(8 * n);
        b.chunks_exact(8)
            .map(|c| {
                (u64::from_le_bytes(c.try_into().unwrap()) & ((1u128 << bits) - 1) as u64) as usize
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Polynomial helpers.

/// `eq(r, b)` over the cube, `r_0` against the most significant bit of `b`.
fn eq_table(r: &[EF]) -> Vec<EF> {
    let mut t = vec![EF::ONE];
    for &x in r {
        t = t.iter().flat_map(|&e| [e * (EF::ONE + x), e * x]).collect();
    }
    t
}

fn eq(a: &[EF], b: &[EF]) -> EF {
    a.iter()
        .zip(b)
        .map(|(&x, &y)| x * y + (EF::ONE + x) * (EF::ONE + y))
        .fold(EF::ONE, |p, v| p * v)
}

/// The round polynomial at `x` from `sent = [h_0, h_2, …, h_d]` and the
/// round's claim `h(0) + h(1) = target`, i.e. `h_1 = target + h_2 + … + h_d`.
fn round(sent: &[EF], target: EF, x: EF) -> EF {
    let h1 = sent[1..].iter().fold(target, |a, &c| a + c);
    let mut coeffs = vec![sent[0], h1];
    coeffs.extend(&sent[1..]);
    coeffs.iter().rev().fold(EF::ZERO, |a, &c| a * x + c)
}

/// `U(x)` as a linear form on `σ` (order `(j, e)`): `σ_{j,e}` has
/// coefficient `pow_e(x)·x_{j+1}···x_k` (1-indexed), `pow_0 = 1`, `pow_e =
/// Σ_u x_u^e`.
fn mask_form(x: &[EF], e: usize) -> Vec<EF> {
    let k = x.len();
    let pow: Vec<EF> = (0..e)
        .map(|e| {
            if e == 0 {
                EF::ONE
            } else {
                x.iter().map(|&v| (0..e).fold(EF::ONE, |a, _| a * v)).sum()
            }
        })
        .collect();
    let mut out = Vec::with_capacity((k + 1) * e);
    for j in 0..=k {
        let tail = x[j..].iter().fold(EF::ONE, |a, &v| a * v);
        out.extend(pow.iter().map(|&p| p * tail));
    }
    out
}

/// An `EF` form as a form on `K` coordinates: `κ` becomes `κ·(1, y, y²)`.
fn coords(form: &[EF]) -> Vec<EF> {
    let y = EF::new([K::ZERO, K::ONE, K::ZERO]);
    form.iter().flat_map(|&c| [c, c * y, c * y * y]).collect()
}

fn dot(a: &[EF], b: &[EF]) -> EF {
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}

/// `Σ_b eq[b]·row_b(x)` from a leaf, `dim` `K` coordinates per row.
fn fold(leaf: &[K], eq: &[EF], dim: usize) -> EF {
    eq.iter()
        .zip(leaf.chunks(dim))
        .map(|(&e, c)| {
            e * if dim == 1 {
                EF::from(c[0])
            } else {
                EF::new([c[0], c[1], c[2]])
            }
        })
        .sum()
}

// ---------------------------------------------------------------------------
// Merkle trees (`merkle.rs` docs).

fn keys() -> ([u8; 32], [u8; 32]) {
    (
        blake3::derive_key(LEAF_CONTEXT, b""),
        blake3::derive_key(NODE_CONTEXT, b""),
    )
}

fn merkle(
    root: &[u8; 32],
    depth: usize,
    leaf_len: usize,
    idx: &[usize],
    o: &Opening,
) -> Result<(), MerkleFail> {
    if o.leaves.len() != idx.len() || o.leaves.iter().any(|l| l.len() != leaf_len) {
        return Err(MerkleFail::Shape);
    }
    let (lk, nk) = keys();
    let node = |l: &[u8; 32], r: &[u8; 32]| {
        *blake3::keyed_hash(&nk, &[&l[..], &r[..]].concat()).as_bytes()
    };
    let mut level: Vec<(usize, [u8; 32])> = idx
        .iter()
        .zip(&o.leaves)
        .map(|(&x, l)| {
            (
                x,
                *blake3::keyed_hash(
                    &lk,
                    &l.iter()
                        .flat_map(|k| k.to_bits().to_le_bytes())
                        .collect::<Vec<_>>(),
                )
                .as_bytes(),
            )
        })
        .collect();
    let mut sib = o.siblings.iter();
    for _ in 0..depth {
        let mut next = Vec::new();
        let mut i = 0;
        while i < level.len() {
            let (x, h) = level[i];
            if x % 2 == 0 && level.get(i + 1).is_some_and(|n| n.0 == x + 1) {
                next.push((x / 2, node(&h, &level[i + 1].1)));
                i += 2;
            } else {
                let s = sib.next().ok_or(MerkleFail::Siblings)?;
                next.push((x / 2, if x % 2 == 0 { node(&h, s) } else { node(s, &h) }));
                i += 1;
            }
        }
        level = next;
    }
    if sib.next().is_some() {
        return Err(MerkleFail::Siblings);
    }
    if level[0].1 == *root {
        Ok(())
    } else {
        Err(MerkleFail::Root)
    }
}

// ---------------------------------------------------------------------------
// The verifier.

pub struct Verifier<'a> {
    statement: &'a str,
    inst: &'a Instance,
    params: DParams,
    byte_len: usize,
    digest: [u8; 32],
    dims: Vec<Dim>,
    /// `W + MASK`: the packed witness and the ring-switching mask.
    packed_len: usize,
    cache: Mutex<HashMap<Vec<u8>, [EF; 3]>>,
}

impl<'a> Verifier<'a> {
    pub fn new(
        statement: &'a str,
        inst: &'a Instance,
        params: &DParams,
        byte_len: usize,
    ) -> Verifier<'a> {
        let mut h = blake3::Hasher::new_derive_key(DIGEST_CONTEXT);
        for d in [
            inst.log_half,
            inst.num_public,
            inst.num_witness,
            inst.rows.len(),
        ] {
            h.update(&(d as u64).to_le_bytes());
        }
        for cols in inst.rows.iter().flatten() {
            h.update(&(cols.len() as u32).to_le_bytes());
            for c in cols {
                h.update(&c.to_le_bytes());
            }
        }
        let packed_len = inst.num_witness.div_ceil(64) + MASK;
        let aux = 3 * (3 + (OUTER_E + 2) * (inst.log_half + 2));
        let dims = dims(packed_len + aux, params);
        Verifier {
            statement,
            inst,
            params: params.clone(),
            byte_len,
            digest: *h.finalize().as_bytes(),
            dims,
            packed_len,
            cache: Mutex::new(HashMap::new()),
        }
    }

    /// The fields of an encoded proof, in order (for the fuzzer).
    pub fn layout(&self, bytes: &[u8]) -> Result<Vec<Field>, Reason> {
        decode(
            self.inst.log_half + 1,
            &self.dims,
            self.params.salt_elems,
            bytes,
        )
        .map(|(_, f)| f)
    }

    /// `Ã, B̃, C̃` at `(x, y)`, every non-zero read.
    fn matrices(&self, x: &[EF], y: &[EF]) -> [EF; 3] {
        let config: Vec<u8> = x.iter().chain(y).flat_map(|&e| to_bytes(e)).collect();
        if let Some(m) = self.cache.lock().unwrap().get(&config) {
            return *m;
        }
        let (ex, ey) = (eq_table(x), eq_table(y));
        let mut out = [EF::ZERO; 3];
        for (row, m) in self.inst.rows.iter().enumerate() {
            for (o, cols) in out.iter_mut().zip(m) {
                *o += ex[row] * cols.iter().map(|&c| ey[c as usize]).sum::<EF>();
            }
        }
        self.cache.lock().unwrap().insert(config, out);
        out
    }

    pub fn verify(&self, publics: &[bool], inputs: &[u8], bytes: &[u8]) -> Result<(), Reason> {
        let inst = self.inst;
        if publics.len() != inst.num_public || inputs.len() != self.byte_len {
            return Err(Reason::Shape);
        }
        let n = inst.log_half;
        let nvar = n + 1;
        let salt = self.params.salt_elems;
        let (p, _) = decode(nvar, &self.dims, salt, bytes)?;

        // Binding, then the root of oracle 1.
        let mut ts = Ts(blake3::Hasher::new_derive_key(TRANSCRIPT_CONTEXT));
        let mut list = vec![self.params.stages.len() as u64, salt as u64];
        for s in &self.params.stages {
            list.extend([s.log_fold, s.log_inv_rate, s.queries, s.pow].map(|v| v as u64));
        }
        let binding: [Vec<u8>; 7] = [
            self.statement.as_bytes().to_vec(),
            SUITE.as_bytes().to_vec(),
            PROTOCOL.as_bytes().to_vec(),
            list.iter().flat_map(|v| v.to_le_bytes()).collect(),
            self.digest.to_vec(),
            inputs.to_vec(),
            publics.iter().map(|&b| b as u8).collect(),
        ];
        binding.iter().for_each(|b| ts.absorb(b));
        ts.absorb(&p.root);

        // The outer zerocheck: µ̃, ε, β, then per round the message and α_j.
        ts.absorb_efs(&[p.mu_outer]);
        let eps = ts.ef();
        let beta: Vec<EF> = (0..nvar).map(|_| ts.ef()).collect();
        let mut outer_final = p.mu_outer;
        let mut alpha = Vec::new();
        for (j, sent) in p.outer.iter().enumerate() {
            ts.absorb_efs(sent);
            let x = if j + 1 < nvar {
                ts.ef()
            } else {
                ts.ef_where(|x| x != EF::ZERO && x != EF::ONE)
                    .ok_or(Reason::Resample)?
            };
            outer_final = round(sent, outer_final, x);
            alpha.push(x);
        }
        // `v_M`, ρ, then the inner sumcheck from `µ̃_in + ε_in·Σ ρ^M v_M`.
        let [va, vb, vc] = p.values;
        ts.absorb_efs(&p.values);
        let rho = ts.ef();
        ts.absorb_efs(&[p.mu_inner]);
        let eps_in = ts.ef();
        let mut inner_final = p.mu_inner + eps_in * (va + rho * vb + rho * rho * vc);
        let mut r = Vec::new();
        for sent in &p.inner {
            ts.absorb_efs(sent);
            let x = ts.ef();
            inner_final = round(sent, inner_final, x);
            r.push(x);
        }
        let [ma, mb, mc] = self.matrices(&alpha, &r);
        let tau_r = ma + rho * mb + rho * rho * mc;

        // Ring switching: ŝ, then ρ_rs, λ.
        ts.absorb_efs(&p.s_hat);
        let rho_rs = ts.ef();
        let lambda = ts.ef();
        let (r0, rp) = (r[0], &r[1..]);
        let (r_hi, r_lo) = rp.split_at(n - 6);
        let w_eval = dot(&eq_table(r_lo), &p.s_hat);
        let mut input_eval = EF::ZERO;
        for i in
            core::iter::once(0).chain((0..publics.len()).filter(|&j| publics[j]).map(|j| j + 1))
        {
            let bits: Vec<EF> = (0..n)
                .map(|l| EF::from_bool(i >> (n - 1 - l) & 1 == 1))
                .collect();
            input_eval += eq(rp, &bits);
        }
        let z_eval = (EF::ONE + r0) * input_eval + r0 * w_eval;
        let mut rho_pow = vec![EF::ONE];
        for u in 1..192 {
            rho_pow.push(rho_pow[u - 1] * rho_rs);
        }
        let bit = |e: EF, u: usize| e.coefficients()[u / 64].to_bits() >> (u % 64) & 1;
        // Σ_u ρ_rs^u·ŝ'_u, bit v of ŝ'_u being GF(2)-coordinate u of ŝ_v.
        let rows_value: EF = (0..192)
            .map(|u| {
                rho_pow[u]
                    * EF::from(K::new(
                        (0..64).fold(0u64, |a, v| a | bit(p.s_hat[v], u) << v),
                    ))
            })
            .sum();
        let c_out = outer_final + eps * eq(&beta, &alpha) * (va * vb + vc);
        let c_in = inner_final + eps_in * tau_r * z_eval;
        let l2 = lambda * lambda;
        let an = alpha[nvar - 1];
        let slope = r.iter().fold(EF::ONE, |a, &x| a * x) * eps_in * (an * an + an);
        let mut form: Vec<EF> = eq_table(r_hi)[..self.packed_len]
            .iter()
            .map(|&e| {
                (0..192)
                    .filter(|&u| bit(e, u) == 1)
                    .map(|u| rho_pow[u])
                    .sum()
            })
            .collect();
        let mut aux: Vec<EF> = [EF::ONE, rho, rho * rho]
            .iter()
            .map(|&w| l2 * slope * w)
            .collect();
        aux.extend(mask_form(&alpha, OUTER_E).into_iter().map(|c| lambda * c));
        aux.extend(mask_form(&r, 2).into_iter().map(|c| l2 * c));
        form.extend(coords(&aux));
        let mut value = rows_value + lambda * c_out + l2 * c_in;

        // The stages.
        let mut root = p.root;
        for (i, (d, msg)) in self.dims.iter().zip(&p.stages).enumerate() {
            let s = i + 1;
            ts.absorb_efs(&[msg.mu]);
            let eps = ts.ef();
            let mut target = msg.mu + eps * value;
            let mut gamma = Vec::new();
            for sent in &msg.rounds {
                ts.absorb_efs(sent);
                let g = ts.ef();
                target = round(sent, target, g);
                gamma.push(g);
            }
            // The form folded by eq(γ, ·) over the rows: row b holds flat
            // positions b·D… at coefficients t + p….
            let eq_g = eq_table(&gamma);
            let mut f = vec![EF::ZERO; d.used];
            for (pos, &c) in form.iter().enumerate() {
                f[d.t + d.slots + pos % d.data] += eps * eq_g[pos / d.data] * c;
            }
            let big_gamma: EF = gamma.iter().copied().sum();
            let slu = if i == 0 {
                coords(&[EF::ONE, big_gamma])
            } else {
                vec![EF::ONE, big_gamma]
            };
            for (j, c) in slu.into_iter().enumerate() {
                f[d.t + j] += c;
            }
            let dim = if i == 0 { 1 } else { 3 };
            let cols = dim << d.k;
            let leaf_len = cols + salt;
            match &msg.end {
                End::Switch {
                    root: next,
                    y,
                    nonce,
                    opening,
                } => {
                    ts.absorb(next);
                    let z = ts
                        .ef_where(|z| z.coefficients()[1..] != [K::ZERO; 2])
                        .ok_or(Reason::Resample)?;
                    let beta = (0..MAX_DRAWS)
                        .map(|_| (0..d.pad).map(|_| ts.ef()).collect::<Vec<_>>())
                        .find(|b| b.iter().any(|x| *x != EF::ZERO))
                        .ok_or(Reason::Resample)?;
                    ts.absorb_efs(&[*y]);
                    if !ts.pow(*nonce, d.pow) {
                        return Err(Reason::Pow(s));
                    }
                    let queries = ts.indices(d.t, d.log_m);
                    let mut distinct = queries.clone();
                    distinct.sort_unstable();
                    distinct.dedup();
                    merkle(&root, d.log_m, leaf_len, &distinct, opening)
                        .map_err(|e| Reason::Merkle(s, e))?;
                    let rho = ts.ef();
                    // F ++ 0, plus ρ·(X(z) ++ β), plus ρ^{q+1}·X(x_q) per drawn query.
                    let mut next_form = f;
                    next_form.resize(d.used + d.pad, EF::ZERO);
                    let mut w = rho;
                    for (c, b) in next_form
                        .iter_mut()
                        .zip(basis_at(z, d.log_row).into_iter().take(d.used).chain(beta))
                    {
                        *c += w * b;
                    }
                    let mut next_value = target + w * *y;
                    for &x in &queries {
                        w *= rho;
                        let leaf = &opening.leaves[distinct.binary_search(&x).unwrap()];
                        for (c, b) in next_form
                            .iter_mut()
                            .zip(&basis_at(point(x), d.log_row)[..d.used])
                        {
                            *c += w * *b;
                        }
                        next_value += w * fold(leaf, &eq_g, dim);
                    }
                    (form, value, root) = (next_form, next_value, *next);
                }
                End::Last {
                    mu,
                    disclosed,
                    nonce,
                    opening,
                } => {
                    ts.absorb_efs(&[*mu]);
                    let gs = ts.ef();
                    ts.absorb_efs(disclosed);
                    if dot(&f, disclosed) != *mu + gs * target {
                        return Err(Reason::Claim);
                    }
                    if !ts.pow(*nonce, d.pow) {
                        return Err(Reason::Pow(s));
                    }
                    let mut distinct = ts.indices(d.t, d.log_m);
                    distinct.sort_unstable();
                    distinct.dedup();
                    if opening.leaves.len() != distinct.len() {
                        return Err(Reason::Merkle(s, MerkleFail::Shape));
                    }
                    // Each leaf with the mask row's value `g(x) = P_d(x) +
                    // γ_⋆·fold(x)` put back after the rows.
                    let leaves = distinct
                        .iter()
                        .zip(&opening.leaves)
                        .map(|(&x, l)| {
                            let g = dot(&basis_at(point(x), d.log_row)[..d.used], disclosed)
                                + gs * fold(&l[..cols], &eq_g, dim);
                            [&l[..cols], &g.coefficients(), &l[cols..]].concat()
                        })
                        .collect();
                    let full = Opening {
                        leaves,
                        siblings: opening.siblings.clone(),
                    };
                    merkle(&root, d.log_m, leaf_len + 3, &distinct, &full)
                        .map_err(|e| Reason::Merkle(s, e))?;
                }
            }
        }
        Ok(())
    }
}

/// The crate verifier's verdict in [`Reason`]'s terms.
pub fn reason(e: &pq_prover_d::VerifyError) -> Reason {
    use pq_prover_d::VerifyError as V;
    use pq_prover_d::encode::DecodeError;
    use pq_prover_d::iopp::VerifyError as I;
    use pq_prover_d::merkle::MerkleError;
    let m = |e: &MerkleError| match e {
        MerkleError::Shape => MerkleFail::Shape,
        MerkleError::Siblings => MerkleFail::Siblings,
        MerkleError::Root => MerkleFail::Root,
    };
    match e {
        V::Publics { .. } | V::ByteInputs { .. } => Reason::Shape,
        V::Decode(DecodeError::Truncated) => Reason::Truncated,
        V::Decode(DecodeError::Trailing) => Reason::Trailing,
        V::Decode(DecodeError::Count) => Reason::Count,
        V::OutOfDraws | V::Stages(I::OutOfDraws) => Reason::Resample,
        V::Stages(I::Pow { stage }) => Reason::Pow(*stage),
        V::Stages(I::Merkle { stage, error }) => Reason::Merkle(*stage, m(error)),
        V::Stages(I::BaseCase) => Reason::Claim,
    }
}
