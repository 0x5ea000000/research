//! A plain verifier of prover C written from spec §14 alone. What it does not
//! compute itself, and whose errors it would not see:
//!
//! - the fields and their extensions, the latter through prover B's trait
//!   `BExt`;
//! - from `pq_primitives`, the leaf hash, the compression, `bytes_to_elems`
//!   and the reference duplex (`ProofTranscript`: absorption, samples, query
//!   indices and the proof-of-work check);
//! - the system's serialization (`R1cs::digest_input`), which the caller
//!   gives and which it expands into explicit matrices;
//! - from the test helpers (`common`), `eq` and `pow`.
//!
//! Nothing comes from the crate under test, and everything is computed by the
//! specification's formulas, without the crate's shortcuts.
//!
//! Where §14 fixes no order between two checks it takes the crate's, so that
//! the two give one reason: a stage's opening before the next proof of work,
//! the base case's equation before its opening.

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_primitives::{
    Digest, ProofTranscript, Suite, bytes_to_elems, proof_compress, proof_leaf_hash,
};
use pq_prover_b::BExt;

use crate::common::{eq, pow};

/// Why the reference rejects; stage 0 is the reduction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reason {
    Decode,
    Pow(usize, &'static str),
    OutOfDraws,
    Merkle(usize),
    BaseCase,
}

/// The configuration, as §14.2 lists it.
#[derive(Clone)]
pub struct Params {
    pub aux: usize,
    pub salt: usize,
    pub cap: usize,
    /// `pow_zero`, `pow_ood`, `pow_batch`, `pow_query`, `pow_fold`.
    pub pow: [usize; 5],
    pub k: Vec<usize>,
    pub log_m: Vec<usize>,
    pub t: Vec<usize>,
}

/// A row of a matrix: its non-zero entries.
type Row<F> = Vec<(usize, F)>;

/// `A`, `B`, `C`, and what the binding takes of the system.
pub struct System<S: Suite> {
    /// `ℓ`.
    half: usize,
    log_witness: usize,
    rows: Vec<[Row<S::F>; 3]>,
    digest: Digest<S::F>,
}

/// A linear form of `z`, all `2ℓ` coefficients.
type Form<F> = Vec<F>;

fn axpy<F: PrimeField64>(to: &mut Form<F>, by: F, x: &Form<F>) {
    for (t, &x) in to.iter_mut().zip(x) {
        *t += by * x;
    }
}

struct Elems<F>(std::vec::IntoIter<F>);

impl<F: PrimeField64> Elems<F> {
    fn one(&mut self) -> F {
        self.0.next().expect("an element")
    }
    fn int(&mut self) -> usize {
        self.one().as_canonical_u64() as usize
    }
    fn many(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.one()).collect()
    }
}

/// Appends rows and allots cells.
struct Build<F> {
    size: usize,
    rows: Vec<[Row<F>; 3]>,
    next_cell: usize,
}

impl<F: PrimeField64> Build<F> {
    fn unit(&self, column: usize, by: F) -> Form<F> {
        let mut f = vec![F::ZERO; self.size];
        f[column] = by;
        f
    }
    fn cell(&mut self) -> Form<F> {
        self.next_cell += 1;
        self.unit(self.next_cell - 1, F::ONE)
    }
    fn row(&mut self, abc: [&Form<F>; 3]) {
        self.rows.push(abc.map(|f| {
            let entries = f.iter().copied().enumerate();
            entries.filter(|(_, x)| !x.is_zero()).collect()
        }));
    }
}

/// A step of the permutation: its kind, its argument, its constants.
type Step<F> = (usize, usize, Vec<F>);

struct Permutation<F> {
    alpha: usize,
    layers: Vec<Vec<F>>,
    steps: Vec<Step<F>>,
}

impl<F: PrimeField64> Permutation<F> {
    fn apply(&self, state: &mut Vec<Form<F>>, b: &mut Build<F>) {
        let width = state.len();
        for (kind, argument, constants) in &self.steps {
            match kind {
                0 => {
                    let matrix = &self.layers[*argument];
                    *state = (0..width)
                        .map(|u| {
                            let mut out = vec![F::ZERO; b.size];
                            for (v, lane) in state.iter().enumerate() {
                                axpy(&mut out, matrix[u * width + v], lane);
                            }
                            out
                        })
                        .collect();
                }
                1 => {
                    for (lane, &c) in state.iter_mut().zip(constants) {
                        lane[0] += c;
                    }
                }
                _ => {
                    for lane in &mut state[..*argument] {
                        // The last cell is the output, whichever way the
                        // S-box goes; the power is checked forwards.
                        let cells: Vec<Form<F>> = (0..if self.alpha == 3 { 2 } else { 4 })
                            .map(|_| b.cell())
                            .collect();
                        let output = cells.last().expect("cells").clone();
                        let (x, y) = if *kind == 2 {
                            (&*lane, &output)
                        } else {
                            (&output, &*lane)
                        };
                        if self.alpha == 3 {
                            b.row([x, x, &cells[0]]);
                            b.row([&cells[0], x, y]);
                        } else {
                            b.row([x, x, &cells[0]]);
                            b.row([&cells[0], x, &cells[1]]);
                            b.row([&cells[1], &cells[1], &cells[2]]);
                            b.row([&cells[2], x, y]);
                        }
                        *lane = output;
                    }
                }
            }
        }
    }
}

impl<S: Suite> System<S> {
    /// The matrices of §14.6, *The constraint system*, from the
    /// serialization of §14.2.
    pub fn new(serialized: Vec<S::F>) -> Self {
        let f = |x: usize| S::F::from_u64(x as u64);
        let digest = proof_leaf_hash::<S>(&serialized);
        let mut r = Elems(serialized.into_iter());
        let version = bytes_to_elems::<S::F>(b"R1CS_V1");
        assert_eq!(r.many(version.len()), version);
        let [n_row, n_var, n_pub, n_gate, n_call] = [(); 5].map(|()| r.int());
        let mut log_witness = 0;
        while (1 << log_witness) < n_var.max(n_pub + 1).max(n_row.div_ceil(2)) {
            log_witness += 1;
        }
        let half = 1usize << log_witness;
        let [width, d, alpha, n_layer, n_step] = [(); 5].map(|()| r.int());
        let permutation = Permutation {
            alpha,
            layers: (0..n_layer).map(|_| r.many(width * width)).collect(),
            steps: (0..n_step)
                .map(|_| {
                    let (kind, argument) = (r.int(), r.int());
                    (kind, argument, r.many(if kind == 1 { argument } else { 0 }))
                })
                .collect(),
        };
        type Pair<F> = (usize, F);
        type Gate<F> = (Vec<F>, Vec<Pair<F>>);
        type Call<F> = (usize, Vec<F>, Vec<Pair<F>>);
        fn pairs<F: PrimeField64>(r: &mut Elems<F>, n: usize) -> Vec<Pair<F>> {
            (0..n).map(|_| (r.int(), r.one())).collect()
        }
        // A gate's coefficients (none for a byte check) and wires.
        let gates: Vec<Gate<S::F>> = (0..n_gate)
            .map(|_| match r.int() {
                0 => (r.many(6), pairs(&mut r, 4)),
                _ => (Vec::new(), pairs(&mut r, 1)),
            })
            .collect();
        // A call's kind, the sponge's length and tag, the wires.
        let calls: Vec<Call<S::F>> = (0..n_call)
            .map(|_| match r.int() {
                0 => {
                    let m = r.int();
                    let capacity = [vec![f(m)], r.many(d - 1)].concat();
                    (0, capacity, pairs(&mut r, m))
                }
                1 => (1, Vec::new(), pairs(&mut r, 2 * d)),
                _ => (2, Vec::new(), pairs(&mut r, d + 1)),
            })
            .collect();
        assert!(r.0.next().is_none());

        // The cells of the calls are the last variables.
        let sboxes: usize = permutation
            .steps
            .iter()
            .filter(|s| s.0 >= 2)
            .map(|s| s.1)
            .sum();
        let per_permutation = sboxes * if alpha == 3 { 2 } else { 4 };
        let blocks = |m: usize| m.div_ceil(width - d).max(1);
        let cells: usize = calls
            .iter()
            .map(|(kind, _, wires)| match kind {
                0 => blocks(wires.len()) * per_permutation,
                1 => per_permutation,
                _ => d + per_permutation,
            })
            .sum();
        let byte_checks = gates.iter().filter(|g| g.0.is_empty()).count();
        let mut b = Build {
            size: 2 * half,
            rows: Vec::new(),
            next_cell: half + n_var - cells,
        };
        let mut next_bit = b.next_cell - 8 * byte_checks;
        let mut digests: Vec<Form<S::F>> = Vec::new();
        let form =
            |b: &Build<S::F>, digests: &[Form<S::F>], &(kind, value): &Pair<S::F>| -> Form<S::F> {
                let index = value.as_canonical_u64() as usize;
                match kind {
                    0 => b.unit(0, value),
                    1 => b.unit(1 + index, S::F::ONE),
                    2 => b.unit(half + index, S::F::ONE),
                    _ => digests[index].clone(),
                }
            };

        for (kind, capacity, wires) in &calls {
            let inputs: Vec<Form<S::F>> = wires.iter().map(|w| form(&b, &digests, w)).collect();
            let zero = vec![S::F::ZERO; 2 * half];
            let mut state = vec![zero; width];
            if *kind == 0 {
                for (lane, &c) in state.iter_mut().zip(capacity) {
                    lane[0] = c;
                }
                for i in 0..blocks(inputs.len()) {
                    for (lane, x) in state[d..]
                        .iter_mut()
                        .zip(inputs.iter().skip(i * (width - d)))
                    {
                        axpy(lane, S::F::ONE, x);
                    }
                    permutation.apply(&mut state, &mut b);
                }
                digests.extend_from_slice(&state[d..2 * d]);
                continue;
            }
            let mut input = inputs;
            if *kind == 2 {
                let acc = digests[digests.len() - d..].to_vec();
                let bit = input.pop().expect("the bit");
                b.row([&bit, &bit, &bit]);
                let mut right = Vec::new();
                for (acc, sibling) in acc.iter().zip(&mut input) {
                    let l = b.cell();
                    let (mut difference, mut moved) = (sibling.clone(), l.clone());
                    axpy(&mut difference, S::F::NEG_ONE, acc);
                    axpy(&mut moved, S::F::NEG_ONE, acc);
                    b.row([&bit, &difference, &moved]);
                    let mut r = acc.clone();
                    axpy(&mut r, S::F::ONE, sibling);
                    axpy(&mut r, S::F::NEG_ONE, &l);
                    right.push(r);
                    *sibling = l;
                }
                input.extend(right);
            }
            state[..2 * d].clone_from_slice(&input);
            permutation.apply(&mut state, &mut b);
            for u in 0..d {
                let mut out = input[u].clone();
                for x in [&input[d + u], &state[u], &state[d + u]] {
                    axpy(&mut out, S::F::ONE, x);
                }
                digests.push(out);
            }
        }
        assert_eq!(b.next_cell, half + n_var);

        // The gates and byte checks come first in the rows.
        let call_rows = std::mem::take(&mut b.rows);
        let zero = vec![S::F::ZERO; 2 * half];
        for (q, wires) in &gates {
            let w: Vec<Form<S::F>> = wires.iter().map(|w| form(&b, &digests, w)).collect();
            if q.is_empty() {
                let mut rest = w[0].clone();
                for u in 0..8 {
                    let bit = b.unit(next_bit + u, S::F::ONE);
                    b.row([&bit, &bit, &bit]);
                    axpy(&mut rest, -f(1 << u), &bit);
                }
                next_bit += 8;
                b.row([&zero, &zero, &rest]);
                continue;
            }
            let mut c = b.unit(0, -q[5]);
            for u in 0..4 {
                axpy(&mut c, -q[1 + u], &w[u]);
            }
            if q[0].is_zero() {
                b.row([&zero, &zero, &c]);
            } else {
                let mut a = zero.clone();
                axpy(&mut a, q[0], &w[0]);
                b.row([&a, &w[1], &c]);
            }
        }
        b.rows.extend(call_rows);
        assert_eq!(b.rows.len(), n_row);
        Self {
            half,
            log_witness,
            rows: b.rows,
            digest,
        }
    }
}

/// The proof's bytes, read in order.
struct Bytes<'a, S: Suite> {
    left: &'a [u8],
    suite: core::marker::PhantomData<S>,
}

type Read<T> = Result<T, Reason>;

impl<S: Suite> Bytes<'_, S> {
    fn elem(&mut self) -> Read<S::F> {
        let width = if S::F::ORDER_U64 >> 32 == 0 { 4 } else { 8 };
        if self.left.len() < width {
            return Err(Reason::Decode);
        }
        let (head, tail) = self.left.split_at(width);
        self.left = tail;
        let x = head.iter().rev().fold(0u64, |x, &b| x << 8 | u64::from(b));
        (x < S::F::ORDER_U64)
            .then(|| S::F::from_u64(x))
            .ok_or(Reason::Decode)
    }
    fn elems(&mut self, n: usize) -> Read<Vec<S::F>> {
        (0..n).map(|_| self.elem()).collect()
    }
    fn ext<EF: BExt<S::F>>(&mut self) -> Read<EF> {
        let c = self.elems(EF::DIMENSION)?;
        Ok(EF::from_basis_coefficients_fn(|i| c[i]))
    }
    fn exts<EF: BExt<S::F>>(&mut self, n: usize) -> Read<Vec<EF>> {
        (0..n).map(|_| self.ext()).collect()
    }
    fn digests(&mut self, n: usize) -> Read<Vec<Digest<S::F>>> {
        (0..n)
            .map(|_| Ok(Digest(self.elems(S::DIGEST_LEN)?)))
            .collect()
    }
    /// A minimal LEB128 length of at most `max`.
    fn count(&mut self, max: usize) -> Read<usize> {
        let mut x = 0u128;
        for i in 0.. {
            let (&byte, tail) = self.left.split_first().ok_or(Reason::Decode)?;
            self.left = tail;
            x |= u128::from(byte & 0x7f) << (7 * i);
            if byte & 0x80 == 0 {
                if (i > 0 && byte == 0) || x > max as u128 {
                    return Err(Reason::Decode);
                }
                break;
            }
            if i == 9 {
                return Err(Reason::Decode);
            }
        }
        Ok(x as usize)
    }
}

/// An opening: the leaves, each its column and its salt, and the siblings.
struct Opening<S: Suite> {
    leaves: Vec<[Vec<S::F>; 2]>,
    siblings: Vec<Digest<S::F>>,
}

/// A stage's messages; what follows its sumcheck is either a code switch or
/// the base case.
struct Messages<S: Suite, EF> {
    mask_sum: EF,
    /// Each round's two coefficients and its `pow_fold` witness.
    rounds: Vec<([EF; 2], S::F)>,
    /// `y_i`, or `μ_⋆`.
    value: EF,
    /// The cap of the next oracle.
    cap: Vec<Digest<S::F>>,
    ood_pow: S::F,
    batch_pow: S::F,
    query_pow: S::F,
    /// `f*`, `v*`, `s*`, `r*`.
    disclosure: [Vec<EF>; 4],
    opening: Opening<S>,
}

fn dot<EF: PrimeCharacteristicRing + Copy>(c: &[EF], f: &[EF]) -> EF {
    assert_eq!(c.len(), f.len());
    c.iter().zip(f).fold(EF::ZERO, |acc, (&c, &f)| acc + c * f)
}

/// `Σ_b x[(b, j)]·eq(b, γ)`.
fn fold<EF: PrimeCharacteristicRing + Copy>(x: &[EF], gamma: &[EF]) -> Vec<EF> {
    let len = x.len() >> gamma.len();
    let mut out = vec![EF::ZERO; len];
    for b in 0..1usize << gamma.len() {
        let e = eq(b, gamma);
        for j in 0..len {
            out[j] += x[b * len + j] * e;
        }
    }
    out
}

/// Verifies a proof: the statement's and the suite's names, the byte inputs
/// (at their fixed lengths), the public values.
pub fn verify<S, EF>(
    system: &System<S>,
    p: &Params,
    statement: &str,
    byte_inputs: &[&[u8]],
    publics: &[S::F],
    proof: &[u8],
) -> Result<(), Reason>
where
    S: Suite,
    S::F: TwoAdicField,
    EF: BExt<S::F>,
{
    let k = EF::DIMENSION;
    let n = p.k.len();
    let nvar = system.log_witness + 1;
    let half = system.half;
    let [pow_zero, pow_ood, pow_batch, pow_query, pow_fold] = p.pow;
    let f = |x: usize| S::F::from_u64(x as u64);
    let theta = |j: usize| EF::from_basis_coefficients_fn(|i| f(usize::from(i == j)));

    // The stage layout: ℓ_i, a_i, p_i, t_i and the pads.
    let (mut main, mut aux) = (half, p.aux);
    let mut lengths = Vec::new();
    let mut pads = Vec::new();
    for i in 0..n {
        main /= 1 << p.k[i];
        let mask = if i == 0 { 2 * k } else { 2 };
        lengths.push([main, aux, mask, p.t[i]]);
        if i + 1 < n {
            let rows = 1 << p.k[i + 1];
            let filled = aux + mask + p.t[i];
            aux = (filled + 1).div_ceil(rows);
            pads.push(rows * aux - filled);
        }
    }
    let cap_len = |i: usize| 1usize << p.cap.min(p.log_m[i]);

    // The proof, whole, before the transcript.
    let mut r = Bytes::<S> {
        left: proof,
        suite: core::marker::PhantomData,
    };
    let first_cap = r.digests(cap_len(0))?;
    let mu: EF = r.ext()?;
    let zero_witness = r.elem()?;
    let coefficients: Vec<Vec<EF>> = (0..nvar).map(|_| r.exts(5)).collect::<Read<_>>()?;
    let v: Vec<EF> = r.exts(3)?;
    let rho_witness = r.elem()?;
    let mut stages: Vec<Messages<S, EF>> = Vec::new();
    for (i, parts) in lengths.iter().enumerate() {
        let last = i + 1 == n;
        let mask_sum = r.ext()?;
        let rounds = (0..p.k[i])
            .map(|_| Ok(([r.ext()?, r.ext()?], r.elem()?)))
            .collect::<Read<_>>()?;
        let mut m = Messages {
            mask_sum,
            rounds,
            value: EF::ZERO,
            cap: Vec::new(),
            ood_pow: S::F::ZERO,
            batch_pow: S::F::ZERO,
            query_pow: S::F::ZERO,
            disclosure: [const { Vec::new() }; 4],
            opening: Opening {
                leaves: Vec::new(),
                siblings: Vec::new(),
            },
        };
        if last {
            m.value = r.ext()?;
            m.batch_pow = r.elem()?;
            for (part, &len) in m.disclosure.iter_mut().zip(parts) {
                *part = r.exts(len)?;
            }
            m.query_pow = r.elem()?;
        } else {
            m.cap = r.digests(cap_len(i + 1))?;
            m.ood_pow = r.elem()?;
            m.value = r.ext()?;
            m.query_pow = r.elem()?;
            m.batch_pow = r.elem()?;
        }
        let column = (1 << p.k[i]) * if i == 0 { 1 } else { k };
        let leaves = r.count(p.t[i])?;
        m.opening.leaves = (0..leaves)
            .map(|_| Ok([r.elems(column)?, r.elems(p.salt)?]))
            .collect::<Read<_>>()?;
        let siblings = r.count(p.t[i] * (p.log_m[i] - p.cap.min(p.log_m[i])))?;
        m.opening.siblings = r.digests(siblings)?;
        stages.push(m);
    }
    if !r.left.is_empty() {
        return Err(Reason::Decode);
    }

    // 1. The binding and the public values.
    let string = |b: &[u8]| [vec![f(b.len())], bytes_to_elems::<S::F>(b)].concat();
    let mut list = vec![k, 6, 3, n, p.aux, p.salt, p.cap];
    list.extend(p.pow);
    list.extend(p.k.iter().chain(&p.log_m).chain(&p.t));
    assert_eq!(list.len(), 12 + 3 * n);
    let mut binding = [
        string(statement.as_bytes()),
        string(S::NAME.as_bytes()),
        string(b"logos-pq/prover-c/v1"),
        vec![f(list.len())],
        list.into_iter().map(f).collect(),
        vec![f(S::DIGEST_LEN)],
        system.digest.0.clone(),
    ]
    .concat();
    for b in byte_inputs {
        binding.extend(string(b));
    }
    let mut t = ProofTranscript::<S>::new(&[]);
    let digests = |t: &mut ProofTranscript<S>, cap: &[Digest<S::F>]| {
        for x in cap.iter().flat_map(|d| &d.0) {
            t.observe(*x);
        }
    };
    binding.iter().chain(publics).for_each(|&x| t.observe(x));

    // 2 to 7. The reduction.
    digests(&mut t, &first_cap);
    t.observe_ext(&mu);
    if !t.check_witness(pow_zero, zero_witness) {
        return Err(Reason::Pow(0, "pow_zero"));
    }
    let epsilon: EF = t.sample_ext();
    let beta: Vec<EF> = (0..nvar).map(|_| t.sample_ext()).collect();
    let mut target = mu;
    let mut alpha: Vec<EF> = Vec::new();
    for (j, h) in coefficients.iter().enumerate() {
        h.iter().for_each(|c| t.observe_ext(c));
        let mut a: EF = t.sample_ext();
        if j + 1 == nvar {
            let mut draws = 1;
            while a == EF::ZERO || a == EF::ONE {
                if draws == 8 {
                    return Err(Reason::OutOfDraws);
                }
                a = t.sample_ext();
                draws += 1;
            }
        }
        // h(0) + h(1) = 2·h_0 + h_1 + h_2 + … + h_5.
        let linear = target - h[0].double() - h[1] - h[2] - h[3] - h[4];
        target = [
            (0, h[0]),
            (1, linear),
            (2, h[1]),
            (3, h[2]),
            (4, h[3]),
            (5, h[4]),
        ]
        .iter()
        .fold(EF::ZERO, |acc, &(e, c)| acc + c * pow(a, e));
        alpha.push(a);
    }
    v.iter().for_each(|x| t.observe_ext(x));
    if !t.check_witness(pow_batch, rho_witness) {
        return Err(Reason::Pow(0, "pow_batch"));
    }
    let rho: EF = t.sample_ext();
    let ze = [EF::ONE, rho, rho * rho, rho * rho * rho];

    let last = alpha[nvar - 1];
    // Σ_M ze_M·Σ_a M[idx(a), c]·eq(α, a), for every column c.
    let mut columns = vec![EF::ZERO; 2 * half];
    for (row, abc) in system.rows.iter().enumerate() {
        let half_bit = if row >= half { last } else { EF::ONE - last };
        let weight = eq(row % half, &alpha[..nvar - 1]) * half_bit;
        for (m, entries) in abc.iter().enumerate() {
            for &(c, x) in entries {
                columns[c] += ze[m] * weight * x;
            }
        }
    }
    let mut inputs = vec![EF::ZERO; half];
    inputs[0] = EF::ONE;
    for (i, &x) in publics.iter().enumerate() {
        inputs[1 + i] = EF::from(x);
    }
    let eq_beta_alpha = beta.iter().zip(&alpha).fold(EF::ONE, |acc, (&b, &a)| {
        acc * (b * a + (EF::ONE - b) * (EF::ONE - a))
    });
    let mut value = ze[0] * v[0] + ze[1] * v[1] + ze[2] * v[2] - dot(&columns[..half], &inputs)
        + ze[3] * (target - epsilon * (v[0] * v[1] - v[2]) * eq_beta_alpha);
    let mut c = columns[half..].to_vec();
    let mut d = vec![EF::ZERO; p.aux << p.k[0]];
    for m in 0..3 {
        for j in 0..k {
            d[m * k + j] = ze[m] * (last * last - last) * theta(j);
        }
    }
    for u in 0..=nvar {
        let tail = alpha[u..].iter().fold(EF::ONE, |acc, &a| acc * a);
        for e in 0..5 {
            let power = if e == 0 {
                EF::ONE
            } else {
                alpha.iter().fold(EF::ZERO, |acc, &a| acc + pow(a, e))
            };
            for j in 0..k {
                d[3 * k + (5 * u + e) * k + j] = ze[3] * power * tail * theta(j);
            }
        }
    }

    // 8. The stages.
    let mut cap = first_cap;
    for (i, m) in stages.iter().enumerate() {
        let [l_i, a_i, p_i, t_i] = lengths[i];
        t.observe_ext(&m.mask_sum);
        let epsilon: EF = t.sample_ext();
        let mut target = m.mask_sum + value * epsilon;
        let mut gamma: Vec<EF> = Vec::new();
        for ([c0, c2], witness) in &m.rounds {
            t.observe_ext(c0);
            t.observe_ext(c2);
            if !t.check_witness(pow_fold, *witness) {
                return Err(Reason::Pow(i + 1, "pow_fold"));
            }
            let g: EF = t.sample_ext();
            target = *c0 + (target - c0.double() - *c2) * g + *c2 * g * g;
            gamma.push(g);
        }
        let scale = |x: Vec<EF>| -> Vec<EF> { x.iter().map(|&x| epsilon * x).collect() };
        let (c1, d1) = (scale(fold(&c, &gamma)), scale(fold(&d, &gamma)));
        let sum = gamma.iter().fold(EF::ZERO, |acc, &g| acc + g);
        let slots: Vec<EF> = if i == 0 {
            (0..k)
                .map(theta)
                .chain((0..k).map(|j| theta(j) * sum))
                .collect()
        } else {
            vec![EF::ONE, sum]
        };
        let point = |x: usize| {
            let omega = S::F::two_adic_generator(p.log_m[i]);
            EF::from(S::F::GENERATOR * omega.exp_u64(x as u64))
        };
        // The fold of each opened column, by leaf index; `extra` gives what a
        // leaf holds after its column.
        let open = |queries: &[usize],
                    extra: &dyn Fn(usize, EF) -> Vec<S::F>|
         -> Result<Vec<(usize, EF)>, Reason> {
            let mut indices = queries.to_vec();
            indices.sort_unstable();
            indices.dedup();
            if indices.len() != m.opening.leaves.len() {
                return Err(Reason::Merkle(i + 1));
            }
            let mut folds = Vec::new();
            let mut nodes = Vec::new();
            for (&x, [column, salt]) in indices.iter().zip(&m.opening.leaves) {
                let elements: Vec<EF> = if i == 0 {
                    column.iter().map(|&x| EF::from(x)).collect()
                } else {
                    column
                        .chunks(k)
                        .map(|c| EF::from_basis_coefficients_fn(|u| c[u]))
                        .collect()
                };
                let folded = fold(&elements, &gamma)[0];
                folds.push((x, folded));
                let leaf = [column.clone(), extra(x, folded), salt.clone()].concat();
                nodes.push((x, proof_leaf_hash::<S>(&leaf)));
            }
            let mut siblings = m.opening.siblings.iter();
            for _ in p.cap.min(p.log_m[i])..p.log_m[i] {
                let mut parents: Vec<(usize, Digest<S::F>)> = Vec::new();
                let mut level = nodes.into_iter().peekable();
                while let Some((x, node)) = level.next() {
                    let pair = if x % 2 == 0 && level.peek().is_some_and(|y| y.0 == x + 1) {
                        [node, level.next().expect("the right node").1]
                    } else {
                        let sibling = siblings.next().ok_or(Reason::Merkle(i + 1))?.clone();
                        if x % 2 == 0 {
                            [node, sibling]
                        } else {
                            [sibling, node]
                        }
                    };
                    parents.push((x / 2, proof_compress::<S>(&pair[0], &pair[1])));
                }
                nodes = parents;
            }
            if siblings.next().is_some() || nodes.iter().any(|(x, node)| cap[*x] != *node) {
                return Err(Reason::Merkle(i + 1));
            }
            Ok(folds)
        };

        if i + 1 == n {
            t.observe_ext(&m.value);
            if !t.check_witness(pow_batch, m.batch_pow) {
                return Err(Reason::Pow(n, "pow_batch"));
            }
            let g: EF = t.sample_ext();
            let [f_s, v_s, s_s, r_s] = &m.disclosure;
            m.disclosure.iter().flatten().for_each(|x| t.observe_ext(x));
            if !t.check_witness(pow_query, m.query_pow) {
                return Err(Reason::Pow(n, "pow_query"));
            }
            let queries: Vec<usize> = (0..t_i).map(|_| t.sample_bits(p.log_m[i])).collect();
            if dot(&c1, f_s) + dot(&d1, v_s) + dot(&slots, s_s) != m.value + target * g {
                return Err(Reason::BaseCase);
            }
            let coefficients = [&r_s[..], s_s, f_s, v_s].concat();
            open(&queries, &|x, folded| {
                let h = point(x);
                let mut encoded = EF::ZERO;
                let mut power = EF::ONE;
                for &c in &coefficients {
                    encoded += c * power;
                    power *= h;
                }
                (encoded - folded * g)
                    .as_basis_coefficients_slice()
                    .to_vec()
            })?;
            return Ok(());
        }

        digests(&mut t, &m.cap);
        if !t.check_witness(pow_ood, m.ood_pow) {
            return Err(Reason::Pow(i + 1, "pow_ood"));
        }
        let z: EF = t.sample_ext();
        let mut beta = vec![EF::ZERO; pads[i]];
        for _ in 0..8 {
            beta = (0..pads[i]).map(|_| t.sample_ext()).collect();
            if beta.iter().any(|&b| b != EF::ZERO) {
                break;
            }
        }
        if beta.iter().all(|&b| b == EF::ZERO) {
            return Err(Reason::OutOfDraws);
        }
        t.observe_ext(&m.value);
        if !t.check_witness(pow_query, m.query_pow) {
            return Err(Reason::Pow(i + 1, "pow_query"));
        }
        let queries: Vec<usize> = (0..t_i).map(|_| t.sample_bits(p.log_m[i])).collect();
        let folds = open(&queries, &|_, _| Vec::new())?;
        if !t.check_witness(pow_batch, m.batch_pow) {
            return Err(Reason::Pow(i + 1, "pow_batch"));
        }
        let rho: EF = t.sample_ext();

        // The three families, each as (form on f, form on v, target).
        let zeros = |n: usize| vec![EF::ZERO; n];
        let powers = |x: EF, from: usize, n: usize| -> Vec<EF> {
            let start = pow(x, from);
            (0..n)
                .scan(start, |acc, _| {
                    let out = *acc;
                    *acc *= x;
                    Some(out)
                })
                .collect()
        };
        let mut families = vec![
            (c1, [d1, slots, zeros(t_i), zeros(pads[i])].concat(), target),
            (
                powers(z, 0, l_i),
                [powers(z, l_i, a_i + p_i + t_i), beta].concat(),
                m.value,
            ),
        ];
        for x in &queries {
            let h = point(*x);
            let folded = folds.iter().find(|y| y.0 == *x).expect("opened").1;
            families.push((
                powers(h, t_i + p_i, l_i),
                [
                    powers(h, t_i + p_i + l_i, a_i),
                    powers(h, t_i, p_i),
                    powers(h, 0, t_i),
                    zeros(pads[i]),
                ]
                .concat(),
                folded,
            ));
        }
        c = zeros(l_i);
        d = zeros(a_i + p_i + t_i + pads[i]);
        value = EF::ZERO;
        for (e, (on_f, on_v, target)) in families.iter().enumerate() {
            let nu = pow(rho, e);
            c.iter_mut().zip(on_f).for_each(|(c, &x)| *c += nu * x);
            d.iter_mut().zip(on_v).for_each(|(d, &x)| *d += nu * x);
            value += nu * *target;
        }
        cap = m.cap.clone();
    }
    unreachable!("the last stage returns")
}
