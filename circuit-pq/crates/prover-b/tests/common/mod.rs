//! Shared fixtures of the STARK-layer tests (`tests/stark.rs`, `tests/zk.rs`,
//! `tests/fri.rs`, `tests/stir.rs`, `tests/stir_stark.rs`, `tests/whir.rs`,
//! `tests/whir_stark.rs`, `tests/statements.rs`, `tests/negative.rs`,
//! `tests/fuzz.rs`): the circuits and their honest instances, the
//! parameters (FRI's, STIR's and WHIR's), STIR's and WHIR's query draws
//! read from a transcript log, and [`Direct`], a
//! test-only low-degree test that stands in for a real IOPP.
//!
//! [`Direct`] sends the coefficients of the tested
//! polynomial `f` as its proof, which are uniform thanks to the randomizer
//! `R_EF` (spec §12.6), and checks them exactly: the verifier reads exactly
//! `2^log_degree` coefficients (the degree bound), then, after a query
//! proof of work, spot-checks `num_queries` positions drawn from the
//! transcript against the input openings. Its `revealed_functionals` is
//! `num_queries` (one point per position: no coset leaves). It has no tree
//! and no commit round, and it never bypasses the leakage budget.

#![allow(dead_code)]

pub mod size;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations::{self};
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{Circuit, CircuitBuilder, Wire};
use pq_primitives::{Digest, Dst, MerklePath, Suite, path_root};
use pq_prover::ProofRng;
use pq_prover::StatementId;
use pq_prover_b::encode::{DecodeError, Reader, Writer};
use pq_prover_b::field::BExt;
use pq_prover_b::iopp::fri::{FriParams, fold_schedule};
use pq_prover_b::iopp::stir::StirParams;
use pq_prover_b::iopp::whir::{self, WhirParams};
use pq_prover_b::iopp::{Input, Iopp};
use pq_prover_b::stark::{BParams, PowSites, VerifyError};
use pq_prover_b::transcript::Op;
use pq_prover_b::{Batching, Candidate, ConfigError, Mat, Transcript, ntt};

/// The gate and hash smoke circuits' statements: no byte inputs.
pub const GATE: StatementId = StatementId::new("logos-pq/test/gate/v1", &[]);
pub const HASH: StatementId = StatementId::new("logos-pq/test/hash/v1", &[]);

/// A statement instance: its name, ID, circuit, public values, witness and
/// byte inputs.
pub struct Instance<S: AirSuite> {
    pub name: &'static str,
    pub id: StatementId,
    /// Builds the circuit (a `Circuit` is not `Clone`).
    pub circuit: fn() -> Circuit<S>,
    pub publics: Vec<S::F>,
    pub witness: Vec<S::F>,
    pub bytes: Vec<Vec<u8>>,
}

impl<S: AirSuite> Instance<S> {
    /// The byte inputs as slices.
    pub fn byte_inputs(&self) -> Vec<&[u8]> {
        self.bytes.iter().map(Vec::as_slice).collect()
    }
}

/// The gate circuit: `c = a·b`, `d = c + 5`, `a` witness, `b` and `d`
/// public.
pub fn gate_circuit<S: AirSuite>() -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let (pb, pd) = (publics[0], publics[1]);
    let a = b.witness();
    let c = b.mul(a, pb);
    let d2 = b.lin(&[(S::F::ONE, c)], S::F::from_u64(5));
    b.assert_eq(d2, pd);
    b.build()
}

/// The gate circuit's instance `a = a_value`, `b = 7`.
pub fn gate<S: AirSuite>(a_value: u64) -> Instance<S> {
    let f = S::F::from_u64;
    Instance {
        name: "gate",
        id: GATE,
        circuit: gate_circuit::<S>,
        publics: vec![f(7), f(7 * a_value + 5)],
        witness: vec![f(a_value)],
        bytes: Vec::new(),
    }
}

const DEPTH: usize = 2;

/// The hash smoke circuit: `leaf = hash(KDF, sk)`, a 2-level Merkle path
/// from it, its root the public values (preprocessed columns, the wire bus,
/// the byte bus, periodic columns, ports, `Link`).
pub fn hash_circuit<S: AirSuite>() -> Circuit<S> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let root_pub = b.public(d);
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let siblings: Vec<Vec<Wire>> = (0..DEPTH)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..DEPTH).map(|_| b.witness()).collect();
    b.assert_bool(bits[0]);
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    for (&p, &r) in root_pub.iter().zip(&root.digest) {
        b.assert_eq(p, r);
    }
    b.build()
}

/// The hash smoke circuit's instance.
pub fn hash<S: AirSuite>() -> Instance<S> {
    let d = S::DIGEST_LEN;
    let elems = |from: u64, n: u64| (from..from + n).map(S::F::from_u64).collect::<Vec<_>>();
    let sk_values = elems(11, S::SECRET_LEN as u64);
    let path = MerklePath {
        nodes: (0..DEPTH as u64)
            .map(|i| Digest(elems(100 * (i + 1), d as u64)))
            .collect(),
        selectors: vec![true, false],
    };
    let publics = path_root::<S>(&S::hash(Dst::Kdf, &sk_values), &path).0;
    let mut witness = sk_values;
    for node in &path.nodes {
        witness.extend_from_slice(&node.0);
    }
    witness.extend(path.selectors.iter().map(|&bit| S::F::from_bool(bit)));
    Instance {
        name: "hash",
        id: HASH,
        circuit: hash_circuit::<S>,
        publics,
        witness,
        bytes: Vec::new(),
    }
}

/// ZKTransfer (two inputs, three outputs), PoL and PoQ in its three roles:
/// honest instances of the circuit's mutation inventory.
pub fn statements<S: AirSuite>() -> Vec<Instance<S>> {
    let mut out = Vec::new();
    let (p, w) = mutations::transfer::instance::<S>(1, 2, 3);
    let [publics, witness] = mutations::transfer::honest_io::<S>(&p, &w);
    out.push(Instance {
        name: "transfer",
        id: StatementId::ZK_TRANSFER,
        circuit: transfer_circuit::<S>,
        publics,
        witness,
        bytes: vec![p.msg.to_vec()],
    });
    let (_, p, w) = mutations::pol::instance::<S>(1);
    let [publics, witness] = mutations::pol::io::<S>(&p, &w);
    out.push(Instance {
        name: "pol",
        id: StatementId::POL,
        circuit: pol_circuit::<S>,
        publics,
        witness,
        bytes: vec![p.msg.to_vec()],
    });
    for (name, role) in ["poq-core", "poq-leader", "poq-pow"]
        .into_iter()
        .zip(mutations::poq::ROLES)
    {
        let (p, w) = mutations::poq::instance::<S>(1, role);
        let [publics, witness] = mutations::poq::io::<S>(&p, &w);
        out.push(Instance {
            name,
            id: StatementId::POQ,
            circuit: poq_circuit::<S>,
            publics,
            witness,
            bytes: vec![p.k_part_one.to_vec(), p.k_part_two.to_vec()],
        });
    }
    out
}

/// The gate and hash smoke circuits, and in release builds every statement.
pub fn instances<S: AirSuite>() -> Vec<Instance<S>> {
    let mut out = vec![gate::<S>(3), hash::<S>()];
    if !cfg!(debug_assertions) {
        out.extend(statements::<S>());
    }
    out
}

/// `SALT_ELEMS` of the suite's field: 3 on Goldilocks, 5 on KoalaBear.
pub fn salt_elems<S: Suite>() -> usize {
    pq_prover_b::zk::salt_elems::<S::F>()
}

/// Test parameters: blowup 2, `num_queries` queries, small proof-of-work at
/// every site, cap height 2, the suite's salt.
pub fn params<S: Suite>(batching: Batching, num_queries: usize) -> BParams {
    BParams {
        log_blowup: 1,
        num_queries,
        pow: PowSites {
            lookup: 2,
            ood: 3,
            batch: 1,
            commit: 0,
            query: 2,
        },
        batching,
        cap_height: 2,
        salt_elems: salt_elems::<S>(),
    }
}

/// FRI's parameters (spec §12.7).
pub fn fri(log_arity: usize, log_final_len: usize, input_coset_leaves: bool) -> FriParams {
    FriParams {
        log_arity,
        log_final_len,
        input_coset_leaves,
    }
}

/// STIR's parameters (spec §12.8), the first fold equal to the later ones.
pub fn stir(
    log_folding: usize,
    log_final_len: usize,
    ood_samples: usize,
    round_queries: Vec<usize>,
) -> StirParams {
    StirParams {
        log_first_folding: log_folding,
        log_folding,
        log_final_len,
        ood_samples,
        round_queries,
    }
}

/// `log2 T` of `circuit`'s proofs (spec §12.6: `T = 2·|H|`).
pub fn log_degree_of<S: AirSuite>(circuit: &Circuit<S>) -> usize
where
    S::F: TwoAdicField,
{
    let height = pq_prover_b::arith::Program::compile(circuit.air()).height();
    height.trailing_zeros() as usize + 1
}

/// A STIR schedule fitted to the tested degree `2^log_degree`: folds of
/// `2^log_folding` to a final polynomial of `2^log_final_len` coefficients,
/// `s = min(ood_samples, d_min − 2)` out-of-domain samples (`d_min` the
/// smallest `d_i`, `i ≥ 1`) and `t_{i−1} = min(t, d_i − 1 − s)` shift
/// queries in each round, so that `t_{i−1} + s < d_i` (spec §12.8,
/// *Configuration checks*), and `t_M = t` final queries. Sets
/// `b.num_queries` to `t_0`. The schedule may still be one §12.8 refuses
/// (no round, a fold arity below 4).
pub fn stir_fit(
    b: &mut BParams,
    log_degree: usize,
    log_folding: usize,
    log_final_len: usize,
    ood_samples: usize,
    t: usize,
) -> StirParams {
    stir_fit_first(
        b,
        log_degree,
        log_folding,
        log_folding,
        log_final_len,
        ood_samples,
        t,
    )
}

/// [`stir_fit`] with a first fold of `2^log_first_folding` (spec §12.8,
/// *Rounds*: `r_0 = log_first_folding`, then FRI's schedule of the rest).
pub fn stir_fit_first(
    b: &mut BParams,
    log_degree: usize,
    log_first_folding: usize,
    log_folding: usize,
    log_final_len: usize,
    ood_samples: usize,
    t: usize,
) -> StirParams {
    let r0 = log_first_folding.min(log_degree.saturating_sub(log_final_len));
    let folds: Vec<usize> = core::iter::once(r0)
        .chain(fold_schedule(log_degree - r0, log_folding, log_final_len))
        .collect();
    // log2 d_i for i = 1, …, M.
    let mut log_d = log_degree;
    let degrees: Vec<usize> = folds
        .iter()
        .take(folds.len().saturating_sub(1))
        .map(|r| {
            log_d -= r;
            1usize << log_d
        })
        .collect();
    let d_min = degrees.iter().copied().min().unwrap_or(2);
    let s = ood_samples.min(d_min.saturating_sub(2));
    let mut queries: Vec<usize> = degrees
        .iter()
        .map(|&d| t.min(d.saturating_sub(1 + s)).max(1))
        .collect();
    queries.push(t);
    b.num_queries = queries[0];
    StirParams {
        log_first_folding,
        ..stir(log_folding, log_final_len, s, queries[1..].to_vec())
    }
}

/// A WHIR schedule fitted to the tested degree `2^log_degree` (spec §12.9,
/// *Rounds*): a first fold of `2^log_first_folding`, later folds of
/// `2^log_folding`, a final polynomial of `2^log_final_len` coefficients,
/// `s = max(1, min(ood_samples, 2^{m_min} − 2))` out-of-domain samples
/// (`m_min` the smallest `m_i`, `1 ≤ i ≤ M − 1`) and `t_{i−1} = min(t,
/// 2^{m_i} − 1 − s)` shift queries in each iteration, so that `t_{i−1} + s <
/// 2^{m_i}` (fewer constraints than coefficients, which §12.9 does not
/// require), and `t_{M−1} = t` final queries. Sets `b.num_queries` to
/// `t_0`. The schedule may still be one §12.9 refuses (the first fold does
/// not fit, a domain too small).
pub fn whir_fit(
    b: &mut BParams,
    log_degree: usize,
    log_first_folding: usize,
    log_folding: usize,
    log_final_len: usize,
    ood_samples: usize,
    t: usize,
) -> WhirParams {
    let mut p = WhirParams {
        log_first_folding,
        log_folding,
        log_final_len,
        ood_samples,
        round_queries: Vec::new(),
    };
    let rounds = whir::rounds(log_degree + b.log_blowup, log_degree, &p);
    let d_min = rounds
        .iter()
        .skip(1)
        .map(|r| 1usize << r.log_degree)
        .min()
        .unwrap_or(usize::MAX);
    let s = ood_samples.min(d_min.saturating_sub(2)).max(1);
    let mut queries: Vec<usize> = rounds
        .iter()
        .skip(1)
        .map(|r| t.min((1usize << r.log_degree).saturating_sub(1 + s)).max(1))
        .collect();
    queries.push(t);
    b.num_queries = queries[0];
    p.ood_samples = s;
    p.round_queries = queries;
    p
}

/// The query indices of a WHIR transcript, split by iteration: iteration
/// 1's shift indices (`t_0`), …, iteration `M − 1`'s (`t_{M−2}`), the final
/// ones (`t_{M−1}`).
pub fn whir_split_draws(p: &WhirParams, draws: &[(usize, usize)]) -> Vec<Vec<(usize, usize)>> {
    assert_eq!(draws.len(), p.round_queries.iter().sum::<usize>());
    let mut out = Vec::new();
    let mut rest = draws;
    for &c in &p.round_queries {
        let (head, tail) = rest.split_at(c);
        out.push(head.to_vec());
        rest = tail;
    }
    out
}

/// The index draws of a transcript log: `(log_n, index)` in order.
pub fn index_draws(log: &[Op]) -> Vec<(usize, usize)> {
    log.iter()
        .filter_map(|op| match op {
            Op::SampleIndex { log_n, index } => Some((*log_n, *index)),
            _ => None,
        })
        .collect()
}

/// The sorted, distinct values of `v`.
pub fn sorted(mut v: Vec<usize>) -> Vec<usize> {
    v.sort_unstable();
    v.dedup();
    v
}

/// The query indices of a STIR transcript, split by round: round 1's shift
/// indices (`t_0`), …, round `M`'s (`t_{M−1}`), the final ones (`t_M`).
pub fn split_draws(
    b: &BParams,
    p: &StirParams,
    draws: &[(usize, usize)],
) -> Vec<Vec<(usize, usize)>> {
    let counts: Vec<usize> = core::iter::once(b.num_queries)
        .chain(p.round_queries.iter().copied())
        .collect();
    assert_eq!(draws.len(), counts.iter().sum::<usize>());
    let mut out = Vec::new();
    let mut rest = draws;
    for c in counts {
        let (head, tail) = rest.split_at(c);
        out.push(head.to_vec());
        rest = tail;
    }
    out
}

/// Fixed entropy number `i`.
pub fn entropy(i: u64) -> [u8; 32] {
    let mut e = [0u8; 32];
    e[..8].copy_from_slice(&i.to_le_bytes());
    e[31] = 0x5a;
    e
}

/// FNV-1a-64 of `bytes`.
pub fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

// ---------------------------------------------------------------------------
// The direct low-degree test.

/// The direct low-degree test (module documentation).
#[derive(Clone, Copy, Debug)]
pub struct Direct;

/// [`Direct`]'s proof: the coefficients of `f`, and the query proof of work.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectProof<F, EF> {
    pub coeffs: Vec<EF>,
    pub pow: F,
}

/// The coefficients of the polynomial whose evaluations on the LDE coset
/// `shift · ⟨ω_M⟩` (bit-reversed order) are `codeword`.
pub fn interpolate<F: TwoAdicField + Ord, EF: BasedVectorSpace<F> + Copy>(
    codeword: &[EF],
    shift: F,
) -> Vec<EF> {
    let k = EF::DIMENSION;
    let flat: Vec<F> = codeword
        .iter()
        .flat_map(|e| e.as_basis_coefficients_slice().to_vec())
        .collect();
    let coeffs = ntt::coeffs_from_coset_evals(Mat::new(flat, k), shift);
    coeffs
        .values
        .chunks_exact(k)
        .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}

/// `p(x)` for the coefficients `coeffs` (Horner).
pub fn eval_at<F: TwoAdicField, EF: BExt<F>>(coeffs: &[EF], x: F) -> EF {
    coeffs.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c)
}

/// The point of natural index `i` of the LDE coset of `2^log_lde` points.
pub fn lde_point<F: TwoAdicField>(log_lde: usize, i: usize) -> F {
    ntt::default_shift::<F>() * F::two_adic_generator(log_lde).exp_u64(i as u64)
}

impl<S: Suite, EF: BExt<S::F>> Iopp<S, EF> for Direct
where
    S::F: TwoAdicField + Ord,
{
    type Params = ();
    type Proof = DirectProof<S::F, EF>;

    fn candidate() -> Candidate {
        Candidate::Fri
    }

    fn config_elems(_: &()) -> Vec<S::F> {
        Vec::new()
    }

    fn input_leaf_arity(_: &()) -> usize {
        1
    }

    fn check(_: &BParams, _: &(), _: usize, _: usize) -> Result<(), ConfigError> {
        Ok(())
    }

    fn revealed_functionals(b: &BParams, _: &(), _: usize) -> usize {
        b.num_queries
    }

    fn tree_leaves(_: &BParams, _: &(), _: usize) -> Vec<usize> {
        Vec::new()
    }

    fn prove(
        b: &BParams,
        _: &(),
        codeword: &[EF],
        log_degree: usize,
        transcript: &mut Transcript<S>,
        _salts: &mut ProofRng<S>,
    ) -> (Self::Proof, Vec<usize>) {
        let log_lde = codeword.len().trailing_zeros() as usize;
        let mut coeffs = interpolate::<S::F, EF>(codeword, ntt::default_shift());
        assert!(
            coeffs[1 << log_degree..].iter().all(|c| *c == EF::ZERO),
            "the tested polynomial is of low degree"
        );
        coeffs.truncate(1 << log_degree);
        for c in &coeffs {
            transcript.observe_ext(c);
        }
        let pow = transcript.grind(b.pow.query);
        let positions = (0..b.num_queries)
            .map(|_| transcript.sample_index(log_lde))
            .collect();
        (DirectProof { coeffs, pow }, positions)
    }

    fn verify(
        b: &BParams,
        _: &(),
        proof: &Self::Proof,
        log_degree: usize,
        transcript: &mut Transcript<S>,
        input: &mut Input<'_, EF>,
    ) -> Result<(), VerifyError> {
        if proof.coeffs.len() != 1 << log_degree {
            return Err(VerifyError::Iopp("degree"));
        }
        for c in &proof.coeffs {
            transcript.observe_ext(c);
        }
        if !transcript.check_pow(b.pow.query, proof.pow) {
            return Err(VerifyError::Pow("query"));
        }
        let log_lde = log_degree + b.log_blowup;
        let positions: Vec<usize> = (0..b.num_queries)
            .map(|_| transcript.sample_index(log_lde))
            .collect();
        let values = input(&positions)?;
        if values.len() != positions.len() {
            return Err(VerifyError::Iopp("input count"));
        }
        for (&i, &v) in positions.iter().zip(&values) {
            if eval_at::<S::F, EF>(&proof.coeffs, lde_point::<S::F>(log_lde, i)) != v {
                return Err(VerifyError::Iopp("spot check"));
            }
        }
        Ok(())
    }

    fn encode(proof: &Self::Proof, w: &mut Writer<S>) {
        for c in &proof.coeffs {
            w.ext(c);
        }
        w.elem(proof.pow);
    }

    fn decode(
        _: &BParams,
        _: &(),
        log_degree: usize,
        r: &mut Reader<'_, S>,
    ) -> Result<Self::Proof, DecodeError> {
        let coeffs = (0..1usize << log_degree)
            .map(|_| r.ext::<EF>())
            .collect::<Result<_, _>>()?;
        let pow = r.elem()?;
        Ok(DirectProof { coeffs, pow })
    }
}
