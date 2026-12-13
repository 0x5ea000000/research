//! B's transcript binding (spec §12.2): the elements B's transcript absorbs
//! before any prover message, and the start of B's hedge input (§12.5).
//!
//! In this order, each item length-prefixed (a byte string `b` as `[|b|] ‖
//! bytes_to_elems(b)`, `|b|` its byte length; a list as its element count,
//! then its elements):
//!
//! 1. the statement ID ([`StatementId::name`]);
//! 2. the suite name (`S::NAME`);
//!
//! then the candidate's protocol string ([`Candidate::protocol`], one of
//! `PROVER_B_PROTOCOLS` of `pq-primitives`), B's addition, then
//!
//! 3. B's configuration list ([`BConfig::to_elems`], `13 + n_iopp`
//!    elements);
//! 4. the circuit digest (`D` elements, A's for the same statement and
//!    suite);
//! 5. the byte inputs, each at its fixed length
//!    ([`StatementId::byte_lengths`]).
//!
//! Items 1–2 are A's (§2.6 O6); the element after them is `|b| ∈ {24, 25}`
//! in B and `13` in A, so the two bindings, and the transcripts, part there.

use p3_field::PrimeField64;
use pq_primitives::{PROVER_B_PROTOCOLS, Suite, bytes_to_elems};
use pq_prover::{ByteInputsError, StatementId};

/// How a random linear combination draws its coefficients (§12.2
/// `batching`), for the constraint combination and the DEEP batch alike.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Batching {
    /// The powers `1, α, α², …` of one challenge `α` (element `0`).
    Powers,
    /// Independent challenges, one per term (element `1`).
    Independent,
}

impl Batching {
    /// The configuration element: `0` for powers, `1` for independent.
    pub const fn value(self) -> usize {
        match self {
            Self::Powers => 0,
            Self::Independent => 1,
        }
    }
}

/// Prover B's candidate (§12.2): it gives both the protocol string the
/// binding absorbs and the `protocol` element of the configuration list, so
/// the two cannot disagree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Candidate {
    /// FRI (§12.7), element `1`.
    Fri,
    /// STIR (§12.8), element `2`.
    Stir,
    /// WHIR, element `3` (reserved).
    Whir,
}

impl Candidate {
    /// Every candidate, in protocol-element order.
    pub const ALL: [Self; 3] = [Self::Fri, Self::Stir, Self::Whir];

    /// The protocol element: `1` FRI, `2` STIR, `3` WHIR.
    pub const fn value(self) -> usize {
        match self {
            Self::Fri => 1,
            Self::Stir => 2,
            Self::Whir => 3,
        }
    }

    /// The protocol string, `PROVER_B_PROTOCOLS[value − 1]`.
    pub const fn protocol(self) -> &'static str {
        PROVER_B_PROTOCOLS[self.value() - 1]
    }
}

/// B's configuration list (spec §12.2, item 3): the parameters shared by
/// every candidate, then the candidate's own (`iopp_params`, FRI's
/// `[log_arity, log_final_len, input_coset_leaves]`, STIR's
/// `[log_first_folding, log_folding, log_final_len, ood_samples, t_1, …,
/// t_M]`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BConfig {
    /// The candidate (its element is the list's first).
    pub candidate: Candidate,
    /// The extension degree.
    pub k: usize,
    /// `log2` of the blowup.
    pub log_blowup: usize,
    /// The number of queries.
    pub num_queries: usize,
    /// Proof-of-work bits of the lookup site.
    pub pow_lookup: usize,
    /// Proof-of-work bits of the out-of-domain site.
    pub pow_ood: usize,
    /// Proof-of-work bits of the batch site.
    pub pow_batch: usize,
    /// Proof-of-work bits of every commit round of the IOPP.
    pub pow_commit: usize,
    /// Proof-of-work bits of the query site.
    pub pow_query: usize,
    /// The random linear combinations' coefficients.
    pub batching: Batching,
    /// `SALT_ELEMS`: salt elements of each private-tree leaf (§12.3).
    pub salt_elems: usize,
    /// The Merkle cap height `c` (§12.3).
    pub cap_height: usize,
    /// The candidate's own parameters, in its order (`n_iopp` = their
    /// count).
    pub iopp_params: Vec<usize>,
}

impl BConfig {
    /// The list's length without `iopp_params`: `protocol` to `n_iopp`.
    pub const FIXED_LEN: usize = 13;

    /// The list as integers, in the order of §12.2: `protocol, k,
    /// log_blowup, num_queries, pow_lookup, pow_ood, pow_batch, pow_commit,
    /// pow_query, batching, salt_elems, cap_height, n_iopp, iopp_params…`.
    pub fn values(&self) -> Vec<usize> {
        let mut v = vec![
            self.candidate.value(),
            self.k,
            self.log_blowup,
            self.num_queries,
            self.pow_lookup,
            self.pow_ood,
            self.pow_batch,
            self.pow_commit,
            self.pow_query,
            self.batching.value(),
            self.salt_elems,
            self.cap_height,
            self.iopp_params.len(),
        ];
        v.extend_from_slice(&self.iopp_params);
        v
    }

    /// The list as elements, `13 + n_iopp` of them (without the count that
    /// prefixes it in the binding).
    ///
    /// # Panics
    ///
    /// If a value is not below `p`.
    pub fn to_elems<F: PrimeField64>(&self) -> Vec<F> {
        self.values().into_iter().map(element).collect()
    }
}

/// B's binding (module documentation) of statement `id` in suite `S`, under
/// `config` (whose candidate gives the protocol string), for a circuit of
/// digest `circuit_digest` and the byte inputs `byte_inputs`. Byte inputs
/// of another count or length than the statement's are an `Err`, checked
/// before anything is built.
///
/// # Panics
///
/// If `circuit_digest` is not `S::DIGEST_LEN` elements, or if a
/// configuration value is not below `p` (none comes from a verifier's
/// input).
pub fn binding<S: Suite>(
    id: StatementId,
    config: &BConfig,
    circuit_digest: &[S::F],
    byte_inputs: &[&[u8]],
) -> Result<Vec<S::F>, ByteInputsError> {
    let expected = id.byte_lengths();
    if byte_inputs.len() != expected.len()
        || byte_inputs.iter().zip(expected).any(|(b, &n)| b.len() != n)
    {
        return Err(ByteInputsError {
            expected: expected.to_vec(),
            got: byte_inputs.iter().map(|b| b.len()).collect(),
        });
    }
    assert_eq!(
        circuit_digest.len(),
        S::DIGEST_LEN,
        "a circuit digest of D elements"
    );
    let mut elems = Vec::new();
    push_bytes(&mut elems, id.name().as_bytes());
    push_bytes(&mut elems, S::NAME.as_bytes());
    push_bytes(&mut elems, config.candidate.protocol().as_bytes());
    push_list(&mut elems, &config.to_elems());
    push_list(&mut elems, circuit_digest);
    for bytes in byte_inputs {
        push_bytes(&mut elems, bytes);
    }
    Ok(elems)
}

/// An integer below `p` as one element.
fn element<F: PrimeField64>(x: usize) -> F {
    assert!((x as u64) < F::ORDER_U64, "binding: {x} is not below p");
    F::from_u64(x as u64)
}

/// A list: its element count, then its elements.
fn push_list<F: PrimeField64>(out: &mut Vec<F>, list: &[F]) {
    out.push(element(list.len()));
    out.extend_from_slice(list);
}

/// A byte string: its byte length, then `bytes_to_elems` (spec §2.2).
fn push_bytes<F: PrimeField64>(out: &mut Vec<F>, bytes: &[u8]) {
    out.push(element(bytes.len()));
    out.extend(bytes_to_elems::<F>(bytes));
}
