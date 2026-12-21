//! C's binding (spec §14.2) and the start of its transcript, the duplex of
//! §1.5 (prover B's [`Transcript`]).

use p3_field::PrimeField64;
use pq_primitives::{Digest, PROVER_C_PROTOCOL, Suite, bytes_to_elems};
use pq_prover::{ByteInputsError, StatementId};
use pq_prover_b::Transcript;

/// C's binding: §2.6 O6's items 1–2 (the statement ID and the suite name),
/// the protocol string `PROVER_C_PROTOCOL`, the configuration list `config`
/// ([`crate::CParams::config_list`]), the circuit digest `digest` and the byte
/// inputs at the statement's fixed lengths; a byte string `b` as `[|b|] ‖
/// bytes_to_elems(b)`, a list as its element count then its elements.
///
/// # Errors
///
/// Byte inputs of another count or length, checked before anything is built.
///
/// # Panics
///
/// If `digest` is not `D` elements or a configuration value is not below `p`
/// (neither comes from a verifier's input: `CConfig::new` refuses such a
/// configuration).
pub fn binding<S: Suite>(
    statement: &StatementId,
    config: &[usize],
    digest: &Digest<S::F>,
    byte_inputs: &[&[u8]],
) -> Result<Vec<S::F>, ByteInputsError> {
    let expected = statement.byte_lengths();
    if byte_inputs.len() != expected.len()
        || byte_inputs.iter().zip(expected).any(|(b, &n)| b.len() != n)
    {
        return Err(ByteInputsError {
            expected: expected.to_vec(),
            got: byte_inputs.iter().map(|b| b.len()).collect(),
        });
    }
    assert_eq!(digest.0.len(), S::DIGEST_LEN, "a digest of D elements");
    let mut elems = Vec::new();
    push_bytes(&mut elems, statement.name().as_bytes());
    push_bytes(&mut elems, S::NAME.as_bytes());
    push_bytes(&mut elems, PROVER_C_PROTOCOL.as_bytes());
    let config: Vec<S::F> = config.iter().map(|&v| element(v)).collect();
    push_list(&mut elems, &config);
    push_list(&mut elems, &digest.0);
    for bytes in byte_inputs {
        push_bytes(&mut elems, bytes);
    }
    Ok(elems)
}

/// The transcript that has absorbed the binding, then the public values.
pub(crate) fn start<S: Suite>(binding: &[S::F], publics: &[S::F]) -> Transcript<S> {
    let mut transcript = Transcript::new(binding);
    transcript.observe_slice(publics);
    transcript
}

/// An integer below `p` as one element.
fn element<F: PrimeField64>(x: usize) -> F {
    assert!((x as u64) < F::ORDER_U64, "binding: {x} is not below p");
    F::from_usize(x)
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
