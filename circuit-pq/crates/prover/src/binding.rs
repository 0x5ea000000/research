//! The transcript binding of spec §2.6 O6: the elements prover A's
//! transcript absorbs before any prover message ([`Binding`]), and the
//! circuit digest it carries ([`circuit_digest`]).
//!
//! The binding is, in this order, each item length-prefixed (a byte string
//! `b` as `[|b|] ‖ bytes_to_elems(b)`, a list as its element count then its
//! elements):
//!
//! 1. the statement ID ([`StatementId::name`]);
//! 2. the suite name (`S::NAME`);
//! 3. the configuration ([`ConfigParams`], 13 elements);
//! 4. the circuit digest (`D` elements);
//! 5. the byte inputs, each at its fixed length ([`StatementId::byte_lengths`]).
//!
//! The same elements start every hedge input of a proof (spec §1.5, *RNG
//! hedge*, item 1), and items 1–2 alone are the input of the verifier key's
//! public root ([`Binding::statement_prefix`]).

use p3_field::PrimeField64;
use pq_air::AirSuite;
use pq_circuit::Circuit;
use pq_circuit::statements::encoding::{K_PART_BYTES, MSG_BYTES};
use pq_primitives::{Digest, Suite, bytes_to_elems, proof_leaf_hash};

use crate::zk::ZkParams;

/// A statement as the transcript names it: its ID (spec §2.6 O6 item 1,
/// the relation and its version, ASCII) and the fixed byte length of each of
/// its byte inputs, in order (item 5). The verifier key's salts derive from
/// the ID (public salts: a verifier rebuilds the key) and the binding
/// starts with it: a configuration holds one
/// `StatementId`, so the two cannot disagree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StatementId {
    name: &'static str,
    byte_lengths: &'static [usize],
}

impl StatementId {
    /// ZKTransfer (spec §6): `msg`, 32 bytes.
    pub const ZK_TRANSFER: Self = Self::new("logos-pq/ZKTransfer/v2", &[MSG_BYTES]);
    /// PoL (spec §7): `msg`, 32 bytes.
    pub const POL: Self = Self::new("logos-pq/PoL/v2", &[MSG_BYTES]);
    /// PoQ (spec §8): `k_part_one`, then `k_part_two`, 16 bytes each.
    pub const POQ: Self = Self::new("logos-pq/PoQ/v2", &[K_PART_BYTES, K_PART_BYTES]);

    /// The statement `name` with byte inputs of the lengths `byte_lengths`,
    /// in order.
    ///
    /// # Panics
    ///
    /// If `name` is not ASCII.
    pub const fn new(name: &'static str, byte_lengths: &'static [usize]) -> Self {
        assert!(name.is_ascii(), "a statement ID is ASCII");
        Self { name, byte_lengths }
    }

    /// The ID.
    pub const fn name(&self) -> &'static str {
        self.name
    }

    /// The byte inputs' fixed lengths, in order.
    pub const fn byte_lengths(&self) -> &'static [usize] {
        self.byte_lengths
    }
}

/// The configuration list of spec §2.6 O6 item 3: every parameter the
/// verifier depends on beyond the suite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConfigParams {
    /// The extension degree `k` of the challenges.
    pub extension_degree: usize,
    /// The FRI, grinding, hiding and Merkle parameters.
    pub params: ZkParams,
    /// `SALT_ELEMS`: salt elements per hiding-tree leaf.
    pub salt_elems: usize,
}

impl ConfigParams {
    /// The list's length.
    pub const LEN: usize = 13;

    /// The list, in the order of spec §2.6 O6 item 3: `k`, `log2` of the
    /// blowup, the queries, the proof-of-work bits of the lookup,
    /// out-of-domain, batch, commit and query sites, the random codewords,
    /// `log2` of the folding arity, `log2` of the final-polynomial length,
    /// the cap height, `SALT_ELEMS`.
    pub fn values(&self) -> [usize; Self::LEN] {
        let p = &self.params;
        [
            self.extension_degree,
            p.log_blowup,
            p.num_queries,
            p.lookup_pow_bits,
            p.ood_pow_bits,
            p.batch_pow_bits,
            p.commit_pow_bits,
            p.query_pow_bits,
            p.num_random_codewords,
            p.max_log_arity,
            p.log_final_poly_len,
            p.cap_height,
            self.salt_elems,
        ]
    }

    /// Whether every value is below `p`, as the binding encodes each as one
    /// element.
    pub fn fits<F: PrimeField64>(&self) -> bool {
        self.values().iter().all(|&v| (v as u64) < F::ORDER_U64)
    }
}

/// Byte inputs that are not those of the statement: another count, or a
/// length other than the fixed one (spec §2.6 O6 item 5: rejected before
/// anything is absorbed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByteInputsError {
    /// The statement's byte lengths, in order.
    pub expected: Vec<usize>,
    /// The lengths given.
    pub got: Vec<usize>,
}

impl From<ByteInputsError> for pq_circuit::VerifyError {
    fn from(e: ByteInputsError) -> Self {
        Self::ByteInputs {
            expected: e.expected,
            got: e.got,
        }
    }
}

/// The transcript binding of one proof (module documentation): the elements
/// the transcript absorbs first, for the prover and the verifier alike, and
/// the start of every hedge input of the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding<F> {
    elems: Vec<F>,
}

impl<F: PrimeField64> Binding<F> {
    /// The binding of `statement` in suite `S` under `config`, for a circuit
    /// of digest `circuit_digest` and the byte inputs `byte_inputs`. Byte
    /// inputs of another count or length than the statement's are an `Err`,
    /// checked first.
    ///
    /// # Panics
    ///
    /// If `circuit_digest` is not `S::DIGEST_LEN` elements or a
    /// configuration value is not below `p` (neither comes from a verifier's
    /// input: [`circuit_digest`] and `ZkConfig::new` guarantee them).
    pub fn new<S: Suite<F = F>>(
        statement: &StatementId,
        config: &ConfigParams,
        circuit_digest: &Digest<F>,
        byte_inputs: &[&[u8]],
    ) -> Result<Self, ByteInputsError> {
        let elems = binding_elems::<S>(
            statement,
            None,
            &config.values(),
            circuit_digest,
            byte_inputs,
        )?;
        Ok(Self { elems })
    }

    /// Items 1–2 of the binding: `[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖
    /// bytes_to_elems(suite)`, the input of the verifier key's public root
    /// (its salts are public: a verifier rebuilds the key).
    pub fn statement_prefix<S: Suite<F = F>>(statement: &StatementId) -> Vec<F> {
        let mut elems = Vec::new();
        push_bytes(&mut elems, statement.name().as_bytes());
        push_bytes(&mut elems, S::NAME.as_bytes());
        elems
    }

    /// The elements, in absorption order.
    pub fn elems(&self) -> &[F] {
        &self.elems
    }
}

/// The layout of §2.6 O6 (module documentation): items 1–2, the protocol
/// string `protocol` of a prover that has one (spec §14.2; prover A has
/// none), the configuration list `config`, the circuit digest and the byte
/// inputs. [`Binding::new`] is this function with prover A's list.
///
/// # Errors
///
/// Byte inputs of another count or length than the statement's, checked
/// before anything is built.
///
/// # Panics
///
/// If `circuit_digest` is not `S::DIGEST_LEN` elements or a configuration
/// value is not below `p`: neither may come from a verifier's input.
pub fn binding_elems<S: Suite>(
    statement: &StatementId,
    protocol: Option<&str>,
    config: &[usize],
    circuit_digest: &Digest<S::F>,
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
    assert_eq!(
        circuit_digest.0.len(),
        S::DIGEST_LEN,
        "a circuit digest of D elements"
    );
    let mut elems = Binding::statement_prefix::<S>(statement);
    if let Some(protocol) = protocol {
        push_bytes(&mut elems, protocol.as_bytes());
    }
    let config: Vec<S::F> = config.iter().map(|&v| element(v)).collect();
    push_list(&mut elems, &config);
    push_list(&mut elems, &circuit_digest.0);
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

/// The circuit digest of spec §2.6 O6 item 4: the proof leaf sponge (§1.5,
/// capacity `[len, tag(PROOF_LEAF_V1)]`) over the AIR's serialization
/// ([`Circuit::digest_input`]: shape, periodic columns, row-0 bus tuples,
/// count bounds, the suite's constraint constants).
pub fn circuit_digest<S: AirSuite>(circuit: &Circuit<S>) -> Digest<S::F> {
    proof_leaf_hash::<S>(&circuit.digest_input())
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use pq_primitives::{
        GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2, PROVER_A2_PROTOCOL, PROVER_B_PROTOCOLS,
        PROVER_C_PROTOCOL, bytes_to_elems,
    };

    use super::*;

    fn config(k: usize) -> ConfigParams {
        ConfigParams {
            extension_degree: k,
            params: ZkParams::baseline(k),
            salt_elems: 3,
        }
    }

    fn digest<S: Suite>(start: u64) -> Digest<S::F> {
        Digest(
            (start..start + S::DIGEST_LEN as u64)
                .map(S::F::from_u64)
                .collect(),
        )
    }

    /// The binding is the spec's layout, item by item.
    fn layout<S: Suite>() {
        let f = |x: usize| S::F::from_u64(x as u64);
        let (k_one, k_two) = ([5u8; 16], [6u8; 16]);
        let cfg = config(5);
        let d = digest::<S>(100);
        let b = Binding::new::<S>(&StatementId::POQ, &cfg, &d, &[&k_one, &k_two]).expect("binding");
        let mut expected = Vec::new();
        for bytes in [StatementId::POQ.name().as_bytes(), S::NAME.as_bytes()] {
            expected.push(f(bytes.len()));
            expected.extend(bytes_to_elems::<S::F>(bytes));
        }
        assert_eq!(Binding::statement_prefix::<S>(&StatementId::POQ), expected);
        expected.push(f(13));
        expected.extend(
            [5, 3, 38, 0, 0, 0, 0, 16, 5, 1, 0, 0, 3]
                .iter()
                .map(|&x| f(x)),
        );
        expected.push(f(S::DIGEST_LEN));
        expected.extend_from_slice(&d.0);
        for bytes in [&k_one, &k_two] {
            expected.push(f(16));
            expected.extend(bytes_to_elems::<S::F>(bytes));
        }
        assert_eq!(b.elems(), &expected[..]);
        // PoQ's 1 + 3 / 1 + 6 elements per `k_part`, PoL's 1 + 5 / 1 + 11
        // for `msg` (spec §2.5).
        let per_k = if S::F::ORDER_U64 > u32::MAX as u64 {
            4
        } else {
            7
        };
        let without = Binding::new::<S>(
            &StatementId::new(StatementId::POQ.name(), &[]),
            &cfg,
            &d,
            &[],
        )
        .expect("binding");
        assert_eq!(b.elems().len() - without.elems().len(), 2 * per_k);
        let msg = Binding::new::<S>(&StatementId::POL, &cfg, &d, &[&[0u8; 32]]).expect("binding");
        let per_msg = if S::F::ORDER_U64 > u32::MAX as u64 {
            6
        } else {
            12
        };
        assert_eq!(
            msg.elems().len() - Binding::statement_prefix::<S>(&StatementId::POL).len(),
            14 + 1 + S::DIGEST_LEN + per_msg
        );
    }

    /// Every item, every configuration value (`SALT_ELEMS` and `k`
    /// included) and every byte changes the binding.
    fn every_item_binds<S: Suite>() {
        let cfg = config(5);
        let d = digest::<S>(100);
        let msg = [7u8; 32];
        let honest = Binding::new::<S>(&StatementId::POL, &cfg, &d, &[&msg]).expect("binding");
        let mut others = vec![
            Binding::new::<S>(&StatementId::ZK_TRANSFER, &cfg, &d, &[&msg]),
            Binding::new::<S>(
                // Another version of the statement.
                &StatementId::new("logos-pq/PoL/v999", &[32]),
                &cfg,
                &d,
                &[&msg],
            ),
            Binding::new::<S>(&StatementId::POL, &cfg, &digest::<S>(101), &[&msg]),
        ];
        for i in 0..ConfigParams::LEN {
            let mut values = cfg.values();
            values[i] += 1;
            let [
                k,
                log_blowup,
                num_queries,
                lookup,
                ood,
                batch,
                commit,
                query,
                ncw,
                arity,
                fin,
                cap,
                salt,
            ] = values;
            let changed = ConfigParams {
                extension_degree: k,
                params: ZkParams {
                    log_blowup,
                    num_queries,
                    lookup_pow_bits: lookup,
                    ood_pow_bits: ood,
                    batch_pow_bits: batch,
                    commit_pow_bits: commit,
                    query_pow_bits: query,
                    num_random_codewords: ncw,
                    max_log_arity: arity,
                    log_final_poly_len: fin,
                    cap_height: cap,
                },
                salt_elems: salt,
            };
            assert_eq!(changed.values(), values);
            others.push(Binding::new::<S>(&StatementId::POL, &changed, &d, &[&msg]));
        }
        for i in 0..32 {
            let mut m = msg;
            m[i] ^= 1;
            others.push(Binding::new::<S>(&StatementId::POL, &cfg, &d, &[&m]));
        }
        // The same bytes, another declared length: the length prefix.
        let mut short = msg;
        short[31] = 0;
        let zero_end = Binding::new::<S>(&StatementId::POL, &cfg, &d, &[&short]).expect("binding");
        let declared_31 = Binding::new::<S>(
            &StatementId::new(StatementId::POL.name(), &[31]),
            &cfg,
            &d,
            &[&short[..31]],
        )
        .expect("binding");
        assert_eq!(
            bytes_to_elems::<S::F>(&short[..31]),
            bytes_to_elems::<S::F>(&short)
        );
        assert_ne!(zero_end, declared_31);
        for other in others {
            assert_ne!(other.expect("binding"), honest);
        }
    }

    /// Byte inputs of another length or count: `Err` before any element.
    fn byte_lengths_checked<S: Suite>() {
        let cfg = config(5);
        let d = digest::<S>(100);
        let k = [1u8; 17];
        for inputs in [
            vec![&k[..16]],
            vec![&k[..16], &k[..16], &k[..16]],
            vec![&k[..15], &k[..16]],
            vec![&k[..16], &k[..17]],
            vec![&k[..17], &k[..16]],
        ] {
            assert_eq!(
                Binding::new::<S>(&StatementId::POQ, &cfg, &d, &inputs),
                Err(ByteInputsError {
                    expected: vec![16, 16],
                    got: inputs.iter().map(|b| b.len()).collect(),
                })
            );
        }
        for n in [0, 31, 33] {
            assert!(Binding::new::<S>(&StatementId::POL, &cfg, &d, &[&[0u8; 40][..n]]).is_err());
        }
    }

    /// Spec §12.2, §13.2, §14.2: provers B, A2 and C absorb their protocol
    /// string `b` between items 2 and 3, as `[|b|] ‖ bytes_to_elems(b)` with
    /// `|b|` the byte length. The element after item 2 is therefore `13` in A
    /// (item 3's element count) and `|b|` in the others: no protocol string
    /// has `|b| = 13`, and no two provers' strings have one length. The
    /// strings are distinct, and neither statement IDs nor suite names.
    fn protocol_strings_are_disjoint_from_statement_ids<S: Suite>() {
        let f = |x: usize| S::F::from_u64(x as u64);
        let names = [
            StatementId::ZK_TRANSFER.name(),
            StatementId::POL.name(),
            StatementId::POQ.name(),
            GlP2::NAME,
            GlRpo::NAME,
            KbP2::NAME,
            KbRpo::NAME,
            GlRpoP2::NAME,
            KbRpoP2::NAME,
        ];
        let protocols = [
            &PROVER_B_PROTOCOLS[..],
            &[PROVER_A2_PROTOCOL, PROVER_C_PROTOCOL],
        ]
        .concat();
        for (i, b) in protocols.iter().enumerate() {
            assert!(b.is_ascii());
            assert!(!names.contains(b), "{b} is a statement ID or suite name");
            assert!(!protocols[..i].contains(b), "{b} names two protocols");
            assert_ne!(b.len(), ConfigParams::LEN, "{b}: |b| = 13");
        }
        for b in PROVER_B_PROTOCOLS {
            assert_ne!(b.len(), PROVER_A2_PROTOCOL.len(), "{b}: |b| is A2's");
            assert_ne!(b.len(), PROVER_C_PROTOCOL.len(), "{b}: |b| is C's");
        }
        assert_eq!(
            (PROVER_A2_PROTOCOL.len(), PROVER_C_PROTOCOL.len()),
            (21, 20)
        );
        let cfg = config(5);
        let d = digest::<S>(100);
        for (id, inputs) in [
            (StatementId::ZK_TRANSFER, vec![&[0u8; 32][..]]),
            (StatementId::POL, vec![&[0u8; 32][..]]),
            (StatementId::POQ, vec![&[0u8; 16][..], &[0u8; 16][..]]),
        ] {
            let prefix = Binding::statement_prefix::<S>(&id);
            let a = Binding::new::<S>(&id, &cfg, &d, &inputs).expect("binding");
            assert_eq!(&a.elems()[..prefix.len()], &prefix[..]);
            assert_eq!(a.elems()[prefix.len()], f(13));
            for b in &protocols {
                let mut b_start = prefix.clone();
                push_bytes(&mut b_start, b.as_bytes());
                assert_eq!(b_start[prefix.len()], f(b.len()));
                assert_ne!(b_start[prefix.len()], a.elems()[prefix.len()]);
                // The rest is A's layout.
                let whole =
                    binding_elems::<S>(&id, Some(b), &cfg.values(), &d, &inputs).expect("binding");
                assert_eq!(whole, [&b_start[..], &a.elems()[prefix.len()..]].concat());
                assert!(binding_elems::<S>(&id, Some(b), &cfg.values(), &d, &[]).is_err());
            }
        }
    }

    macro_rules! suite_tests {
        ($($m:ident: $s:ty;)*) => {$(
            mod $m {
                use super::*;

                #[test]
                fn layout() {
                    super::layout::<$s>();
                }
                #[test]
                fn protocol_strings_are_disjoint_from_statement_ids() {
                    super::protocol_strings_are_disjoint_from_statement_ids::<$s>();
                }
                #[test]
                fn every_item_binds() {
                    super::every_item_binds::<$s>();
                }
                #[test]
                fn byte_lengths_checked() {
                    super::byte_lengths_checked::<$s>();
                }
            }
        )*};
    }

    suite_tests! {
        gl_p2: GlP2;
        gl_rpo: GlRpo;
        kb_p2: KbP2;
        kb_rpo: KbRpo;
        gl_rpo_p2: GlRpoP2;
        kb_rpo_p2: KbRpoP2;
    }

    /// The suite name is item 2: the suites of one field differ.
    #[test]
    fn suite_binds() {
        let cfg = config(5);
        let gl = |name: &str| {
            let mut v = Vec::new();
            push_bytes::<<GlP2 as Suite>::F>(&mut v, name.as_bytes());
            v
        };
        let p2 = Binding::new::<GlP2>(&StatementId::POL, &cfg, &digest::<GlP2>(1), &[&[0; 32]])
            .expect("binding");
        let rpo = Binding::new::<GlRpo>(&StatementId::POL, &cfg, &digest::<GlRpo>(1), &[&[0; 32]])
            .expect("binding");
        assert_ne!(p2.elems(), rpo.elems());
        let prefix = Binding::statement_prefix::<GlP2>(&StatementId::POL);
        assert!(prefix.ends_with(&gl("gl-p2")));
        let kb = Binding::new::<KbP2>(&StatementId::POL, &cfg, &digest::<KbP2>(1), &[&[0; 32]])
            .expect("binding");
        let kb_rpo =
            Binding::new::<KbRpo>(&StatementId::POL, &cfg, &digest::<KbRpo>(1), &[&[0; 32]])
                .expect("binding");
        assert_ne!(kb.elems(), kb_rpo.elems());
        // A mixed suite binds its own name, not its statement suite's.
        let gl_mixed =
            Binding::new::<GlRpoP2>(&StatementId::POL, &cfg, &digest::<GlRpoP2>(1), &[&[0; 32]])
                .expect("binding");
        assert_ne!(gl_mixed.elems(), rpo.elems());
        assert!(
            Binding::statement_prefix::<GlRpoP2>(&StatementId::POL).ends_with(&gl("gl-rpo-p2"))
        );
        let kb_mixed =
            Binding::new::<KbRpoP2>(&StatementId::POL, &cfg, &digest::<KbRpoP2>(1), &[&[0; 32]])
                .expect("binding");
        assert_ne!(kb_mixed.elems(), kb_rpo.elems());
    }
}
