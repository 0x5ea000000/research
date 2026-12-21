//! Honest instances to prove: a Merkle path circuit and the committed
//! vectors of the three statements, with small parameters taken by hand (no
//! security claim is made on them).

#![allow(dead_code)]

use std::path::PathBuf;

use p3_field::{PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_circuit::mutations::{path_circuit, path_io, path_witness};
use pq_circuit::statements::encoding::{
    pol_public_values, pol_witness, poq_public_values, poq_witness, transfer_public_values,
    transfer_witness,
};
use pq_circuit::statements::{pol::pol_circuit, poq::poq_circuit, transfer::transfer_circuit};
use pq_circuit::{Circuit, CircuitBuilder};
use pq_primitives::{Digest, Dst, MerklePath, path_root};
use pq_prover::StatementId;
use pq_prover_b::BExt;
use pq_prover_c::{CConfig, CParams};
use pq_statements::vectors::read_vectors;

use crate::common::params;

/// The path circuit's statement: two byte inputs of 16 bytes.
pub const PATH: StatementId = StatementId::new("logos-pq/test/path/v1", &[16, 16]);

/// A statement instance.
pub struct Instance<S: AirSuite> {
    pub name: String,
    pub id: StatementId,
    pub circuit: fn() -> Circuit<S>,
    pub publics: Vec<S::F>,
    pub witness: Vec<S::F>,
    pub bytes: Vec<Vec<u8>>,
}

impl<S: AirSuite<F: TwoAdicField + Ord>> Instance<S> {
    pub fn byte_inputs(&self) -> Vec<&[u8]> {
        self.bytes.iter().map(Vec::as_slice).collect()
    }

    /// The configuration of the instance with [`small`] parameters.
    pub fn config<EF: BExt<S::F>>(&self) -> CConfig<S, EF> {
        let circuit = (self.circuit)();
        let p = small::<S::F>(EF::DIMENSION, circuit.r1cs().log_witness());
        CConfig::new(self.id, &circuit, p).expect("legal")
    }
}

/// `hash(KDF, secret)` and a path of one level from it to the public root.
pub fn path<S: AirSuite>(seed: u64) -> Instance<S> {
    let (sk, path, leaf) = path_io::<S>(1, seed, &[]);
    Instance {
        name: format!("path {seed}"),
        id: PATH,
        circuit: || path_circuit::<S>(1).circuit,
        publics: path_root::<S>(&leaf, &path).0,
        witness: path_witness::<S>(&sk, &path),
        bytes: vec![vec![0x11; 16], [vec![0x22; 15], vec![0]].concat()],
    }
}

/// A circuit with every kind of row: gates with and without a product, a
/// constant, a byte check, a sponge of two blocks, a compression and two
/// Merkle levels with the bits 1 and 0; its root is public.
fn every_row_circuit<S: AirSuite>() -> Circuit<S> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let root = b.public(d);
    let witness: Vec<_> = (0..4 + 3 * d + (S::WIDTH - d))
        .map(|_| b.witness())
        .collect();
    let (head, tail) = witness.split_at(4);
    let (nodes, long) = tail.split_at(3 * d);
    let product = b.mul(head[0], head[1]);
    let sum = b.add(product, head[1]);
    b.range_byte(head[1]);
    let seven = b.constant(S::F::from_u64(7));
    // Two elements more than a block of W − D.
    let hash = b.hash(Dst::NoteCmV1, &[long, &[sum, seven]].concat());
    let leaf = b.compress(&hash.digest, &nodes[..d]);
    let siblings = [nodes[d..2 * d].to_vec(), nodes[2 * d..].to_vec()];
    let out = b.merkle_root(&leaf, &siblings, &head[2..]);
    for (&p, &h) in root.iter().zip(&out.digest) {
        b.assert_eq(p, h);
    }
    b.build()
}

/// An honest instance of [`every_row_circuit`], its values taken in order.
pub fn every_row<S: AirSuite>() -> Instance<S> {
    let d = S::DIGEST_LEN;
    let elems = |from: u64, n: usize| -> Vec<S::F> {
        (from..from + n as u64).map(S::F::from_u64).collect()
    };
    let head = [1000, 200, 1, 0].map(S::F::from_u64);
    let nodes: Vec<Digest<S::F>> = (1..4).map(|i| Digest(elems(100 * i, d))).collect();
    let long = elems(500, S::WIDTH - d);
    let sum = head[0] * head[1] + head[1];
    let input = [&long[..], &[sum, S::F::from_u64(7)]].concat();
    let leaf = S::compress(&S::hash(Dst::NoteCmV1, &input), &nodes[0]);
    let path = MerklePath {
        nodes: nodes[1..].to_vec(),
        selectors: vec![true, false],
    };
    Instance {
        name: "every kind of row".into(),
        id: StatementId::new("logos-pq/test/rows/v1", &[]),
        circuit: every_row_circuit::<S>,
        publics: path_root::<S>(&leaf, &path).0,
        witness: [
            &head[..],
            &nodes.iter().flat_map(|n| n.0.clone()).collect::<Vec<_>>(),
            &long,
        ]
        .concat(),
        bytes: Vec::new(),
    }
}

/// The committed vectors of ZKTransfer, PoL and PoQ in its three roles.
pub fn statements<S: AirSuite>() -> Vec<Instance<S>> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME);
    let v = read_vectors::<S>(&dir).expect("vectors");
    let (t, p) = (&v.transfer, &v.pol);
    let mut out = vec![
        Instance {
            name: "transfer".into(),
            id: StatementId::ZK_TRANSFER,
            circuit: transfer_circuit::<S>,
            publics: transfer_public_values::<S>(&t.public, &t.outputs).expect("encodable"),
            witness: transfer_witness::<S>(&t.witness),
            bytes: vec![t.public.msg.to_vec()],
        },
        Instance {
            name: "pol".into(),
            id: StatementId::POL,
            circuit: pol_circuit::<S>,
            publics: pol_public_values::<S>(&p.public, &p.outputs).expect("encodable"),
            witness: pol_witness::<S>(&p.witness),
            bytes: vec![p.public.msg.to_vec()],
        },
    ];
    out.extend(v.poq.iter().map(|case| Instance {
        name: format!("poq, {:?}", case.witness.role),
        id: StatementId::POQ,
        circuit: poq_circuit::<S>,
        publics: poq_public_values::<S>(&case.public, &case.outputs).expect("encodable"),
        witness: poq_witness::<S>(&case.witness),
        bytes: vec![
            case.public.k_part_one.to_vec(),
            case.public.k_part_two.to_vec(),
        ],
    }));
    assert_eq!(out.len(), 5, "PoQ has three roles");
    out
}

/// Three stages, blowup at least 2, a few queries, a little grinding at
/// every site.
pub fn small<F: PrimeField64>(k: usize, log_witness: usize) -> CParams {
    let foldings: &[usize] = if log_witness < 14 {
        &[3, 2, 2]
    } else {
        &[5, 4, 3]
    };
    let mut p = params::<F>(k, log_witness, foldings, &[12, 10, 8], 1);
    p.pow.zero = 1;
    p
}

/// The entropy of every attempt: `i` in the first bytes.
pub fn entropy(i: u64) -> impl FnMut() -> Result<[u8; 32], String> {
    let mut e = [0x5a; 32];
    e[..8].copy_from_slice(&i.to_le_bytes());
    move || Ok(e)
}
