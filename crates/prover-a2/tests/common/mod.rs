//! Fixtures of A2's tests: the gate and hash smoke circuits, the
//! statements' honest instances, the test parameters, fixed entropy, and
//! `for_each_suite!`.

#![allow(dead_code)]

use p3_field::extension::{
    BinomialExtensionField, CubicTrinomialExtensionField, QuinticTrinomialExtensionField,
};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_air::AirSuite;
use pq_circuit::mutations;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{Circuit, CircuitBuilder, Wire};
use pq_primitives::{Digest, Dst, MerklePath, Suite, path_root};
use pq_prover::StatementId;
use pq_prover_a2::A2Params;
use pq_security::{BaseField, Extension, Grinding};

pub type Gl3 = CubicTrinomialExtensionField<Goldilocks>;
pub type Gl5 = BinomialExtensionField<Goldilocks, 5>;
pub type Kb5 = QuinticTrinomialExtensionField<KoalaBear>;
pub type Kb8 = BinomialExtensionField<KoalaBear, 8>;

/// `$tests!(module, suite, configuration type, D, extension, the field's
/// other extension, another suite of the field)` for the six suites.
#[allow(unused_macros)]
macro_rules! for_each_suite {
    ($tests:ident) => {
        $tests!(gl_p2, GlP2, GlA2Config, 4, Gl3, Gl5, GlRpo);
        $tests!(gl_rpo, GlRpo, GlA2Config, 4, Gl3, Gl5, GlRpoP2);
        $tests!(kb_p2, KbP2, KbA2Config, 9, Kb5, Kb8, KbRpo);
        $tests!(kb_rpo, KbRpo, KbA2Config, 9, Kb5, Kb8, KbRpoP2);
        $tests!(gl_rpo_p2, GlRpoP2, GlA2Config, 4, Gl3, Gl5, GlRpo);
        $tests!(kb_rpo_p2, KbRpoP2, KbA2Config, 9, Kb5, Kb8, KbRpo);
    };
}
#[allow(unused_imports)]
pub(crate) use for_each_suite;

/// The gate and hash smoke circuits' statements: no byte inputs.
pub const GATE: StatementId = StatementId::new("logos-pq/test/gate/v1", &[]);
pub const HASH: StatementId = StatementId::new("logos-pq/test/hash/v1", &[]);
/// The same circuits under statements with one 32-byte input, and with two
/// 16-byte inputs.
const GATE_MSG: StatementId = StatementId::new("logos-pq/test/gate-msg/v1", &[32]);
const HASH_PARTS: StatementId = StatementId::new("logos-pq/test/hash-parts/v1", &[16, 16]);

/// A statement instance: its name, ID, circuit, public values, witness and
/// byte inputs.
pub struct Instance<S: AirSuite> {
    pub name: &'static str,
    pub id: StatementId,
    pub circuit: fn() -> Circuit<S>,
    pub publics: Vec<S::F>,
    pub witness: Vec<S::F>,
    pub bytes: Vec<Vec<u8>>,
}

impl<S: AirSuite> Instance<S> {
    pub fn byte_inputs(&self) -> Vec<&[u8]> {
        self.bytes.iter().map(Vec::as_slice).collect()
    }
}

/// `c = a·b`, `d = c + 5`, `a` witness, `b` and `d` public.
pub fn gate_circuit<S: AirSuite>() -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let a = b.witness();
    let c = b.mul(a, publics[0]);
    let d = b.lin(&[(S::F::ONE, c)], S::F::from_u64(5));
    b.assert_eq(d, publics[1]);
    b.build()
}

pub fn gate<S: AirSuite>(a: u64) -> Instance<S> {
    let f = S::F::from_u64;
    Instance {
        name: "gate",
        id: GATE,
        circuit: gate_circuit::<S>,
        publics: vec![f(7), f(7 * a + 5)],
        witness: vec![f(a)],
        bytes: Vec::new(),
    }
}

const DEPTH: usize = 2;

/// `leaf = hash(KDF, sk)` and a 2-level Merkle path from it to the public
/// root: preprocessed and periodic columns, both buses, ports, `Link`.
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

pub fn hash<S: AirSuite>() -> Instance<S> {
    let d = S::DIGEST_LEN;
    let elems = |from: u64, n: u64| (from..from + n).map(S::F::from_u64).collect::<Vec<_>>();
    let sk = elems(11, S::SECRET_LEN as u64);
    let path = MerklePath {
        nodes: (0..DEPTH as u64)
            .map(|i| Digest(elems(100 * (i + 1), d as u64)))
            .collect(),
        selectors: vec![true, false],
    };
    let publics = path_root::<S>(&S::hash(Dst::Kdf, &sk), &path).0;
    let mut witness = sk;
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

/// ZKTransfer (two inputs, three outputs), PoL and PoQ in its three roles.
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

/// The gate and hash circuits, and in release builds every statement.
pub fn instances<S: AirSuite>() -> Vec<Instance<S>> {
    let mut out = vec![gate::<S>(3), hash::<S>()];
    if !cfg!(debug_assertions) {
        out.extend(statements::<S>());
    }
    out
}

/// The calculator's extension of `EF` over `S`'s field.
pub fn extension<S: Suite, EF: BasedVectorSpace<S::F>>() -> Extension {
    let field = if S::F::ORDER_U64 > u64::from(u32::MAX) {
        BaseField::Goldilocks
    } else {
        BaseField::KoalaBear
    };
    Extension {
        field,
        degree: EF::DIMENSION,
    }
}

/// Test parameters: blowup 2, 8 queries, a little grinding at every site,
/// arity 4 to a final polynomial of 4 coefficients, cap height 2.
pub fn params<S: Suite, EF: BasedVectorSpace<S::F>>() -> A2Params {
    A2Params {
        ext: extension::<S, EF>(),
        log_blowup: 1,
        num_queries: 8,
        grinding: Grinding {
            lookup: 2,
            ood: 3,
            batch: 1,
            commit_per_round: 1,
            query: 2,
        },
        log_arity: 2,
        log_final_len: 2,
        cap_height: 2,
        salt_elems: pq_prover::salt_elems::<S>(),
    }
}

/// The entropy of every attempt: `i` in the first bytes.
pub fn entropy(i: u64) -> impl FnMut() -> Result<[u8; 32], String> {
    let mut e = [0u8; 32];
    e[..8].copy_from_slice(&i.to_le_bytes());
    e[31] = 0x5a;
    move || Ok(e)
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

/// The gate and hash circuits under statements with byte inputs, and in
/// release builds every statement: the instances of the negative tests.
pub fn bound_instances<S: AirSuite>() -> Vec<Instance<S>> {
    let mut g = gate::<S>(3);
    g.id = GATE_MSG;
    g.bytes = vec![(1u8..33).collect()];
    let mut h = hash::<S>();
    h.id = HASH_PARTS;
    h.bytes = vec![vec![0x11; 16], [vec![0x22; 15], vec![0]].concat()];
    let mut out = vec![g, h];
    if !cfg!(debug_assertions) {
        out.extend(statements::<S>());
    }
    out
}

/// [`params`] without proof of work: no witness to pass by chance, so a
/// changed transcript is rejected at the next check that reads it.
pub fn params_without_grinding<S: Suite, EF: BasedVectorSpace<S::F>>() -> A2Params {
    A2Params {
        grinding: Grinding::NONE,
        ..params::<S, EF>()
    }
}

/// Byte inputs as slices.
pub fn slices(inputs: &[Vec<u8>]) -> Vec<&[u8]> {
    inputs.iter().map(Vec::as_slice).collect()
}
