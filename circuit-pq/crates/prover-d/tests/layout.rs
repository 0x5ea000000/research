//! The statements' matrices as the protocol reads them, for each statement:
//! - the blocks and the layout do not depend on the values (nor on PoQ's
//!   role);
//! - every derived variable is fixed by one row from the public values and the
//!   witness inputs, so the witness inputs determine the assignment;
//! - the matrices in block form equal the sparse ones at random points, `τ`
//!   included;
//! - the witness generation without stored rows gives the same columns, and
//!   the honest assignment satisfies the expanded instance;
//! - the instance's digest, which the transcript binds, is pinned: it changes
//!   with any row, any index or the layout.

use pq_prover_d::circuit::blocks::Blocked;
use pq_prover_d::circuit::instance::{Instance, MatrixEval};
use pq_prover_d::circuit::native::{
    QuotaRole, build_pol, build_poq, build_transfer, check_pol, check_poq, check_transfer,
};
use pq_prover_d::circuit::pol::{self, Pol};
use pq_prover_d::circuit::poq::{self, Poq};
use pq_prover_d::circuit::r1cs::R1cs;
use pq_prover_d::circuit::transfer::{self, Transfer};
use pq_prover_d::rng::{ef, efs};
use rand::SeedableRng;
use rand::rngs::StdRng;

/// What a statement's test expects.
struct Expected {
    /// Rows that only check, by the constraint they belong to.
    checks: usize,
    /// The free witness inputs.
    inputs: usize,
    log_half: usize,
    witness_bits: usize,
    /// The copies of the blocks `blake3` and `merkle-node`.
    copies: [usize; 2],
    digest: &'static str,
}

/// Every property above but the values' independence, on the honest circuit
/// `cs` with its assignment as the statement computes it.
fn check(cs: R1cs, publics: &[bool], witness: &[bool], expected: &Expected) -> (Blocked, Instance) {
    assert!(cs.is_satisfied());
    let free: Vec<u32> = cs
        .public_vars()
        .iter()
        .chain(cs.inputs())
        .copied()
        .collect();
    let u = cs.uniqueness(&free).unwrap();
    assert!(
        u.unused_free.is_empty(),
        "{} free variables in no row",
        u.unused_free.len()
    );
    assert_eq!(u.checks, expected.checks);
    assert_eq!(cs.inputs().len(), expected.inputs);

    let (blocked, p, w) = Blocked::from_r1cs(&cs);
    drop(cs);
    assert_eq!((&p[..], &w[..]), (publics, witness));
    assert_eq!(blocked.num_witness, expected.witness_bits);
    assert_eq!(blocked.log_half, expected.log_half);
    let copies: Vec<_> = blocked
        .types
        .iter()
        .map(|t| (t.name, t.copies.len()))
        .collect();
    let [blake3, node] = expected.copies;
    assert_eq!(copies, [("blake3", blake3), ("merkle-node", node)]);

    let instance = blocked.expand();
    let digest = blake3::Hash::from(instance.digest()).to_hex();
    assert_eq!(digest.as_str(), expected.digest);
    assert_eq!(
        instance.first_violation(&instance.z(publics, witness)),
        None
    );

    let mut rng = StdRng::seed_from_u64(9);
    let nvar = instance.nvar();
    let (x, y) = (efs(&mut rng, nvar), efs(&mut rng, nvar));
    assert_eq!(blocked.eval(&x, &y), instance.eval(&x, &y));
    let rho = ef(&mut rng);
    assert!(blocked.tau(&x, rho) == instance.tau(&x, rho));
    (blocked, instance)
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: reads every non-zero")]
fn pol() {
    let (_, _, p, w) = build_pol(&mut StdRng::seed_from_u64(0));
    let out = check_pol(&p, &w).expect("honest instance");
    let expected = Expected {
        // P1, P3 and the two outputs (4 × 256), P2, P4 and P5.
        checks: 1024 + 3,
        inputs: 43_448,
        log_half: 21,
        witness_bits: pol::WITNESS_BITS,
        copies: [15, 160],
        digest: "6992981659e0802ed253d63d1a05e6b9f278e422f8d353b61da871e950e88685",
    };
    let cs = pol::circuit(&p, &out, &w, true);
    let (blocked, _) = check(
        cs,
        &Pol::publics(&p, &out),
        &Pol::witness(&p, &out, &w),
        &expected,
    );
    assert_eq!(blocked, Pol::blocked(), "the layout depends on the values");
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: reads every non-zero")]
fn transfer() {
    let (_, p, w) = build_transfer(&mut StdRng::seed_from_u64(0), 4, 8);
    let out = check_transfer(&p, &w).expect("honest instance");
    let expected = Expected {
        // C1 (4 × 64), the nullifiers (4 × 256), C2 (6 pairs), C3 (4 × 256),
        // the commitments (8 × 256), C4 (8 × 64), C5 and the excess (128).
        checks: 256 + 1024 + 6 + 1024 + 2048 + 512 + 1 + 128,
        inputs: 49_312,
        log_half: 22,
        witness_bits: transfer::WITNESS_BITS,
        copies: [47, 160],
        digest: "c92c3ca19411c65bf320da2d1e0d01081c646c6bf8bc5fa6ce6f6031ba217c6a",
    };
    let cs = transfer::circuit(&p, &out, &w, true);
    let (publics, witness) = (Transfer::publics(&p, &out), Transfer::witness(&p, &out, &w));
    let (blocked, _) = check(cs, &publics, &witness, &expected);
    assert_eq!(
        blocked,
        Transfer::blocked(),
        "the layout depends on the values"
    );
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only: reads every non-zero")]
fn poq() {
    let honest = |role| {
        let (p, w) = build_poq(&mut StdRng::seed_from_u64(0), role);
        let out = check_poq(&p, &w).expect("honest instance");
        (p, out, w)
    };
    let (p, out, w) = honest(QuotaRole::Core);
    let expected = Expected {
        // The role (4), Q1 (2), Q2 (1), Q3 (256), Q4 (256 + 3), Q5 (1) and the
        // key nullifier (256).
        checks: 4 + 2 + 1 + 256 + 259 + 1 + 256,
        inputs: 37_923,
        log_half: 21,
        witness_bits: poq::WITNESS_BITS,
        copies: [14, 140],
        digest: "fe28bc7044aa1b6053075b29aed28b68602b2501885e6f5c1adcbe65c9d586ed",
    };
    let cs = poq::circuit(&p, &out, &w, true);
    let (publics, witness) = (Poq::publics(&p, &out), Poq::witness(&p, &out, &w));
    let (blocked, instance) = check(cs, &publics, &witness, &expected);
    assert_eq!(blocked, Poq::blocked(), "the layout depends on the values");
    for role in [QuotaRole::Leader, QuotaRole::Pow] {
        let (p, out, w) = honest(role);
        let cs = poq::circuit_flags(&p, &out, &w, [true; 3], true);
        assert_eq!(
            Blocked::from_r1cs(&cs).0,
            blocked,
            "the layout depends on the role"
        );
        let z = instance.z(&Poq::publics(&p, &out), &Poq::witness(&p, &out, &w));
        assert_eq!(instance.first_violation(&z), None, "{role:?}");
    }
}
