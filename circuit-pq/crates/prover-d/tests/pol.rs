//! PoL: the native reference and the R1CS give the same
//! verdict on an honest instance and on rejected ones.

use pq_prover_d::circuit::native::{
    self, Digest, NoteSet, PolOutputs, PolPublic, PolViolation, PolWitness, build_pol, check_pol,
    note_commitment, note_nullifier, public_key,
};
use pq_prover_d::circuit::pol::{pol_r1cs, scope_of};
use rand::SeedableRng;
use rand::rngs::StdRng;

fn instance(seed: u64) -> (native::Ledger, usize, PolPublic, PolWitness, PolOutputs) {
    let (ledger, set, p, w) = build_pol(&mut StdRng::seed_from_u64(seed));
    let out = check_pol(&p, &w).expect("honest instance");
    (ledger, set, p, w, out)
}

/// The R1CS rejects, at the scope of the native verdict.
fn both_reject(p: &PolPublic, w: &PolWitness, out: &PolOutputs, v: PolViolation) {
    assert_eq!(check_pol(p, w).err(), Some(v));
    let cs = pol_r1cs(p, out, w);
    assert!(!cs.is_satisfied());
    assert_eq!(cs.first_violation(), Some(scope_of(v)));
}

#[test]
fn honest_witness_satisfies() {
    for seed in 0..3 {
        let (_, _, p, w, out) = instance(seed);
        let cs = pol_r1cs(&p, &out, &w);
        assert!(cs.is_satisfied(), "violated: {:?}", cs.first_violation());
    }
}

#[test]
fn wrong_outputs_rejected() {
    let (_, _, p, w, mut out) = instance(1);
    out.entropy_contribution[31] ^= 0x80;
    let cs = pol_r1cs(&p, &out, &w);
    assert_eq!(cs.first_violation(), Some("eq-outputs"));
}

#[test]
fn wrong_merkle_sibling_rejected() {
    let (_, _, p, w, out) = instance(2);
    for level in [0, 17, 39] {
        let mut bad = w.clone();
        bad.cm_aged_path.nodes[level][0] ^= 1;
        both_reject(&p, &bad, &out, PolViolation::NotAged);
        let mut bad = w.clone();
        bad.set_aged_path[level][5] ^= 4;
        both_reject(&p, &bad, &out, PolViolation::NotAged);
        let mut bad = w.clone();
        bad.low_leaf_path.nodes[level][31] ^= 2;
        both_reject(&p, &bad, &out, PolViolation::NotLatest);
        let mut bad = w.clone();
        bad.set_latest_path[level][9] ^= 1;
        both_reject(&p, &bad, &out, PolViolation::NotLatest);
    }
    // A flipped selector is a wrong path too.
    let mut bad = w.clone();
    bad.cm_aged_path.selectors[3] ^= true;
    both_reject(&p, &bad, &out, PolViolation::NotAged);
}

#[test]
fn losing_ticket_rejected() {
    let (_, _, mut p, w, out) = instance(3);
    // Threshold 0: no ticket wins.
    p.t0 = [0; 32];
    p.t1 = [0; 32];
    both_reject(&p, &w, &out, PolViolation::LosesLottery);
    // Same note, constants for a total stake 2^20 times its value (α = 2^-20):
    // this ticket, which won at α = 4, now loses.
    let (_, _, mut p, w, out) = instance(3);
    let (t0, t1) = native::lottery_constants(w.value << 20);
    p.t0 = t0;
    p.t1 = t1;
    both_reject(&p, &w, &out, PolViolation::LosesLottery);
}

/// Spending the note puts its nullifier in the IMT: neither the leaf holding
/// it nor the one pointing to it proves non-membership.
#[test]
fn wrong_nullifier_rejected() {
    let (mut ledger, set, mut p, w, out) = instance(4);
    let cm = note_commitment(
        w.value,
        &w.nonce,
        &public_key(&w.nf_key),
        &public_key(&w.staking_sk),
    );
    let nf = note_nullifier(&cm, &w.nf_key);
    ledger.sets[set].spend(nf).unwrap();
    p.eligible_latest = ledger.eligible_root();
    let latest_set_path = ledger.set_path(set).nodes;
    let with_leaf = |l: native::LowLeaf| {
        let mut bad = w.clone();
        bad.low_leaf_nf = l.low_nf;
        bad.low_leaf_next_nf = l.next_nf;
        bad.low_leaf_path = l.path;
        bad.set_latest_path = latest_set_path.clone();
        bad
    };
    // The leaf (nf, next): low_nf = nf fails P4.
    let own = ledger.sets[set].own_leaf(&nf).unwrap();
    both_reject(&p, &with_leaf(own), &out, PolViolation::LowLeafNotBelow);
    // The predecessor leaf (low, nf): next = nf fails P5.
    let pred = predecessor(&ledger.sets[set], &nf);
    both_reject(&p, &with_leaf(pred), &out, PolViolation::NextLeafNotAbove);
    // A stale witness from before the spend fails P3.
    both_reject(&p, &w, &out, PolViolation::NotLatest);
}

/// The leaf `(x, nf)` pointing to `nf`: the leaf of the greatest nullifier
/// (or the sentinel) below `nf`.
fn predecessor(s: &NoteSet, nf: &Digest) -> native::LowLeaf {
    s.own_leaf(&low_before(s, nf)).unwrap()
}

/// The greatest nullifier (or the sentinel) below `nf`.
fn low_before(s: &NoteSet, nf: &Digest) -> Digest {
    let mut pred = *nf;
    // nf − 1 is not in the tree (random digests), so its low leaf is the
    // greatest nullifier below nf.
    for b in pred.iter_mut().rev() {
        let (v, borrow) = b.overflowing_sub(1);
        *b = v;
        if !borrow {
            break;
        }
    }
    s.low_leaf(&pred).expect("nf − 1 is not a nullifier").low_nf
}
