//! Native reference of PoL (spec §7), ZKTransfer (spec §6) and PoQ (spec §8) in prover D's
//! encoding: bytes and integers, every hash BLAKE3 (`blake3` crate).
//! Independent of the constraint system.
//!
//! Encoding (replaces spec §§1.2–1.4, 2.1–2.4, 5.1):
//! - A digest, a secret key and a nonce are 32 bytes. A 64-bit integer (value,
//!   slot) is 8 little-endian bytes.
//! - Every tagged hash `hash(DST, x_1 ‖ … ‖ x_n)` is
//!   `blake3::derive_key(context(DST), x_1 ‖ … ‖ x_n)`, the inputs concatenated
//!   in the spec's order; [`context`] is the tag. The context key is a constant,
//!   so a hash of at most 64 bytes is one compression.
//! - A Merkle node is `derive_key(context("MERKLE_NODE_V1"), left ‖ right)`:
//!   one compression of the two digests, the tag in the key. It is also the
//!   spec's other compression, the output nonce `compress(seed, [j, 0, …])`
//!   ([`output_nonce`]), `j` a 32-byte little-endian integer.
//! - Digest order (§2.3): lexicographic on the bytes from byte 0 (`[u8; 32]`'s
//!   `Ord`), i.e. the digest read as a big-endian integer.
//! - Ticket integer (§2.4): the ticket digest read as a little-endian 256-bit
//!   integer; `VRF_order = 2^256`.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use rand::{Rng, RngExt};

pub type Digest = [u8; 32];
pub const ZERO: Digest = [0; 32];
/// Every path's depth (spec §7).
pub const DEPTH: usize = 40;

/// The BLAKE3 `derive_key` context of a domain-separation tag.
pub fn context(dst: &str) -> String {
    format!("logos prover-d bin-blake3 2026-12-22 {dst}")
}

pub fn hash(dst: &str, parts: &[&[u8]]) -> Digest {
    blake3::derive_key(&context(dst), &parts.concat())
}

pub fn node(l: &Digest, r: &Digest) -> Digest {
    hash("MERKLE_NODE_V1", &[l, r])
}
pub fn public_key(sk: &Digest) -> Digest {
    hash("KDF", &[sk])
}
/// `nf_key = hash(NF_KDF_V1, spending_sk)`, all 32 bytes (no truncation).
pub fn nullifier_key(spending_sk: &Digest) -> Digest {
    hash("NF_KDF_V1", &[spending_sk])
}
pub fn note_commitment(value: u64, nonce: &Digest, pk: &Digest, stake_pk: &Digest) -> Digest {
    hash("NOTE_CM_V1", &[&value.to_le_bytes(), nonce, pk, stake_pk])
}
pub fn note_nullifier(cm: &Digest, nf_key: &Digest) -> Digest {
    hash("NOTE_NF_V1", &[cm, nf_key])
}
pub fn eligible_leaf(cm_root: &Digest, nf_root: &Digest) -> Digest {
    hash("ELIGIBLE_SET_LEAF_V1", &[cm_root, nf_root])
}
pub fn imt_leaf(nf: &Digest, next: &Digest) -> Digest {
    hash("NULLIFIER_IMT_LEAF_V1", &[nf, next])
}
pub fn lottery_ticket(epoch_nonce: &Digest, slot: u64, cm: &Digest, staking_sk: &Digest) -> Digest {
    hash(
        "LEAD_V1",
        &[epoch_nonce, &slot.to_le_bytes(), cm, staking_sk],
    )
}
pub fn entropy_contribution(slot: u64, cm: &Digest, staking_sk: &Digest) -> Digest {
    hash("NONCE_CONTRIB_V1", &[&slot.to_le_bytes(), cm, staking_sk])
}
pub fn reward_nonce(slot: u64, reward_randomness: &Digest) -> Digest {
    hash("REWARD_NONCE_V1", &[&slot.to_le_bytes(), reward_randomness])
}
/// Wallet derivation (spec §11.3), applied by no statement.
pub fn reward_randomness(staking_sk: &Digest, slot: u64) -> Digest {
    hash("REWARD_RANDOMNESS_V1", &[staking_sk, &slot.to_le_bytes()])
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MerklePath {
    pub nodes: Vec<Digest>,
    /// Bit `i` of the leaf index: 1 when the sibling is on the left.
    pub selectors: Vec<bool>,
}

/// Spec §3.1.
pub fn path_root(leaf: &Digest, path: &MerklePath) -> Digest {
    path.nodes
        .iter()
        .zip(&path.selectors)
        .fold(
            *leaf,
            |acc, (n, &s)| if s { node(n, &acc) } else { node(&acc, n) },
        )
}

// ---- lottery (spec §4 with VRF_order = 2^256) ----

/// `⌊−2^256 · ln(1 − 1/30)⌋` and `⌊2^256 · ln²(1 − 1/30) / 2⌋`, from Python's
/// `decimal` at 200 digits (`scripts/lottery_constants.py`).
const T0_CONSTANT: &str = "8adc5a7bb0f8225796107f7c9eddc843916d6f3d5dbdee2e43a02e7c6f00e61";
const T1_CONSTANT: &str = "25a9279c7faf71d9baa0359b21cd8dd1dde4ddd109fb702c9f9180547df110";

pub fn vrf_order() -> BigUint {
    BigUint::from(1u8) << 256
}

pub fn to_le32(x: &BigUint) -> Digest {
    let b = x.to_bytes_le();
    assert!(b.len() <= 32, "integer above 2^256");
    let mut out = ZERO;
    out[..b.len()].copy_from_slice(&b);
    out
}

/// `(t0, t1_pub)` of spec §4.2 for `inferred_total_stake`, as 32 little-endian
/// bytes each.
pub fn lottery_constants(inferred_total_stake: u64) -> (Digest, Digest) {
    assert!(inferred_total_stake > 0);
    let s = BigUint::from(inferred_total_stake);
    let t0 = BigUint::parse_bytes(T0_CONSTANT.as_bytes(), 16).unwrap() / &s;
    let t1 = BigUint::parse_bytes(T1_CONSTANT.as_bytes(), 16).unwrap() / (&s * &s);
    let order = vrf_order();
    (to_le32(&t0), to_le32(&((&order - t1) % &order)))
}

/// `v · (t0 + t1·v) mod 2^256`.
pub fn threshold(value: u64, t0: &Digest, t1: &Digest) -> BigUint {
    let v = BigUint::from(value);
    let (t0, t1) = (BigUint::from_bytes_le(t0), BigUint::from_bytes_le(t1));
    (&v * (t0 + t1 * &v)) % vrf_order()
}

pub fn wins(ticket: &Digest, value: u64, t0: &Digest, t1: &Digest) -> bool {
    BigUint::from_bytes_le(ticket) < threshold(value, t0, t1)
}

// ---- ledger (spec §3, §5.3) ----

/// A sparse Merkle tree, of depth [`DEPTH`] unless made by
/// [`Tree::with_depth`]; unset leaves are [`ZERO`].
#[derive(Clone)]
pub struct Tree {
    leaves: BTreeMap<u64, Digest>,
    empty: Vec<Digest>,
}

impl Tree {
    pub fn new() -> Self {
        Self::with_depth(DEPTH)
    }
    pub fn with_depth(depth: usize) -> Self {
        let mut empty = vec![ZERO];
        for h in 0..depth {
            empty.push(node(&empty[h], &empty[h]));
        }
        Self {
            leaves: BTreeMap::new(),
            empty,
        }
    }
    fn depth(&self) -> usize {
        self.empty.len() - 1
    }
    pub fn set(&mut self, i: u64, d: Digest) {
        self.leaves.insert(i, d);
    }
    fn len(&self) -> u64 {
        self.leaves.last_key_value().map_or(0, |(k, _)| k + 1)
    }
    fn at(&self, h: usize, i: u64) -> Digest {
        if self.leaves.range(i << h..(i + 1) << h).next().is_none() {
            return self.empty[h];
        }
        if h == 0 {
            return self.leaves[&i];
        }
        node(&self.at(h - 1, 2 * i), &self.at(h - 1, 2 * i + 1))
    }
    pub fn root(&self) -> Digest {
        self.at(self.depth(), 0)
    }
    pub fn path(&self, i: u64) -> MerklePath {
        MerklePath {
            nodes: (0..self.depth())
                .map(|h| self.at(h, (i >> h) ^ 1))
                .collect(),
            selectors: (0..self.depth()).map(|h| (i >> h) & 1 == 1).collect(),
        }
    }
}

impl Default for Tree {
    fn default() -> Self {
        Self::new()
    }
}

/// A note set: a commitment tree and a nullifier indexed Merkle tree (§3.3).
#[derive(Clone)]
pub struct NoteSet {
    cms: Tree,
    /// IMT leaves `(nf, next)` in insertion order; leaf 0 is the sentinel.
    imt: Vec<(Digest, Digest)>,
    imt_tree: Tree,
}

pub struct LowLeaf {
    pub low_nf: Digest,
    pub next_nf: Digest,
    pub path: MerklePath,
}

impl NoteSet {
    pub fn new() -> Self {
        let mut s = Self {
            cms: Tree::new(),
            imt: vec![(ZERO, ZERO)],
            imt_tree: Tree::new(),
        };
        s.imt_tree.set(0, imt_leaf(&ZERO, &ZERO));
        s
    }
    pub fn append(&mut self, cm: Digest) -> u64 {
        let i = self.cms.len();
        self.cms.set(i, cm);
        i
    }
    fn low_index(&self, nf: &Digest) -> usize {
        (0..self.imt.len())
            .filter(|&i| self.imt[i].0 < *nf)
            .max_by_key(|&i| self.imt[i].0)
            .expect("the sentinel is below every non-zero nf")
    }
    /// Inserts `nf`; `Err` if present (zero included).
    pub fn spend(&mut self, nf: Digest) -> Result<(), &'static str> {
        if nf == ZERO || self.imt.iter().any(|l| l.0 == nf) {
            return Err("AlreadyPresent");
        }
        let low = self.low_index(&nf);
        let old_next = self.imt[low].1;
        self.imt[low].1 = nf;
        self.imt.push((nf, old_next));
        self.imt_tree
            .set(low as u64, imt_leaf(&self.imt[low].0, &nf));
        self.imt_tree
            .set(self.imt.len() as u64 - 1, imt_leaf(&nf, &old_next));
        Ok(())
    }
    /// The low leaf of `nf`, or `None` if `nf` is in the tree.
    pub fn low_leaf(&self, nf: &Digest) -> Option<LowLeaf> {
        if *nf == ZERO || self.imt.iter().any(|l| l.0 == *nf) {
            return None;
        }
        let i = self.low_index(nf);
        Some(LowLeaf {
            low_nf: self.imt[i].0,
            next_nf: self.imt[i].1,
            path: self.imt_tree.path(i as u64),
        })
    }
    /// The leaf `(nf, next)` holding `nf` itself, for spent-note tests.
    pub fn own_leaf(&self, nf: &Digest) -> Option<LowLeaf> {
        let i = self.imt.iter().position(|l| l.0 == *nf)?;
        Some(LowLeaf {
            low_nf: self.imt[i].0,
            next_nf: self.imt[i].1,
            path: self.imt_tree.path(i as u64),
        })
    }
    pub fn cm_root(&self) -> Digest {
        self.cms.root()
    }
    pub fn nf_root(&self) -> Digest {
        self.imt_tree.root()
    }
    pub fn cm_path(&self, i: u64) -> MerklePath {
        self.cms.path(i)
    }
}

impl Default for NoteSet {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Default)]
pub struct Ledger {
    pub sets: Vec<NoteSet>,
}

impl Ledger {
    fn eligible(&self) -> Tree {
        let mut t = Tree::new();
        for (i, s) in self.sets.iter().enumerate() {
            t.set(i as u64, eligible_leaf(&s.cm_root(), &s.nf_root()));
        }
        t
    }
    pub fn eligible_root(&self) -> Digest {
        self.eligible().root()
    }
    pub fn set_path(&self, i: usize) -> MerklePath {
        self.eligible().path(i as u64)
    }
}

// ---- PoL (spec §7) ----

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PolPublic {
    pub slot: u64,
    pub epoch_nonce: Digest,
    /// `t0`, `t1_pub` as 256-bit little-endian integers: below `2^256` by type.
    pub t0: Digest,
    pub t1: Digest,
    pub eligible_aged: Digest,
    pub eligible_latest: Digest,
    /// In no constraint (bound by the transcript).
    pub msg: [u8; 32],
    pub reward_value: u64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PolWitness {
    pub nf_key: Digest,
    pub staking_sk: Digest,
    pub value: u64,
    pub nonce: Digest,
    pub set_selectors: Vec<bool>,
    pub cm_aged_path: MerklePath,
    pub nf_root_aged: Digest,
    pub set_aged_path: Vec<Digest>,
    pub low_leaf_nf: Digest,
    pub low_leaf_next_nf: Digest,
    pub low_leaf_path: MerklePath,
    pub cm_root_latest: Digest,
    pub set_latest_path: Vec<Digest>,
    pub reward_public_key: Digest,
    pub reward_randomness: Digest,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PolOutputs {
    pub entropy_contribution: Digest,
    pub reward_commitment: Digest,
}

/// Spec §7.5 without P0 (`t0`, `t1 < 2^256` hold by type).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PolViolation {
    NotAged,
    LosesLottery,
    NotLatest,
    LowLeafNotBelow,
    NextLeafNotAbove,
}

/// All derivations of spec §7.4, then the first violated constraint in the
/// order of §7.5. Panics on paths of another depth.
pub fn check_pol(p: &PolPublic, w: &PolWitness) -> Result<PolOutputs, PolViolation> {
    use PolViolation::*;
    assert!(
        [&w.cm_aged_path, &w.low_leaf_path]
            .iter()
            .all(|q| q.nodes.len() == DEPTH && q.selectors.len() == DEPTH)
            && w.set_selectors.len() == DEPTH
            && w.set_aged_path.len() == DEPTH
            && w.set_latest_path.len() == DEPTH,
        "check_pol: paths must have DEPTH levels"
    );
    let set_path = |nodes: &[Digest]| MerklePath {
        nodes: nodes.to_vec(),
        selectors: w.set_selectors.clone(),
    };
    let pk = public_key(&w.nf_key);
    let stake_pk = public_key(&w.staking_sk);
    let cm = note_commitment(w.value, &w.nonce, &pk, &stake_pk);
    let cm_root_aged = path_root(&cm, &w.cm_aged_path);
    let aged = path_root(
        &eligible_leaf(&cm_root_aged, &w.nf_root_aged),
        &set_path(&w.set_aged_path),
    );
    let ticket = lottery_ticket(&p.epoch_nonce, p.slot, &cm, &w.staking_sk);
    let nf = note_nullifier(&cm, &w.nf_key);
    let nf_root_latest = path_root(
        &imt_leaf(&w.low_leaf_nf, &w.low_leaf_next_nf),
        &w.low_leaf_path,
    );
    let latest = path_root(
        &eligible_leaf(&w.cm_root_latest, &nf_root_latest),
        &set_path(&w.set_latest_path),
    );
    let entropy = entropy_contribution(p.slot, &cm, &w.staking_sk);
    let rn = reward_nonce(p.slot, &w.reward_randomness);
    let reward_cm = note_commitment(
        p.reward_value,
        &rn,
        &w.reward_public_key,
        &w.reward_public_key,
    );

    if aged != p.eligible_aged {
        return Err(NotAged);
    }
    if !wins(&ticket, w.value, &p.t0, &p.t1) {
        return Err(LosesLottery);
    }
    if latest != p.eligible_latest {
        return Err(NotLatest);
    }
    if w.low_leaf_nf >= nf {
        return Err(LowLeafNotBelow);
    }
    if w.low_leaf_next_nf != ZERO && nf >= w.low_leaf_next_nf {
        return Err(NextLeafNotAbove);
    }
    Ok(PolOutputs {
        entropy_contribution: entropy,
        reward_commitment: reward_cm,
    })
}

const NUM_SETS: usize = 3;

fn random_digest(rng: &mut impl Rng) -> Digest {
    let mut d = ZERO;
    rng.fill_bytes(&mut d);
    d
}

/// An honest instance as spec §7 `build_pol`: value uniform in `[2^20, 2^40)`,
/// inferred total stake a quarter of it, the nonce redrawn until the note
/// wins; three note sets with decoys and a spent nullifier, the note in a
/// random set; the aged state a snapshot before one more append and spend in
/// every set. Returns the latest ledger, the note's set and the statement.
pub fn build_pol(rng: &mut impl Rng) -> (Ledger, usize, PolPublic, PolWitness) {
    let (_, ledger, set, p, w) = build_pol_ledgers(rng);
    (ledger, set, p, w)
}

/// [`build_pol`] with the aged ledger first.
pub fn build_pol_ledgers(rng: &mut impl Rng) -> (Ledger, Ledger, usize, PolPublic, PolWitness) {
    let nf_key = nullifier_key(&random_digest(rng));
    let staking_sk = random_digest(rng);
    let value: u64 = rng.random_range(1 << 20..1 << 40);
    let (t0, t1) = lottery_constants(value / 4);
    let epoch_nonce = random_digest(rng);
    let slot: u64 = rng.random();
    let (pk, stake_pk) = (public_key(&nf_key), public_key(&staking_sk));
    let (nonce, cm) = loop {
        let nonce = random_digest(rng);
        let cm = note_commitment(value, &nonce, &pk, &stake_pk);
        if wins(
            &lottery_ticket(&epoch_nonce, slot, &cm, &staking_sk),
            value,
            &t0,
            &t1,
        ) {
            break (nonce, cm);
        }
    };
    let set = rng.random_range(0..NUM_SETS);
    let mut ledger = Ledger::default();
    let mut index = 0;
    for s in 0..NUM_SETS {
        let mut ns = NoteSet::new();
        ns.append(random_digest(rng));
        if s == set {
            index = ns.append(cm);
        }
        ns.append(random_digest(rng));
        ns.spend(random_digest(rng)).unwrap();
        ledger.sets.push(ns);
    }
    let aged = ledger.clone();
    for ns in &mut ledger.sets {
        ns.append(random_digest(rng));
        ns.spend(random_digest(rng)).unwrap();
    }
    let nf = note_nullifier(&cm, &nf_key);
    let low = ledger.sets[set].low_leaf(&nf).expect("the note is unspent");
    let aged_set_path = aged.set_path(set);
    let latest_set_path = ledger.set_path(set);
    let mut msg = [0u8; 32];
    rng.fill_bytes(&mut msg);
    let public = PolPublic {
        slot,
        epoch_nonce,
        t0,
        t1,
        eligible_aged: aged.eligible_root(),
        eligible_latest: ledger.eligible_root(),
        msg,
        reward_value: rng.random(),
    };
    let witness = PolWitness {
        nf_key,
        staking_sk,
        value,
        nonce,
        set_selectors: aged_set_path.selectors,
        cm_aged_path: aged.sets[set].cm_path(index),
        nf_root_aged: aged.sets[set].nf_root(),
        set_aged_path: aged_set_path.nodes,
        low_leaf_nf: low.low_nf,
        low_leaf_next_nf: low.next_nf,
        low_leaf_path: low.path,
        cm_root_latest: ledger.sets[set].cm_root(),
        set_latest_path: latest_set_path.nodes,
        reward_public_key: random_digest(rng),
        reward_randomness: reward_randomness(&staking_sk, slot),
    };
    (aged, ledger, set, public, witness)
}

// ---- ZKTransfer (spec §6) ----

/// Input and output slots of `zkTransfer(4, 8, 40)` (spec §6).
pub const MAX_INPUTS: usize = 4;
pub const MAX_OUTPUTS: usize = 8;

/// `seed = hash(NONCE_SEED_V1, N_0 ‖ … ‖ N_3 ‖ nonce_randomness)` (spec §5.2).
pub fn nonce_seed(nullifiers: &[Digest], nonce_randomness: &Digest) -> Digest {
    let mut parts: Vec<&[u8]> = nullifiers.iter().map(|n| &n[..]).collect();
    parts.push(nonce_randomness);
    hash("NONCE_SEED_V1", &parts)
}

/// `compress(seed, [j, 0, …, 0])` (spec §5.2): the Merkle node compression,
/// `j` as a 32-byte little-endian integer.
pub fn output_nonce(seed: &Digest, j: u32) -> Digest {
    let mut i = ZERO;
    i[..4].copy_from_slice(&j.to_le_bytes());
    node(seed, &i)
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferPublic {
    pub inputs_active: Vec<bool>,
    pub outputs_active: Vec<bool>,
    pub tx_cm_root: Digest,
    /// In no constraint (bound by the transcript).
    pub msg: [u8; 32],
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferInput {
    pub spending_sk: Digest,
    pub stake_pk: Digest,
    pub nonce: Digest,
    pub value: u64,
    pub path: MerklePath,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferOutput {
    pub pk: Digest,
    pub stake_pk: Digest,
    pub value: u64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferWitness {
    pub inputs: Vec<TransferInput>,
    pub outputs: Vec<TransferOutput>,
    pub nonce_randomness: Digest,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferOutputs {
    pub nullifiers: Vec<Digest>,
    pub commitments: Vec<Digest>,
    pub excess_value: u128,
}

/// Spec §6.5, with its slots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TransferViolation {
    InactiveInputHasValue(usize),
    DuplicateNullifier(usize, usize),
    InputNotInTree(usize),
    InactiveOutputHasValue(usize),
    Unbalanced,
}

/// Every derivation of spec §6.4, unchecked: the outputs the statement gives
/// if it holds, with `excess_value = Σ value_i − Σ value'_j mod 2^128` (the
/// circuit's), and each input's root. Panics on another shape.
pub fn transfer_outputs(p: &TransferPublic, w: &TransferWitness) -> (TransferOutputs, Vec<Digest>) {
    assert!(
        p.inputs_active.len() == MAX_INPUTS
            && p.outputs_active.len() == MAX_OUTPUTS
            && w.inputs.len() == MAX_INPUTS
            && w.outputs.len() == MAX_OUTPUTS
            && w.inputs
                .iter()
                .all(|i| i.path.nodes.len() == DEPTH && i.path.selectors.len() == DEPTH),
        "transfer: shape (4, 8) with paths of DEPTH levels"
    );
    let (nullifiers, roots): (Vec<Digest>, Vec<Digest>) = w
        .inputs
        .iter()
        .zip(&p.inputs_active)
        .map(|(i, &a)| {
            let nf_key = nullifier_key(&i.spending_sk);
            let cm = note_commitment(i.value, &i.nonce, &public_key(&nf_key), &i.stake_pk);
            (
                if a {
                    note_nullifier(&cm, &nf_key)
                } else {
                    ZERO
                },
                path_root(&cm, &i.path),
            )
        })
        .unzip();
    let seed = nonce_seed(&nullifiers, &w.nonce_randomness);
    let commitments = (w.outputs.iter().zip(&p.outputs_active).enumerate())
        .map(|(j, (o, &b))| {
            if b {
                note_commitment(o.value, &output_nonce(&seed, j as u32), &o.pk, &o.stake_pk)
            } else {
                ZERO
            }
        })
        .collect();
    let in_sum: u128 = w.inputs.iter().map(|i| u128::from(i.value)).sum();
    let out_sum: u128 = w.outputs.iter().map(|o| u128::from(o.value)).sum();
    (
        TransferOutputs {
            nullifiers,
            commitments,
            excess_value: in_sum.wrapping_sub(out_sum),
        },
        roots,
    )
}

/// Spec §6.5: the outputs, or the first violated constraint in the order of
/// `check_transfer` (circuit-pq `crates/statements/src/transfer.rs`).
pub fn check_transfer(
    p: &TransferPublic,
    w: &TransferWitness,
) -> Result<TransferOutputs, TransferViolation> {
    use TransferViolation::*;
    let (out, roots) = transfer_outputs(p, w);
    let (a, b) = (&p.inputs_active, &p.outputs_active);
    if let Some(i) = (0..MAX_INPUTS).find(|&i| !a[i] && w.inputs[i].value != 0) {
        return Err(InactiveInputHasValue(i));
    }
    for i in 0..MAX_INPUTS {
        for j in i + 1..MAX_INPUTS {
            if a[i] && a[j] && out.nullifiers[i] == out.nullifiers[j] {
                return Err(DuplicateNullifier(i, j));
            }
        }
    }
    if let Some(i) = (0..MAX_INPUTS).find(|&i| a[i] && roots[i] != p.tx_cm_root) {
        return Err(InputNotInTree(i));
    }
    if let Some(j) = (0..MAX_OUTPUTS).find(|&j| !b[j] && w.outputs[j].value != 0) {
        return Err(InactiveOutputHasValue(j));
    }
    let in_sum: u128 = w.inputs.iter().map(|i| u128::from(i.value)).sum();
    let out_sum: u128 = w.outputs.iter().map(|o| u128::from(o.value)).sum();
    if in_sum < out_sum {
        return Err(Unbalanced);
    }
    Ok(out)
}

/// An honest instance as circuit-pq's `build_transfer`: one note set holding
/// the `n_in` input notes, each after a decoy, and a last decoy; inputs active
/// in slots `0..n_in`, outputs in `0..n_out`; uniform `u64` input values,
/// output values a random total of at most the input sum, split at random;
/// inactive slots have value 0, random keys and nonce and (inputs) a random
/// path. Returns the note set and the statement.
pub fn build_transfer(
    rng: &mut impl Rng,
    n_in: usize,
    n_out: usize,
) -> (NoteSet, TransferPublic, TransferWitness) {
    assert!(n_in <= MAX_INPUTS && n_out <= MAX_OUTPUTS);
    let mut set = NoteSet::new();
    let mut inputs: Vec<TransferInput> = (0..MAX_INPUTS)
        .map(|i| TransferInput {
            spending_sk: random_digest(rng),
            stake_pk: random_digest(rng),
            nonce: random_digest(rng),
            value: if i < n_in { rng.random() } else { 0 },
            path: MerklePath {
                nodes: (0..DEPTH).map(|_| random_digest(rng)).collect(),
                selectors: (0..DEPTH).map(|_| rng.random()).collect(),
            },
        })
        .collect();
    let mut indices = Vec::with_capacity(n_in);
    for input in &inputs[..n_in] {
        set.append(random_digest(rng));
        let pk = public_key(&nullifier_key(&input.spending_sk));
        indices.push(set.append(note_commitment(
            input.value,
            &input.nonce,
            &pk,
            &input.stake_pk,
        )));
    }
    set.append(random_digest(rng));
    for (input, &index) in inputs.iter_mut().zip(&indices) {
        input.path = set.cm_path(index);
    }
    let max = u128::from(u64::MAX);
    let in_sum: u128 = inputs.iter().map(|i| u128::from(i.value)).sum();
    let mut rem = rng.random_range(0..=in_sum.min(n_out as u128 * max));
    let outputs = (0..MAX_OUTPUTS)
        .map(|j| {
            let value = if j < n_out {
                let rest = (n_out - 1 - j) as u128 * max;
                let v = rng.random_range(rem.saturating_sub(rest)..=rem.min(max));
                rem -= v;
                v as u64
            } else {
                0
            };
            TransferOutput {
                pk: random_digest(rng),
                stake_pk: random_digest(rng),
                value,
            }
        })
        .collect();
    assert_eq!(rem, 0);
    let mut msg = [0u8; 32];
    rng.fill_bytes(&mut msg);
    let public = TransferPublic {
        inputs_active: (0..MAX_INPUTS).map(|i| i < n_in).collect(),
        outputs_active: (0..MAX_OUTPUTS).map(|j| j < n_out).collect(),
        tx_cm_root: set.cm_root(),
        msg,
    };
    (
        set,
        public,
        TransferWitness {
            inputs,
            outputs,
            nonce_randomness: random_digest(rng),
        },
    )
}

// ---- PoQ (spec §8) ----

/// Depth of the core-node key tree (circom `nLevelsPK`).
pub const CORE_DEPTH: usize = 20;
/// Bits of the index and of the quotas (circom `bitsQuota`): prover D's
/// encoding has exactly this many, so a larger value has no encoding.
pub const QUOTA_BITS: u32 = 20;

/// The role a proof is made under (circom `selector`: 0, 1, 2).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum QuotaRole {
    Core,
    Leader,
    Pow,
}

impl QuotaRole {
    pub const ALL: [QuotaRole; 3] = [QuotaRole::Core, QuotaRole::Leader, QuotaRole::Pow];

    /// The circuit's one-hot flags `(core, leader, pow)`.
    pub fn flags(self) -> [bool; 3] {
        QuotaRole::ALL.map(|r| r == self)
    }

    /// The role of one-hot flags; `None` for any other pattern, which is no
    /// role and so no witness.
    pub fn from_flags(flags: [bool; 3]) -> Option<QuotaRole> {
        QuotaRole::ALL.into_iter().find(|r| r.flags() == flags)
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PoqPublic {
    pub core_quota: u32,
    pub leader_quota: u32,
    pub pow_quota: u32,
    pub core_root: Digest,
    /// The halves of the Blend one-time signature key: in no constraint
    /// (bound by the transcript).
    pub k_part_one: [u8; 16],
    pub k_part_two: [u8; 16],
    pub pol_epoch_nonce: Digest,
    /// `t0`, `t1_pub` as 256-bit little-endian integers: below
    /// `VRF_order = 2^256` by type.
    pub pol_t0: Digest,
    pub pol_t1: Digest,
    pub pol_window_first_slot: u64,
    pub pol_window_last_slot: u64,
    pub pol_eligible_aged: Digest,
    /// A 256-bit little-endian integer, below `2^256` by type.
    pub pow_blend_difficulty: Digest,
}

/// The PoL branch (spec §8.2): the aged side of a PoL witness and its slot.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PoqPolBranch {
    pub pol_sl: u64,
    pub nf_key: Digest,
    pub staking_sk: Digest,
    pub value: u64,
    pub nonce: Digest,
    pub set_selectors: Vec<bool>,
    pub cm_aged_path: MerklePath,
    pub set_aged_path: Vec<Digest>,
    pub low_leaf_nf: Digest,
    pub low_leaf_next_nf: Digest,
    pub low_leaf_path: MerklePath,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PoqWitness {
    pub role: QuotaRole,
    pub index: u32,
    pub core_sk: Digest,
    pub core_path: MerklePath,
    pub pol: PoqPolBranch,
    pub pow_nonce: Digest,
}

/// Spec §8.5 without Q0 (`PublicOutOfRange`): `t0`, `t1` and the
/// difficulty are below `VRF_order = 2^256` by type, and there is no `p`
/// for a quota to exceed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PoqViolation {
    SlotOutOfWindow,
    IndexOverQuota,
    NotRegistered,
    NotLeader,
    PowNotWinning,
}

pub fn quota_of(p: &PoqPublic, role: QuotaRole) -> u32 {
    match role {
        QuotaRole::Core => p.core_quota,
        QuotaRole::Leader => p.leader_quota,
        QuotaRole::Pow => p.pow_quota,
    }
}

/// `pow_ticket = hash(Empty, pow_nonce ‖ epoch_nonce)`, `Empty` the tag `""`.
pub fn pow_ticket(pow_nonce: &Digest, epoch_nonce: &Digest) -> Digest {
    hash("", &[pow_nonce, epoch_nonce])
}

/// The key nullifier of `w.role` (spec §8.4), unchecked:
/// `hash(KEY_NULLIFIER_V1, hash(SELECTION_RANDOMNESS_V1, key ‖ index ‖ x))`,
/// the index 4 bytes little-endian and `x` the slot's 8 bytes and 24 zeros
/// (Leader) or the epoch nonce (Core, Pow).
pub fn key_nullifier(p: &PoqPublic, w: &PoqWitness) -> Digest {
    let (key, x) = match w.role {
        QuotaRole::Core => (&w.core_sk, p.pol_epoch_nonce),
        QuotaRole::Leader => {
            let mut x = ZERO;
            x[..8].copy_from_slice(&w.pol.pol_sl.to_le_bytes());
            (&w.pol.staking_sk, x)
        }
        QuotaRole::Pow => (&w.pow_nonce, p.pol_epoch_nonce),
    };
    let sr = hash(
        "SELECTION_RANDOMNESS_V1",
        &[key, &w.index.to_le_bytes(), &x],
    );
    hash("KEY_NULLIFIER_V1", &[&sr])
}

/// Every derivation of spec §8.4, then the first violated constraint in the
/// order of §8.5 (Q1, Q2, then the selected role's), else the key
/// nullifier. Panics on paths of another depth.
pub fn check_poq(p: &PoqPublic, w: &PoqWitness) -> Result<Digest, PoqViolation> {
    use PoqViolation::*;
    use QuotaRole::*;
    let pol = &w.pol;
    assert!(
        w.core_path.nodes.len() == CORE_DEPTH
            && w.core_path.selectors.len() == CORE_DEPTH
            && [&pol.cm_aged_path, &pol.low_leaf_path]
                .iter()
                .all(|q| q.nodes.len() == DEPTH && q.selectors.len() == DEPTH)
            && pol.set_selectors.len() == DEPTH
            && pol.set_aged_path.len() == DEPTH,
        "check_poq: core path of CORE_DEPTH levels, PoL paths of DEPTH"
    );
    // Every branch, whatever the role.
    let registered = path_root(&public_key(&w.core_sk), &w.core_path) == p.core_root;
    let nf_root_aged = path_root(
        &imt_leaf(&pol.low_leaf_nf, &pol.low_leaf_next_nf),
        &pol.low_leaf_path,
    );
    let cm = note_commitment(
        pol.value,
        &pol.nonce,
        &public_key(&pol.nf_key),
        &public_key(&pol.staking_sk),
    );
    let set_path = MerklePath {
        nodes: pol.set_aged_path.clone(),
        selectors: pol.set_selectors.clone(),
    };
    let aged = path_root(
        &eligible_leaf(&path_root(&cm, &pol.cm_aged_path), &nf_root_aged),
        &set_path,
    ) == p.pol_eligible_aged;
    let wins_lottery = wins(
        &lottery_ticket(&p.pol_epoch_nonce, pol.pol_sl, &cm, &pol.staking_sk),
        pol.value,
        &p.pol_t0,
        &p.pol_t1,
    );
    let nf = note_nullifier(&cm, &pol.nf_key);
    let unspent =
        pol.low_leaf_nf < nf && (pol.low_leaf_next_nf == ZERO || nf < pol.low_leaf_next_nf);
    let leader = aged && wins_lottery && unspent;
    let ticket = pow_ticket(&w.pow_nonce, &p.pol_epoch_nonce);
    let pow_wins =
        BigUint::from_bytes_le(&ticket) < BigUint::from_bytes_le(&p.pow_blend_difficulty);

    if !(p.pol_window_first_slot <= pol.pol_sl && pol.pol_sl <= p.pol_window_last_slot) {
        return Err(SlotOutOfWindow);
    }
    let quota = quota_of(p, w.role);
    if !(quota >> QUOTA_BITS == 0 && w.index >> QUOTA_BITS == 0 && w.index < quota) {
        return Err(IndexOverQuota);
    }
    match w.role {
        Core if !registered => Err(NotRegistered),
        Leader if !leader => Err(NotLeader),
        Pow if !pow_wins => Err(PowNotWinning),
        _ => Ok(key_nullifier(p, w)),
    }
}

/// Registered keys in the core tree of [`build_poq`], the node's included.
const CORE_KEYS: u64 = 4;

fn random_path(rng: &mut impl Rng, depth: usize) -> MerklePath {
    MerklePath {
        nodes: (0..depth).map(|_| random_digest(rng)).collect(),
        selectors: (0..depth).map(|_| rng.random()).collect(),
    }
}

/// An honest instance of `role`, as circuit-pq's `build_poq`: quotas uniform
/// in `[1, 2^20)`, a core tree of 4 registered keys, the PoL branch from
/// [`build_pol_ledgers`]' aged state (its low leaf in the IMT at the
/// freeze), a window of up to `2^16` slots on each side of the note's slot,
/// a difficulty of `2^256 / 16`, random `k_part_*`, and an index uniform
/// below the role's quota. The other two branches hold random data of the
/// statement's shape that fails their checks.
pub fn build_poq(rng: &mut impl Rng, role: QuotaRole) -> (PoqPublic, PoqWitness) {
    let mut quota = || rng.random_range(1..1u32 << QUOTA_BITS);
    let (core_quota, leader_quota, pow_quota) = (quota(), quota(), quota());

    let mut core_sk = random_digest(rng);
    let position = rng.random_range(0..CORE_KEYS);
    let mut core_tree = Tree::with_depth(CORE_DEPTH);
    for i in 0..CORE_KEYS {
        core_tree.set(
            i,
            if i == position {
                public_key(&core_sk)
            } else {
                random_digest(rng)
            },
        );
    }
    let mut core_path = core_tree.path(position);

    let (aged, _, set, pp, pw) = build_pol_ledgers(rng);
    let cm = note_commitment(
        pw.value,
        &pw.nonce,
        &public_key(&pw.nf_key),
        &public_key(&pw.staking_sk),
    );
    let low = aged.sets[set]
        .low_leaf(&note_nullifier(&cm, &pw.nf_key))
        .expect("unspent at the freeze");
    let mut pol = PoqPolBranch {
        pol_sl: pp.slot,
        nf_key: pw.nf_key,
        staking_sk: pw.staking_sk,
        value: pw.value,
        nonce: pw.nonce,
        set_selectors: pw.set_selectors,
        cm_aged_path: pw.cm_aged_path,
        set_aged_path: pw.set_aged_path,
        low_leaf_nf: low.low_nf,
        low_leaf_next_nf: low.next_nf,
        low_leaf_path: low.path,
    };
    let window_first = pp.slot.saturating_sub(rng.random_range(0..1 << 16));
    let window_last = pp.slot.saturating_add(rng.random_range(0..1 << 16));

    let difficulty = to_le32(&(vrf_order() / 16u32));
    let pow_nonce = loop {
        let nonce = random_digest(rng);
        let ticket = pow_ticket(&nonce, &pp.epoch_nonce);
        if (BigUint::from_bytes_le(&ticket) < BigUint::from_bytes_le(&difficulty))
            == (role == QuotaRole::Pow)
        {
            break nonce;
        }
    };

    if role != QuotaRole::Core {
        core_sk = random_digest(rng);
        core_path = random_path(rng, CORE_DEPTH);
    }
    if role != QuotaRole::Leader {
        let set_aged = random_path(rng, DEPTH);
        pol = PoqPolBranch {
            pol_sl: pp.slot,
            nf_key: random_digest(rng),
            staking_sk: random_digest(rng),
            value: rng.random(),
            nonce: random_digest(rng),
            set_selectors: set_aged.selectors,
            cm_aged_path: random_path(rng, DEPTH),
            set_aged_path: set_aged.nodes,
            low_leaf_nf: random_digest(rng),
            low_leaf_next_nf: random_digest(rng),
            low_leaf_path: random_path(rng, DEPTH),
        };
    }
    let mut k_part_one = [0u8; 16];
    let mut k_part_two = [0u8; 16];
    rng.fill_bytes(&mut k_part_one);
    rng.fill_bytes(&mut k_part_two);
    let public = PoqPublic {
        core_quota,
        leader_quota,
        pow_quota,
        core_root: core_tree.root(),
        k_part_one,
        k_part_two,
        pol_epoch_nonce: pp.epoch_nonce,
        pol_t0: pp.t0,
        pol_t1: pp.t1,
        pol_window_first_slot: window_first,
        pol_window_last_slot: window_last,
        pol_eligible_aged: pp.eligible_aged,
        pow_blend_difficulty: difficulty,
    };
    let index = rng.random_range(0..quota_of(&public, role));
    (
        public,
        PoqWitness {
            role,
            index,
            core_sk,
            core_path,
            pol,
            pow_nonce,
        },
    )
}
