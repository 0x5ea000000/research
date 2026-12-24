//! JSON codec of the PoL test vectors (`vectors/bin-blake3/`): one object
//! `{suite, relation, seed, cases}` per file.
//!
//! Encoding: every 32-byte value is 64 lowercase hex digits, byte 0 first
//! (`t0`, `t1` are little-endian integers, so their first digits are the least
//! significant); a `u64` is a decimal string; selectors are a string of `0`/`1`,
//! level 0 first. Honest cases are `{public, witness, outputs}`; rejected
//! cases add `violation`, and their `outputs` are the claimed ones, so that the
//! named constraint is the one that fails.

use pq_prover_d::circuit::native::{
    Digest, MerklePath, PolOutputs, PolPublic, PolViolation, PolWitness,
};
use serde_json::{Map, Value, json};

pub const SUITE: &str = "bin-blake3";

/// The violation name of a case whose statement holds with other outputs.
pub const WRONG_OUTPUTS: &str = "WrongOutputs";

#[derive(Clone, PartialEq, Debug)]
pub struct Case {
    pub public: PolPublic,
    pub witness: PolWitness,
    pub outputs: PolOutputs,
    /// `None` for an honest case.
    pub violation: Option<String>,
}

/// The name of every [`PolViolation`], as written in the files.
pub const VIOLATIONS: [PolViolation; 5] = [
    PolViolation::NotAged,
    PolViolation::LosesLottery,
    PolViolation::NotLatest,
    PolViolation::LowLeafNotBelow,
    PolViolation::NextLeafNotAbove,
];

/// The file's text: keys sorted (`serde_json`'s default map), so the bytes are
/// a function of the cases.
pub fn encode(seed: u64, cases: &[Case]) -> String {
    let cases: Vec<Value> = cases.iter().map(case_to_json).collect();
    let file =
        json!({ "suite": SUITE, "relation": "pol", "seed": seed.to_string(), "cases": cases });
    serde_json::to_string_pretty(&file).unwrap() + "\n"
}

/// The cases of a file. Panics on anything malformed: test support only.
pub fn decode(text: &str) -> Vec<Case> {
    let file: Value = serde_json::from_str(text).unwrap();
    assert_eq!(file["suite"], SUITE);
    assert_eq!(file["relation"], "pol");
    file["cases"]
        .as_array()
        .unwrap()
        .iter()
        .map(case_from_json)
        .collect()
}

fn case_to_json(c: &Case) -> Value {
    let (p, w, o) = (&c.public, &c.witness, &c.outputs);
    let mut v = json!({
        "public": {
            "slot": p.slot.to_string(),
            "epoch_nonce": hex(&p.epoch_nonce),
            "t0": hex(&p.t0),
            "t1": hex(&p.t1),
            "eligible_aged": hex(&p.eligible_aged),
            "eligible_latest": hex(&p.eligible_latest),
            "msg": hex(&p.msg),
            "reward_value": p.reward_value.to_string(),
        },
        "witness": {
            "nf_key": hex(&w.nf_key),
            "staking_sk": hex(&w.staking_sk),
            "value": w.value.to_string(),
            "nonce": hex(&w.nonce),
            "set_selectors": bits(&w.set_selectors),
            "cm_aged_path": path(&w.cm_aged_path),
            "nf_root_aged": hex(&w.nf_root_aged),
            "set_aged_path": hexes(&w.set_aged_path),
            "low_leaf_nf": hex(&w.low_leaf_nf),
            "low_leaf_next_nf": hex(&w.low_leaf_next_nf),
            "low_leaf_path": path(&w.low_leaf_path),
            "cm_root_latest": hex(&w.cm_root_latest),
            "set_latest_path": hexes(&w.set_latest_path),
            "reward_public_key": hex(&w.reward_public_key),
            "reward_randomness": hex(&w.reward_randomness),
        },
        "outputs": {
            "entropy_contribution": hex(&o.entropy_contribution),
            "reward_commitment": hex(&o.reward_commitment),
        },
    });
    if let Some(name) = &c.violation {
        v["violation"] = json!(name);
    }
    v
}

fn case_from_json(v: &Value) -> Case {
    let m: &Map<String, Value> = v.as_object().unwrap();
    let (p, w, o) = (&v["public"], &v["witness"], &v["outputs"]);
    Case {
        public: PolPublic {
            slot: uint(&p["slot"]),
            epoch_nonce: digest(&p["epoch_nonce"]),
            t0: digest(&p["t0"]),
            t1: digest(&p["t1"]),
            eligible_aged: digest(&p["eligible_aged"]),
            eligible_latest: digest(&p["eligible_latest"]),
            msg: digest(&p["msg"]),
            reward_value: uint(&p["reward_value"]),
        },
        witness: PolWitness {
            nf_key: digest(&w["nf_key"]),
            staking_sk: digest(&w["staking_sk"]),
            value: uint(&w["value"]),
            nonce: digest(&w["nonce"]),
            set_selectors: unbits(&w["set_selectors"]),
            cm_aged_path: unpath(&w["cm_aged_path"]),
            nf_root_aged: digest(&w["nf_root_aged"]),
            set_aged_path: digests(&w["set_aged_path"]),
            low_leaf_nf: digest(&w["low_leaf_nf"]),
            low_leaf_next_nf: digest(&w["low_leaf_next_nf"]),
            low_leaf_path: unpath(&w["low_leaf_path"]),
            cm_root_latest: digest(&w["cm_root_latest"]),
            set_latest_path: digests(&w["set_latest_path"]),
            reward_public_key: digest(&w["reward_public_key"]),
            reward_randomness: digest(&w["reward_randomness"]),
        },
        outputs: PolOutputs {
            entropy_contribution: digest(&o["entropy_contribution"]),
            reward_commitment: digest(&o["reward_commitment"]),
        },
        violation: m.get("violation").map(|x| x.as_str().unwrap().to_owned()),
    }
}

pub fn hex(d: &Digest) -> String {
    d.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn digest(v: &Value) -> Digest {
    let s = v.as_str().expect("hex string");
    assert!(
        s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        "{s:?}"
    );
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

pub fn hexes(ds: &[Digest]) -> Vec<String> {
    ds.iter().map(hex).collect()
}

pub fn digests(v: &Value) -> Vec<Digest> {
    v.as_array().unwrap().iter().map(digest).collect()
}

pub fn uint(v: &Value) -> u64 {
    v.as_str().expect("decimal string").parse().unwrap()
}

pub fn bits(b: &[bool]) -> String {
    b.iter().map(|&x| if x { '1' } else { '0' }).collect()
}

pub fn unbits(v: &Value) -> Vec<bool> {
    v.as_str()
        .unwrap()
        .chars()
        .map(|c| match c {
            '0' => false,
            '1' => true,
            _ => panic!("selector {c:?}"),
        })
        .collect()
}

pub fn path(p: &MerklePath) -> Value {
    json!({ "nodes": hexes(&p.nodes), "selectors": bits(&p.selectors) })
}

pub fn unpath(v: &Value) -> MerklePath {
    MerklePath {
        nodes: digests(&v["nodes"]),
        selectors: unbits(&v["selectors"]),
    }
}
