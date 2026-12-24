//! JSON codec of the PoQ vectors (`vectors/bin-blake3/poq*.json`), in the
//! encoding of [`super::vectors`]: one object `{suite, relation, seed,
//! cases}` per file, `relation` the file's name (circuit-pq §9). Quotas and
//! the index are decimal strings, `k_part_*` 32 hex digits, the role
//! `"core"`, `"leader"` or `"pow"`, and the output the key nullifier.

use super::vectors::{SUITE, bits, digest, digests, hex, hexes, path, uint, unbits, unpath};
use pq_prover_d::circuit::native::{Digest, PoqPolBranch, PoqPublic, PoqWitness, QuotaRole};
use serde_json::{Value, json};

#[derive(Clone, PartialEq, Debug)]
pub struct Case {
    pub public: PoqPublic,
    pub witness: PoqWitness,
    /// The key nullifier; for a rejected case the claimed one, what the
    /// circuit derives, so that only the named constraint fails.
    pub outputs: Digest,
    /// `None` for an honest case.
    pub violation: Option<String>,
}

pub fn encode(relation: &str, seed: u64, cases: &[Case]) -> String {
    let cases: Vec<Value> = cases.iter().map(case_to_json).collect();
    let file =
        json!({ "suite": SUITE, "relation": relation, "seed": seed.to_string(), "cases": cases });
    serde_json::to_string_pretty(&file).unwrap() + "\n"
}

/// The cases of a file. Panics on anything malformed: test support only.
pub fn decode(relation: &str, text: &str) -> Vec<Case> {
    let file: Value = serde_json::from_str(text).unwrap();
    assert_eq!(
        (&file["suite"], &file["relation"]),
        (&json!(SUITE), &json!(relation))
    );
    file["cases"]
        .as_array()
        .unwrap()
        .iter()
        .map(case_from_json)
        .collect()
}

fn role_name(r: QuotaRole) -> &'static str {
    match r {
        QuotaRole::Core => "core",
        QuotaRole::Leader => "leader",
        QuotaRole::Pow => "pow",
    }
}

fn hex16(b: &[u8; 16]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn bytes16(v: &Value) -> [u8; 16] {
    let s = v.as_str().expect("hex string");
    assert!(
        s.len() == 32 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        "{s:?}"
    );
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

fn case_to_json(c: &Case) -> Value {
    let (p, w, o) = (&c.public, &c.witness, &c.outputs);
    let pol = &w.pol;
    let mut v = json!({
        "public": {
            "core_quota": p.core_quota.to_string(),
            "leader_quota": p.leader_quota.to_string(),
            "pow_quota": p.pow_quota.to_string(),
            "core_root": hex(&p.core_root),
            "k_part_one": hex16(&p.k_part_one),
            "k_part_two": hex16(&p.k_part_two),
            "pol_epoch_nonce": hex(&p.pol_epoch_nonce),
            "pol_t0": hex(&p.pol_t0),
            "pol_t1": hex(&p.pol_t1),
            "pol_window_first_slot": p.pol_window_first_slot.to_string(),
            "pol_window_last_slot": p.pol_window_last_slot.to_string(),
            "pol_eligible_aged": hex(&p.pol_eligible_aged),
            "pow_blend_difficulty": hex(&p.pow_blend_difficulty),
        },
        "witness": {
            "role": role_name(w.role),
            "index": w.index.to_string(),
            "core_sk": hex(&w.core_sk),
            "core_path": path(&w.core_path),
            "pol": {
                "pol_sl": pol.pol_sl.to_string(),
                "nf_key": hex(&pol.nf_key),
                "staking_sk": hex(&pol.staking_sk),
                "value": pol.value.to_string(),
                "nonce": hex(&pol.nonce),
                "set_selectors": bits(&pol.set_selectors),
                "cm_aged_path": path(&pol.cm_aged_path),
                "set_aged_path": hexes(&pol.set_aged_path),
                "low_leaf_nf": hex(&pol.low_leaf_nf),
                "low_leaf_next_nf": hex(&pol.low_leaf_next_nf),
                "low_leaf_path": path(&pol.low_leaf_path),
            },
            "pow_nonce": hex(&w.pow_nonce),
        },
        "outputs": { "key_nullifier": hex(o) },
    });
    if let Some(name) = &c.violation {
        v["violation"] = json!(name);
    }
    v
}

fn case_from_json(v: &Value) -> Case {
    let (p, w) = (&v["public"], &v["witness"]);
    let pol = &w["pol"];
    let u32_ = |x: &Value| -> u32 { u32::try_from(uint(x)).expect("a u32") };
    let role = match w["role"].as_str().unwrap() {
        "core" => QuotaRole::Core,
        "leader" => QuotaRole::Leader,
        "pow" => QuotaRole::Pow,
        r => panic!("role {r:?}"),
    };
    Case {
        public: PoqPublic {
            core_quota: u32_(&p["core_quota"]),
            leader_quota: u32_(&p["leader_quota"]),
            pow_quota: u32_(&p["pow_quota"]),
            core_root: digest(&p["core_root"]),
            k_part_one: bytes16(&p["k_part_one"]),
            k_part_two: bytes16(&p["k_part_two"]),
            pol_epoch_nonce: digest(&p["pol_epoch_nonce"]),
            pol_t0: digest(&p["pol_t0"]),
            pol_t1: digest(&p["pol_t1"]),
            pol_window_first_slot: uint(&p["pol_window_first_slot"]),
            pol_window_last_slot: uint(&p["pol_window_last_slot"]),
            pol_eligible_aged: digest(&p["pol_eligible_aged"]),
            pow_blend_difficulty: digest(&p["pow_blend_difficulty"]),
        },
        witness: PoqWitness {
            role,
            index: u32_(&w["index"]),
            core_sk: digest(&w["core_sk"]),
            core_path: unpath(&w["core_path"]),
            pol: PoqPolBranch {
                pol_sl: uint(&pol["pol_sl"]),
                nf_key: digest(&pol["nf_key"]),
                staking_sk: digest(&pol["staking_sk"]),
                value: uint(&pol["value"]),
                nonce: digest(&pol["nonce"]),
                set_selectors: unbits(&pol["set_selectors"]),
                cm_aged_path: unpath(&pol["cm_aged_path"]),
                set_aged_path: digests(&pol["set_aged_path"]),
                low_leaf_nf: digest(&pol["low_leaf_nf"]),
                low_leaf_next_nf: digest(&pol["low_leaf_next_nf"]),
                low_leaf_path: unpath(&pol["low_leaf_path"]),
            },
            pow_nonce: digest(&w["pow_nonce"]),
        },
        outputs: digest(&v["outputs"]["key_nullifier"]),
        violation: v.get("violation").map(|x| x.as_str().unwrap().to_owned()),
    }
}
