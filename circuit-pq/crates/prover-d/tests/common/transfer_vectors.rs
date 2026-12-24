//! JSON codec of the ZKTransfer vectors (`vectors/bin-blake3/transfer*.json`),
//! in the encoding of [`super::vectors`]: one object `{suite, relation,
//! seed, cases}` per file, `relation` the file's name (circuit-pq §9). Flags
//! are a string of `0`/`1`, slot 0 first; `excess_value` a decimal string.

use super::vectors::{SUITE, bits, digest, hex, path, uint, unbits, unpath};
use pq_prover_d::circuit::native::{
    TransferInput, TransferOutput, TransferOutputs, TransferPublic, TransferWitness,
};
use serde_json::{Value, json};

#[derive(Clone, PartialEq, Debug)]
pub struct Case {
    pub public: TransferPublic,
    pub witness: TransferWitness,
    /// For a rejected case, the claimed outputs: what the circuit derives,
    /// so that only the named constraint fails.
    pub outputs: TransferOutputs,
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

fn case_to_json(c: &Case) -> Value {
    let (p, w, o) = (&c.public, &c.witness, &c.outputs);
    let mut v = json!({
        "public": {
            "inputs_active": bits(&p.inputs_active),
            "outputs_active": bits(&p.outputs_active),
            "tx_cm_root": hex(&p.tx_cm_root),
            "msg": hex(&p.msg),
        },
        "witness": {
            "inputs": w.inputs.iter().map(|i| json!({
                "spending_sk": hex(&i.spending_sk),
                "stake_pk": hex(&i.stake_pk),
                "nonce": hex(&i.nonce),
                "value": i.value.to_string(),
                "path": path(&i.path),
            })).collect::<Vec<_>>(),
            "outputs": w.outputs.iter().map(|o| json!({
                "pk": hex(&o.pk),
                "stake_pk": hex(&o.stake_pk),
                "value": o.value.to_string(),
            })).collect::<Vec<_>>(),
            "nonce_randomness": hex(&w.nonce_randomness),
        },
        "outputs": {
            "nullifiers": o.nullifiers.iter().map(hex).collect::<Vec<_>>(),
            "commitments": o.commitments.iter().map(hex).collect::<Vec<_>>(),
            "excess_value": o.excess_value.to_string(),
        },
    });
    if let Some(name) = &c.violation {
        v["violation"] = json!(name);
    }
    v
}

fn case_from_json(v: &Value) -> Case {
    let (p, w, o) = (&v["public"], &v["witness"], &v["outputs"]);
    let list = |x: &Value| x.as_array().unwrap().clone();
    Case {
        public: TransferPublic {
            inputs_active: unbits(&p["inputs_active"]),
            outputs_active: unbits(&p["outputs_active"]),
            tx_cm_root: digest(&p["tx_cm_root"]),
            msg: digest(&p["msg"]),
        },
        witness: TransferWitness {
            inputs: list(&w["inputs"])
                .iter()
                .map(|i| TransferInput {
                    spending_sk: digest(&i["spending_sk"]),
                    stake_pk: digest(&i["stake_pk"]),
                    nonce: digest(&i["nonce"]),
                    value: uint(&i["value"]),
                    path: unpath(&i["path"]),
                })
                .collect(),
            outputs: list(&w["outputs"])
                .iter()
                .map(|o| TransferOutput {
                    pk: digest(&o["pk"]),
                    stake_pk: digest(&o["stake_pk"]),
                    value: uint(&o["value"]),
                })
                .collect(),
            nonce_randomness: digest(&w["nonce_randomness"]),
        },
        outputs: TransferOutputs {
            nullifiers: list(&o["nullifiers"]).iter().map(digest).collect(),
            commitments: list(&o["commitments"]).iter().map(digest).collect(),
            excess_value: o["excess_value"]
                .as_str()
                .expect("decimal string")
                .parse()
                .unwrap(),
        },
        violation: v.get("violation").map(|x| x.as_str().unwrap().to_owned()),
    }
}
