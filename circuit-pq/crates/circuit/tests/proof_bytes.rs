//! The bytes of a fixed statement proof are pinned: the PoL proof of the
//! committed vectors (`vectors/<suite>/pol.json`) under each suite's
//! non-ZK `suite_config` (deterministic) has its pinned length and
//! FNV-1a-64 fingerprint (first taken before the packed suite permutations,
//! re-pinned at each deliberate AIR change since), whatever the build's
//! packing (default or `RUSTFLAGS="-C target-cpu=native"`). The
//! batch-STARK prover commits matrices of several shapes (preprocessed,
//! main, lookup, quotient, FRI rounds) through the packed Merkle trees, so a
//! packed hash that diverged from the scalar one would change these bytes.
//! Proving: release builds only.

use std::path::PathBuf;

use pq_air::AirSuite;
use pq_circuit::statements::pol::{prove_pol, verify_pol};
use pq_circuit::{CircuitConfig, Proof, suite_config};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_statements::vectors::read_vectors;

fn vectors_dir<S: AirSuite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::STATEMENT_NAME)
}

/// FNV-1a, 64 bits: a fingerprint that does not depend on the Rust release.
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The PoL proof of the committed vectors under `config`, verified: its
/// serialized length and fingerprint.
fn pol_proof<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) -> (usize, u64)
where
    Proof<SC>: serde::Serialize,
{
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.pol;
    let (proof, outputs) = prove_pol::<S, SC>(config, &case.public, &case.witness).expect("prover");
    assert_eq!(outputs, case.outputs);
    verify_pol::<S, SC>(config, &case.public, &outputs, &proof).expect("verifier");
    let bytes = postcard::to_allocvec(&proof).expect("serialize");
    (bytes.len(), fnv1a(&bytes))
}

#[test]
#[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
fn pol_proof_bytes_unchanged() {
    let got = [
        (GlP2::NAME, pol_proof::<GlP2, _>(&suite_config::<GlP2>())),
        (GlRpo::NAME, pol_proof::<GlRpo, _>(&suite_config::<GlRpo>())),
        (KbP2::NAME, pol_proof::<KbP2, _>(&suite_config::<KbP2>())),
        (KbRpo::NAME, pol_proof::<KbRpo, _>(&suite_config::<KbRpo>())),
    ];
    // First taken at the commit before the packed permutations (lane-by-lane
    // scalar permutation, scalar Merkle trees), in a default and a
    // `-C target-cpu=native` build (the same bytes); re-pinned at each
    // deliberate AIR change since, as noted beside the values.
    let expected: [(&str, usize, u64); 4] = [
        // Re-pinned with the compressed schedule columns (the mask's
        // selectors, periodic `Hold` and byte table) after the RPO suites'
        // one round per row; before: gl-p2 160 345 B, gl-rpo 129 699 B,
        // kb-p2 166 897 B, kb-rpo 126 015 B.
        ("gl-p2", 159377, 0xf61e_04ca_9b35_5299),
        ("gl-rpo", 130139, 0x1bd0_c251_155f_6f83),
        ("kb-p2", 162737, 0x3f91_4354_f17a_c13c),
        // kb-rpo re-pinned with its degree-1 port values: 120 055 B,
        // 0x6f92_b5af_f389_47fc before.
        ("kb-rpo", 118159, 0x11dc_3399_aab1_eb65),
    ];
    // On a mismatch, the message lists every value as `expected` takes it
    // (for a deliberate re-pin); a passing run prints nothing.
    let lines: String = got
        .iter()
        .map(|(name, (len, fp))| format!("(\"{name}\", {len}, {fp:#018x}),\n"))
        .collect();
    for ((name, (len, fingerprint)), (e_name, e_len, e_fp)) in got.iter().zip(expected) {
        assert_eq!(*name, e_name);
        assert_eq!((*len, *fingerprint), (e_len, e_fp), "{name}; got:\n{lines}");
    }
}
