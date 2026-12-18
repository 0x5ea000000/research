#![cfg_attr(feature = "guest", no_std)]

//! Cost model of the Logos Proof of Leadership statement (research PR #31,
//! `circuit-pq/crates/statements/src/pol.rs`) with SHA-256 as the hash.
//! Same derivations and comparisons, four Merkle paths of depth 40. The
//! checks are folded into a flag byte of the output instead of asserted, so
//! any witness of the right length runs the full statement. The witness is
//! untrusted advice (hidden by a zero-knowledge proof); slot, epoch nonce,
//! lottery constants and reward value are the public input.

extern crate alloc;
use alloc::vec::Vec;

use jolt::UntrustedAdvice;
use jolt_inlines_sha2::Sha256;

const DEPTH: usize = 40;
const PATH: usize = DEPTH * 32;
pub const WITNESS_LEN: usize = 5440;
pub const PUBLIC_LEN: usize = 112;

type D = [u8; 32];

fn h(parts: &[&[u8]]) -> D {
    let mut s = Sha256::new();
    for p in parts {
        s.update(p);
    }
    s.finalize()
}

fn path_root(leaf: &D, nodes: &[u8], selectors: u64) -> D {
    let mut cur = *leaf;
    for i in 0..DEPTH {
        let sib = &nodes[i * 32..(i + 1) * 32];
        cur = if (selectors >> i) & 1 == 1 {
            h(&[sib, &cur])
        } else {
            h(&[&cur, sib])
        };
    }
    cur
}

fn u256(b: &[u8]) -> [u64; 4] {
    let mut l = [0u64; 4];
    for i in 0..4 {
        let mut x = [0u8; 8];
        x.copy_from_slice(&b[i * 8..(i + 1) * 8]);
        l[i] = u64::from_le_bytes(x);
    }
    l
}

fn mul_u64(a: &[u64; 4], v: u64) -> [u64; 4] {
    let mut r = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let t = (a[i] as u128) * (v as u128) + carry;
        r[i] = t as u64;
        carry = t >> 64;
    }
    r
}

fn add(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    let mut r = [0u64; 4];
    let mut carry = 0u128;
    for i in 0..4 {
        let t = (a[i] as u128) + (b[i] as u128) + carry;
        r[i] = t as u64;
        carry = t >> 64;
    }
    r
}

fn lt(a: &[u64; 4], b: &[u64; 4]) -> bool {
    for i in (0..4).rev() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

#[jolt::provable(
    max_input_size = 4096,
    max_untrusted_advice_size = 8192,
    stack_size = 65536,
    max_trace_length = 4194304
)]
fn pol(witness: UntrustedAdvice<Vec<u8>>, public_input: Vec<u8>) -> [u8; 32] {
    let w: &[u8] = &witness;
    let p: &[u8] = &public_input;
    assert!(w.len() == WITNESS_LEN && p.len() == PUBLIC_LEN);
    let epoch_nonce = &p[0..32];
    let slot = &p[32..40];
    let t0 = &p[40..72];
    let t1 = &p[72..104];
    let reward_value = &p[104..112];

    let mut o = 0usize;
    let mut take = |n: usize| {
        let s = &w[o..o + n];
        o += n;
        s
    };
    let nf_key = take(32);
    let staking_sk = take(32);
    let value = take(8);
    let nonce = take(32);
    let sel_cm = u64::from_le_bytes(take(8).try_into().unwrap());
    let sel_set = u64::from_le_bytes(take(8).try_into().unwrap());
    let sel_low = u64::from_le_bytes(take(8).try_into().unwrap());
    let cm_aged_path = take(PATH);
    let nf_root_aged = take(32);
    let set_aged_path = take(PATH);
    let low_nf = take(32);
    let next_nf = take(32);
    let low_leaf_path = take(PATH);
    let cm_root_latest = take(32);
    let set_latest_path = take(PATH);
    let reward_pk = take(32);
    let reward_rand = take(32);

    // The note and its aged membership.
    let pk = h(&[nf_key]);
    let stake_pk = h(&[staking_sk]);
    let cm = h(&[value, nonce, &pk, &stake_pk]);
    let cm_root_aged = path_root(&cm, cm_aged_path, sel_cm);
    let aged_leaf = h(&[&cm_root_aged, nf_root_aged]);
    let eligible_aged = path_root(&aged_leaf, set_aged_path, sel_set);

    // Lottery: ticket < v * (t0 + t1 * v) mod 2^256.
    let ticket = h(&[epoch_nonce, slot, &cm, staking_sk]);
    let v = u64::from_le_bytes(value.try_into().unwrap());
    let threshold = mul_u64(&add(&u256(t0), &mul_u64(&u256(t1), v)), v);
    let wins = lt(&u256(&ticket), &threshold);

    // Nullifier and non-membership in the latest state.
    let nf = h(&[&cm, nf_key]);
    let low_leaf = h(&[low_nf, next_nf]);
    let nf_root_latest = path_root(&low_leaf, low_leaf_path, sel_low);
    let latest_leaf = h(&[cm_root_latest, &nf_root_latest]);
    let eligible_latest = path_root(&latest_leaf, set_latest_path, sel_set);
    let below = lt(&u256(low_nf), &u256(&nf));
    let next = u256(next_nf);
    let above = next == [0u64; 4] || lt(&u256(&nf), &next);

    // Outputs.
    let entropy = h(&[slot, &cm, staking_sk]);
    let reward_nonce = h(&[slot, reward_rand]);
    let reward_cm = h(&[reward_value, &reward_nonce, reward_pk, reward_pk]);

    let flags = [wins as u8 | (below as u8) << 1 | (above as u8) << 2];
    h(&[&eligible_aged, &eligible_latest, &entropy, &reward_cm, &flags])
}
