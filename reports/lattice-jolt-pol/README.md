# Proof of Leadership on Lattice Jolt: a first measurement

A cost model of the Proof of Leadership statement run on the lattice version of the Jolt zkVM (Akita commitments, Whiteout zero knowledge), to have a data point next to the hash-based STARK work in `circuit-pq`.

Result in one line: a zero-knowledge proof is about 108 KB whatever the trace size, proving takes 1.8 s on one thread with BLAKE3, and proof aggregation is not available on this path today.

## What was run

- Jolt: `a16z/jolt`, branch `whiteout/e2e`, commit `a065660` (2026-12-16). On `main` the `akita` and `zk` features cannot be combined, lattice zero knowledge exists only on the `whiteout/*` branches.
- Akita: `LayerZero-Labs/akita`, rev `5658dae`, as pinned by that Jolt commit.
- Machine: Apple M3, 8 cores, 16 GB, macOS, rustc 1.99.1.
- Harness: Jolt's own `benchmark::clear_vs_akita_zk` test (the one behind its mDOC figures) with a `pol` workload added, and `examples/recursion` with a `pol` inner program added. Every proof is verified by Jolt's verifier in the same run.

The changes to the Jolt checkout are in `jolt-a065660.patch`. `run.sh` wraps the commands. Raw output is in `logs/`.

## The statement

`guest/*/lib.rs` follows `circuit-pq/crates/statements/src/pol.rs` (research PR #31): the note commitment from its keys, aged membership (two Merkle paths of depth 40), the lottery ticket against `v * (t0 + t1 * v)`, the nullifier and its low leaf under the latest root (two more paths of depth 40), the two ordering checks, the entropy contribution and the reward note commitment. That is 160 node hashes and about 12 others.

It is a cost model, not a valid PoL:

- The checks are not asserted. Their results go into a flag byte of the output, so a random witness runs the whole statement.
- The hash is SHA-256 or BLAKE3 instead of the suite permutation. Lottery arithmetic is modulo 2^256.
- In the BLAKE3 guest an input longer than 64 bytes is chained 32 bytes at a time, because the Jolt inline takes one block. A Merkle node is one compression.
- The witness (5,440 bytes) is untrusted advice, which the zero-knowledge proof hides. The public input is 112 bytes: epoch nonce, slot, `t0`, `t1`, reward value.

## Single proof

Median of 3 proofs, verification median of 5, peak RSS of the 8-thread run.

| Guest | Mode | Cycles | Padded trace | Proof (bytes) | Prove, 8 threads | Prove, 1 thread | Verify, 1 thread | Peak RSS |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| SHA-256 | clear | 881,723 | 2^20 | 94,973 | 0.93 s | 3.74 s | 11.5 ms | 936 MiB |
| SHA-256 | ZK | 881,723 | 2^20 | 108,770 | 1.22 s | 4.47 s | 20.0 ms | 1,096 MiB |
| BLAKE3 | clear | 342,108 | 2^19 | 94,043 | 0.55 s | 1.81 s | 10.2 ms | 588 MiB |
| BLAKE3 | ZK | 342,108 | 2^19 | 108,164 | 0.75 s | 2.47 s | 17.6 ms | 640 MiB |
| BLAKE3, optimized | ZK | 163,153 | 2^18 | 107,645 | 0.59 s | 1.79 s | 16.3 ms | 555 MiB |

"Optimized" decodes both inputs in one copy and hashes each node with the keyed 64-byte inline (`pol_fast`).

For reference, Jolt's stock mDOC guest on the same machine, clear: 95,467 bytes, 1.06 s on 8 threads, 12.9 ms verification, 1,048 MiB.

Observations:

- Proof size does not follow the trace. From 2^20 to 2^18 it moves by about 1 KB. Zero knowledge adds about 14 KB.
- Time and memory have a floor. Halving the trace from 2^19 to 2^18 saves 28 % of the single-thread time. Below that the statement is no longer what is being paid for.
- Verification is 16 to 20 ms on one thread with zero knowledge.

## Recursion

The lattice path has no outer proof. `examples/recursion/README.md` says "This Akita path supports trace execution only; its outer `verify` operation is not implemented." The harness runs the verifier as a guest and counts cycles. It takes clear proofs only, and inner programs without advice, so the inner PoL here is `pol_public` (same work, all inputs public).

| Inner proof | Proofs verified | Verification cycles | Guest trace | Outer trace would be |
|---|---:|---:|---:|---:|
| Fibonacci (stock) | 1 | 98.2 M | 99.9 M | 2^27 |
| Fibonacci (stock) | 2 | 98.2 M + 92.8 M | 193.5 M | 2^28 |
| PoL, BLAKE3 optimized | 1 | 135.5 M | 138.0 M | 2^28 |
| PoL, BLAKE3 optimized | 2 | 135.5 M + 130.1 M | 269.0 M | 2^29 |

The guest accepts in all four runs. Setup is embedded in the guest image (`--embed`).

- Verifying one PoL proof costs about 830 times the statement it proves (135.5 M against 163 k cycles).
- A second proof costs 4 % less than the first. There is no sharing to speak of.
- Producing the outer proof was not attempted: it is not implemented, and a 2^28 trace does not fit this machine.

`specs/recursion-guest.md` in the Jolt checkout reports 79.0 M rows for the Fibonacci case. The 99.9 M here was measured on this branch with the README's commands. The difference was not investigated.

## Drawbacks

- **No aggregation.** The lattice path produces no outer proof, zero-knowledge proofs have no recursion mode, and verifying one proof in a guest costs about 830 times the statement (see Recursion). Akita commitments cannot be added, so there is no cheap folding either.
- **Memory.** 0.55 GB at the smallest trace and 1.1 GB at 2^20, on a laptop.
- **A floor on time and size.** About 1.5 s on one thread and 107 KB remain however small the statement gets. The proof is also larger than one Blend message payload (17,755 bytes on `tl/rollup_channels` of logos-lips).
- **Soundness rests on Module-SIS.** A break of the lattice assumption allows forged proofs. Zero knowledge is statistical and does not depend on it.
- **Open security analysis.** No QROM analysis, no end-to-end soundness bound, papers unpublished, no audit (see below).
- **Maturity.** A development branch of software whose README says "Jolt is in alpha and is not suitable for production use at this time."
- **Schedules per statement.** The packaged zero-knowledge schedule bundle did not cover this workload's opening shape and had to be generated. `crates/jolt-akita/schedules/README.md` calls these catalogs "part of the verifier's trusted preprocessing".
- **A zkVM in the node.** The verifier needs the Jolt and Akita stack and the guest image, where a custom AIR needs one small verifier.

## What the sources say about security

Read from the Akita checkout at `5658dae`, quotes checked against the files. No parameter was recomputed.

- Module-SIS instances are sized by a policy named `Quantum169BitADPS16` with `target_log2_rop=169.0` (`crates/akita-params/src/sis/generated_sis_table/policy_review.txt`).
- The stated targets are "statements about two concrete models, not an end-to-end security bound" (`book/src/intro.md`).
- Fiat-Shamir is analysed in the classical random oracle model only. The same chapter says there is no "quantum-random-oracle analysis".
- Zero knowledge is statistical (`crates/akita-zk/src/lib.rs`).
- "Akita is not yet a formally audited production release." (`SECURITY.md`). "The Akita paper is unpublished and still changing." (`docs/documentation.md`).
- Akita commitments cannot be added: "There is no homomorphic `combine_commitments`, which is impossible for Ajtai because of the gadget decomposition" (`specs/archive/2026-Q3/akita-polyops-cutover.md`). No post-quantum folding scheme was found in either repository.

## Not done

- No measurement on a Raspberry Pi 5.
- No guest with Poseidon2 or RPO as the statement hash.
- No valid PoL instance (consistent ledger, asserted checks).
- ZkTransfer and Proof of Quota were not run.

## Reproduce

```sh
git clone https://github.com/a16z/jolt.git && cd jolt
git checkout a065660bb && git apply ../jolt-a065660.patch
cargo install --path . --root ../cli
rustup component add rust-src          # the recursion guest builds with std
export JOLT_POL_ROOT=$PWD/..

../run.sh clear pol_blake3_fast
../run.sh schedules pol_blake3_fast    # once per workload, before zk
../run.sh zk pol_blake3_fast
JOLT_BENCH_THREADS=1 ../run.sh zk pol_blake3_fast
```

Workloads: `pol` (SHA-256), `pol_blake3`, `pol_blake3_fast`, `mdoc`.

Recursion:

```sh
export RUST_MIN_STACK=268435456 RUST_LOG=info
cargo build --release -p recursion --features akita,field-inline,ntt-inline
target/release/recursion generate --example pol --proofs 2 --workdir /tmp/rec-pol
RAYON_NUM_THREADS=1 target/release/recursion trace --embed --example pol --workdir /tmp/rec-pol
```

The mDOC README passes a third argument `32` to `gen_zk_schedules`. The binary at this commit takes input and output only, `run.sh` calls it that way.
