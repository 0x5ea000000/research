# Blend with post-quantum primitives: the layer key exchange and the layer signature

Measurements, 2026-12-05. Section 4 added 2026-12-11, revised 2026-12-14.

**Question.** The [candidate document for Blend](https://nomos-tech.notion.site/PQ-Migration-for-Logos-Blockchain-3aa261aa09df801f9ec1e4f32f9dee75) sizes a post-quantum KEM and signature for the message encapsulation, and the benchmark document beside it measures the primitives alone. Two things were left open: what one Blend layer costs with a KEM in it, and which signature fits a key that signs once.

**Result.**

- In the node code, X-Wing (X25519 + ML-KEM-768) adds 3,360 bytes to a message, from 19,313 to 22,673 (+17.4%). A node spends 1.6 ms on the public header of a message and 56 µs on the attempt to decapsulate it. X-Wing leaves the attempt at 55 µs with AWS-LC and raises it to 126 µs with the RustCrypto crates (section 4).
- A larger curve: P-384 with ML-KEM-1024 raises the attempt to 193 µs with AWS-LC and to 0.92 ms with the RustCrypto crates, and the message to 24,308 bytes. The curve sets the time and the ML-KEM parameter set sets the size.
- The layer signing key is a one-time key, so the sender generates four keys per message. Key generation, not signing, decides which signature fits.
- SLH-DSA does not fit this key: 0.58 s of sender time per message for the small sets, 68 KB per message for the fast ones.
- Falcon is the smallest lattice option (6,252 bytes per message) and costs 20 ms of key generation per message.
- A one-time hash signature (LM-OTS) costs 8,944 bytes and 0.41 ms per message at W=4, or 4,720 bytes and 3.1 ms at W=8.
- Section 1 is the first measurement: a model of one layer, with a combiner that reuses the one-time key, on the 18,878-byte message the specification had then. It adds 64 µs to a receiver. Section 4 replaces it.
- Section 3 looks at larger curves, after the NSA advisory and the Ethereum Foundation warning on BN254 of December 2026. Any other pairing curve means a new scalar field, so the same state migration as a hash-based proof. If the weakness is specific to BN254, BLS12-381 keeps the circuits toolchain: 3.0 ms verification against 2.3 ms. If it is the 255-bit subgroup, BW6-761 is the candidate: 13 ms, proving 5.6 times slower, and a rewrite of the circuits.

**Limits.** One machine, an Apple M3, not the Raspberry Pi 5 reference of the benchmark document. The layer measurement of section 1 is a model built from the same primitives, not the node code, and it leaves out the Proof of Quota; section 4 measures the node code. Sizes are given against the 19,313-byte message of the specification today; the timings of sections 1 and 2 were taken on the 18,878-byte message of an earlier revision. No proof system was measured. The LM-OTS and FN-DSA libraries are pre-release. Section 3 rests on an assumption that no public source confirms.

## What the specification fixes

Read from `logos-lips`, branch `tl/rollup_channels` at `4552a381`. The message size on `master` (`9d1e928d`) is 19,313 bytes.

| | | Source |
| --- | --- | --- |
| Message size | 18,878 bytes at `4552a381`, 19,313 bytes on `master` | `blend-protocol.md` |
| Layer signing key | "a one-time signature key", bound by the Proof of Quota as two 16-byte parts | `proof-of-quota.md`, Step 6 |
| Key use | "Each key is used for a single encapsulation of a message" | `blend-protocol.md` |
| Signature covers | the private header and the payload | `message-encapsulation.md`, `signing_body` |
| Layer key | X25519 between the one-time key and the node key, both converted from Ed25519 | `message-encapsulation.md` |

The counts per message are the ones of the candidate document: 3 key exchanges (one per blending header) and 4 signatures with 4 public keys (the public header and 3 blending headers).

The candidate document sizes everything against a message of 36,039 bytes. The specification has since moved to 19,313 bytes, so its percentages are roughly half of what they are now.

## Setup

| | |
| --- | --- |
| Machine | Apple M3, macOS 26.6.2, one thread, no core pinning |
| Toolchain | rustc 1.93.0, release, `lto = true`, `codegen-units = 1`, no target flags |
| Key exchange | `x25519-dalek` 2.0.1, `ml-kem` 0.2.3 |
| Signatures | `ed25519-dalek` 2.2.0, `ml-dsa` 0.1.2, `slh-dsa` 0.2.0, `fn-dsa` 0.4.0, `lms-signature` 0.1.0-rc.2 |
| Symmetric | `blake2` 0.10.6, `chacha20` 0.9.1 |
| Timing | median and 99th percentile of N runs after a warm-up; N is 2,000 to 5,000, and 10 to 30 for SLH-DSA key generation and signing |

The layer run was repeated three times, the signature run twice. Medians of key generation and signing agree within 2% between runs, medians of verification within 6%.

## 1. One layer with a hybrid KEM

Section 4 repeats this measurement in the node code, with X-Wing in place of the combiner below and with newer libraries. The model below runs on the 18,878-byte message of `tl/rollup_channels`.

The model: the receiver verifies the Ed25519 signature over the message, converts the key and computes the X25519 secret, derives a key with BLAKE2b and applies ChaCha20 to the message. The hybrid adds one ML-KEM-768 decapsulation, feeds both secrets, the ciphertext and both public keys to the hash, and the message is 3 × 1,088 bytes longer. The sender does the same for three layers, with key generation and signing.

| | Today | Hybrid | Difference |
| --- | ---: | ---: | ---: |
| Receiver, one layer | 192 µs | 256 µs | +64 µs (+33%) |
| Sender, three layers | 667 µs | 855 µs | +188 µs (+28%) |
| Message | 18,878 B | 22,142 B | +3,264 B (+17%) |

Parts, alone: Ed25519 verification over 18,878 bytes 90 µs, X25519 with the key conversion 48 µs, ML-KEM-768 encapsulation 36 µs and decapsulation 45 µs, ChaCha20 over the message 54 µs.

The candidate document counts +3,168 bytes because it replaces the 32-byte key of each layer by the ciphertext. In the hybrid the key stays, and it is the signing key in any case, so the full 1,088 bytes are added per layer.

The node also verifies a Groth16 proof per layer, which this model leaves out. The difference in the table is therefore an upper bound on the relative cost.

## 2. A signature for a key that signs once

One fresh key signs one 18,878-byte message. "4 layers" is four public keys and four signatures. "Sender" is four key generations and four signatures, by medians.

| Scheme | Public key | Signature | 4 layers | Key generation | Sign (median / p99) | Verify | Sender |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Ed25519 (today) | 32 B | 64 B | 384 B | 17 µs | 103 / 152 µs | 90 µs | 0.48 ms |
| ML-DSA-44 | 1,312 B | 2,420 B | 14,928 B | 148 µs | 0.40 / 2.0 ms | 93 µs | 2.2 ms |
| ML-DSA-65 | 1,952 B | 3,309 B | 21,044 B | 250 µs | 0.70 / 3.8 ms | 119 µs | 3.8 ms |
| ML-DSA-87 | 2,592 B | 4,627 B | 28,876 B | 346 µs | 0.77 / 4.0 ms | 161 µs | 4.5 ms |
| FN-DSA-512 | 897 B | 666 B | 6,252 B | 4.6 ms (p99 10 ms) | 0.29 / 0.47 ms | 118 µs | 19.6 ms |
| FN-DSA-1024 | 1,793 B | 1,280 B | 12,292 B | 19 ms (p99 76 ms) | 0.48 / 0.76 ms | 144 µs | 78 ms |
| SLH-DSA-SHA2-128f | 32 B | 17,088 B | 68,480 B | 0.26 ms | 6.0 ms | 397 µs | 25 ms |
| SLH-DSA-SHA2-128s | 32 B | 7,856 B | 31,552 B | 16 ms | 128 ms | 147 µs | 576 ms |
| SLH-DSA-SHA2-192f | 48 B | 35,664 B | 142,848 B | 0.39 ms | 11 ms | 629 µs | 45 ms |
| SLH-DSA-SHA2-192s | 48 B | 16,224 B | 65,088 B | 25 ms | 253 ms | 248 µs | 1.1 s |
| LM-OTS, SHA-256, W=4 | 56 B | 2,180 B | 8,944 B | 60 µs | 43 / 66 µs | 47 µs | 0.41 ms |
| LM-OTS, SHA-256, W=8 | 56 B | 1,124 B | 4,720 B | 0.51 ms | 0.26 / 0.34 ms | 0.27 ms | 3.1 ms |

The SHAKE sets of SLH-DSA are in the result files. They are about four times slower than the SHA-2 sets in this library.

The message with X-Wing (22,673 bytes, section 4) and then the signature change, against the 19,313 bytes of today.

| Scheme | Message | Against today |
| --- | ---: | ---: |
| LM-OTS W=8 | 27,009 B | 1.40× |
| FN-DSA-512 | 28,541 B | 1.48× |
| LM-OTS W=4 | 31,233 B | 1.62× |
| ML-DSA-44 | 37,217 B | 1.93× |
| ML-DSA-65 | 43,333 B | 2.24× |
| SLH-DSA-SHA2-128s | 53,841 B | 2.79× |
| SLH-DSA-SHA2-128f | 90,769 B | 4.70× |

### Reading

- **SLH-DSA.** Its size and signing time pay for a tree of 2^64 signatures per key. A key that signs once uses none of it. It suits keys that sign rarely and are verified often: the public key is 32 bytes and verification is 147 µs for the 128s set.
- **FN-DSA.** Verification and signature size are the best of the lattice schemes. Key generation is 4.6 ms with a 99th percentile of 10 ms, and four are needed per message. For a long-lived key this cost is paid once. The library signs with floating-point arithmetic: native on this machine, and an emulation elsewhere that it describes as a best effort at constant time.
- **ML-DSA.** The only final lattice signature standard. Signing has a 99th percentile five times its median, from rejection sampling. Signing is deterministic in this library, so the benchmark changes the message on every run; the first signature run did not, and is not kept.
- **LM-OTS.** The one-time signature inside LMS (RFC 8554, approved by NIST SP 800-208 as part of LMS). Signing two messages with one key breaks that key: the two signatures let an observer forge others, where a reused Ed25519 key only links two messages. The specification already gives each key one message, and with this scheme an implementation has to keep that rule. The node generates leader proofs ahead of use, each with a fresh key, and holds them in a buffer (`blend/provers`), so a restart must not bring a used key back. The public key is a 32-byte hash plus 24 bytes of identifier that a protocol could fix.
- **Binding to the Proof of Quota.** The proof binds a 32-byte key. A hash-based public key fits as it is. An ML-DSA or FN-DSA key would be bound by its hash. This is my reading of the circuit input, not something the specification states.

## 3. Larger curves

### What the advisory says

The NSA advisory ["Immediate Actions to Push Toward Post-Quantum"](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF) (PP-26-4956, December 2026) names no broken algorithm. Its inventory step asks to check for "algorithms not approved in CNSA 2.0 or CNSA 1.0 (e.g., DSA, elliptic curves other than P-384 or P-521 for ECDH or ECDSA, EdDSA, deprecated Diffie-Hellman groups, pairing-based cryptography)". Its interim suite is CNSA 1.0: ECDH and ECDSA on P-384, RSA and Diffie-Hellman at 3072 bits, SHA-384. Its target suite is CNSA 2.0: ML-KEM-1024, ML-DSA-87, AES-256, SHA-384 or SHA-512, and LMS or XMSS for signing firmware and software. A hybrid key exchange is allowed.

The [joint statement of OpenAI and Anthropic](https://openai.com/index/joint-statement-recent-advances-cryptography/) of 5 December 2026 says of weaknesses found in some widely used cryptography that they "are in the underlying mathematics and have always existed", that NIST's post-quantum standards are not affected, and names no algorithm.

The list above is what the approved suites exclude, so by itself it does not say that 256-bit curves are weak.

On 6 December 2026 the Ethereum Foundation ([Justin Drake and Antonio Sanso](https://blog.ethereum.org/2026/12/06/bn254-security-warning)) wrote that "BN254 should now be treated as insecure, including against classical, non-quantum attackers", and that "Ethereum L1 is not at risk". The post gives no attack, no cost and no security level, and does not mention BLS12-381.

That leaves two readings, and this section costs both:

- **A, the subgroup.** Curves with a subgroup of about 256 bits are weaker than believed. BLS12-381 has a 255-bit subgroup and does not help.
- **B, BN254 itself.** The weakness is on the side where BN254 was already weakest, its extension field. The warning names BN254 only and says that Ethereum L1 is not at risk, and the validators of Ethereum sign on BLS12-381, which fits B better. This is my inference.

Vitalik Buterin's [thread on X](https://x.com/VitalikButerin/status/2129619575419617493) of the same day leans to A. He passes on unconfirmed word that elliptic curve discrete logarithms have become cheaper, perhaps O(n^(1/3)) or L[1/2] with very high constant factors. As quoted in the press, he calls BLS12-381 "no longer comfortably safe" ([The Block](https://www.theblock.co/news/defi/2026-12-06-vitalik-buterin-says-cryptography-behind-ethereums-validators-is-no-longer-comfortably-safe-450816)) and puts BN254 at "only ~78 bits of security" without any new attack ([Unchained](https://unchainedcrypto.com/ethereum-foundation-tells-tornado-cash-users-to-exit-says-bn254-is-unsafe/)), where this report uses the published estimates of about 100. None of this is published work.

### Proof system

A pairing curve has two margins: the order r of the subgroup that holds the proof elements, and the extension field, attacked by the number field sieve. The second is why BN254 is rated at about 100 bits. A weakness of 256-bit curves concerns the first.

Groth16 with arkworks 0.5, a circuit of 20,000 constraints and 9 public inputs (the Proof of Leadership has 20,460 and 9), one thread, median of three runs:

| Curve | Subgroup r | Base field | Proof | Verification key | Prove | Verify |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| BN254 (today) | 254 bits | 254 bits | 128 B | 552 B | 0.32 s | 2.3 ms |
| BLS12-381 | 255 bits | 381 bits | 192 B | 824 B | 0.53 s | 3.0 ms |
| BLS12-377 | 253 bits | 377 bits | 192 B | 824 B | 0.54 s | 2.9 ms |
| BW6-761 | 377 bits | 761 bits | 288 B | 1,352 B | 1.77 s | 13.1 ms |
| MNT4-753 | 753 bits | 753 bits | 380 B | 1,623 B | 5.82 s | 27.6 ms |
| MNT6-753 | 753 bits | 753 bits | 475 B | 1,908 B | 8.31 s | 35.8 ms |

The node proves with rapidsnark, which is faster than arkworks, so the ratios matter and not the times. Proving times vary by up to 10% between runs.

- BLS12-381 raises the extension field margin (about 126 bits in the [IETF draft](https://www.ietf.org/archive/id/draft-irtf-cfrg-pairing-friendly-curves-08.html)) and leaves the subgroup at 255 bits. It answers reading B and not reading A. circom and snarkjs support it, so the circuits toolchain stays, at 192-byte proofs and 1.7 times the proving time.
- BW6-761 answers reading A: a 377-bit subgroup, at 5.6 times the proving time and 5.8 times the verification time of BN254.
- If the cost of a discrete logarithm were the cube root of r instead of the square root, the first guess in the post above, the subgroups would stand at about 85 bits for BN254, BLS12-381 and Ed25519, 126 bits for BW6-761, 128 bits for P-384 and 174 bits for P-521. This is arithmetic on a rumour and leaves out the extension field. Under a subexponential cost a larger curve gains less, and no figure can be given without the constants.
- Every curve other than BN254, BLS12-381 included, has another scalar field. The Poseidon2 instance, every ZK key, commitment, nullifier and Merkle root, the lottery constants, the circuits and the trusted setup change with it. That is the list of a move to a hash-based proof.
- circom 2.x accepts `bn128`, `bls12381`, `goldilocks`, `grumpkin`, `pallas`, `vesta` and `secq256r1` as fields, so BLS12-381 can be targeted with the present circuits toolchain and the curves with a larger subgroup cannot. arkworks has BW6-761 and the MNT curves, gnark has BW6-761.
- BN462 (r of 462 bits), BLS24-509 (409 bits) and BLS48-581 (518 bits) have no arkworks crate and are not measured. The first and last sizes are computed from the parameters in the IETF draft.

### Signatures

Same message as section 2, median of 2,000 runs (500 for P-521), pure Rust `p384` and `p521` 0.13:

| Scheme | Public key | Signature | Key generation | Sign | Verify |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ed25519 (today) | 32 B | 64 B | 17 µs | 102 µs | 90 µs |
| ECDSA P-384 | 49 B | 96 B | 476 µs | 566 µs | 994 µs |
| ECDSA P-521 | 67 B | 132 B | 772 µs | 894 µs | 1,417 µs |
| ML-DSA-44 (section 2) | 1,312 B | 2,420 B | 148 µs | 402 µs | 93 µs |
| ML-DSA-87 (section 2) | 2,592 B | 4,627 B | 346 µs | 767 µs | 161 µs |

- A larger curve buys small signatures and nothing against a quantum computer. ML-DSA verifies faster than P-384 in these libraries and is the end state.
- `rustls` 0.23.46 has P-384 as a key exchange group and no hybrid of it with ML-KEM. Its hybrids are X25519MLKEM768 and SECP256R1MLKEM768. The key types of `libp2p-identity` 0.2.14 are Ed25519, RSA, secp256k1 and ECDSA.
- For key exchange the hybrid with ML-KEM already carries the security if X25519 is weak.

## 4. The classical side of the hybrid KEM

Measurements, 2026-12-11.

**Question.** Section 3 costs the case that 256-bit curves are weaker than believed. For the layer key of Blend the hybrid with ML-KEM already carries the security in that case, and a larger curve restores the second leg. What does it cost, in the key encapsulation alone and in the message path of the node?

### Candidates

Each candidate is one Diffie-Hellman group and one ML-KEM parameter set, combined as the CG framework of [draft-irtf-cfrg-concrete-hybrid-kems-03](https://datatracker.ietf.org/doc/draft-irtf-cfrg-concrete-hybrid-kems/) does: `ss = SHA3-256(ss_PQ || ss_T || ct_T || ek_T || label)`. The ciphertext is the ML-KEM ciphertext followed by a fresh public key of the group. P-384 and P-521 points are uncompressed, as that draft encodes them. A message is the 19,313 bytes of the Blend specification plus three ciphertexts.

| Hybrid | In the draft | Encapsulation key | Ciphertext | Message |
| --- | --- | ---: | ---: | ---: |
| X25519 + ML-KEM-768 | MLKEM768-X25519, identical to X-Wing | 1,216 B | 1,120 B | 22,673 B (+17.4%) |
| X448 + ML-KEM-768 | no | 1,240 B | 1,144 B | 22,745 B (+17.8%) |
| P-384 + ML-KEM-768 | no | 1,281 B | 1,185 B | 22,868 B (+18.4%) |
| P-384 + ML-KEM-1024 | MLKEM1024-P384 | 1,665 B | 1,665 B | 24,308 B (+25.9%) |
| P-521 + ML-KEM-1024 | no | 1,701 B | 1,701 B | 24,416 B (+26.4%) |

The draft pairs P-384 with ML-KEM-1024 only. The third row keeps ML-KEM-768 to separate the cost of the curve from the cost of the parameter set.

### Setup

| | |
| --- | --- |
| Machine | Apple M3, one thread, no core pinning |
| Mechanism alone | `bench/kem`, rustc 1.93.0, release, `lto = true`, `codegen-units = 1`; median of 2,000 runs (500 for P-521 with RustCrypto), two runs |
| RustCrypto | `ml-kem` 0.3.7 and 0.3.4, `x25519-dalek` 3.0.0, `p384` 0.14.0, `p521` 0.14.1, `x448` 0.14.0-pre.12, `x-wing` 0.1.1 |
| AWS-LC | `aws-lc-rs` 1.19.0 (`aws-lc-sys` 0.47.0). Its key agreement has no X448. |
| Node | `logos-blockchain` master at `9f3d3b1e`, crate `blend/message`, with `bench/node-layer/kem.patch`; rustc 1.100.0, the `bench` profile of the workspace (fat LTO); `divan`, median of 1,000 samples (40 samples of 256 iterations for the attempt), two runs |

The decapsulation key is held expanded, except in the rows named `x-wing` crate.

### The mechanism alone

Median, µs.

| | RustCrypto | AWS-LC |
| --- | ---: | ---: |
| X25519, shared secret | 44 | 27 |
| X448, shared secret | 488 | |
| P-384, shared secret | 800 | 154 |
| P-521, shared secret | 612 | 233 |
| ML-KEM-768, decapsulate | 13 (65 with 0.3.4) | 14 |
| ML-KEM-1024, decapsulate | 17 (93 with 0.3.4) | 21 |

| Hybrid, encapsulate / decapsulate | RustCrypto | AWS-LC |
| --- | ---: | ---: |
| X25519 + ML-KEM-768 | 82 / 57 | 53 / 42 |
| X448 + ML-KEM-768 | 991 / 501 | |
| P-384 + ML-KEM-768 | 1,007 / 808 | 228 / 169 |
| P-384 + ML-KEM-1024 | 1,017 / 819 | 235 / 176 |
| P-521 + ML-KEM-1024 | 797 / 615 | 345 / 255 |

- `ml-kem` 0.3.5 to 0.3.7 were published on 8 and 9 December 2026. Decapsulation is five times faster in 0.3.7 than in 0.3.4. With 0.3.4 the X25519 hybrid takes 112 / 109 µs.
- The `x-wing` crate takes 68 µs to encapsulate and 92 µs to decapsulate (111 and 170 µs with `ml-kem` 0.3.4). It keeps the 32-byte key and expands it on every decapsulation, an ML-KEM key generation and an X25519 public key each time.
- `x-wing` 0.1.1 states revision 06 of the X-Wing draft. It reproduces the first test vector of revision 11.
- In the RustCrypto crates P-521 is faster than P-384, and `x448` is a pre-release.

### The message path of the node

The patch adds the ciphertext as the last field of the blending header, derives the layer key from the shared secret and the one-time key, and leaves the ciphertext of the first blending header out of the layer's encryption, as [logos-lips#594](https://github.com/logos-co/logos-lips/pull/594) specifies. One candidate is compiled in at a time. The fixture is a message of three layers with a payload body of 18,187 bytes, three Proofs of Quota generated by the prover of the node, and the Proofs of Selection that follow from them. All checks run with the verifier of the node.

- **Public header**: the signature and the Proof of Quota of the public header. Every node, every novel message.
- **Attempt**: decapsulation by a node that is not the receiver, which every node does on every novel message. It ends where the wrongly decrypted header stops parsing, so it is averaged over 256 node keys.
- **Last layer**: decapsulation by the receiver of the innermost layer.
- **Sender**: three encapsulations and the message built from them, without proof generation.

Median, µs, mean of two runs. `ml-kem` is 0.3.4 in the RustCrypto rows: the workspace does not resolve a crate published in the last three days.

| | Message | KEM encapsulate | KEM decapsulate | Attempt | Last layer | Sender |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| master (X25519 between converted keys) | 19,313 B | | 48 | 56 | 187 | 604 |
| X-Wing, AWS-LC | 22,673 B | 53 | 41 | 55 | 196 | 686 |
| X-Wing, RustCrypto | 22,673 B | 111 | 110 | 126 | 267 | 868 |
| X-Wing, `x-wing` crate | 22,673 B | 109 | 169 | 188 | 322 | 862 |
| P-384 + ML-KEM-768, AWS-LC | 22,868 B | 228 | 169 | 184 | 324 | 1,222 |
| P-384 + ML-KEM-1024, AWS-LC | 24,308 B | 236 | 176 | 193 | 337 | 1,268 |
| P-384 + ML-KEM-768, RustCrypto | 22,868 B | 1,654 | 869 | 892 | 1,022 | 5,502 |
| P-384 + ML-KEM-1024, RustCrypto | 24,308 B | 1,675 | 898 | 924 | 1,058 | 5,611 |

The public header takes 1.64 ms, the median of the sixteen runs, which range from 1.57 to 1.94 ms. Decapsulation by the receiver of an outer layer verifies the Proof of Quota of the next header and takes 1.8 to 2.7 ms. Both are set by the Groth16 verification and vary by up to 15% between two runs of one build. The other columns agree within 2%.

At the 124 messages a node reads in a round, if all are novel:

| | Public header | Attempt | Sum |
| --- | ---: | ---: | ---: |
| master | 203 ms | 7 ms | 210 ms |
| X-Wing, AWS-LC | 203 ms | 7 ms | 210 ms |
| X-Wing, RustCrypto | 203 ms | 16 ms | 219 ms |
| X-Wing, `x-wing` crate | 203 ms | 23 ms | 226 ms |
| P-384 + ML-KEM-1024, AWS-LC | 203 ms | 24 ms | 227 ms |
| P-384 + ML-KEM-1024, RustCrypto | 203 ms | 115 ms | 318 ms |

### Reading

- The Proof of Quota sets the cost of a message at a node. The attempt to decapsulate is 3% of it today.
- X-Wing costs a node nothing with AWS-LC. With the `x-wing` crate and the `ml-kem` release the workspace resolves today, the attempt takes 0.13 ms more and the sender's three layers 0.26 ms more.
- P-384 with ML-KEM-1024 costs a node 0.14 ms more per message with AWS-LC, 8% more work in a round. With the RustCrypto crates it costs 0.87 ms more, 51% more work in a round. The workspace builds `p384` without its default features, which include the precomputed tables: an encapsulation takes 1.65 ms there against 1.0 ms in the standalone build.
- ML-KEM-1024 in place of ML-KEM-768 adds 9 µs and 1,440 bytes per message. The curve sets the time, the parameter set sets the size.
- With P-384 the library is a protocol-level choice: the node has to take the curve from AWS-LC, or accept the RustCrypto figures. With X25519 either works.
- A node that uses the `x-wing` crate pays the key expansion on every message. Holding the expanded key takes a third off the attempt.

### Limits

- One machine. The Raspberry Pi 5 run is not done.
- Node master encrypts each blending header with its own cipher. The single key stream of [logos-lips#578](https://github.com/logos-co/logos-lips/pull/578) is not in it.
- The hybrids other than the `x-wing` crate are composed in the benchmark from the two components. They are checked against themselves only, not against test vectors, and the labels of the two that are not in the draft are placeholders.
- The patch is a benchmark, not an implementation: the seven golden encodings of the crate that contain a blending header are not regenerated and fail, the other 42 tests pass for every candidate, and the crates that depend on `blend/message` are not updated.
- The patch unwraps the result of the key agreement, and on decapsulation the point comes from the sender. `aws-lc-rs` 1.19.0 returns an error for an X25519 point of small order and for 97 bytes that are not a P-384 point, and the RustCrypto P-384 path unwraps the decoding of the point, so a crafted ciphertext stops a node built from the patch. `x25519-dalek` 3.0.0 returns the all-zero value for the same X25519 points. logos-lips#594 rejects such keys and ciphertexts.
- The standalone benchmark uses crates published within the last three days (`ml-kem` 0.3.7, `ecdsa` 0.17.1). The node workspace refuses them, and its figures are those of the older releases.
- Recipient anonymity is argued for X-Wing in logos-lips#594. The same argument has not been made for a hybrid with P-384.

## Standards, as of December 2026

- FIPS 203 (ML-KEM), FIPS 204 (ML-DSA) and FIPS 205 (SLH-DSA) are final.
- FIPS 206 (FN-DSA) is not final. I found no NIST page showing a public draft. `fn-dsa` 0.4.0 warns that its keys may not match the final standard.
- [NIST SP 800-230](https://csrc.nist.gov/pubs/sp/800/230/ipd), initial public draft of April 2026, adds six SLH-DSA sets limited to 2^24 signatures per key: signatures of 3,856, 7,752 and 14,944 bytes at categories 1, 3 and 5, with slower signing. No Rust library has them yet, so they are not measured here.
- HQC is absent from the benchmark document because `liboqs` 0.15.0 ships it disabled. I found no published draft of its standard.

## Not done

- A run on the Raspberry Pi 5 with a pinned core and the reference flags.
- The node benchmark with `ml-kem` 0.3.7, once the workspace resolves it.
- Test vectors of MLKEM1024-P384 against the composition of section 4.
- XMSS, and LMS with a small tree.
- A proof system for the Proof of Quota.
- The extension field margin of the MNT curves, Poseidon2 parameters for the larger fields, and whether a setup ceremony exists for BW6-761.

## Reproduce

```sh
cd bench/layer && cargo run --release
cd bench/signatures && cargo run --release
cd bench/curves && cargo run --release
cd bench/kem && cargo run --release
```

The node benchmark of section 4, in a checkout of `logos-blockchain` at `9f3d3b1e`:

```sh
git apply <this report>/bench/node-layer/kem.patch
cargo bench -p logos-blockchain-blend-message --bench layer
cargo bench -p logos-blockchain-blend-message --bench layer --no-default-features --features kem-aws-p384-mlkem1024
```

The features are `kem-xwing-crate` (default), `kem-xwing`, `kem-p384-mlkem768`, `kem-p384-mlkem1024`, `kem-aws-xwing`, `kem-aws-p384-mlkem768` and `kem-aws-p384-mlkem1024`. For the master row, copy `bench/node-layer/master-layer.rs` to `blend/message/benches/layer.rs` in an unpatched checkout and add the `[[bench]]` entry named `layer`. `bench/node-layer/table.py` prints the medians of the result files.

Outputs of the runs above are in `results/`.
