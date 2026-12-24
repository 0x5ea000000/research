# Prover D: protocol specification

Crate: `crates/prover-d` (`pq-prover-d`). Protocol string `logos-pq/prover-d/v1`, suite `bin-blake3`. **Status: research prototype. Its soundness and its zero knowledge are not proven, and §15 lists what is owed.**

Prover D proves the three statements of [`pq-statements.md`](pq-statements.md) (§6 to §8) with BLAKE3 in place of the arithmetic hashes. Each statement is a rank-1 constraint system over GF(2). It is proved over a binary field with the zero-knowledge reduction and the masked WHIR of ePrint 2026/391, the ones prover C uses over KoalaBear and Goldilocks (`pq-statements.md` §14).

This document specifies the proof format, the transcript and the verifier. Given the instance (§3), an independent implementation needs nothing else: `crates/prover-d/tests/common/independent.rs` is one, and the tests compare its verdicts with the crate's. The document also states what the prover must do for its proofs to be accepted and to hide the witness. **Where this document and the code disagree, the code is the source of truth.**

The constraints of each statement are not restated here. They are in `src/circuit/{pol,transfer,poq}.rs`, their layout is §3.1, and the instance digests of §3 pin them.

## 1. Notation and conventions

- Indices are **0-based** everywhere unless said otherwise. `n` is `log_half`; `nvar = n + 1`.
- `‖` is byte concatenation. `LE64(x)` is the 8-byte little-endian encoding of an integer, `LE32` the 4-byte one.
- A multilinear table over `m` variables is indexed by `b ∈ [0, 2^m)`, and **variable 0 is the most significant bit of `b`**. So `eq(r, b) = Π_{j<m} (r_j·b_j + (1 + r_j)(1 + b_j))` with `b_j = bit (m − 1 − j)` of `b`. Every sumcheck binds variable 0 first: binding variable 0 of a table `t` of length `2L` to `x` gives `t'[i] = t[i] + x·(t[i + L] + t[i])`.
- In characteristic 2, `+` and `−` are XOR.

## 2. Fields, encodings and codes

### 2.1 Fields

- **`K = GF(2^64) = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`.** An element is the `u64` of its coefficients: bit `v` is the coefficient of `x^v`. Encoding: `LE64` of that `u64` (8 bytes).
- **`EF = K[y]/(y^3 + y + 1)`, 192 bits.** An element is `c_0 + c_1·y + c_2·y²`, `c_i ∈ K`. Encoding: `LE64(c_0) ‖ LE64(c_1) ‖ LE64(c_2)` (24 bytes). Its GF(2)-coordinate `u ∈ [0, 192)` is bit `u mod 64` of `c_{⌊u/64⌋}`. `K` embeds in `EF` as `c_0`.
- Every bit string of the right width is an element, so decoding has no range check.
- `θ = (1, y, y²)`: an `EF` element `x` equals `Σ_c θ_c·x_c` over its `K` coordinates. A linear form `κ` on an `EF` element is the form `(κ·θ_0, κ·θ_1, κ·θ_2)` on its three `K` coordinates; call this `coord(κ)`, and apply it element-wise to vectors.

### 2.2 Reed–Solomon codes by the additive NTT

All codes share one basis of `K` over GF(2): `β_b = x^b` (the `K` element `1 << b`).
- `U_i = span{β_0, …, β_{i−1}}`; the domain of `2^m` points is `U_m`, and **point `q` is the `K` element whose `u64` is `q`**.
- `W_i(X) = Π_{u ∈ U_i} (X − u)`, computed by `W_0(X) = X`, `W_{i+1}(X) = W_i(X)·(W_i(X) + W_i(β_i))`.
- `X̂_i(X) = W_i(X) / W_i(β_i)`, and the novel basis `X_j(X) = Π_{i : bit i of j = 1} X̂_i(X)`, of degree `j`.
- A row of `R = 2^d` coefficients `a_0, …, a_{R−1}` is the polynomial `P(X) = Σ_j a_j·X_j(X)`. Its codeword on `2^m ≥ R` points is `(P(q))_{q < 2^m}`.
- `basis(z, d) = (X_j(z))_{j < 2^d}` for any `z ∈ EF`: start from `[1]` and, for `i = 0 … d − 1`, append `out[j]·X̂_i(z)` for every existing `j` (so index `j + 2^i` has bit `i` set). An `EF` row is encoded coordinate-wise.

The verifier needs only `basis(·, d)` at domain points and at the out-of-domain points. The prover additionally needs the encoder (any correct evaluation of `P` on the domain; the crate uses the LCH14 additive NTT).

## 3. The instance and its digest

An instance is a rank-1 constraint system over GF(2) on `z ∈ GF(2)^{2^{n+1}}`:
- **Layout of `z`.** The input half is `z[0] = 1`, `z[1 … num_public]` the public values, then zeros up to `2^n`. The witness half starts at `2^n`: the witness bits, then (prover only, §6) the ring-switching mask, then zeros.
- **Rows.** A list of `rows` entries, each three sorted lists of column indices into `z`: the non-zeros of `A[i]`, `B[i]`, `C[i]`. An entry may be empty (padding rows of the block layout, §3.1). Rows from `rows` up to `2^{n+1}` are zero. `(Az)_i ∘ (Bz)_i = (Cz)_i` must hold for every row.
- **Multilinear extension of a matrix.** `M̃(x, y) = Σ_{(i, c) : c ∈ M[i]} eq(x, i)·eq(y, c)` for `x, y ∈ EF^{nvar}`, both with the §1 bit order. (A column listed twice cancels.) The crate evaluates it through the block form of `src/circuit/blocks.rs`; any method giving the same value is valid.
- **`n`** is the least integer `≥ 6` such that `2^n ≥ max(64·(W + 256), 1 + num_public, ⌈rows/2⌉, 1)`, with **`W = ⌈num_witness / 64⌉` the packed witness length** (§6) and `rows` the length of the row list, padding included.

**R1CS digest**. BLAKE3 in `derive_key` mode with context **`"logos prover-d v0 r1cs digest"`** over

`LE64(n) ‖ LE64(num_public) ‖ LE64(num_witness) ‖ LE64(rows)` then, per row and per matrix `A, B, C` in order, `LE32(len) ‖ LE32(c_0) ‖ … ‖ LE32(c_{len−1})`.

| Statement | Statement identifier | `n` | Public bits | Witness bits | Digest |
|---|---|---:|---:|---:|---|
| PoL | `logos prover-d pol: proof of leadership, spec section 7` | 21 | 1,920 | 2,009,700 | `6992981659e0802ed253d63d1a05e6b9f278e422f8d353b61da871e950e88685` |
| ZKTransfer | `logos prover-d transfer: zkTransfer(4, 8, 40), spec section 6` | 22 | 3,468 | 2,327,979 | `c92c3ca19411c65bf320da2d1e0d01081c646c6bf8bc5fa6ce6f6031ba217c6a` |
| PoQ | `logos prover-d poq: proof of quota, spec section 8` | 21 | 1,980 | 1,776,940 | `fe28bc7044aa1b6053075b29aed28b68602b2501885e6f5c1adcbe65c9d586ed` |
| Tracer (tests) | `logos prover-d tracer: blake3 64-byte preimage` | 15 | 256 | — | not pinned |

The tracer is a test statement in plain allocation order (`Instance::from_r1cs`); its dimensions are not pinned.

### 3.1 Block layout of PoL, ZKTransfer and PoQ

For these three statements the witness columns and the rows are not in the circuit's allocation and constraint order but in the block layout of `src/circuit/blocks.rs` (`Layout::of`):
- **Block types** (`blake3`, `merkle-node`) are taken in the order of their first recorded copy. A type's own variables per copy split into power-of-two groups by the binary decomposition of their count, largest first.
- **Columns.** All (type, group) regions are stably sorted by group size, largest first; within a region the copies are stacked in copy order, each group aligned to its size. Every other non-public variable follows, in variable order. This is the witness order of `z`'s witness half.
- **Rows.** Types are stably sorted by `log_rows = ⌈log2(rows per copy)⌉`, largest first; copy `c` of a type occupies the aligned row block `(row >> log_rows) + c`, and `row` advances by `copies << log_rows`. The constraints outside every block (the glue) follow, in constraint order. The rows of a block past its copy's constraints are empty, and so is any gap; they count in the instance's `rows`.

The verifier may evaluate `M̃` from the expanded row list or from the block form; both give the same value.

### 3.2 Public values and byte inputs

Every statement has 32 bytes of **byte inputs** (`msg`; for PoQ `k_part_one ‖ k_part_two`, 16 bytes each), bound by the transcript only. Public values are bits; a byte string contributes its bytes in order, each least significant bit first, and an integer is its little-endian bytes. In order:

| Statement | Public values (bits) |
|---|---|
| PoL (1,920) | `slot` (8 B LE), `epoch_nonce`, `t0`, `t1`, `eligible_aged`, `eligible_latest` (32 B each), `reward_value` (8 B LE), then the outputs `entropy_contribution`, `reward_commitment` (32 B each) |
| ZKTransfer (3,468) | `inputs_active` (4 single bits), `outputs_active` (8 single bits), `tx_cm_root` (32 B), then the 4 nullifiers and 8 commitments (32 B each), `excess_value` (16 B LE) |
| PoQ (1,980) | `core_quota`, `leader_quota`, `pow_quota` (20 bits each, least significant first), `core_root`, `pol_epoch_nonce`, `pol_t0`, `pol_t1` (32 B each), `pol_window_first_slot`, `pol_window_last_slot` (8 B LE each), `pol_eligible_aged`, `pow_blend_difficulty`, then the output `key_nullifier` (32 B each) |

## 4. Configuration

A configuration is `salt_elems` and a list of stages, each `(k_i, log_inv_rate_i, t_i, pow_i)`: rows folded `2^{k_i}`, blowup `2^{log_inv_rate_i}`, queries `t_i`, grinding bits `pow_i`. **The verifier accepts only the named sets below, on an instance of the matching `n`,** and builds the configuration from the statement and the set's name, never from the proof. All named sets have `salt_elems = 3`.

| Set | `n` | Stages `(k, log2 1/rate, t, pow)` |
|---|---:|---|
| `pol/proven-udr` | 21 | (5, 3, 126, 16) |
| `pol/proven-jb` | 21 | (6, 7, 31, 14) |
| `pol/conjectured` | 21 | (5, 7, 15, 11), (3, 7, 15, 13) |
| `transfer/proven-udr` | 22 | (5, 3, 127, 16) |
| `transfer/proven-jb` | 22 | (5, 7, 31, 16), (3, 7, 33, 14) |
| `transfer/conjectured` | 22 | (5, 7, 15, 14), (3, 7, 15, 16) |
| `poq/proven-udr` | 21 | (5, 4, 124, 16) |
| `poq/proven-jb` | 21 | (6, 7, 34, 15) |
| `poq/conjectured` | 21 | (5, 7, 16, 16), (3, 7, 15, 11) |
| `tracer/proven-udr` | 15 | (2, 2, 147, 16) |
| `tracer/proven-jb` | 15 | (3, 7, 30, 16) |
| `tracer/conjectured` | 15 | (4, 7, 15, 13) |
| `pol-22/proven-udr` | 22 | (4, 3, 125, 16), (3, 3, 128, 16) |
| `pol-22/proven-jb` | 22 | (5, 6, 35, 15), (3, 6, 36, 16) |
| `pol-22/conjectured` | 22 | (5, 7, 15, 11), (4, 7, 15, 14) |

**Configuration list** (absorbed in the binding): `N` (the number of stages), `salt_elems`, then per stage `k_i, log_inv_rate_i, t_i, pow_i`, each as `LE64`.

### 4.1 Stage dimensions

Let `nvar = n + 1`, and the **first message length** `L_1 = W + 256 + 3·(3 + 7·(nvar + 1))` `K` coordinates: the packed witness with its mask (§6), then the auxiliary block (§5.1). For stage `i = 1 … N` (1-based here, `N` stages):

| Quantity | Stage 1 | Stage `i > 1` |
|---|---|---|
| Row element | `K` | `EF` |
| `p_i`, mask slots per row | 6 (`K` coordinates of two `EF`) | 2 (`EF`) |
| `D_i`, message coordinates per row | `max(1, ⌈L_1 / 2^{k_1}⌉)` | `⌈(used_{i−1} + 1) / 2^{k_i}⌉` |
| `used_i` | `t_i + p_i + D_i` | same |
| `log_row_i` (`R_i = 2^{log_row_i}`) | `⌈log2 used_i⌉` | same |
| `log_domain_i` (`m_i = 2^{log_domain_i}`) | `log_row_i + log_inv_rate_i` | same |
| `pad_{i−1}` | | `2^{k_i}·D_i − used_{i−1}` (always `≥ 1`) |

A row of stage `i` holds, in novel-basis coefficients, positions `[0, t_i)` the seeds, `[t_i, t_i + p_i)` the mask slots, `[t_i + p_i, used_i)` the message, then zeros up to `R_i`. The flat message of stage `i` maps coordinate `f` to row `⌊f / D_i⌋`, position `t_i + p_i + (f mod D_i)`; positions past the flat message's end are zero. The real rate of stage `i` is `used_i / m_i`, not `R_i / m_i` or the nominal rate.

## 5. The transcript

### 5.1 Primitive

One BLAKE3 hasher in `derive_key` mode with context **`"logos prover-d v1 transcript"`**, fed a byte stream:
- **absorb(`b`)** appends `0x00 ‖ LE64(len(b)) ‖ b`;
- **squeeze(`L`)** appends `0x01`, then returns the first `L` bytes of the XOF output of the whole stream so far (marker included). The hasher keeps its state; the next squeeze starts again at XOF offset 0 of the longer stream.

Derived operations:
- **challenge** = squeeze(24) read as an `EF` element (§2.1).
- **indices(`t`, `m`)** = squeeze(`8t`), split into `t` chunks of 8 bytes; index `j` = `LE64⁻¹(chunk_j) & (2^m − 1)`. Indices are kept in draw order, duplicates included.
- **pow(`nonce`, `bits`)**: absorb(`LE64(nonce)`), then squeeze(32); it passes iff the first `bits` bits of the output are zero, reading byte 0 first and each byte from its most significant bit. A site with `pow_i = 0` still absorbs a nonce and squeezes; every nonce passes. The honest prover sends the least passing nonce.
- **Message grouping**: every prover message below is absorbed as **one** absorb call over the concatenation of its elements' encodings: a whole round's coefficients, `v_A ‖ v_B ‖ v_C`, all 64 columns of `ŝ`, the whole disclosed row. A single element (`µ̃`, `y_i`, `μ_⋆`) is an absorb of 24 bytes; a root an absorb of 32 bytes.

### 5.2 Binding

Before anything else, seven absorbs, in this order:

1. the statement identifier (UTF-8, §3);
2. the suite, `bin-blake3`;
3. the protocol string, `logos-pq/prover-d/v1`;
4. the configuration list (§4), `8·(2 + 4N)` bytes;
5. the R1CS digest (32 bytes);
6. the byte inputs (32 bytes);
7. the public values, **one byte (0 or 1) per bit**.

### 5.3 Order of everything

| Step | Absorb (prover message) | Squeeze |
|---|---|---|
| 0 | the seven binding items | |
| 1 | root of oracle 1 | |
| 2 | `µ̃` | `ε`, then `β_0, …, β_{nvar−1}` (one challenge each) |
| 3, for `j < nvar` | outer round `j`: `h_0 ‖ h_2 ‖ h_3 ‖ h_4 ‖ h_5` | `α_j`; for `j = nvar − 1` resampled (§7) |
| 4 | `v_A ‖ v_B ‖ v_C` | `ρ` |
| 5 | `µ̃_in` | `ε_in` |
| 6, for `j < nvar` | inner round `j`: `h_0 ‖ h_2` | `r_j` |
| 7 | `ŝ_0 ‖ … ‖ ŝ_63` | `ρ_rs`, then `λ` |
| 8, per stage `i` | `µ̃_i` | `ε_i` |
| 8a, per round `j < k_i` | `h_0 ‖ h_2` | `γ_{i,j}` |
| 9, stage `i < N` | root of oracle `i + 1` | `z_i` (resampled), then `β_i` (a vector of `pad_i` challenges, resampled as a whole; §7) |
| 9a | `y_i` | |
| 9b | pow: `LE64(nonce_i)` | 32 bytes, checked against `pow_i` |
| 9c | | indices(`t_i`, `log_domain_i`), then `ρ_i` |
| 10, stage `N` | `μ_⋆` | `γ_⋆` |
| 10a | disclosed row `d_0 ‖ … ‖ d_{used_N − 1}` | |
| 10b | pow: `LE64(nonce_N)` | 32 bytes, checked against `pow_N` |
| 10c | | indices(`t_N`, `log_domain_N`) |

## 6. Packing and ring switching

- **Packed witness** `w'_i = Σ_{v<64} z[2^n + 64i + v]·x^v ∈ K` for `i < W + 256`, **`W = ⌈num_witness/64⌉`**. Elements `[W, W + 256)` are the **ring-switching mask**: 256 uniform `K` elements (16,384 uniform bits) written into the witness half at `z[2^n + 64W …]`, read by no constraint. The prover runs the reduction on `z` with the mask in place. The configuration is refused unless `n ≥ 6` and `W + 256 ≤ 2^{n−6}`.
- Split `r' = (r_1, …, r_n)` (the inner challenges without `r_0`) as `r_hi = (r_1, …, r_{n−6})` and `r_lo = (r_{n−5}, …, r_n)`, the last 6.
- **`ŝ_v = Σ_i eq(r_hi, i)·bit_v(w'_i) ∈ EF`** for `v < 64`; the prover sends `ŝ = (ŝ_0, …, ŝ_63)`.
- **Column check**: `w̃(r') = Σ_{v<64} eq(r_lo, v)·ŝ_v`. It is never sent separately.
- **Rows**: `ŝ'_u ∈ K` for `u < 192` has bit `v` equal to GF(2)-coordinate `u` of `ŝ_v`. **Batched value** `μ_rs = Σ_{u<192} ρ_rs^u·ŝ'_u`.
- **Form** `A_i = Σ_{u<192} ρ_rs^u·[coordinate u of eq(r_hi, i)]` for `i < W + 256`; honestly `⟨A, w'⟩ = μ_rs`.
- **Input half**: `ṽ(r') = Σ_{i ≤ num_public} eq(r', i)·z[i]` (the constant and the public values).
- **`z̃(r) = (1 + r_0)·ṽ(r') + r_0·w̃(r')`.**

## 7. Resampling and restarts

A resampled challenge is drawn at most **8** times (`MAX_DRAWS`); each draw is a full squeeze.

| Challenge | Accepted when | Ninth draw needed |
|---|---|---|
| `α_{nvar−1}` | `∉ {0, 1}` | verifier: `OutOfDraws`; prover: restart |
| `z_i`, `i < N` | `∉ K`, i.e. coordinate 1 or 2 non-zero | verifier: `Stages(OutOfDraws)`; prover: restart |
| `β_i`, `i < N` | the whole vector of `pad_i` challenges has some non-zero coordinate; otherwise the **whole vector** is redrawn (`pad_i` new squeezes). `z_i` is drawn first. | verifier: `Stages(OutOfDraws)`; prover: restart |
| span event (prover only) | `eq(r_hi, i)` for `i ∈ [W, W + 256)` span `EF` over GF(2), tested right after `ŝ` is absorbed | prover: restart |

**Attempt cap.** The prover makes at most **8 attempts** (`MAX_ATTEMPTS`), each with fresh randomness (§11); after the eighth restart it returns `TooManyRetries`. All restart events depend on public challenges only.

## 8. The R1CS reduction

### 8.1 Masks

A **mask tuple** for `k` variables and `E` terms is `σ_{j,e} ∈ EF`, `j = 0 … k`, `e < E`, ordered `(j, e)`. It defines

`ŝ_e(X_0, …, X_{k−1}) = Σ_{j=0}^{k} σ_{j,e}·X_j·X_{j+1}···X_{k−1}` (for `j = k` the empty product 1),

and `U = Σ_e ŝ_e·pow_e` with `pow_0 = 1`, `pow_e = Σ_u X_u^e` (CFW26 Definition 6.1). Its **linear form at `x`** is the vector with entry `(j, e)` equal to `pow_e(x)·x_j···x_{k−1}`, so `U(x) = ⟨form(x), σ⟩`. The verifier never needs `U` on the cube.

The reduction's masks are `ξ̄ = (ξ̄_A, ξ̄_B, ξ̄_C) ∈ EF^3`, the outer mask `ξ` (`k = nvar`, `E = 5`) and the inner mask `σ_in` (`k = nvar`, `E = 2`). The **auxiliary block** is their `K` coordinates in the order `ξ̄`, `ξ`, `σ_in`, each element as `c_0, c_1, c_2`: `3·(3 + 7·(nvar + 1))` coordinates. It follows the packed witness in oracle 1's flat message.

### 8.2 Round messages

A round polynomial `h(X) = Σ_e h_e X^e` is sent without `h_1`. From the round's target `T`, `h(0) + h(1) = T` gives **`h_1 = T + h_2 + … + h_d`**, and the next target is `h(x)` at the round's challenge `x`. No round is checked; every check is consumed into a later claim.

### 8.3 Outer zerocheck

Start target `µ̃` (sent). `F̂_M(X) = M̃z(X) + ξ̄_M·(X_{nvar−1}² + X_{nvar−1})` for `M ∈ {A, B, C}`. The prover runs the sumcheck of `U^ξ + ε·eq(β, ·)·(F̂_A·F̂_B + F̂_C)` over `nvar` variables, degree 5 per round, challenges `α = (α_0, …, α_{nvar−1})`. Let `T_out` be the last target.

Then the prover sends **`v_M = F̂_M(α) = M̃z(α) + ξ̄_M·(α_{nvar−1}² + α_{nvar−1})`**.

### 8.4 Inner sumcheck

`τ(y) = Ã(α, y) + ρ·B̃(α, y) + ρ²·C̃(α, y)`. Start target **`µ̃_in + ε_in·(v_A + ρ·v_B + ρ²·v_C)`**. The prover runs the sumcheck of `U^{σ_in} + ε_in·τ·z̃` over `nvar` variables, degree 2, challenges `r = (r_0, …, r_{nvar−1})`; `r_0` selects the half of `z`. Let `T_in` be the last target. The verifier computes `τ(r)` from the matrices (§3).

### 8.5 The two claims on the auxiliary block

With `Π_r = r_0·r_1···r_{nvar−1}` (all `nvar` inner challenges, `r_0` included) and `a = α_{nvar−1}` (the last outer challenge):

- **`C_out`**: `U^ξ(α) = T_out + ε·eq(β, α)·(v_A·v_B + v_C)`.
- **`C_in`**: `U^{σ_in}(r) + Π_r·ε_in·(a² + a)·(ξ̄_A + ρ·ξ̄_B + ρ²·ξ̄_C) = T_in + ε_in·τ(r)·z̃(r)`.

The `ξ̄` term in `C_in` corrects the inner start, which contains the `ξ̄` offset of `v_M` that the true sum lacks; since each round's check is consumed, the offset reaches the last target multiplied by `Π_r`.

## 9. The first claim

After step 7 of §5.3 (`ρ_rs`, `λ` squeezed), the claim on oracle 1's flat message `M_1 = (w'_0, …, w'_{W+255}, aux)` is `⟨c_1, M_1⟩ = μ_1` with

- `c_1 = A` on the first `W + 256` coordinates (§6), then on the auxiliary block `coord(·)` of the `EF` form
  `λ²·Π_r·ε_in·(a² + a)·(1, ρ, ρ²)` on `ξ̄`, `λ·form_ξ(α)` on `ξ` (`E = 5`), `λ²·form_{σ_in}(r)` on `σ_in` (`E = 2`);
- `μ_1 = μ_rs + λ·(T_out + ε·eq(β, α)·(v_A·v_B + v_C)) + λ²·(T_in + ε_in·τ(r)·z̃(r))`.

Coordinates of `M_1` past `L_1` (up to `2^{k_1}·D_1`) have coefficient 0.

## 10. The stages (zero-knowledge WHIR)

### 10.1 Oracles and Merkle trees

Oracle `i` has `2^{k_i}` rows of `R_i` coefficients (§4.1). **Leaf `x`** (`x < m_i`) is, as `K` coordinates: for each row `b = 0 … 2^{k_i} − 1` in order, the row's codeword value at point `x` (1 coordinate at stage 1, the 3 coordinates of an `EF` later); at stage `N` only, then the mask row's `g(x)` (3 coordinates); then `salt_elems` salt elements.

- **Leaf hash**: keyed BLAKE3 with key `derive_key("logos prover-d v0 merkle leaf", "")` over the leaf's coordinates, `LE64` each.
- **Node hash**: keyed BLAKE3 with key `derive_key("logos prover-d v0 merkle node", "")` over `left ‖ right` (64 bytes).
- The tree has depth `log_domain_i`; leaf `x` is at position `x`. The root is the commitment.

**Multi-opening** of the sorted distinct query indices: the opened leaves in increasing index order, then the siblings. Siblings are listed level by level from the leaves; within a level, for each known index in increasing order whose sibling (`index XOR 1`) is not also known, that sibling's hash. Known indices at the next level are the deduplicated parents. Verification recomputes the root the same way and refuses with `Shape` (wrong leaf count or length), `Siblings` (too few, or any left over after the root) or `Root`.

### 10.2 Stage `i`

The claim is `⟨c_i, M_i⟩ = μ_i` on the flat message, mapped into the `2^{k_i} × R_i` table by §4.1 (`c` and `M` tables of the same shape).

1. The prover sends `µ̃_i`, the sum over the cube of its stage mask `U_i = ŝ_0 + ŝ_1·pow_1` (`k = k_i`, `E = 2`); `ε_i` is squeezed.
2. Sumcheck of `U_i + ε_i·Σ_pos c(X, pos)·M(X, pos)` over the `k_i` row variables, from target `µ̃_i + ε_i·μ_i`, degree 2, challenges `γ_i = (γ_{i,0}, …)`. Binding the row variables of the `c` table gives `c̄` (length `R_i`); let `T_i` be the last target.
3. **Residual form** `F_i` on the folded row's first `used_i` coordinates: `ε_i·c̄[pos]`, plus on the slots `(1, Γ_i)` with `Γ_i = Σ_j γ_{i,j}` added at positions `t_i, t_i + 1` (stage `i > 1`), or `coord((1, Γ_i))` added at positions `t_i … t_i + 5` (stage 1). Honestly `⟨F_i, M̄_i⟩ = T_i`, `M̄_i` the folded row.
4. **Query fold.** For a domain point `x` with opened leaf `ℓ`: `fold_i(x) = Σ_b eq(γ_i, b)·row_b(x)`, reading `row_b(x)` from the leaf's first `dim·2^{k_i}` coordinates (`dim` = 1 at stage 1, 3 later).

**Code switch, stage `i < N`.**
- The next flat message is `M_{i+1} = (M̄_i[0 … used_i), pad_i)`, `pad_i` uniform `EF` elements, committed as oracle `i + 1` (its root is absorbed).
- `z_i`, `β_i` are squeezed (§7). The prover sends **`y_i = Σ_{j < used_i} X_j(z_i)·M̄_i[j] + ⟨β_i, pad_i⟩`** (`X_j` from `basis(z_i, log_row_i)`).
- Proof of work, then `t_i` indices `q_0, …, q_{t_i − 1}` on oracle `i`; the opening of the distinct ones is verified against oracle `i`'s root.
- `ρ_i` is squeezed. **Next claim**, on `M_{i+1}` (length `used_i + pad_i`):
  - form `= (F_i, 0^{pad_i}) + ρ_i·(basis(z_i)[0 … used_i), β_i) + Σ_{j < t_i} ρ_i^{j+2}·(basis(q_j)[0 … used_i), 0^{pad_i})`;
  - value `= T_i + ρ_i·y_i + Σ_{j < t_i} ρ_i^{j+2}·fold_i(q_j)`.
  So the residual has weight 1, the out-of-domain claim `ρ_i`, and query `j` (0-based, in draw order, **duplicates included, each with its own power**) `ρ_i^{j+2}`. `basis(q)` is `basis(point(q), log_row_i)`.

**Base case, stage `N`.**
- The prover's mask row `g` has `R_N` coefficients, uniform on the first `used_N` and zero after; its codeword is committed in oracle `N`'s leaves (§10.1).
- The prover sends **`μ_⋆ = ⟨F_N, g[0 … used_N)⟩`**; `γ_⋆` is squeezed; the prover discloses **`d = g + γ_⋆·M̄_N`** on `used_N` coordinates.
- The verifier checks **`⟨F_N, d⟩ = μ_⋆ + γ_⋆·T_N`** (`BaseCase` otherwise), then the proof of work, then draws `t_N` indices.
- The opened leaves of stage `N` are sent **without** `g(x)`. For each distinct `x` the verifier puts back `g(x) = Σ_{j < used_N} X_j(x)·d_j + γ_⋆·fold_N(x)` (3 coordinates) right after the row values, and verifies the opening with leaf length `dim·2^{k_N} + 3 + salt_elems`.

## 11. Prover randomness (hedge)

Not checked by a verifier, but required for zero knowledge. Per attempt `a`:
- **Root seed** = BLAKE3 `derive_key` with context **`"logos prover-d v1 rng hedge"`** over, each part prefixed by `LE64(len)` (no `0x00` marker): the seven binding items, `LE64(a)` with attempts counted from 0, the public values (one byte per bit), the witness in the instance's column order (§3.1), one byte per bit and without the ring-switching mask, and 32 bytes of fresh OS entropy.
- A ChaCha12 generator (`rand`'s `StdRng`) on the root seed gives the 32-byte seeds of `2N + 2` forks, in this order: the reduction; stage 1 … stage `N`; the pads of stages 1 … `N − 1`; the base case; the salts. Each seed is drawn as `[u8; 32]` through `rand`'s standard distribution, which takes one `next_u32` per byte and keeps its low byte: fork `f` gets the low bytes of the root's 32-bit words `32f … 32f + 31`, not 32 consecutive keystream bytes.
- **Draws.** A `K` element is one `next_u64` of its fork (two consecutive 32-bit words, the first one low); an `EF` element is three, `c_0` first. Reduction fork: `ξ̄`, `ξ`, `σ_in` (each `EF` as three `u64`), then the 256 mask elements. Stage fork `i`: its mask tuple `σ_i` (order `(j, e)`), then row by row the `t_i` seeds. Pad fork `i`: `pad_i` elements. Base-case fork: `g`. Salt fork: one stream across all trees in commit order, leaf by leaf.
- Row `b`'s slots hold `(ŝ_0(b), ŝ_1(b))` of the stage mask (stage 1: their six `K` coordinates).

Exact reproduction of these draws is needed only to reproduce pinned proof bytes; any uniform randomness keeps proofs valid.

## 12. Proof encoding

| Field | Bytes |
|---|---|
| root of oracle 1 | 32 |
| `µ̃` | 24 |
| outer rounds, `nvar` × `(h_0, h_2, h_3, h_4, h_5)` | `nvar·120` |
| `v_A, v_B, v_C` | 72 |
| `µ̃_in` | 24 |
| inner rounds, `nvar` × `(h_0, h_2)` | `nvar·48` |
| `ŝ` | 1,536 |
| per stage `i`: `µ̃_i`, then `k_i` × `(h_0, h_2)` | `24 + 48·k_i` |
| stage `i < N`: root of oracle `i + 1`, `y_i`, `nonce_i` (`LE64`), opening | `32 + 24 + 8 + …` |
| stage `N`: `μ_⋆`, `d` (`used_N` elements), `nonce_N`, opening | `24·(1 + used_N) + 8 + …` |
| **opening** | `LE32(leaves)` in `[1, t_i]`; the leaves, each `dim·2^{k_i} + salt_elems` `K` (stage `N` without `g(x)`); `LE32(siblings)` in `[0, t_i·log_domain_i]`; the siblings, 32 bytes each |

The decoder refuses `Truncated`, `Trailing` (bytes left after the last field) and `Count` (a count out of range). Every other length is fixed by the configuration and the instance, so one byte string decodes one way.

## 13. Verifier procedure and refusals

In this order; the first failure is the verdict.

1. `Publics` or `ByteInputs`: public values or byte inputs of the wrong length.
2. `Decode(Truncated | Trailing | Count)` (§12).
3. Binding and root of oracle 1 absorbed; the reduction replayed (§8): `OutOfDraws` if `α_{nvar−1}` needs a ninth draw. No other refusal: the reduction's checks are consumed.
4. `ŝ` absorbed, `ρ_rs`, `λ` squeezed, the first claim formed (§9).
5. Per stage `i < N` (numbered from 1), inside `Stages(…)`: `OutOfDraws` for `z_i` or `β_i`; `Pow`; `Merkle` with `Shape`, `Siblings` or `Root`.
6. Stage `N`, inside `Stages(…)`: `BaseCase`; `Pow`; `Merkle` with `Shape` for a leaf count or length; then `Merkle` for the opening with `g(x)` put back.

Which reason is reported when several checks fail is a convention, not part of the protocol.

**Prover refusals.** At the construction of the configuration (`Refusal`): `NoStage`; `Fold` (`k_i < 1` or `> 20`); `Rate` (`log_inv_rate_i < 1`: at rate 1 every word is a codeword); `Queries` (`t_i < 1` or `> 2^16`); `Pow` (`pow_i > 32`); `Domain` (`log_domain_i > 30`); `Salt` (`64·salt_elems < 128 + ⌈log2 Σ_i m_i⌉`); `Witness` (§6); `NotNamed`; `Insecure` (the calculator puts the named set below 128 composed bits, or its zero-knowledge terms fail, on this instance). At proving (`ProveError`): `Shape`, `Unsatisfied` (the first row where `Az ∘ Bz ≠ Cz`), `Entropy` (no OS entropy), `TooManyRetries` (8 restarts).

## 14. Zero knowledge: what hides each message

Every value the verifier sees is masked.

| Message | What hides it | Where the mask is committed |
|---|---|---|
| Outer rounds (§8.3) | `U^ξ`, the product-form mask of CFW26 Definition 6.1 with `E = 5` | `ξ`, in oracle 1's auxiliary block |
| `v_A, v_B, v_C` | `ξ̄_M·(a² + a)`, where `a ∉ {0, 1}` by resampling | `ξ̄`, in the auxiliary block |
| Inner rounds (§8.4) | `U^{σ_in}`, `E = 2` | `σ_in`, in the auxiliary block |
| `ŝ` (§6) | 256 packed elements of uniform bits that no constraint reads. `ŝ` is uniform exactly when their `eq(r_hi, i)` span `EF`, and the prover restarts otherwise (§7) | after the packed witness |
| Stage rounds (§10.2) | `U_i`, `E = 2` | the mask slots of each row |
| Openings | `t_i` seeds per row (CFW26 Lemma 3.29) and `salt_elems` salts per leaf | the rows and the leaves |
| Out-of-domain answers `y_i` | `⟨β_i, pad_i⟩` with a pad of at least one element (CFW26 Lemma 9.4) | the message of oracle `i + 1` |
| Disclosed row `d` | the uniform row `g` | the leaves of oracle `N` |

## 15. Differences from prover C, and what is owed

The structure is prover C's: one committed oracle per stage, the masked reduction, the masked stages, the code switches and the base case. The differences are these.

| Step | Prover C | Prover D | What D still owes |
|---|---|---|---|
| Field | KoalaBear or Goldilocks, with an extension | GF(2^64) and its cubic extension | A soundness and zero-knowledge proof of ePrint 2026/391 in characteristic 2. The rank of the mask map (Lemma 6.2) is only checked numerically, for `E = 2` up to 8 variables and `E = 5` up to 16. |
| Hash | Poseidon2 or RPO, in the statements and in the proof | BLAKE3, in the statements and in the proof | |
| After `v_A, v_B, v_C` | The claim on `z` goes to the stages | Spartan's inner sumcheck runs first, because ring switching needs a claim on `w̃` at a point | A zero-knowledge argument for the masked inner sumcheck, whose public start is off by the `ξ̄` term that `C_in` corrects. The correction is exact, so it costs no soundness. |
| Ring switching | None, the witness is in the base field | Diamond and Posen's (ePrint 2024/504, Construction 3.1), with `ŝ` masked | A zero-knowledge proof of ring switching with this mask, jointly with the inner sumcheck. The probability that the `eq(r_hi, i)` do not span `EF` is estimated at `2^-64` per attempt and has no proven bound. |
| Security level | Checked by the benchmark harness | Checked when the configuration is built, which accepts only the named sets | |

Three more limits hold for any use of the figures.
- **The hash term** counts BLAKE3 at its 128-bit collision level, the convention of prover C. Under the published quantitative bounds the composed level is slightly lower, about 127.6 to 127.8 bits.
- **Named sets are tuned to the statements' present witness sizes.** Each set reaches 128 bits only in a window of witness sizes, which `config::named_sets` lists. A change to a statement's circuit may need new sets.
- **The verifier evaluates the three matrices itself**, so it holds the whole constraint system, as prover C's does.
