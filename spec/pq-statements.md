# PQ statements of the Logos circuits

Normative specification of the post-quantum (hash-based STARK) counterparts of the
Logos circuits. Security target: 128-bit classical for every commitment, nullifier and
Merkle node. Only Poseidon2 and Rescue-Prime Optimized (RPO) are used as hashes.
Reference implementation: `crates/primitives` (§1–§4) and `crates/statements` (§5–§9,
§11).

## 1. Suites and hashing

### 1.1 Suites

A *suite* fixes a prime field `F_p`, a permutation `P` of `F_p^W`, and the derived
sponge (§1.2) and compression (§1.4). `D` is the digest length; it is also the sponge
capacity. `R = W − D` is the sponge rate. `P` is the *statement permutation*: every
hash of §1–§8 applies it. A suite also fixes the *proof permutation* of proof-system
hashing (§1.5), a permutation of `F_p^W` too: `P` itself in the first four suites below,
Poseidon2 in the two mixed suites.

| Suite | Field, `p` | Permutation | `α` | `W` | `R` | `D` | `SECRET_LEN` | `TICKET_LIMBS` | Rounds | Instance and source of the rounds |
|---|---|---|---|---|---|---|---|---|---|---|
| `gl-p2`  | Goldilocks, `2^64 − 2^32 + 1` | Poseidon2 | 7 | 12 | 8  | 4 | 3 | 3 | `R_F = 8`, `R_P = 22` | Plonky3 `default_goldilocks_poseidon2_12`. `R_P`: interpolation bound `⌈64/log2 7⌉ + ⌈log_7 12⌉ − 5 = 20`, `⌈1.075 · 20⌉ = 22`; `R_F`: statistical bound 6, +2. |
| `gl-rpo` | Goldilocks, `2^64 − 2^32 + 1` | RPO       | 7 | 12 | 8  | 4 | 3 | 3 | 7 | Plonky3 `RpoGoldilocks::from_standard_constants` = RPO of eprint 2022/1577 with `(c = 4, λ = 128)`; interoperable with Miden-crypto. |
| `kb-p2`  | KoalaBear, `2^31 − 2^24 + 1`  | Poseidon2 | 3 | 24 | 15 | 9 | 6 | 5 | `R_F = 8`, `R_P = 23` | Plonky3 `default_koalabear_poseidon2_24`. `R_P`: Gröbner bound `⌈20.23⌉ = 21`, `⌈1.075 · 21⌉ = 23`; `R_F`: statistical bound 6, +2. |
| `kb-rpo` | KoalaBear, `2^31 − 2^24 + 1`  | RPO (with concluding linear step) | 3 | 24 | 15 | 9 | 6 | 5 | 8 | `KbRpoPermutation` (`crates/primitives/src/rpo.rs`): the structure, MDS matrix and S-box of Plonky3 `RpoKoalaBear` (layout of RPO-M31, eprint 2024/1635, with the smallest valid S-box of KoalaBear), 8 rounds, constants from the seed `"RPO(2130706433,24,9,128)"` (derivation below). |
| `gl-rpo-p2` | Goldilocks, `2^64 − 2^32 + 1` | statements: RPO; proofs: Poseidon2 | 7 | 12 | 8  | 4 | 3 | 3 | 7; `R_F = 8`, `R_P = 22` | `P`: the permutation of `gl-rpo`; proof permutation: the permutation of `gl-p2` (§1.5). |
| `kb-rpo-p2` | KoalaBear, `2^31 − 2^24 + 1`  | statements: RPO (with concluding linear step); proofs: Poseidon2 | 3 | 24 | 15 | 9 | 6 | 5 | 8; `R_F = 8`, `R_P = 23` | `P`: the permutation of `kb-rpo`; proof permutation: the permutation of `kb-p2` (§1.5). |

**Mixed suites.** `gl-rpo-p2` and `kb-rpo-p2` take their statement permutation `P`,
and with it the tags (§1.3), the sponge, Jive, every statement, its AIR (§2.6) and its
test vectors (§9), from `gl-rpo` and `kb-rpo`; their proof permutation is the Poseidon2
permutation of `gl-p2` and `kb-p2` (Plonky3's default constants of the same field and
width). Field, width, rate, capacity, digest, `SECRET_LEN` and `TICKET_LIMBS` are the
parent's. Their names are their own, so their bindings (§2.6 O6, §12.2), and with the
proof permutation their circuit digests, differ from the parent's. The vectors and
tables of §2–§10 are the four suites' with one permutation; the statement layer of a
mixed suite is its parent's by construction, and is tested as such: the mixed suites
read and reproduce their parent's vectors, and the statement-level tests run on them
(`crates/primitives/tests/hashing.rs`, `mixed_suites_hash_statements_with_rpo`;
`crates/statements/tests/vectors.rs`, `mixed_suites_read_the_parent_vectors`). Every
other suite's proof permutation is its `P`.

`gl-p2`, `gl-rpo` and `kb-p2` are the upstream Plonky3 instances at revision
`0d803737b681774186cd283b1fd2d8e493655c82`, unmodified; the test suite pins each to the
upstream known-answer vector (for `gl-rpo`, the Miden-crypto vector that Plonky3
quotes). `kb-rpo` is this specification's own instance. Its known-answer vector, and
again the `gl-rpo` one, are computed by `scripts/rpo_kat.py`, an implementation of RPO
from the round definition below that shares no code with Plonky3 or the reference
implementation and first reproduces the upstream 7-round `RpoKoalaBear` vector. The two
Poseidon2 vectors are Plonky3's own; no third-party (HorizenLabs) vector for these two
instances was available to check them against.

Sizes:

- Digest `D`: `4 · log2 p ≈ 256` bits (Goldilocks), `9 · log2 p ≈ 278.9` bits (KoalaBear).
  Eight KoalaBear elements would give only 247.9 bits, i.e. ~124-bit collision security.
- `SECRET_LEN` (secret keys, the nullifier key included, and randomness): 3 elements,
  `3 · log2 p = 191.999999999` bits (Goldilocks), 6 elements, `6 · log2 p = 185.93` bits
  (KoalaBear). The single-target claim is 128 bits, the design level of the
  permutations; the margin is for multi-target search (§5.2 Key security).
- `TICKET_LIMBS = k`: the lottery works modulo `VRF_order = p^k`, `k = 3` on Goldilocks
  (`≈ 2^192.0`) and `k = 5` on KoalaBear (`≈ 2^154.9`), the least `k` for which the
  floor of the lottery's order-2 term loses at most `≈ 5 · 10^-4` of it at every 64-bit
  stake (§2.4, §4.3).

**Round numbers and the capacity.** The Poseidon2 round numbers depend on the
security level, `p`, `W` and `α` only (statistical, interpolation and Gröbner-basis
bounds of the Poseidon/Poseidon2 papers); the capacity does not enter, so they hold for
the capacities used here.

For RPO the Rescue-Prime round search (reference script `get_number_of_rounds` of the
Marvellous repository) returns `⌈1.5 · max(5, l1)⌉`, where `l1` is the least `N` with
`binom(v(N) + d(N), v(N))^2 > 2^128`, `v(N) = W(N−1) + R`, `d(N) = ⌊(α−1)·W·(N−1)/2⌋ + 2`.
The capacity enters only through the rate `R`. For `kb-rpo`:

| `R` (`c`) | `N = 2` | `N = 3` | `l1` | `max(5, l1)` |
|---|---|---|---|---|
| 16 (`c = 8`, Plonky3 `RpoKoalaBear`) | `2^121.0` | `2^218.0` | 3 | 5 |
| 15 (`c = 9`, `kb-rpo`)               | `2^119.6` | `2^216.4` | 3 | 5 |

(squared binomials). A smaller rate lowers the Gröbner estimate slightly, but `l1`
stays 3 and the 5-round floor is the binding term in both cases, so the capacity does
not change the round count the formula gives: `⌈1.5 · max(5, l1)⌉ = ⌈1.5 · 5⌉ = 8` at
capacity 8 and at capacity 9. The same computation for `gl-rpo` (`W = 12`, `R = 8`,
`α = 7`) also gives `l1 = 3`, floor 5, formula 8. Meanwhile the generic sponge bound
improves with the capacity (§1.2).

`kb-rpo` uses the formula's 8 rounds. `gl-rpo` keeps 7, RPO's own relaxation of the
Rescue-Prime margin: eprint 2022/1577 fixes 7 rounds where the formula gives 8
(`7 = 1.4 · 5` over the 5-round floor, against the formula's factor 1.5), and that
instance is the published, interoperable one. The relaxation is published for
Goldilocks (2022/1577) and for Mersenne-31 with `α = 5` (2024/1635) only. Plonky3's
`RpoKoalaBear` carries the 7 over to KoalaBear with `α = 3`, but no analysis for
KoalaBear backs it, so `kb-rpo` takes the unrelaxed `⌈1.5 · max(5, l1)⌉ = 8` (8/7 the
permutation cost of the upstream instance).

**`kb-rpo` permutation.** For each round `r < 8`: `MDS`, add `ARK[2r]`, `x ↦ x^3`,
`MDS`, add `ARK[2r + 1]`, `x ↦ x^{1/3}`; then the concluding linear step: `MDS`, add
`ARK[16]`. Here `x^{1/3} = x^{1420470955}` (`3 · 1420470955 = 2(p − 1) + 1`), `MDS` is
the 24 × 24 circulant `M[i][j] = row[(j − i) mod 24]` with `row` the first row of
Plonky3 `MdsMatrixKoalaBear` at width 24 (`koala-bear/src/mds.rs`,
`MATRIX_CIRC_MDS_24`), and `ARK[s] ∈ F_p^{24}`. Round constants: the SHAKE-256 output
of the ASCII seed `RPO(2130706433,24,9,128)` is read as `17 · 24 = 408` consecutive
5-byte chunks (`⌈log2 p / 8⌉ + 1` bytes), each a little-endian integer reduced mod
`p`; chunk `24s + i` is `ARK[s]_i`. The seed has the `"RPO(p,m,c,λ)"` form of eprint
2022/1577, the form of the `gl-rpo` seed, with `m = 24`, the capacity `c = 9` of this
suite and `λ = 128`. This is Plonky3's `RpoKoalaBear` with 8 rounds and these
constants; with the Plonky3 seed `"RPO-KB:p=2130706433,m=24,c=8,n=7"` and 7 rounds the
same definition gives the upstream permutation (checked by `scripts/rpo_kat.py` and by
a unit test of `rpo.rs`).

*Caveat*: no published third-party cryptanalysis of RPO over KoalaBear with `α = 3`
exists. The 8 rounds are the generic Rescue-Prime count for `λ = 128`, not the result
of an analysis specific to KoalaBear. `kb-rpo-p2` hashes its statements with this
permutation, so the caveat applies to it as well. What the published bounds and results
say at these parameters:

- *Statistical attacks* are out of reach from the first round. `x^3` is 2-uniform, so
  an active S-box has differential probability at most `2/p = 2^-29.99` and (Weil
  bound, eprint 2020/820 §3.1) linear correlation at most `2/√p`; the MDS matrix forces
  at least `m + 1 = 25` active S-boxes per round (eprint 2019/426, Appendix H). One
  round bounds a differential trail by `2^-749.7` and a linear correlation by
  `2^-362.4`. The differential round count of eprint 2020/1143 §4.1 is `ℓ0 = 0.341`.
  The bounds assume the matrix is MDS; its 1 × 1 to 3 × 3 minors are non-zero, as are
  samples of the larger ones, which is evidence and not a proof.
- *The Gröbner-basis estimate* of eprint 2020/1143 §2.4 first exceeds `2^128` at 3
  rounds (`2^216.4`, against `2^119.6` at 2); at 8 rounds it is `2^696.2`.
- *Degree arguments give no security at this field size.* The inverse S-box gives
  the univariate degree its maximum `p − 1` within the first round, at any field size
  (the design intent of Rescue, eprint 2019/426). Over KoalaBear (`p ≈ 2^31`), as over
  Goldilocks (`p ≈ 2^64`), that maximum is far below `2^128`, so degree arguments give
  no security of their own, for `kb-rpo` as for `gl-rpo`; univariate interpolation is
  no better than generic search. The margin rests on the multivariate algebraic
  bounds.
- *Published algebraic attacks on Rescue-type permutations.* Eprint 2024/347 §4.3
  reports that the FreeLunch technique does not directly apply to RPO and
  Rescue-Prime, which invert in every branch. The resultant attacks of eprint
  2024/886, 2025/259 and 2026/1281 report results on width-3 Rescue instances over
  large fields; the deepest practical solution they report is 6 rounds (19 variables
  of the folded system, against 193 at 8 rounds of `kb-rpo`). Their complexities have
  not been re-derived for a width-24 permutation over a 31-bit field. The Bézout
  bound on the ideal degree of the folded system, `α^{m·N}`, is `2^114.1` at 3 rounds
  and `2^304.3` at 8; it is an upper bound, so a cost estimate taken from it holds
  only if the true ideal degree is close to it.
- *The circulant MDS commutes with the cyclic rotation and the S-box layer is
  element-wise*, so for every divisor `d` of 24 the subspace of period-`d` states is
  preserved by both layers; as both S-boxes are odd, so is the subspace of
  anti-periodic states (`v_{i+d} = −v_i`, `d ∈ {1, 2, 3, 4, 6, 12}`). The round
  constants break all of them in every round: each `ARK` vector has minimal rotation
  period 24 and lies in no anti-periodic subspace.

None of this is specific cryptanalysis of `α = 3` over KoalaBear, and no external
review of the instance has been published.

**Poseidon2 margins.** Minimum round numbers for 128 bits (bounds of the Poseidon2
paper, as in its round-number script) against the deployed ones:

| Suite | Binding term | Minimum `(R_F, R_P)` | `R_P` minimum at `R_F = 8` | Deployed | Margin |
|---|---|---|---|---|---|
| `gl-p2` | interpolation: `R_F + R_P ≥ 26` | (6, 20) | 18 | (8, 22) | +2 `R_F`, +4 `R_P` |
| `kb-p2` | Gröbner (second bound): `R_F + R_P ≥ 26.23` | (6, 21) | 19 | (8, 23) | +2 `R_F`, +4 `R_P` |

The deployed numbers add 2 full rounds to the statistical minimum 6 and take
`⌈1.075 · R_P⌉` of the minimum at `R_F = 6`. The binding term bounds `R_F + R_P`, so the
two extra full rounds lower the partial-round minimum by 2 (all five bounds of the
script re-evaluated at `R_F = 8`), and the effective partial-round margin is 4. No
published attack known at the time of writing reaches either full instance or the
CICO-`k` problems (`k ≤ D`) this sponge relies on.

### 1.2 Tagged sponge

State layout: `state[0..D]` is the capacity, `state[D..W]` the rate.

`hash(dst, x)` for `x ∈ F_p^n`, `n < p`:

1. `state = [n, tag(dst)_0, …, tag(dst)_{D−2}, 0, …, 0]` (capacity = length and tag,
   rate zero).
2. Absorb: split `x` into blocks of `R` elements, the last one zero-filled. For each
   block, add it into `state[D..W]` and apply `P`. If `n = 0`, apply `P` once.
3. Squeeze: the digest is `state[D..2D]` (`R ≥ D` in every suite, so one block).

This is the SAFE-style construction: the IO pattern (here the single length `n`) and
the domain separator are bound into the capacity at initialisation instead of being
absorbed, so a hash costs `max(1, ⌈n/R⌉)` permutations. No padding is needed: for a
fixed `n` the zero-filled blocks determine `x`, and `n` is fixed by the capacity. In a
circuit the length lane, the tag lanes, the initial rate and the zero-filled lanes are
constants of the AIR, never witness values (§2.6 O4).

**Security.** For each pair `(n, dst)` the sponge is a sponge with a fixed initial
capacity; distinct pairs give distinct initial capacities (`n < p` is encoded exactly
and the 13 statement tags and the wallet tag are pairwise distinct, §1.3). In the
ideal-permutation model the sponge is indifferentiable from a random oracle up to
`≈ q²/p^D` for `q` permutation queries (Bertoni et al., EUROCRYPT 2008), i.e. `≈ 2^-256`
and `2^-278.9` per query pair. With `c = D · log2 p` the capacity in bits (256 and
278.9), the generic bounds are:

- collision: `2^{c/2}`, 128 bits (Goldilocks) and 139.4 bits (KoalaBear);
- preimage and second preimage: also `2^{c/2}`, not `2^c`. A multi-block
  meet-in-the-middle matches on the capacity, and the attacker chooses `n`; only a
  single-block preimage of fixed length costs `2^c`.

The KoalaBear figures are generic: both KoalaBear permutations have round numbers
derived for 128 bits (§1.1), so algebraic attacks are excluded only up to `2^128`. The
KoalaBear claim is therefore 128 bits (generic 139.4; the permutation's design level is
128), here and wherever a KoalaBear figure exceeds 128.

*Convention for the bit counts (non-normative; no parameter depends on it).* A generic
collision bound over a set of `N` values (`p^D` digests, `p^c` capacities) is the exact
birthday bound `Pr ≤ q(q − 1)/(2N) < q²/(2N)`, which counts `(log2 N + 1)/2` bits: the
work at which it reaches 1 (the generic attack needs about `√(πN/2)` queries). Prover A's
soundness calculator (`pq-security`) counts this way: 128.5 bits on Goldilocks (`N = p^4`;
`log2 N / 2` alone is `127.9999999993`) and 139.95 on KoalaBear (`N = p^9`), both claimed
at the 128-bit design level. The `c/2` figures of this specification are the customary
approximation of the same bound.

Collisions across `(n, dst)` pairs are inner collisions of the same bound, plus an
IV-hit term. There are `14 · p` valid initial capacities (any `n`; the 13 statement
tags and the wallet tag, §1.3), and a query whose output capacity is one of them
restarts a valid hash of some `(n, dst)`: probability `14/p^{D−1}` per query. The
cross-`(n, dst)` advantage is `≲ q²/p^D + 14q/p^{D−1}`; the second term is
`2^-188.2 · q` (Goldilocks) and `2^-244.1 · q` (KoalaBear), `2^-60.2` at `q = 2^128` on
Goldilocks: negligible, but a separate term.

### 1.3 DST tags

`Dst` lists the 13 circom domain-separation constants by their ASCII names
(`misc/constants.circom`): `""` (`Empty`), `KDF`, `NF_KDF_V1`, `NOTE_CM_V1`,
`NOTE_NF_V1`, `ELIGIBLE_SET_LEAF_V1`, `NULLIFIER_IMT_LEAF_V1`, `NONCE_SEED_V1`,
`REWARD_NONCE_V1`, `LEAD_V1`, `NONCE_CONTRIB_V1`, `SELECTION_RANDOMNESS_V1`,
`KEY_NULLIFIER_V1` (the *statement tags*); then the *wallet tag*
`REWARD_RANDOMNESS_V1` (logos-lips, branch `tl/unique_commitments`,
`wallet-technical-standard.md` § "Leader Reward Notes"), which only the wallet
derivation of `reward_randomness` uses (§11.3); then four tags reserved for
proof-system hashing (§1.5), `PROOF_LEAF_V1`, `PROOF_TRANSCRIPT_V1`, `PROOF_RNG_V1` and
`PROOF_RNG_CTR_V1`. No statement uses the last five (`crates/statements/tests/permutations.rs` checks every
hash of the three checkers).

`tag(dst) ∈ F_p^{D−1}`:

1. Encode the ASCII name as field elements: little-endian chunks of 7 bytes if
   `p > 2^56` (Goldilocks), else 3 bytes (KoalaBear); the last chunk may be short
   (`bytes_to_elems`).
2. Absorb these elements as in §1.2 step 2, from the all-zero state (capacity zero,
   no length).
3. The tag is `state[D..2D−1]`, the first `D − 1` squeezed elements.

The tags are constants of the suite (computed once), derived with the statement
permutation `P` in every suite, the four proof-system tags included (in the mixed suites
they are the parent's, although proof-system hashing applies the proof permutation,
§1.5). The derivation has no length
encoding; it is only applied to the 18 fixed names, none of which ends in a NUL byte,
and the resulting 18 tags are checked pairwise distinct and non-zero for every suite. A
non-zero tag also separates the main sponge (capacity `[n, tag]`) from the tag
derivation itself (capacity zero).

### 1.4 Jive compression

`compress(l, r)` for `l, r ∈ F_p^D` is Jive_2 (Bouvier et al., "New design techniques
for efficient arithmetization-oriented hash functions: Anemoi permutations and Jive
compression mode", CRYPTO 2023) on the zero-padded state:

1. `x = l ‖ r ‖ 0^{W−2D}`, `y = P(x)`.
2. Output `i < D`: `(x + y)[i] + (x + y)[D + i]`.

It is used for 2-to-1 Merkle nodes; it is not symmetric in `(l, r)`. In a circuit the
lanes `2D..W` of `x` are the constant zero (§2.6 O4).

**Security.** Jive_2 is proven for a permutation of exactly `2D` elements; here the
`W − 2D` extra lanes (4 for Goldilocks, 6 for KoalaBear) are fixed to zero on input and
discarded on output. With `P` an ideal permutation and `q` forward/inverse queries:

- A forward query on a fresh `x` returns `y` uniform on the not-yet-used values of
  `F_p^W`, so `y[0..D] + y[D..2D]` is uniform on `F_p^D` up to `q/p^W`; the output
  `l + r + y[0..D] + y[D..2D]` is then uniform, and a collision among `q` compressions
  has probability `≤ q²/(2p^D)`.
- An inverse query yields an input of the compression domain (last `W − 2D` lanes zero)
  with probability `≤ 1/(p^{W−2D} − q)`.

Collision advantage `≲ q²/(2p^D) + q/p^{W−2D} + q²/p^W`: 128 bits (Goldilocks,
`p^{W−2D} ≈ 2^256`) and, on KoalaBear (`p^{W−2D} ≈ 2^186`), generic 139.4 bits, claimed
at the 128-bit design level (§1.2); preimage advantage `≲ q/p^D + q/p^{W−2D}`.

**Keyed use (output nonces).** The output nonces (§5.2) are `compress(seed, [i, 0, …,
0])`: Jive used as a PRF keyed by the secret `seed`, so that a holder of some nonces
cannot predict the others. In the ideal-permutation model, for distinct indices `i`
the inputs `seed ‖ [i, 0, …, 0] ‖ 0^{W−2D}` are distinct, so as long as no query of the
adversary is on one of them (forward) or returns one (inverse), the outputs are
uniform up to `Q²/p^W` for `Q` outputs, as in the collision argument above. Such a
query needs the seed: probability `≤ q/2^H` for a seed of min-entropy `H` bits. The
seed hashes the public input nullifiers and the secret `nonce_randomness`
(`SE` elements); with `nonce_randomness` uniform and secret (§11.3 R1),
`H = SE · log2 p` and the PRF advantage is `≲ q/p^{SE} + Q²/p^W`: 192 bits
(Goldilocks) and 185.9 bits (KoalaBear), claimed at the 128-bit design level.

**Separation from the sponge.** Both modes use `P`. For the same permutation input `x`
the sponge outputs `y[D..2D]` and the compression `l + r + y[0..D] + y[D..2D]`; they
agree only if `y[0..D] = −(l + r)`, probability `p^{−D}` per query. Cross-mode
collisions on different inputs are generic collisions with the bounds above.

### 1.5 Domain separation from proof-system hashing

The proof systems that prove these statements (prover A, prover B of §12, prover A2 of
§13 and prover C of §14) hash with the suite's *proof permutation* (§1.1): Merkle
commitments (leaves and 2-to-1 nodes), the Fiat–Shamir sponge and its proofs of work,
and the prover's RNG hedge. In `gl-p2`, `gl-rpo`, `kb-p2` and `kb-rpo` it is the
statement permutation `P`; in `gl-rpo-p2` and `kb-rpo-p2` it is the Poseidon2
permutation of `gl-p2` and `kb-p2`, not `P`. Below, `P` applied by proof-system hashing
denotes the proof permutation; the statement inputs (S1–S3, J) are inputs of the
statement permutation. The rules of this section apply in every suite, the mixed ones
included (normative): there the two uses apply different permutations, which separates
them further, but the separation does not rest on it, and the tags of the proof-system
DSTs are those of §1.3 (derived with the statement permutation). Where the proof
permutation is `P`, the statements and the proofs hash with the same permutation.
Generic collision and preimage bounds would survive a shared input space, but a
zero-knowledge proof in the random-oracle model programs the Fiat–Shamir oracle, and a
simulator cannot program `P` on inputs that the relation also evaluates. The two uses
must therefore apply `P` to disjoint sets of inputs, up to the generic hit terms below.

**Requirement (normative).** In the state layout of §1.2 (capacity `state[0..D]`,
rate `state[D..W]`; a prover whose library uses another layout maps it), statement
hashing applies `P` to four kinds of input:

- (S1) a sponge's first block: capacity `[n, tag(dst)]`, `dst` one of the 13
  statement tags (§1.2) or the wallet tag (§1.3), whose derivation (§11.3) is a sponge
  of §1.2 outside every statement;
- (S2) the tag derivation's first block: capacity zero (§1.3);
- (S3) a sponge's later block: capacity a previous permutation output;
- (J) Jive: `l ‖ r ‖ 0^{W−2D}`, lanes `2D..W` zero (§1.4).

Proof-system hashing applies `P` only to inputs built as follows:

- *Sponges* (Merkle leaves, the Fiat–Shamir transcript, the prover's RNG hedge). The
  capacity starts as `[len, tag(PROOF_LEAF_V1)]` for a leaf of `len` elements,
  `[len, tag(PROOF_RNG_V1)]` for an RNG hedge of `len` elements, or
  `[0, tag(PROOF_TRANSCRIPT_V1)]` for the transcript (tags as in §1.3). Before *every*
  permutation, lane `W − 1` (the last rate lane) is set to the reserved constant `1`;
  the data occupy lanes `D..W−1`, so a block absorbs `R − 1` elements (7 on
  Goldilocks, 14 on KoalaBear), and outputs are read from lanes `D..W−1`. The capacity
  is still `D` lanes, so the generic bounds of §1.2 are unchanged. A sponge
  that starts from the zero capacity or leaves lane `W − 1` free (Plonky3's
  `PaddingFreeSponge` or `DuplexChallenger` as is) is excluded.
- *2-to-1 compression* (Merkle nodes). The input is `x = l ‖ r ‖ 1 ‖ 0^{W−2D−1}`: lane
  `2D` holds the reserved constant `1`, lanes `2D+1..W` are zero. The output is
  Jive_2's (§1.4) on this input: output `i < D` is `(x + P(x))[i] + (x + P(x))[D + i]`.
  It is the statements' compression map, and the collision and preimage bounds of
  §1.4 hold as stated there, with lanes `2D..W` fixed to `1 ‖ 0^{W−2D−1}` instead of
  zero (an inverse query lands on this constant suffix with probability
  `≤ 1/(p^{W−2D} − q)`, as on the zero one). Plonky3's `TruncatedPermutation` as is
  (`P(l ‖ r ‖ 0)[0..D]`, on the inputs of J, no feed-forward) is excluded.
  `W − 2D ≥ 4` in every suite, so lane `2D` and lane `W − 1` are distinct.
- *Counter-mode blocks* (the prover's bulk randomness, `PROOF_RNG_CTR_V1`, below). The
  input is `x = [i] ‖ tag(PROOF_RNG_CTR_V1) ‖ k ‖ 0^{W−2D−1} ‖ [1]`: capacity
  `[i, tag(PROOF_RNG_CTR_V1)]` with `i` a block index, a secret key `k` of `D` elements
  over lanes `D..2D`, lanes `2D..W−1` zero and lane `W − 1` the reserved `1`. Its
  permutation is Poseidon2 of the suite's field and width (Plonky3's default constants)
  in every suite, so on `gl-p2` and `kb-p2` it is `P`, on `gl-rpo` and `kb-rpo` it is
  not `P` and these inputs are no inputs of `P`, and on `gl-rpo-p2` and `kb-rpo-p2` it is
  the proof permutation, as on `gl-p2` and `kb-p2`.

**Leaf and RNG-hedge sponges** (fixed length `len`, bound by the capacity). Split the
input into blocks of `R − 1` elements, the last one zero-filled. For each block,
overwrite lanes `D..W−1` with it, set lane `W − 1` to `1` and apply `P`; if
`len = 0`, apply `P` once to the start state (rate zero, lane `W − 1` set to `1`). The
digest is `state[D..2D]` (`R − 1 ≥ D` in every suite). Every block writes all of lanes
`D..W−1`, so only the capacity carries from one block to the next; for a fixed `len`
the zero-filled blocks determine the input, as in §1.2.

**Transcript (duplex).** The state starts as capacity `[0, tag(PROOF_TRANSCRIPT_V1)]`
and a zero rate, with an empty input queue and an empty output queue.

- *Duplex.* If the input queue holds `m ≥ 1` elements, overwrite lanes `D..D+m` with
  them in order and lanes `D+m..W−1` with zero (nothing is added), then empty the
  queue; if it is empty (a squeeze), the rate is left as it is. Set lane `W − 1` to
  `1`, apply `P`, and set the output queue to lanes `D, D+1, …, W−2`, in this order.
- *Observe* `x ∈ F_p`: empty the output queue, append `x` to the input queue, and
  duplex if it now holds `R − 1` elements. An extension element is observed as its
  `k` coefficients in Plonky3's basis order (`BasedVectorSpace`), a digest as its `D`
  elements, a Merkle cap as its digests in order.
- *Sample* a base element: duplex if the input queue is non-empty or the output queue is
  empty; then remove the first element of the output queue and return it. A sample of
  the extension of degree `k` is `k` successive base samples (they may span a duplex),
  the `i`-th the coefficient of the `i`-th basis element; no sample is rejected (with
  `P` ideal, each base sample is uniform on `F_p` up to the generic terms of §1.2, so
  the extension sample is uniform on `F_{p^k}`).
- *Sample `b` bits* (`2^b < p`): one base sample `s`, read as `[s] mod 2^b` (its low
  `b` bits). FRI query indices are drawn this way. Where `2^b` divides `p − 1` (`b ≤ 32`
  on Goldilocks, `b ≤ 24` on KoalaBear), the value 0 has probability
  `2^{−b}·(1 + (2^b − 1)/p)` and every other value `2^{−b}·(1 − 1/p)`, so a set of values
  of density `δ` has probability at most `δ·(1 + 1/(δp))`. The relative form is the one
  that matters: the query term of the soundness bound is a power of such a probability,
  the number of queries its exponent. For more bits a whole block of values is heavier,
  by up to the factor `2^31/p` on KoalaBear (0.0113 bits per query). So on KoalaBear a
  bit sample, a query index or a proof of work, has at most 24 bits (normative); on
  Goldilocks a query index has at most 32, the field's two-adicity.
- *Proof of work* of `g ≥ 1` bits (every grinding site of the proof: lookup,
  out-of-domain, batch, commit, query, §2.6 O6; in prover C zerocheck, out-of-domain,
  batch, query, fold, §14.2): the witness `w ∈ F_p` is observed,
  then `g` bits are sampled, and `w` is valid iff they are zero. The prover searches
  for `w` in any order; the verifier repeats the observe and the sample. With `g = 0`
  nothing is observed or sampled, and the witness, which Plonky3 still carries in the
  proof at every site, must be `0`: the prover sends `0` and the verifier rejects any
  other value, so no proof element is left free. *Cap (normative):* `g ≤ 24` on KoalaBear
  and `g ≤ 57` on Goldilocks, the largest `g` with `λ_g = ⌊(p − 1)/2^g⌋ + 1 ≥ 89`; a
  configuration with a larger `g` at any site is refused. The witness is one element, so
  a transcript state has no valid witness with probability about `e^{−λ_g}`, at most
  `2^-128` up to the cap (at 28 bits on KoalaBear it would be `3.4 · 10^-4`). That event
  is a completeness term: the honest prover fails, and as it is independent of the witness
  (in the random-oracle model) it costs no zero knowledge. The calculator credits a site
  with `log2 p − log2 λ_g` bits, not `g`.

*Note (non-normative).* Sampling and proof of work follow Plonky3's conventions
(`challenger/src/duplex_challenger.rs:282-288` for the bit sample,
`challenger/src/grinding_challenger.rs:76-82` for `check_witness`) with this duplex and
`P`, except at `g = 0`: Plonky3's default `check_witness` accepts any witness there
(`challenger/src/grinding_challenger.rs:77-79`), so the prover's challenger overrides
it to accept only `w = 0`. Plonky3's proof always carries the out-of-domain, FRI
batch, FRI commit (one per round) and FRI query witnesses, and the lookup witness when
the instance has lookups. At `g = 0` Plonky3's verifiers already reject a nonzero
witness themselves: the FRI verifier the batch, commit and query witnesses, before any
transcript operation, and then skips those steps (`fri/src/verifier.rs:418-448`;
`fri/src/pcs_transcript.rs:463`, `fri/src/transcript.rs:528, 560`); the batch verifier
the out-of-domain and lookup witnesses (`batch-stark/src/transcript.rs:952-958` and
`873-879` respectively), which it then passes to `check_witness` at `g = 0`
(`challenger/src/fs/state/verifier.rs:355-382`). Those two sites are the only ones
where `check_witness` runs at `g = 0`; the override keeps the rule for any other
caller. Plonky3's own `DuplexChallenger` differs (rate first, absorbed count added to
a capacity lane, outputs read last lane first) and is excluded above.

The duplex does not encode how many elements a duplex absorbs (`[x]` and `[x, 0]`
followed by a sample give the same permutation input), so the transcript is injective
only on a fixed sequence of operations. Its sequence is fixed: every count is a
constant of the statement, the suite and the configuration, which are absorbed first
(§2.6 O6), or is absorbed before the elements it counts (the length prefixes of O6,
the degree bits; Plonky3 prefixes its bounded lists), and Plonky3's prover and verifier
states enforce its interaction pattern step by step, a pattern whose fingerprint is
in the seed they absorb (§2.6 O6).

**RNG hedge (`PROOF_RNG_V1`).** A proof attempt draws all its randomness (the salts of
the hiding Merkle trees, the trace randomization, the random codewords, the quotient
masks, the randomizer polynomial) keyed by a *hedge stream*, through the bulk generators
below: the RNG-hedge sponge above, over the input

`binding ‖ [a] ‖ public values ‖ witness ‖ bytes_to_elems(e)`,

with, in this order:

1. `binding`: the elements the transcript absorbs as items 1–5 of §2.6 O6 (statement
   ID, suite, configuration, circuit digest, byte inputs), exactly as absorbed, length
   prefixes included;
2. `a`: the attempt counter, one element: `0` for the first attempt of a proof, then
   `1, 2, …` for each retry of the replay-and-retry loop (`α` in a proper subfield,
   `ζ = 0` or in the trace domain or the LDE coset, a zero LogUp denominator);
3. the public values: the proof's public-value vector, as Plonky3 absorbs it (§2.6 O6,
   note item 8);
4. the witness: the circuit's witness vector, in the circuit's fixed order. For ZKTransfer and PoL it holds the items of §6.2 and §7.2 in table order
   (ZKTransfer: every row of input 0, then of inputs 1, 2, 3, then every row of outputs
   0 to 7, then `nonce_randomness`; every slot, active or not): a digest or a secret as
   its elements, a 64-bit integer as its limbs of §2.1, a bit as `0` or `1`, a path as
   its `nodes` from level 0 up then its `selectors` (§3.1), a list of digests in order.
   For PoQ it holds the items of §8.2 in table order likewise, except that `role` is its
   three role flags and `index` one element, as the circuit holds them. The hedge needs
   only an injective encoding of the secret inputs of fixed length, which this is;
5. `e`: 32 bytes of fresh operating-system entropy, drawn anew for each attempt (5
   elements on Goldilocks, 11 on KoalaBear, §2.2).

Every part has a fixed length for a given statement, suite and configuration, and `len`
is in the capacity, so distinct inputs are distinct sponge inputs.

The stream: after the last absorbing permutation, it yields lanes `D, …, W−2` in order
(the first `D` elements are the hedge digest `σ = state[D..2D]`); when they are used
up, lane `W − 1` is set to `1`, `P` is applied with the rest of the state kept (a
squeeze), and it yields lanes `D, …, W−2` again. A *generator* is such a stream read
through Plonky3's `rand` interface, so that each field element Plonky3 samples from it
is the next stream element (no rejection), an extension element `k` successive ones
(Plonky3's basis order) and a salt `SALT_ELEMS` successive ones:

- Goldilocks: `next_u64` returns `[u]` for the next stream element `u`. Plonky3 samples
  `Goldilocks::new(next_u64)` after a rejection test `next_u64 < p`
  (`goldilocks/src/goldilocks.rs:281-291`); `[u] < p` passes it first time and
  `Goldilocks::new` holds the value as is, so the element is `u`. `next_u32` returns the
  low 32 bits of `[u]`.
- KoalaBear: `next_u32` returns `2 · [u · 2^32 mod p]`. Plonky3 samples
  `MontyField31::new_monty(next_u32 >> 1)` after a rejection test `< p`
  (`monty-31/src/monty_31.rs:154-165`), i.e. reads the 31 bits as a Montgomery form
  (`MONTY_BITS = 32`), whose value is `[u · 2^32 mod p] · 2^{-32} = u`. `next_u64` is
  two such words, the first in the low half.
- `fill_bytes` writes successive words (`next_u64` on Goldilocks, `next_u32` on
  KoalaBear) in little-endian order, truncating the last.
- A generator seeded with 32 bytes `s` (`SeedableRng::from_seed`; `from_rng(g)` seeds
  it with 32 bytes of `g`'s `fill_bytes`) is the hedge stream of the input
  `bytes_to_elems(s)` alone (a `len` of 5 or 11, which no attempt root's input has: an
  attempt root absorbs the binding, the attempt, the public values, the witness and
  the entropy). The verifier key's public root (below) can have that length, 5 on
  Goldilocks for an 8- to 14-byte statement ID and 11 on KoalaBear for a 19- to 21-byte
  one (not the statement IDs of §2.6 O6, 15 and 22 bytes); it is public, and a child
  stream equals it only if the child's 32-byte seed is one fixed value
  (probability `≈ 2^{-247}`).

*Bulk randomness (`PROOF_RNG_CTR_V1`; normative).* A *bulk generator* of a 32-byte seed
`s` is keyed once by the hedge stream of `bytes_to_elems(s)` (the hedge generator seeded
with `s`, above), which serves nothing else, and then serves the stream of one of two
generators, the prover's choice:

- **Counter-mode Poseidon2.** The key `k` is the first `D` elements of the hedge stream
  (its digest `σ`). Block `i = 0, 1, 2, …` (`i < p`) is `P2(x)[D..W−1]`, lanes
  `D, …, W−2` (`W − 1 − D` elements: 7 on Goldilocks, 14 on KoalaBear), with
  `x = [i] ‖ tag(PROOF_RNG_CTR_V1) ‖ k ‖ 0^{W−2D−1} ‖ [1]` (the counter-mode blocks
  above). **`P2` is the Poseidon2 permutation of the suite's field and width with
  Plonky3's default constants (Poseidon2-GL-12, Poseidon2-KB-24) in every suite, the RPO
  suites included.** The stream is `block_0 ‖ block_1 ‖ …`, read through Plonky3's `rand`
  interface exactly as a hedge stream is: each sampled field element is the next stream
  element (no rejection), and `next_u64`, `next_u32` and `fill_bytes` are as above.
- **ChaCha12.** The key is the first 32 bytes of the hedge generator's `fill_bytes` (8
  KoalaBear words, min-entropy `8 · log2 p ≈ 247.9` bits, or 4 Goldilocks words, `≈ 256`
  bits), i.e. `ChaCha12Rng::from_rng` of the hedge generator. The generator is
  `ChaCha12Rng::from_seed(key)` (crate `chacha20` 0.10, nonce 0; `rand`'s `StdRng`):
  `next_u32`, `next_u64` and `fill_bytes` return its keystream as that generator does,
  and Plonky3 samples field elements from it by its own rejection test.

The blocks of either stream are independent, so the prover computes them ahead in
batches, in parallel and (counter mode) packed; the stream is the one defined here, bit
for bit, whatever the thread count (the references: `proof_rng_ctr_stream` of
`pq-primitives`, and `ChaCha12Rng` itself). Neither generator is run, bound (§2.6 O6) or
seen by a verifier: a proof made with either is verified identically, and the generator
is a prover setting, not part of the configuration list. Prover A's default is ChaCha12
in every suite: it proved faster than counter mode on `gl-p2`, `gl-rpo` and `kb-p2`, and
within the noise on `kb-rpo`, where counter-mode Poseidon2 is also a valid choice (the
measurements: the 2026-12-10 benchmark document, `docs/benchmarks`); and it adds no
primitive to any suite's trust base, as ChaCha12 is already the hiding PCS's.

Security assumption of each (a computational term of the zero-knowledge accounting
below, one per bulk generator of a proof, i.e. three per attempt):

- *Counter-mode Poseidon2*: `F_k(i) = P2([i] ‖ tag ‖ k ‖ 0 ‖ 1)[D..W−1]`, a truncated
  keyed permutation in counter mode, is a pseudorandom function of `i` under the secret
  key `k`. The key is a function of the fork's 32-byte seed, whose min-entropy is
  `≈ 256` bits on Goldilocks (4 words) and `8 · log2 p ≈ 247.9` bits on KoalaBear (8
  words, the same as a ChaCha12 key's). With `P2` a random permutation, `q` permutation
  queries find the key with probability about `q / min(p^D, 2^{H})`, `H` the seed's
  min-entropy (`p^D ≈ 2^256` on Goldilocks, `2^278.9` on KoalaBear): at most `2^-128` on
  Goldilocks and `2^-119.9` on KoalaBear at `q = 2^128`, the same bound as for the
  ChaCha12 keys; and two of a proof's `C < 2^24` blocks
  collide on the `D + 1` lanes the stream never reveals (`0..D` and `W − 1`) with
  probability about `C²/p^{D+1}`, below `2^-260`. Beyond the sponge assumption of the hedge, this needs `P2`
  to have no exploitable relation between permutation inputs that differ only in the
  counter lane (chosen, structured inputs under a secret key: the assumption of keyed
  counter or Farfalle-style modes on a permutation). On `gl-rpo` and `kb-rpo` it adds
  Poseidon2 to the suite's trust base, for the prover's randomness only (soundness and
  the verifier use RPO alone). On `gl-rpo-p2` and `kb-rpo-p2` Poseidon2 is already the
  proof permutation.
- *ChaCha12*: ChaCha12 is a pseudorandom generator, the assumption already made for the
  hiding PCS's masks (below).

*Generators of an attempt (normative).* Each attempt builds a fresh proving
configuration and its generators, in this order:

1. the *root*: the hedge stream of the input above; it is used only for the two forks
   below;
2. the hiding MMCS's generator: the bulk generator seeded with 32 bytes of the root's
   `fill_bytes`, passed to `MerkleTreeHidingMmcs::new`
   (`merkle-tree/src/hiding_mmcs.rs:72-82`); it draws the salts of every Merkle tree of
   the attempt's main, LogUp permutation-trace (`batch-stark/src/prover.rs:388`),
   quotient and randomizer commitments (`merkle-tree/src/hiding_mmcs.rs:172-179`);
3. the FRI MMCS: a hiding MMCS of the same hash, compression and cap height (wrapped as
   the extension MMCS), whose generator is the bulk generator seeded with the first 32
   bytes of the hiding MMCS's generator, drawn before that generator serves anything
   (the fork Plonky3's clone of the hiding MMCS makes with `from_rng`,
   `merkle-tree/src/hiding_mmcs.rs:99-106`, before any commitment); it draws the salts
   of the FRI layers;
4. the PCS's generator: the bulk generator seeded with the next 32 bytes of the root,
   passed to `HidingFriPcs::new` (`fri/src/hiding_pcs.rs:149-164`); it draws the
   ChaCha12 keys below and the randomizer polynomial's values
   (`fri/src/hiding_pcs.rs:766-773`).

No clone of the MMCS, the FRI MMCS or the PCS is made while proving (each would fork a
further child, a hedge generator, at `merkle-tree/src/hiding_mmcs.rs:99-106` or
`fri/src/hiding_pcs.rs:131-137`, and must then be added to this list). Every generator
is thus its own stream (the root's `len` differs from the children's hedge inputs, and
the children's 32-byte seeds, hence their keys, are distinct except with probability
`≈ 2^{-247}`). Every root element is used once, as a fork seed; a fork's hedge stream
is used only for its key; and every bulk-stream element is used once, either as a fork
seed (item 3) or a ChaCha12 key or as one random value: an opened salt reveals salts
only, never a seed, a key or the root. The verifying key's preprocessed commitment is
not part of an attempt: it is built with public salts (so that a verifier rebuilds the
key), which hide nothing (the preprocessed columns hold no secret). Its configuration takes hedge generators, no
bulk generator, as items 2–4 do (`from_rng`, the FRI MMCS's forked by Plonky3's clone),
from a *public root*: the hedge stream of `[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖
bytes_to_elems(suite)`, the statement ID and the suite name encoded as in items 1–2 of
the §2.6 O6 binding, with no secret, attempt counter or entropy. The salts are thus
fixed by the statement, the suite and the configuration, and a verifier rebuilds the key
from them alone; its generators are never drawn from while verifying.

**ChaCha12 in the hiding PCS (accepted, a project decision; normative).**
Prover A runs Plonky3 unpatched, and at the revision of §1.1 its hiding PCS forks a
`StdRng` (ChaCha12) from the PCS's generator with `StdRng::from_rng`, i.e. keyed by 32
bytes of that generator's bulk stream (in counter mode 4 Goldilocks or 8 KoalaBear
stream elements, `4 · log2 p ≈ 256` or `8 · log2 p ≈ 247.9` bits; in ChaCha12 mode 32
keystream bytes), once per call:

- ChaCha12 output: the trace randomization rows and the random codewords of each
  committed batch, i.e. of the main trace and of the LogUp permutation trace
  (`batch-stark/src/prover.rs:388`), one key per batch (`fri/src/hiding_pcs.rs:263-275`),
  and the quotient chunks' random columns and their masks `t_i`
  (`fri/src/hiding_pcs.rs:538-551`);
- straight from the bulk streams: the salts of every Merkle tree (the MMCS and FRI
  MMCS generators) and the randomizer polynomial's values (the PCS's generator).

Prover A's zero knowledge is therefore statistical up to these generators' advantages:
the written zero-knowledge proof owes one PRG term per ChaCha12 key of the hiding PCS
and one term per bulk generator of a proof (counter mode's PRF advantage or ChaCha12's
PRG advantage, above), on top of the statistical terms (D4, and the retry loop's
events). A prover that draws the masks from its bulk streams directly (prover B, §12)
has no hiding-PCS
ChaCha12 term.

**Zero-knowledge accounting (D4; informative).** The target is checked per proof and per
random-oracle query: the distinguishing advantage `Q_P·(ε_HVZK + q·L/2^s)`, over `Q_P`
proofs, `q` queries of the distinguisher to the proof hash (not the FRI queries) and `L`
salted leaves of `s` salt bits, is at most `2^-128` at `Q_P = q = 1`, i.e.
`s ≥ 128 + log2 L`, the binding salt rule. Over many proofs and queries the bound
degrades by the factor `Q_P·q`, paid from the salt margin `s − log2 L − 128` that the
calculator (`pq-security`) reports per configuration: 40.95 bits on Goldilocks and 3.95
bits on KoalaBear at the largest `L` of the benchmark matrix. The events the retry loop
excludes (`α` in a proper subfield of the extension; `ζ = 0`, at which Plonky3's opening
divides by zero, or `ζ` in the trace domain or the LDE coset) are handled by rejection
sampling: a released proof's `α` and `ζ` are random-oracle outputs conditioned on the
good set, the distribution a simulator samples and programs, and the attempt count is not
in the proof, so these events cost no statistical distance. The one residual is the
abort after the retry loop's 8 attempts, `Pr[bad]^8` (at most `2^-991.6` on KoalaBear
and `2^-1024` on Goldilocks), which the statistical total includes. ChaCha12 and the
bulk generators are the computational terms above, outside the statistical total.

One more event restarts prover A's attempt, and it depends on the witness: a zero LogUp
denominator, when the lookup challenge `α_L` equals the combination of a tuple of the
trace. Plonky3's batch inversion then panics with the message it also gives for `ζ` in
the LDE coset, and the loop retries both. A released proof's `α_L` is thus conditioned on
a witness-dependent set, at a statistical distance of at most `h·w/|EF|`, with `h` the
trace height before the zero-knowledge doubling and `w` the LogUp count weight per row.
A simulator, which has no trace, cannot sample from that set, so the term is in the
statistical total (at least 132.68 bits on KoalaBear and 170.73 on Goldilocks for the
statements of §6–§8).

*The masking budget (informative).* Plonky3's hiding PCS masks quotient chunk `i` as
`q_i + v_{H_i}·t_i`, with `v_{H_i}` the vanishing polynomial of the chunk's own domain
`H_i`: the mask is zero on `H_i`, so a chunk is unmasked there. A query lands in some
`H_i` with probability 1 at blowups 2 and 4, 1/2 at 8, 1/4 at 16 and 1/8 at 32, and then
opens the raw quotient value at its point `x`, a function of the trace and LogUp columns
at `x` and at `x·g`. Zero knowledge holds because those columns' own masks cover both:
the budget of a trace or LogUp column counts the points `{x_i} ∪ {x_i·g}` of the `q_F`
FRI queries and the conjugates of `ζ` and `ζ·g`, `2·q_F + 2k` values, which Plonky3's
rule `h ≥ 2·(q_F + k·points)` implies. Its factor 2 is therefore needed: a budget of
`q_F + k·points` would not cover `x·g`.

**Configurations prover A refuses (normative).** Before any commitment:
`log_blowup = 0`; no query; a folding arity of 1; fewer random codewords than the
extension degree; a grinding site above the cap (*Proof of work*); a configuration value
not below `p`; and, for the circuit's committed height `2h`, a final polynomial of `2h`
coefficients or more, an LDE coset beyond the field's two-adicity (so a KoalaBear query
index has at most 24 bits) and a salt length that fails the salt rule above (on
KoalaBear, with the lookups of every statement, exactly the LDE cosets of `2^24`
points). The checks that depend on the circuit are made when the key is set up
(`setup_key`), and by a verifier that rebuilds the key (`verify`). A prover or a
verifier that is given a key (`prove_with`, `verify_with`) does not repeat them: the key
must come from that setup, under the same configuration. The calculator refuses the same
shapes, or reports that they fail the salt rule.

A configuration over the masking budget, `h < 2·(q_F + k·points)`, is refused too, but
by Plonky3's hiding PCS and later. A commitment checks the budget for one opening point,
the preprocessed columns' at the key's setup first; the opening and the verifier check
it for the points of each matrix, two for the trace. So with
`2·(q_F + k) ≤ h < 2·(q_F + 2k)` the key is set up and the trees are committed before
the prover fails at the opening. No proof over the budget is returned or accepted. The
calculator does not refuse such a configuration: it reports that the budget is exceeded
and that the zero-knowledge check fails.

The statements' verifiers have a named minimum configuration, `ZkParams::minimum` of
`pq-prover`: `ρ = 1/8`, binary folding to a constant, 16 bits of query grinding, and 137
queries on Goldilocks or 135 on KoalaBear, the fewest that reach 128 bits composed in
the proven unique-decoding regime at that shape.

Properties. The binding and the counter make the streams of two attempts, and of two
proofs of different statements, configurations or byte inputs, distinct even when `e`
repeats or is constant, so no mask or salt is reused across two transcripts and the
retry loop gets fresh randomness on each attempt. With `e` uniform the stream is
uniform (`P` ideal); with `e` predictable it stays unpredictable to anyone without the
witness. The bulk streams inherit both through their keys, under their generator's
assumption. Each proof has one AIR instance, so Plonky3 draws from each generator in a
fixed order (with several instances, the quotient forks at
`fri/src/hiding_pcs.rs:533-538` would follow the thread schedule); hence identical
inputs (the same statement, witness, attempt and `e`) give the same proof, which
reveals nothing more than one proof. `e` and the generators' states are never absorbed
by the transcript or a Merkle tree; generator outputs enter the proof only as the random
values they are drawn for (salts, masks). The hedge's permutation inputs are apart from
the transcript's and the trees' by its tag (first blocks), lane `W − 1` (nodes) and the
IV-hit term (below), and so are the counter-mode blocks' by theirs (on `gl-rpo` and
`kb-rpo` they are not inputs of `P` at all). No other hash uses either tag.

Disjoint by construction, for every block and every node:

- a proof-sponge or counter-mode input and J: lane `W − 1` is `1`, in J it is `0`;
- a proof compression input and J: lane `2D` is `1`, in J it is `0`;
- a proof sponge's first block or a counter-mode block and S1, S2: capacity lanes
  `1..D` hold a proof tag, and the 18 tags are pairwise distinct and non-zero (checked
  for every suite);
- an RNG hedge's first block and a leaf's or the transcript's first block: capacity
  lanes `1..D` hold `tag(PROOF_RNG_V1)`, resp. another proof tag;
- a counter-mode block and the first block of a leaf, the transcript or a hedge:
  capacity lanes `1..D` hold `tag(PROOF_RNG_CTR_V1)`, resp. another proof tag;
- a proof-sponge or counter-mode input and a proof compression input: lane `W − 1` is
  `1`, resp. `0`.

Three groups of inputs must stay apart: the statement inputs (S1–S3, J), the proof's
public hashing (leaves, nodes and the transcript, which the verifier recomputes and a
simulator programs), and the RNG hedge and the counter-mode blocks (secret inputs). Leaves, nodes and the transcript
need not be separated from each other: all three are the proof's public random-oracle
uses, which the verifier recomputes and the zero-knowledge simulator programs as one
oracle; the secret data in leaves (trace rows) are hidden by their salts (D4), not by
separation. The remaining coincidences need a permutation output (a
sponge capacity after a block, or a digest `l`, `r` of a node) to hit a starting
capacity of another group: a proof sponge's later capacity or a node's `l` hitting an
S1/S2 capacity, a statement sponge's later capacity hitting a proof starting capacity,
or a later capacity of the hedge and of a leaf or transcript sponge hitting each other's
starting capacities. Of the `p^D` capacities, the starting capacities number `14p + 1`
for the statements (`[n, tag]` for the 13 statement tags and the wallet tag and any `n`,
and the zero capacity of S2, which is not a tag), `p + 1` for the public proof hashing
(`[len, tag(PROOF_LEAF_V1)]` for any `len`, and `[0, tag(PROOF_TRANSCRIPT_V1)]`) and `2p`
for the secret inputs (`[len, tag(PROOF_RNG_V1)]` for any `len`, and
`[i, tag(PROOF_RNG_CTR_V1)]` for any block index `i`; on `gl-rpo` and `kb-rpo` the latter
are not inputs of `P`, which only lowers the count; in the mixed suites the statement
inputs are inputs of the statement permutation and the other two groups' of the proof
permutation, so a query of one permutation meets only the starting capacities of its
own, which lowers the counts too). A query of one group can hit the
starting capacities of the other two: `(p + 1) + 2p = 3p + 1` for a statement query,
`(14p + 1) + 2p = 16p + 1` for a public proof query, `(14p + 1) + (p + 1) = 15p + 2` for
a secret query (a node's `l` meets only the `14p + 1` statement capacities: a node and a
hedge or counter-mode block differ in lane `W − 1`). All are `≤ 16p + 1 ≤ 17p`, so the
probability is `≤ 17/p^{D−1}` per query (the IV-hit term of §1.2):
`log2 17 − (D − 1) · log2 p` is `4.09 − 191.999999999 = −187.9` on Goldilocks and
`4.09 − 247.91 = −243.8` on KoalaBear, i.e. `2^-187.9` and `2^-243.8` per query,
`2^-59.9` and `2^-115.8` at `q = 2^128`. A later
input of one group equal to one of `E` inputs evaluated by another has probability
`≤ E/p^D` (a generic collision on the `D` output lanes). The zero-knowledge proof
assumes this separation, with these terms (reserved capacities, a reserved sponge
lane and a reserved compression lane), rather than an independent permutation instance.
No statement uses the four proof tags (`crates/statements/tests/permutations.rs` checks
every hash of the three checkers). The wiring into the prover is the proof system's.

## 2. Encodings

Reference implementation: `crates/primitives/src/encode.rs`. Every field element is
read as its canonical integer `[x] ∈ [0, p)`. The internal form of an element need not
be canonical (Plonky3 stores a Goldilocks element possibly unreduced, a KoalaBear
element in Montgomery form), so every integer read of an element uses its canonical
representative (`as_canonical_u64`), and deserialization rejects values `≥ p`. A
circuit cell is an element of `F_p`. Every decoder and checker rejects out-of-range
input. None of them reduces it. A circuit reads an element or a multi-limb value as an
integer only through a canonical decomposition, and proves every integer relation limb
by limb, never on one reconstructed element (§2.6, normative).

### 2.1 64-bit integers (limbs)

Values and slots are 64-bit unsigned integers, encoded as little-endian limbs whose
layout depends on the field (`limb_layout`):

| Field | Condition | Limbs | Bits per limb | Encoding of `v` |
|---|---|---|---|---|
| Goldilocks | `p > 2^63` | 2 | 32 | `[lo, hi]` |
| KoalaBear  | otherwise  | 4 | 16 | `[v_0, v_1, v_2, v_3]` |

Encoding: limb `i` is `⌊v / 2^{i·b}⌋ mod 2^b` for `b` bits per limb. Decoding:
`v = Σ_i [limb_i] · 2^{i·b}`.

*Why KoalaBear differs*: `p = 2^31 − 2^24 + 1 < 2^31`, so a 32-bit limb would wrap
modulo `p`. A limb `x` and `x + p` would get the same encoding: two values would share
one encoding, and a balance check could be cheated. A limb must stay below `p`, which
means at most 30 bits. 16 bits divides 64 and matches the usual 16-bit range-check
lookups.

Validity (`Limbs::from_elems`): exactly the layout's limb count (else
`WrongLimbCount`), and `[limb_i] < 2^b` for every limb (else `LimbOutOfRange`). On
valid limbs, encoding and decoding are inverse bijections between `[0, 2^64)` and the
valid limb vectors. In a circuit this is a range check of every limb to `b` bits.

### 2.2 Bytes to field elements

`bytes_to_elems(b)`: split `b` into chunks of 7 bytes if `p > 2^56` (Goldilocks), else 3
bytes (KoalaBear). The last chunk may be short. Each chunk is read as a little-endian
integer and becomes one element. A chunk is below `2^56` resp. `2^24`, hence below `p`,
so nothing is reduced. The empty input gives no element. Used for the DST names (§1.3)
and the byte inputs `msg` and `k_part_*` (§2.5). It has no length encoding and is not
injective across lengths: `"A"` and `"A\0"` give the same elements. Every use has a
fixed length (the 18 DST names; `msg` 32 bytes; `k_part_one`, `k_part_two` 16 bytes
each), and a byte input is absorbed only at its fixed length or length-prefixed; the
Fiat–Shamir transcript does both (its byte length, then the elements, §2.6 O6).

### 2.3 Digest order

The order is a user decision, 2026-12-07, recorded in the project's design notes. `a < b` (`digest_lt`) for `a, b ∈ F_p^D` compares
element by element from index 0, each element as its canonical integer in `[0, p)`: the
first index `i` with `[a_i] ≠ [b_i]` decides, `a < b ⇔ [a_i] < [b_i]`. Equal digests are
not less than each other. Every element takes part. It is the lexicographic order on
`([a_0], …, [a_{D−1}])`, a strict total order on `F_p^D`. Digests of different lengths
are not comparable (the implementation panics). Wherever digests are ordered (e.g. the
nullifier indexed Merkle tree), this is the order. In a circuit, every element compared
is decomposed canonically (§2.6 O1): its integer `[a_i]` is the canonical one, not
`[a_i] + p`.

### 2.4 Ticket integer and `VRF_order`

With `k = TICKET_LIMBS` (3 for Goldilocks, 5 for KoalaBear, §1.1):

- `VRF_order = p^k`: `≈ 2^192.0` (Goldilocks), `≈ 2^154.94` (KoalaBear).
- `ticket_int(d) = Σ_{i<k} [d_i] · p^i` for a digest `d ∈ F_p^D`.

`ticket_int` takes only the first `k` elements of the digest: `k ≤ D` in every suite
(`3 ≤ 4` on Goldilocks, `5 ≤ 9` on KoalaBear), a compile-time check of the reference
implementation (`crates/primitives/src/suite.rs`). It is a bijection from `F_p^k` onto
`[0, VRF_order)`, so a uniform digest gives a uniform ticket in `[0, VRF_order)`. The
lottery threshold modulo `VRF_order` is defined in §4. In a circuit, each `[d_i]` is
decomposed canonically (§2.6 O1); read as `[d_i] + p`, an element would give another
integer than the ticket integer, possibly not below `VRF_order`.

*Choice of `k`.* The stake `S` and every value count LEPTA, the indivisible unit:
1 LOGOS is `10^9` LEPTA, the hard cap `10^19` LEPTA `≈ 2^63.1`, the staking target
`3 · 10^18` LEPTA `≈ 2^61.4` (logos-lips, branch `tl/unique_commitments`,
`docs/blockchain/raw/overview-cryptoeconomics.md`, "Token Units and Precision";
`block-rewards.md`, `STAKE_TARGET`; `cryptarchia-total-stake-inference.md` 1.1.1, the
estimate in LEPTA). The order-2 lottery term is `⌊t1_constant / S²⌋` (§4.2), with
`t1_constant ≈ 2^{−10.77} · VRF_order`; the floor loses a relative `< S² / t1_constant`
of the term.

*Criterion:* `k` is the least integer such that the floor loses at most a relative
`≈ 5 · 10^-4` of the term for every `S < 2^64`, i.e. `⌊t1_constant / S²⌋ ≳ 2^11` at
`S = 2^64`, i.e. `VRF_order ≳ 2^150` (`2^149.8` for exactly `2^11`). A loss `ε` raises
the threshold at `α` by a relative `≈ ε · c·α/2` (`c = −ln(1−f)`), so at the criterion
by `≤ 4.3 · 10^-7` at `α = 1/20`, below the order-2 approximation error there
(`−4.8 · 10^-7`, §4.3), and the `10^-6` precision of §4.3 holds.

- `k = 2` / `4` (`VRF_order ≈ 2^128` / `2^124`) fail it: `t1_constant ≈ 2^117.2` (GL) /
  `2^113.2` (KB) is below `2^128`, so the term was 0, a loss of 100 %, above
  `S = 2^58.6` (GL) / `2^56.6` (KB), below the staking target, and the lottery fell back
  to the order-1 approximation (+0.085 % relative at `α = 1/20`).
- `k = 3` / `5` meet it: `t1_constant ≈ 2^181.2` (GL) / `2^144.2` (KB), so
  `⌊t1_constant / S²⌋ ≥ 10600561725322235 ≈ 2^53.2` (GL) / `74163 ≈ 2^16.18` (KB) for
  every `S < 2^64`. The loss is `< 9.5 · 10^-17` (GL) / `< 1.35 · 10^-5` (KB) for every
  64-bit `S`, and `< 2.8 · 10^-17` / `< 4.0 · 10^-6` up to the hard cap; the actual
  losses are `2.0 · 10^-17` / `3.6 · 10^-6` at the hard cap and `2.0 · 10^-18` /
  `1.2 · 10^-6` at `S = 2^64 − 1` (§4.3).

### 2.5 Public value encoding

The public inputs of §6.1, §7.1 and §8.1 are given to the proof system as field
elements, range-checked in the circuit (with canonical decompositions, §2.6 O1, wherever
an element is read as an integer). With `b = 32` on Goldilocks and `b = 16` on KoalaBear
(the limb width of §2.1):

| Public value | Encoding | Range |
|---|---|---|
| 64-bit integers: slots, `reward_value` | limbs of §2.1 | every limb `< 2^b` |
| `excess_value` (ZKTransfer output, `≤ 4 · (2^64 − 1) < 2^66`) | little-endian base-`2^b` limbs: 3 × 32-bit (Goldilocks), 5 × 16-bit (KoalaBear) | every limb `< 2^b` |
| quotas `core_quota`, `leader_quota`, `pow_quota` (and the witness `index`) | one element each | the selected quota and `index` `< 2^20` (§8.5 Q2) |
| `t0`, `t1`, `pol_t0`, `pol_t1`, `pow_blend_difficulty` | little-endian base-`2^b` limbs, `⌈log2(VRF_order) / b⌉` of them: 6 (Goldilocks, `⌈192.0 / 32⌉`), 10 (KoalaBear, `⌈154.94 / 16⌉`) | every limb `< 2^b`, and the value `< VRF_order` (else `PublicOutOfRange`) |
| digests | `D` elements | canonical by type |
| flags | one element each | a bit |
| `msg` (32 bytes), `k_part_one`, `k_part_two` (16 bytes each) | bytes, absorbed into the Fiat–Shamir transcript at their fixed length, as their byte length then `bytes_to_elems` (§2.2): `msg` as 1 + 5 elements (Goldilocks) or 1 + 11 (KoalaBear), each `k_part_*` as 1 + 3 or 1 + 6 | none: in no constraint; a verifier rejects another length |

What the transcript absorbs, in which order and encoding, is §2.6 O6; the transcript
itself is the duplex of §1.5.

Quotas are `u32` in the reference implementation. A quota `≥ p` (possible on KoalaBear
only) has no encoding as one element, so the native checker rejects it as well: the
selected quota is already rejected by Q2 (`IndexOverQuota`, since it is `≥ 2^20`), and
the quota of another role is rejected by Q0 (`PublicOutOfRange`, §8.5).

### 2.6 Circuit obligations (normative)

The reference implementation checks the statements over integers and typed values, which
makes several conditions implicit: a value is a `u64`, a sum a `u128`, a hash input has
the length and the zero lanes of its definition. A circuit computes in `F_p` and must
enforce each of them. The obligations O1–O6 bind the AIR and the proof system. Each
states the attack it prevents and the negative tests the implementation runs: witnesses, traces or proofs that a careless AIR or verifier accepts and that
must be rejected. The native checkers cannot express most of them, since their types
exclude them; they are tests of the AIR and of the verifier.

**From field to integer.** A circuit equation holds modulo `p`. It proves the equation
of integers only when the integer values of its two sides differ by less than `p`, which
the range checks of every limb, carry and borrow in it must establish. Every integer
relation of §2–§8 (a comparison, a sum, a product, a reduction) is proven by such
equations, limb by limb or column by column. No 64-bit value, and no other multi-limb
integer, is ever reconstructed as one field element: on Goldilocks the range-valid limbs
`(1, 2^32 − 1)` reconstruct to `1 + (2^32 − 1) · 2^32 = p ≡ 0`, and on KoalaBear the
limbs `(1, 32512, 0, 0)` of `p = 0x7f000001` do the same (8 657 571 868 multiples of `p`
lie below `2^64`).

A comparison `a < c` of two integers in `m`-bit limbs is a *borrow chain*:
`c − a − 1 = Σ_k d_k · 2^{mk}` with, in column `k`,
`c_k − a_k − β_{k−1} = d_k − 2^m · β_k` (`β_{−1} = 1`), every `d_k < 2^m`, every borrow
`β_k` a bit and the last borrow 0. Each column's two sides differ by less than
`2^{m+1} + 2 < p`. `a ≤ c` is the same chain with `β_{−1} = 0`. The last borrow is a
constrained bit: where the statement requires the comparison (P0–P4, Q0–Q2, the
residue and canonical checks of O1 and O3) it is constrained to 0. Where the comparison
is one alternative (P5 and the unspent part of Q4: `next_nf = 0^D` or `nf < next_nf`)
or, in PoQ, where only the selected role's check must hold (Q3–Q5), the last borrow is
an output bit. The bit that enters is `1 − β`, with `β` the last borrow: a last borrow
of 1 means the comparison fails. `1 − β` enters the disjunction, and the bits `1 − β` of
the lottery, unspent and PoW comparisons enter the role check of §8.5, as the circom's
`is_leader` and `is_winning_pow` do. Every range check of a chain (its limbs,
differences and borrows) stays unconditional, whatever the role. A one-element
difference `c − a − 1 < 2^w` is a sound comparison only for operands below `2^w` with
`2^{w+1} ≤ p` (Q2: `w = 20`), since a negative difference must wrap above `2^w`. It is
not a comparison of field elements: on Goldilocks every element is below `2^64`, so
range-checking `[c] − [a] − 1` to 64 bits accepts everything. Elements are compared by a
borrow chain on their canonical limbs.

**O1. Canonical decomposition.** In a circuit, an element read
as an integer is decomposed into limbs *and* the decomposition is proven canonical, i.e.
the integer it denotes is `< p`, as circom's `Num2Bits_strict` / `AliasCheck` do
(`misc/comparator.circom:15-16`). Range-checking the limbs alone is unsound: on
KoalaBear, `x` and `x + p` are both below `2^32`, so both decompose into two 16-bit
limbs, and a prover could read the element as either integer. (For example, on
Goldilocks `x = lo + 2^32 · hi` with `lo, hi < 2^32` and `hi = 2^32 − 1 ⇒ lo = 0`, since
`p − 1 = (2^32 − 1) · 2^32`; on KoalaBear `x = lo + 2^16 · hi` with `lo, hi < 2^16`, `hi
≤ 0x7f00`, and `hi = 0x7f00 ⇒ lo = 0`, since `p − 1 = 0x7f00 · 2^16`.) Likewise every
multi-limb integer that a circuit takes or derives is held in limbs range-checked to
their width and, where its bound is not a power of two, proven below its bound. A range
check to `w` bits with `2^w < p` is already canonical. The complete list:

| Where | Integer | Obligation | If omitted |
|---|---|---|---|
| digest order (§2.3): P4, P5, Q4 (unspent) | every compared element of `low_nf`, `nf`, `next_nf` | canonical, `< p` | a spent note proves non-membership (below); soundness-critical |
| ticket integer (§2.4): P2, Q4 (lottery); PoW ticket (§8.4): Q5 | the first `k` elements `[d_i]` | canonical, `< p` | a non-canonical read only raises `ticket_int`, by `≥ p^{i+1}`, which never wins more; required so that the ticket integer is a function of the digest |
| 64-bit integers (§2.1): `value_i`, `value'_j`, `value`, `slot`, `pol_sl`, the window slots, `reward_value` | 2 / 4 limbs | each `< 2^b` | inflation (O2); many encodings of `pol_sl` (§8.5 Range) |
| `excess_value` (§2.5) | 3 / 5 limbs | each `< 2^b` | inflation (O2) |
| `index`, the selected quota (Q2) | one element | `< 2^20`; `index < quota(role)` as `quota(role) − index − 1 < 2^20`, sound since both are `< 2^20` and `2^21 ≤ p` | unbounded quota |
| `t0`, `t1`, `pol_t0`, `pol_t1`, `pow_blend_difficulty` (§2.5; P0, Q0) | 6 / 10 limbs | each `< 2^b`, and the value `< VRF_order` by a borrow chain against the constant limbs of `VRF_order` | a statement the native checkers reject |
| threshold residue `r` (O3) | `m`-bit limbs | `r < VRF_order` by a borrow chain | every note wins every slot (O3) |
| quotient `q` (O3) | `m`-bit limbs | `q < 2^128` | the columns of `q · V` are unbounded |
| multiplication limbs (O3) | the `m`-bit limbs of `v`, `t0`, `t1`, `q`, `r`, `[d_i]`, `pow_blend_difficulty`, with `m` dividing `b` (16 on Goldilocks, 8 on KoalaBear) | each `< 2^m`; each encoding limb split on its own, `e = Σ_j x_j · 2^{mj}`; each `[d_i]` split canonically | a wrapped product, or a 64-bit recomposition that aliases (O3) |
| product and radix-conversion carries (O3) | one per column | range-checked to the column's bound (O3) | any threshold (O3) |
| C5 carries (O2) | one per column | `c_k ∈ [−8, 7]` | any balance (O2) |
| comparisons: Q1 (`pol_sl − first`, `last − pol_sl`), `ticket_int < r` (P2, Q4), `ticket_int < pow_blend_difficulty` (Q5), `r < VRF_order`, the public values `< VRF_order` (P0, Q0), the per-element comparisons of the digest order (P4, P5, Q4; gadget below), the KoalaBear `hi ≤ 0x7f00` above; `index < quota(role)` (Q2, one element, above) | borrow chains: one borrow per limb | each borrow a bit; the difference limbs range-checked; the last borrow 0, or an output bit (P5 and Q4 disjunctions; Q4, Q5 role check; above) | a slot outside the window (Q1), a losing ticket that wins, a spent note unspent (P5, Q4) |
| radix conversion, ticket ↔ threshold (O3) | `ticket_int` in `m`-bit limbs | the exact identity `ticket_int = Σ_{i<k} [d_i] · p^i` | any ticket integer |

*Digest order gadget.* `a < b` on digests (§2.3) is decided at the first index where
they differ, and that index is not a free hint. Two forms:

- *Per element* (every comparison): `eq_i` by an inverse gadget, `lt_i = 1 − β_i` with
  `β_i` the last borrow of a borrow chain `[a_i] < [b_i]` on canonical limbs, and the
  bit `a < b` as `Σ_i lt_i · Π_{t<i} eq_t` (at most one term is 1). It computes the bit
  whatever its value, so a comparison whose result is an output bit must use it: P5's
  `nf < next_nf` (the alternative to `next_nf = 0^D`) and both comparisons of Q4
  (`low_nf < nf`, `nf < next_nf`), whose bits enter the role check of §8.5 and may be
  0 in a proof of the Core or Pow role.
- *One-hot selector* (a required comparison only, last borrow constrained 0: P4). With
  a one-hot selector `s` (bits, `Σ_i s_i = 1`) and `pre_i = Σ_{t>i} s_t` (1 before the
  selected index), the circuit constrains `pre_i · (a_i − b_i) = 0` for every `i`
  (equality of elements, which is equality of canonical integers) and `[a_j] < [b_j]`
  at the selected index `j`, by a borrow chain on canonical limbs. It cannot express
  a false comparison: for `a ≥ b` no selector satisfies it. Used for an output bit, it
  would leave honest witnesses unsatisfiable (P5 with `next_nf = 0^D`, Q4 in a Core or
  Pow proof), a loss of completeness.

A deciding index that is only a hint, with the earlier elements unconstrained, lets a
prover decide at a later index: `a < b` whenever some element of `a` is below that of
`b`.

*Attack (digest order).* A spent `nf` has the low leaf `(low_nf, nf)`, so P5 / Q4 need
`nf < next_nf` with `next_nf = nf`. Reading an element `next_nf_e` as `[nf_e] + p` (the
first element whose shifted value fits the decomposition: every element on KoalaBear,
`[nf_e] < 2^32 − 1` on Goldilocks) makes `next_nf > nf`: the spent note proves itself
unspent, leads again (PoL) and counts again for the Leader quota (PoQ).

*Negative tests.* (N1a) The low leaf `(low_nf, nf)` of a spent note, with an element of
`next_nf` decomposed as `[nf_e] + p`: P5 and the unspent check of Q4 reject it (on
KoalaBear in a full witness; on Goldilocks at least on the comparison gadget, with an
element below `2^32 − 1`). (N1b) An element of the lottery ticket decomposed as
`[d_i] + p`: rejected. (N1c) `pol_t0`, `t1` or `pow_blend_difficulty` equal to
`VRF_order`, with limbs in range: rejected (P0, Q0). (N1d) Digests `a`, `b` with
`[a_0] > [b_0]` and `[a_1] < [b_1]`, and the deciding index claimed to be 1: `a < b` is
rejected (P4, P5, Q4). (N1e) `index = quota(role)`: rejected (Q2).

**O2. ZKTransfer integers.** C1, C4 and C5 of §6.5 are proven limb-wise, with the
`L` limbs (2 / 4) of every value range-checked to `b` bits (§2.1):

- C1, C4: `(1 − a_i) · value_{i,k} = 0` and `(1 − b_j) · value'_{j,k} = 0` for every
  limb `k`. With the range checks, each limb is 0 as an integer.
- C5: with `K` the limb count of `excess_value` (3 on Goldilocks, 5 on KoalaBear,
  §2.5), its limbs `e_k` range-checked to `b` bits, `c_{−1} = 0`, and the value limbs
  taken as 0 for `k ≥ L`, the `K` column equations

      Σ_i value_{i,k} + c_{k−1} = Σ_j value'_{j,k} + e_k + 2^b · c_k,    k < K,

  with every carry range-checked to `c_k ∈ [−8, 7]` (`c_k + 8` to 4 bits) and the last
  carry `c_{K−1} = 0`. A column holds 4 input limbs, 8 output limbs and an excess limb,
  so the honest carries lie in `[−8, 3]` for `k < L` and are 0 for `k ≥ L`. The
  two sides of a column differ by less than `2^{b+4}` (`2^36` on Goldilocks, `2^20` on
  KoalaBear), below `p`, so each column holds over the integers, and their weighted sum
  is `Σ_i value_i = Σ_j value'_j + excess_value` exactly, with `excess_value ≥ 0`: this
  is C5 and the `excess_value` of §6.3. All slots enter the sums: an inactive slot's
  limbs are 0 (C1, C4).
- No value and no sum is reconstructed as one field element.
- *Other slot counts.* The statement of §6 has `(I, O) = (4, 8)` input and output slots.
  The reference circuit is parameterized by `(I, O)`, `I, O ≥ 1`, to size other shapes,
  with the same constraints per slot and, in C5:
  - the carries in `[−O, −O + 2^w)`, `w = ⌈log2(I + O)⌉` (`[−8, 7]` at `(4, 8)`), a
    superset of the honest `[−O, I − 1]`;
  - the no-wrap condition `(3·(I + O) + 3) · 2^b < p`, checked when the circuit is built:
    at the enforced carry bounds the two sides of a column differ by less than its left
    side;
  - `K = ⌈66/b⌉` limbs for `excess_value`, whatever `I`. They hold every excess while
    `I · (2^64 − 1) < 2^{bK}`: `I ≤ 2^32` on Goldilocks, `I ≤ 2^16` on KoalaBear;
  - the verifier refuses an `excess_value ≥ 2^{64 + ⌈log2 I⌉}`, which no `I` values sum
    to (`2^66` at 4).

  The nonce seed then hashes `I` nullifiers (§5.2). The verifier fixes the shape; it is
  never read from the proof or the instance. Two shapes have the same statement ID: their
  transcripts differ by the circuit digest, whose first item holds the number of public
  values (O6), and their nonce seeds by the input length in the sponge capacity. A shape
  other than `(4, 8)` is not a statement of this document; one that becomes a statement
  takes a statement ID of its own.

*Attack.* The three natural in-field forms are unsound. (1) C1 on the reconstructed
value: on Goldilocks an inactive input with limbs `(1, 2^32 − 1)` passes `(1 − a_i) ·
(lo + 2^32 · hi) = 0` (it reconstructs to `p ≡ 0`), needs no path and no nullifier, and
adds `p ≈ 1.84 · 10^19` LEPTA, 1.8× the supply, to a limb-wise balance: up to 3 inactive
slots per transfer (§6.5, precondition). On KoalaBear every multiple of `p` below `2^64`
does the same. (2) The balance as one field equation: on Goldilocks it accepts `Σ_j
value'_j = Σ_i value_i + p`; on KoalaBear it wraps at `p ≈ 2^31`. (3) Column equations
with unbounded carries: `c_0 = (Σ_i value_{i,0} − Σ_j value'_{j,0} − e_0) · 2^{−b} mod
p` satisfies column 0 for any limbs, and so on: any balance.

*Negative tests.* (N2a) An inactive input with limbs `(1, 2^32 − 1)` (Goldilocks) or
`(1, 32512, 0, 0)` (KoalaBear), and outputs carrying `p` LEPTA more than the active
inputs: rejected. (N2b) `Σ_j value'_j = Σ_i value_i + p` on Goldilocks, with column
equations and carries that satisfy the single field equation: rejected. (N2c)
`Σ_j value'_j = Σ_i value_i + 1`, with each carry the field solution of its column:
rejected.

**O3. Lottery threshold and ticket comparisons.** `V = VRF_order = p^k` is
not the order of the circuit field. With `t0`, `t1` the public constants (`< V`, P0 /
Q0) and `v` the note value, the threshold of §4.2 is proven by:

- the integer identity `v · (t0 + t1 · v) = q · V + r`;
- `r < V`, by a borrow chain against the constant limbs of `V`; the threshold is `r`;
- `q < 2^128`, by its limbs. The left side is at most `(2^64 − 1) · 2^64 · (V − 1)
  < 2^128 · V`, so the true quotient is at most `2^128 − 2^64 − 1` (both fields) and the
  128-bit bound admits it; with `r < V` the identity then fixes `q` and `r` as the
  quotient and the residue. The bound fixes the size of `q · V`, so that both sides of
  the identity have the same limbs;
- `wins ⇔ ticket_int < r`, a borrow chain in a common radix (below).

*Multiplication limbs.* The encoding widths of §2.1 and §2.5 (`b` = 32 / 16) are not
multiplication widths: on KoalaBear one product of two 16-bit limbs,
`(2^16 − 1)^2 = 2^32 − 2^17 + 1`, exceeds `p`; on Goldilocks one product of two 32-bit
limbs is below `p` by only `2^32`, so a column of two products, or of one product and a
carry, can reach `p`. A circuit splits each encoding limb into multiplication limbs of
`m` bits, with `m` dividing `b`: `e = Σ_{j<b/m} x_j · 2^{mj}`, each `x_j < 2^m`. The
split is exact, both sides being below `2^b < p`, and involves one encoding limb only. A
width that does not divide `b` makes a multiplication limb straddle two encoding limbs,
and the split becomes a recomposition across them, e.g. `e_0 + 2^32 · e_1 =
Σ_j x_j · 2^{30j}` on Goldilocks: a 64-bit value as one field element, the form that
"From field to integer" forbids (it aliases modulo `p`). The recommended widths are
`m = 16` on Goldilocks and `m = 8` on KoalaBear. `q` and `r` are born as `m`-bit limbs,
and each `[d_i]` is split canonically (O1). Every product column `j` is carried:

    Σ_{a+c=j} x_a · y_c + carry_{j−1} + addend_j = z_j + 2^m · carry_j

with `z_j < 2^m` and `carry_j` range-checked to `w` bits. *Rule (no wrap):* a column
equation holds over the integers only if both of its sides, at the bounds that the range
checks enforce (not at the honest values), stay below `p`:

    left:  n · (2^m − 1)^2 + (2^w − 1) + (2^m − 1) < p
    right: (2^m − 1) + 2^m · (2^w − 1) < p

with `n` the number of limb products in the column, one addend limb, and `w` large
enough for the honest carries. A column with signed terms must lie, at the enforced
bounds, within one window of `p` consecutive integers. The most products per column
under both bounds, with power-of-two carry ranges (the widths 30, 31, 13 and 14 do not
divide `b` and are shown only to illustrate the rule):

| Field | `m` | products per column | carry bits `w` |
|---|---|---|---|
| Goldilocks | 32 | 0 (one product and a carry can reach `p`) | — |
| Goldilocks | 31 | 2 | 32 |
| Goldilocks | 30 | 8 | 33 |
| Goldilocks | 16 | 2 147 516 416 (≈ `2^31`) | 47 |
| KoalaBear | 16 | 0 (one product exceeds `p`) | — |
| KoalaBear | 14 | 4 | 16 |
| KoalaBear | 13 | 16 | 17 |
| KoalaBear | 8 | 16 448 | 22 |

At the recommended widths the operands have `⌈64/m⌉` limbs for `v` (4 on Goldilocks, 8
on KoalaBear), 12 / 20 for `t0`, `t1`, `r` and `V`, 8 / 16 for `q`, and 4 / 4 for each
`[d_i]`. The longest columns are those of `q · V` (8 / 16 products) and of the radix
conversion below, `Σ_{1≤i<k} [d_i] · p^i` (8 / 16 products, plus the addend `[d_0]`,
since `p^0 = 1`); the products by `v` have 4 / 8. Honest carries fit in 19 / 12 bits,
far inside both bounds. A circuit may use other widths dividing `b`, or another
schedule, when both bounds hold for each of its columns.

*Radix conversion.* The ticket integer is in base `p` (§2.4), the threshold in base
`2^m`. The circuit computes `ticket_int = Σ_{i<k} [d_i] · p^i` in `m`-bit limbs with
carried columns as above, from the canonical limbs of `[d_i]` (O1) and the constant
limbs of `p^i`, then compares it with `r` by a borrow chain. The PoW win (Q5) is the
same conversion of the PoW ticket and a borrow chain against `pow_blend_difficulty` (its
encoding limbs split to `m` bits), with no reduction. Converting the threshold to base
`p` instead is equally valid if it is proven as an exact identity.

*Attack.* If only the limbs of `r` are range-checked, `(q − 1, r + V)` also satisfies
the identity, and `r + V ≥ V > ticket_int` wins. The container of `r` is 192 bits on
Goldilocks (6 × 32 bits in the encoding of §2.5, 12 × 16 at `m = 16`) and 160 bits on
KoalaBear (10 × 16, or 20 × 8 at `m = 8`): the same in both representations, and a
wider container only widens the attack. The forgery needs `q ≥ 1`, which holds for every
`v ≥ 1`: `v · (t0 + t1 · v) ≥ t0 + t1 = V + t0 − ⌊t1_constant / S²⌋ ≥ V`, since
`t0 ≥ ⌊t1_constant / S²⌋` for every `S ≥ 1` (§4.2). On KoalaBear `⌊2^160 / V⌋ = 33`, so
`r + V` fits for every `r`: every note of value `≥ 1` wins every slot. On Goldilocks
`⌊2^192 / V⌋ = 1` and `2^192 − p^3 ≈ 2^161.58`, so `r + V` fits when `r < 2^192 − p^3`,
i.e. for every note whose honest win probability is below `2^-30.4` (`α < 2^-25.5`,
below ≈ 20.6 LOGOS at `S = 10^18`, one LEPTA included): such a note wins every slot. The
result is forged leadership in every PoL proof and every PoQ Leader proof. A product
column that wraps modulo `p` (16-bit limbs multiplied on KoalaBear), or a carry range
checked too wide for the right-hand bound, gives the same freedom.

*Negative tests.* (N3a) For a note that loses honestly, the witness `(q − 1, r + V)`
with the limbs of `r + V` in range: rejected by P2 and by the lottery check of Q4. On
KoalaBear any note serves; on Goldilocks the note needs `r < 2^192 − p^3` (e.g. a value
of 1 LEPTA), in either representation. (N3b) A product or conversion column whose carry
is the field solution of its equation, outside its range: rejected. (N3c)
`ticket_int = r` and `ticket_int = pow_blend_difficulty` (strictness): lose. (N3d) A
multiplication-limb split of a value across two encoding limbs (a 64-bit recomposition)
that aliases modulo `p`: rejected.

**O4. Constant lanes.** Every lane that the hash definitions of §1.2–§1.4 fix is a
constant of the AIR (preprocessed or fixed by the constraints), never a witness value:

- (a) the initial capacity of every sponge: `state[0] = n`, the input length of the
  derivation (§5.2 table), and `state[1..D] = tag(dst)`, the tag of its DST (§1.3);
- (b) the initial rate: zero, so the first block's rate lanes are the first `R` inputs;
- (c) the zero-filled tail of the last block;
- (d) Jive: the lanes `2D..W` of the input are zero (§1.4), for the Merkle nodes and for
  the output nonces;
- (e) the right input `[i, 0, …, 0]` of output nonce `i` (§5.2): `i` the constant index
  of the output slot, the other `D − 1` elements zero;
- (f) the PoQ Leader `x = limbs(pol_sl) ‖ 0^{D−L}` (§8.4): the `D − L` padding elements
  zero;
- (g) the reads: a digest is read only from `state[D..2D]` (the nullifier key from its
  first `SE` elements), a compression output only as in §1.4 step 2; no other output
  lane enters a constraint;
- (h) state continuity: in a hash of several blocks, the input of permutation `j + 1` is
  the output of permutation `j` with block `j + 1` added into `state[D..W]`, every
  capacity lane carried unchanged. The multi-block hashes (§5.2 table) are, on
  Goldilocks, the note commitment (2 permutations), the nonce seed (3), the lottery
  ticket (2) and the entropy contribution (2); on KoalaBear, the note commitment (3),
  the eligible set leaf and the nullifier IMT leaf (2 each), the nonce seed (3), the
  lottery ticket (2), the entropy contribution (2) and the selection randomness (2).
  (The proof system's own sponges follow §1.5 as well, lane `W − 1` set before every
  permutation; that is the prover's obligation, not the statement AIR's.)

The tags are not computed in the circuit (they are constants of the suite, §1.3), and
each derivation has the permutation count of §5.2. Free tail lanes (c) of a careless
AIR, for every derivation of §5.2:

| Hash | Goldilocks (`R = 8`): `n`, free tail lanes | KoalaBear (`R = 15`): `n`, free tail lanes |
|---|---|---|
| nullifier key (`NF_KDF_V1`) | 3, 5 | 6, 9 |
| public key (`KDF`) | 3, 5 | 6, 9 |
| note commitment | 14, 2 | 31, 14 |
| note nullifier | 7, 1 | 15, 0 |
| eligible set leaf | 8, 0 | 18, 12 |
| nullifier IMT leaf | 8, 0 | 18, 12 |
| nonce seed | 19, 5 | 42, 3 |
| lottery ticket | 13, 3 | 28, 2 |
| entropy contribution | 9, 7 | 19, 11 |
| reward nonce | 5, 3 | 10, 5 |
| PoW ticket | 7, 1 | 15, 0 |
| selection randomness | 8, 0 | 16, 14 |
| key nullifier | 4, 4 | 9, 6 |
| Jive: output nonce, Merkle node (`l ‖ r`, zero lanes `2D..W`) | 8, 4 | 18, 6 |

The capacity lanes (a), the initial rate (b) and, in a multi-block hash, the carried
state (h) are free inputs in every suite as well, whatever the tail.

*Cells that no constraint fixes.* "Never a witness value" is about the lanes above. The
trace also has cells that the prover may set to anything, and each is harmless only
because nothing reads it. A change to the AIR that starts to read one of them must
constrain it.

- In the AIR: the input of every padding permutation (its rounds are checked, its entry
  is not; its absorb mask, digest output and port counts are 0); the Merkle `bit` column
  outside the Jive rows and on the output row of a Jive permutation (a port reads it only
  for a Merkle level, on another row); `w_k` in an unbound gate slot and on the rows past
  the gate rows (its count and its coefficient are 0); `mult` on every row (the byte bus
  balances only for the number of queries of each byte, up to the split between the rows
  that repeat the table).
- In the statements, as witness values: the data of inactive ZKTransfer slots (an input's
  keys, nonce and path, an output's `pk'_j` and `stake_pk'_j`); the data of the PoQ roles
  not selected (the core key and path, the PoW nonce, the note and its paths, `pol_sl`
  within the window); the selector `s` of C2, at any value with
  `Σ_e s_e · (N_{i,e} − N_{j,e}) ≠ 0`; the inverse of an equality gadget where the
  difference is 0, and of the canonical-decomposition gadget where the low limb is 0.
- Values that no constraint uses: the digest elements of a Merkle leaf, read only by the
  link to the first level; the digest elements a derivation drops (those from `SE` on of
  the nullifier key's digest, those from `k` on of a ticket); `msg` and `k_part_*`, bound
  by the transcript (O6).

None changes a public value or a constrained bit. The honest prover fills each with a
fixed function of its inputs (0 for an inverse that does not exist, the first index that
differs), and they are in the masked trace.

*Attack.* A free lane is a free input of the hash. A free lane of the note nullifier (a
tail lane on Goldilocks; the length or a tag lane in every suite) gives fresh nullifiers
for a spent note, `p` per free lane, which pass the IMT non-membership and C2: unlimited
double spends. A free lane of the lottery ticket lets the prover grind the ticket: a
note whose honest win probability is `w` wins any slot after ≈ `1/w` hashes (PoL and the
PoQ Leader role). A free lane of the PoW ticket wins the Pow role at will. A free lane
of the entropy contribution lets a leader choose its contribution to the epoch nonce. A
free lane of the key nullifier, of the selection randomness or of the Leader `x` padding
gives fresh key nullifiers for one key and index: unlimited PoQ quota. A free lane of an
output nonce (its padding or its Jive lanes) or of the nonce seed makes the output
nonces prover-chosen, which breaks RFC-588 uniqueness (§6.5, precondition). A witness
`n` or tag collapses the domain separation of §1.2–§1.3. A free lane elsewhere (key
derivations, commitments, set and IMT leaves, reward nonce) computes another function
than the one the ledger and the other statements use, and is excluded whatever its
immediate use. Free Jive lanes on a Merkle node do not make path forgery cheaper, but
void the bounds of §1.4, which assume them zero.

*Negative tests.* (N4) A trace honest except for one of these lanes, set non-zero with
the permutation recomputed: rejected, for each of a tail lane of the note nullifier
(Goldilocks), of the lottery ticket, of the PoW ticket (Goldilocks), of the entropy
contribution and of the key nullifier (both fields); the length lane and one tag lane of
the note nullifier; lane `2D` of an output-nonce compression and of a Merkle node; the
second element of `[i, 0, …, 0]`; one padding element of the Leader `x`; and, in a
multi-block hash (the lottery ticket in both fields), one capacity lane of the second
permutation's input changed from the first permutation's output.
`crates/air/tests/hash.rs` runs (N4) on the sponge and Jive AIR in all four suites, for
every capacity lane, tail lane, Jive zero lane and carried capacity lane of every
derivation of the table above, and for a digest read from other lanes (g); the second
element of `[i, 0, …, 0]` (e) and the Leader padding (f) are values of a call's input,
fixed by the statement AIRs, not by the hash AIR. The statement AIRs (`crates/circuit`)
embed that AIR (`CircuitBuilder::hash`, `compress`, `merkle_root`, every data lane bound
to a wire: `crates/circuit/tests/hash.rs` `no_unbound_lane`) and fix (e) and (f): (e) the
right input of output nonce `j` is the constant wires `[j, 0, …, 0]`
(`statements::transfer`, `CircuitBuilder::constant`, row-0 bus tuples with literal
fields), (f) the Leader padding is the constant 0 folded into the gate coefficients of
the `x` mux (`statements::poq`). The statement-level (N4) tests run in all four suites:
`tests/transfer.rs` `nonce_padding_lane_rejected` (e) and `nullifier_key_reads_first_se`
(g); `tests/pol.rs` `lottery_ticket_tail_lane_rejected`, `entropy_tail_lane_rejected`
and `lottery_ticket_capacity_not_carried_rejected` (h); `tests/poq.rs`
`leader_padding_rejected` (f), `key_nullifier_tail_lane_rejected` and
`pow_ticket_tail_lane_rejected`.

**O5. Digest equality and distinctness.**

- Every equality of digests compares all `D` elements: C3
  (`a_i · (root_{i,e} − tx_cm_root_e) = 0` for every `e < D`), P1, P3, Q3 (registered),
  Q4 (aged), and the zero test `next_nf = 0^D` of P5 and Q4. Where the result is a bit
  rather than a requirement (Q3, Q4 and the `next_nf = 0^D` alternative of P5 and Q4),
  it is the product over all `D` elements of per-element equality bits, each proven by
  an inverse gadget (`δ · inv = 1 − eq`, `δ · eq = 0` for the difference `δ`).
- C2 (`a_i ∧ a_j ⇒ N_i ≠ N_j`) is proven by an inverse: of the difference of one
  element, at an index the prover chooses where they differ, or of a combination `Σ_e
  γ^e · (N_{i,e} − N_{j,e})` with `γ` an extension-field challenge drawn after the
  nullifiers are fixed. An inverse proves distinctness soundly whatever the combination;
  a fixed public linear combination is not complete: it vanishes on a pair of distinct
  nullifiers with probability `1/p` per pair (`2^-31` on KoalaBear, for each of the 6
  pairs).

*Attack.* A comparison of a prefix of `j < D` elements reduces path forgery to a
collision on `j` elements, `p^{j/2}` evaluations (`2^{32j}` on Goldilocks, `2^{15.5j}`
on KoalaBear): a note never appended passes C3, P1 or Q4.

*Negative tests.* (N5a) For each root comparison (C3, P1, P3, Q3, Q4), a public root
equal to the computed one except in its last element, and separately in its first:
rejected. (N5b) `next_nf` zero except in its last element, with `nf > next_nf`: rejected
by P5. (N5c) Two active inputs with equal nullifiers: rejected (C2); two active
nullifiers that differ in one element only: accepted.

**O6. Transcript.** Before its first challenge, the Fiat–Shamir transcript of
a proof absorbs:

- the statement ID (the relation and its version) and the suite (§1.1);
- the full proof-system configuration, i.e. every parameter the verifier depends on
  (permutation and proof hashing, §1.5; extension degree; blowup; number of queries;
  grinding; FRI parameters; trace shape);
- the verifying key: the AIR (its circuit digest, below) and the commitment to its
  preprocessed columns (the constant lanes of O4, the round constants), fixed by the
  verifier for each statement and suite and never taken from the proof;
- every public input and every public output, in the encodings of §2.5. The outputs are
  public values of the proof exactly as the inputs: ZKTransfer `N_0 … N_3`,
  `C_0 … C_7` and `excess_value` (§6.3); PoL `entropy_contribution` and
  `reward_commitment` (§7.3); PoQ `key_nullifier` (§8.3);
- every byte input at its fixed length, length-prefixed (§2.2, §2.5): `msg` (32 bytes,
  5 elements on Goldilocks, 11 on KoalaBear), `k_part_one` and `k_part_two` (16 bytes,
  3 or 6 elements each). A verifier given a byte input of another length rejects it.

**Layout (normative).** The transcript is the duplex of §1.5. Before any prover
message it absorbs the *binding*, in this order, each item length-prefixed: a byte
string `b` as `[|b|] ‖ bytes_to_elems(b)` (its byte length as one element, then §2.2;
the encoding of Plonky3's `observe_seed`), a list of elements as its element count
followed by the elements.

1. The statement ID, a byte string (ASCII): `"logos-pq/ZKTransfer/v2"`,
   `"logos-pq/PoL/v2"` or `"logos-pq/PoQ/v2"`.
2. The suite name, a byte string (ASCII): `"gl-p2"`, `"gl-rpo"`, `"kb-p2"`,
   `"kb-rpo"`, `"gl-rpo-p2"` or `"kb-rpo-p2"` (§1.1): a mixed suite's own name, not its
   statement suite's.
3. The configuration, a list of 13 elements in this order: the extension degree `k`;
   `log2` of the blowup; the number of queries; the proof-of-work bits of each
   grinding site in transcript order (lookup, out-of-domain, batch, commit, query); the
   number of random codewords of the hiding PCS; `log2` of the FRI folding arity
   (Plonky3's `max_log_arity`); `log2` of the FRI final-polynomial length; the Merkle
   cap height; `SALT_ELEMS`.
4. The circuit digest, a list of `D` elements: the leaf sponge of §1.5 (capacity
   `[len, tag(PROOF_LEAF_V1)]`) over the serialization of the statement's AIR below.
   The verifier evaluates the periodic columns and the constraint constants from its
   own AIR, and the transcript binds them only through this digest (Plonky3 absorbs
   only the widths).
5. The byte inputs, each a byte string at its fixed length: ZKTransfer and PoL `msg`
   (`[32]` and 5 elements on Goldilocks, 11 on KoalaBear); PoQ `k_part_one`, then
   `k_part_two` (`[16]` and 3 or 6 elements each). The verifier rejects a byte input of
   another length before absorbing anything.

*Circuit digest serialization (normative).* A list of elements, every integer (all
`< p`) as one element and every field element as itself, in this order:

1. the shape: `[log2 h, w_main, w_prep, n_pub, n_per, n_pin, n_pout]`: in this order,
   `log2` of the AIR's trace height `h` (before any zero-knowledge randomization), the
   main width, the preprocessed width, the number of public values, the number of
   periodic columns, and the numbers of input and of output ports of the hash part
   (`0` each without a hash part);
2. the periodic columns, in column order: for each, its length (its period), then its
   values in row order (the round constants and selectors, the hash part's `Hold` and
   output-row selectors, the port selectors, the byte table `0..256`);
3. the row-0 tuples of the wire bus, in order: their number, then for each
   `[id, 0, i, n]` if its value is public value `i`, or `[id, 1, c, n]` if it is the
   constant `c`, with `n` its count;
4. the count bounds: the four gate-cell weights, then the input-port weights in port
   order, then the output-port weights in port order (the last two absent without a
   hash part);
5. the suite's constraint constants outside the periodic columns: on kb-rpo (and
   kb-rpo-p2, whose AIR is kb-rpo's), `c_fin`
   (`W` elements), then round 0's forward and inverse constants (`W` each: the
   permutation's first round is checked against its input in the sponge and Jive
   constraints, and its concluding step is the output expression); nothing on the
   other suites;
6. the sponge block lengths of the hash part, ascending (the mask of a sponge
   permutation's data lanes is the selector of its block's length): their number, then
   each (`0` without a hash part).

The preprocessed columns are not in it: their commitment is absorbed (note item 9).
The constraint polynomials themselves (the gate, the bus interactions, the hash rounds)
are fixed by the suite and by the version in the statement ID, both absorbed; a change
to them, or to any item above, changes the statement ID's version. The digest of each
statement and suite is pinned by a known-answer test. Provers A and B absorb this
digest as item 4 and bind the constraint polynomials only through the statement ID's
version; prover A2's digest appends a fingerprint of them (§13.2). Prover C has no AIR:
its item 4 digests its constraint system instead (§14.2).

The prover and the verifier build the binding from the statement ID, the suite, the
configuration, the AIR and the byte inputs (never from the proof) and absorb it into the
challenger before Plonky3 starts; Plonky3's own absorptions follow, as Plonky3 makes
them (next note). The public values of the proof are the public inputs and outputs of
§2.5, so items 1–5 and Plonky3's absorptions together cover the list above.

*Scope.* The binding is prover A's, the zero-knowledge
product path. The non-ZK configurations (the suite's own proof hash, and the
Keccak test configuration) stay unbound: they are the like-for-like benchmark baseline,
pinned byte for byte, and are not a product path. A byte input reaches their proofs
only as its public-value elements, which do not encode its length. Prover B (§12)
absorbs the same items with a protocol string between items 2 and 3 and its own
configuration list as item 3 (§12.2); provers A2 (§13) and C (§14) likewise, each with
its own protocol string, configuration list and circuit digest (§13.2, §14.2).

*Note (non-normative): what Plonky3 absorbs next* (`p3-batch-stark` at the revision of
§1.1). The prover (`batch-stark/src/prover.rs:269`) and the verifier
(`batch-stark/src/verifier/mod.rs:744`) start from `config.initialise_challenger()`, a
clone of the configured challenger (`uni-stark/src/config.rs:177-179`), and Plonky3
observes its seed into that state rather than resetting it
(`challenger/src/fs/state/prover.rs:72-77`), so the binding precedes:

6. its domain-separator seed, `observe_seed` of
   `protocol_id ‖ pattern_hash ‖ u32_be(|label|) ‖ label ‖ 0x80`
   (`challenger/src/fs/domain_separator.rs:136-148`,
   `challenger/src/fs/transcript_field.rs:49-67`): a 64-byte protocol identifier
   (version 1, name `"p3-batch-stark"`, zero padding, name length), the 32-byte
   fingerprint of the interaction pattern (instance count, public-value counts, lookup
   and out-of-domain proof-of-work bits, whether there are preprocessed columns, lookups
   and a randomization commitment, the extension's modulus, degree and algebra
   identity), and the label: the instance count, then the trace widths, then the
   preprocessed widths, each a chunk `u32_be(8) ‖ u64_be(v)` (every label chunk is
   prefixed by its big-endian `u32` length,
   `challenger/src/fs/domain_separator.rs:105-109`;
   `batch-stark/src/transcript.rs:408-432`). The fingerprint is a Keccak-256 hash of a
   rendering of this static pattern (`challenger/src/fs/pattern/sequence.rs:114-124`);
   see the Keccak paragraph below;
7. the extended-trace degree bits of every instance, each as an extension element (`k`
   elements: the value, then `k − 1` zeros) (`batch-stark/src/transcript.rs:591-600`);
8. the main-trace commitment, then the public values of every instance as base
   elements (`batch-stark/src/transcript.rs:605-616`);
9. the preprocessed commitment of the verifying key, the verifier's own
   (`batch-stark/src/transcript.rs:619-624`);
10. then the first challenges: with lookups, the lookup proof of work and the lookup
   challenges (`batch-stark/src/transcript.rs:632-662`), else the constraint challenge,
   which has no proof of work. The FRI layer later observes its own seeds
   (`"p3-fri-pcs"`, `"p3-fri"`) and parameters when it is reached, after `ζ`.

**Keccak-256 in Plonky3's seed (accepted, a project decision; normative).** At
the revision of §1.1, Plonky3 computes the 32-byte pattern fingerprint of item 6 with
Keccak-256 in every prove and every verify, and its seeds (item 6 and the FRI layer's)
carry such a fingerprint. Apart from the prover's randomness (§1.5: the hiding PCS's
ChaCha12, accepted above, and the bulk generator, ChaCha12 or Poseidon2 in counter
mode, which on `gl-rpo` and `kb-rpo` is not the suite permutation), this is the only primitive
other than the suite's permutations in proving and verifying, and it is accepted, not patched, as a constant of the protocol's shape: its
input is the static interaction pattern, a function of the statement, the suite and the
configuration, never of a witness, a public value or a prover message. No security
property relies on Keccak. Fiat–Shamir runs only the proof permutation, over the seed's bytes as over
every other input, so soundness and zero knowledge take the 32 bytes as given constants.
Binding does not rest on the fingerprint: the statement ID, the suite, the configuration
and the circuit digest (items 1–4) are absorbed before it and determine the pattern, so
a Keccak collision or preimage cannot make two different statements, suites or
configurations share a transcript. Domain separation from statement hashing (§1.5) is a
property of the inputs of `P` and does not involve Keccak.

The Fiat–Shamir-compiled proof system must be simulation-extractable, at least
simulation-sound with `msg` part of the statement (provers A, B and A2 alike).

*Attack.* An output that is not absorbed before a challenge can be chosen after it (the
"Frozen Heart" class): a prover fixes any nullifier, commitment or `excess_value`.
Plonky3 observes all `public_values` before its first challenge
(`uni-stark/src/transcript.rs:598`, `batch-stark/src/transcript.rs:817` at the revision
of §1.1), so every output must be passed as a public value. Without
simulation-extractability, a front-runner re-binds a victim's ZKTransfer to its own
Mantle transaction (another `msg`) and spends the victim's `excess_value`, which enters
`tx_balance`; the output commitments stay the victim's. A byte input absorbed at a
variable length makes `"A"` and `"A\0"` one transcript input.

*Negative tests.* (N6) A valid proof is rejected when verified with: any one public
input or output element changed (each in turn, e.g. one element of `N_0`, one limb of
`excess_value`, one element of `key_nullifier`); another statement ID, suite or
configuration parameter; another `msg`, `k_part_one` or `k_part_two`; a `msg` of 31 or
33 bytes or a `k_part_*` of 15 or 17 bytes (a trailing zero byte removed or appended); a
preprocessed commitment supplied with the proof instead of the verifier's.

## 3. Trees

Reference implementation: `crates/primitives/src/merkle.rs`. Every tree is a binary
Merkle tree of `2^depth` leaves; leaves and nodes are digests (`F_p^D`), and a node is
`compress(left, right)` (§1.4). The depth is fixed per tree by the statements: 40,
except the PoQ core-key tree (20).

### 3.1 Paths

A Merkle path of a leaf is `(nodes, selectors)`, both of length `depth`. As in the
circom `compute_merkle_root`: `nodes` is "the Merkle path, from the leaf level up to the
root", and `selectors` is "the leaf's indice in little endian bits, from the leaf level
up: 1 when the complementary node is on the left". So `nodes[i]` is the sibling at
level `i` (level 0 = leaves) and `selectors[i]` is bit `i` of the leaf index.

`path_root(leaf, path)`: `acc_0 = leaf`; for `i = 0, …, depth − 1`,
`acc_{i+1} = compress(nodes[i], acc_i)` if `selectors[i] = 1`, else
`compress(acc_i, nodes[i])`. The root is `acc_depth`. A path is valid for root `r` if
`path_root(leaf, path) = r`. In a circuit every selector is checked to be a bit.

### 3.2 Empty leaves

A leaf that was never set is the zero digest `0^D`. The root of an empty subtree of
height `h` is `E_h`: `E_0 = 0^D`, `E_{h+1} = compress(E_h, E_h)`; the empty tree of
depth `d` has root `E_d`.

*Note (non-normative).* The reference `SparseTree` stores only the set leaves and their
ancestors, using `E_h` for every other node.

### 3.3 Nullifier indexed Merkle tree

The nullifier set is an indexed Merkle tree, as the Mantle "Nullifier Indexed Merkle
Tree" (logos-lips, bedrock-mantle). Each used leaf position holds a pair
`(nf, next)` of digests, and the tree leaf is

    imt_leaf(nf, next) = hash(NULLIFIER_IMT_LEAF_V1, nf ‖ next)

(§1.2, input length `2D`). Unused positions hold the zero digest (§3.2), not
`imt_leaf(0, 0)`. Nullifiers are ordered by the digest order (§2.3).

- **Sentinel.** Leaf 0 is `(0^D, next)`, with `next = 0^D` while the tree is empty.
  The zero digest is the least digest and counts as present, so it cannot be inserted.
- **`next`.** `next` is the least inserted nullifier greater than `nf`, or `0^D` if
  there is none: `next = 0^D` means "none greater".
- **Order of the leaves.** Leaves are in insertion order: the `j`-th inserted nullifier
  is at index `j` (the sentinel is index 0). The sorted order is the linked list
  sentinel → `next` → … → `0^D`.
- **Low leaf.** For `nf` not in the tree, the low leaf is the leaf `(low_nf, next)`
  with the greatest `low_nf < nf`; then `next = 0^D` or `nf < next`. The sentinel is the
  low leaf of every `nf` smaller than all inserted nullifiers. Non-membership of `nf`
  is proven by a valid path of `imt_leaf(low_nf, next)` with `low_nf < nf` and
  (`next = 0^D` or `nf < next`), as in the circom `pol_lib` check.
- **Insertion** of `nf`: fails with `AlreadyPresent` if `nf` is in the tree (`0^D`
  included); fails with `Full` if all `2^depth` positions are used. Otherwise, with
  `(low_nf, old_next)` the low leaf of `nf`: the low leaf becomes `(low_nf, nf)` and
  `(nf, old_next)` is appended at the next free index.

## 4. Lottery

Reference implementation: `crates/primitives/src/lottery.rs`; constants:
`scripts/lottery_constants.py`.

A note of value `v` (a 64-bit integer) wins a slot with probability
`φ_f(α) = 1 − (1−f)^α`, `α = v / S`, where `f = 1/30` and `S = inferred_total_stake`
(a positive 64-bit integer). Values and `S` count LEPTA (§2.4): realistic stakes are
`10^17` to `10^19`. Since `φ_f(α) = 1 − e^{α·ln(1−f)}`, its order-2 Taylor
expansion at `α = 0` is

    φ_f(α) ≈ α · (−ln(1−f) − ½ · ln²(1−f) · α)

The statement scales it by `VRF_order = p^k` of the suite's field (§2.4) and compares it
with the ticket integer, which is uniform in `[0, VRF_order)`: a ticket below
`VRF_order · φ_f(α)` wins with probability `≈ φ_f(α)`.

### 4.1 Constants

    t0_constant = ⌊−VRF_order · ln(1−f)⌋
    t1_constant = ⌊VRF_order · ln²(1−f) / 2⌋

computed with 512-bit reals (mpmath), `f = 1/30`. Output of
`python3 scripts/lottery_constants.py`:

| Field | `VRF_order` | `t0_constant` | `t1_constant` |
|---|---|---|---|
| Goldilocks | `p^3 = 0xfffffffd00000005fffffff900000005fffffffd00000001` | `0x8adc5a7a106312e7c452375836769e7ca39841ddcd70943` | `0x25a9279c0eb3fb051d88cdb7e86982d43c6846b4addde6` |
| KoalaBear | `p^5 = 0x7b13d82cc877606388ef602760a00027b000001` | `0x42c2a3165c2a2ce5ba6744771b2ccf66ab16d3` | `0x121b316371f3571ccaf59b8c4eda12b774f35` |

The script asserts that both rows equal the constants pinned in
`crates/primitives/src/lottery.rs`. The constants depend on the field only, so both
suites of a field share them.

### 4.2 Public constants, threshold, win

For a given `S > 0`, computed outside the circuit with exact integers:

    t0     = ⌊t0_constant / S⌋
    t1_pub = (VRF_order − ⌊t1_constant / S²⌋) mod VRF_order

`t1_pub` is `−⌊t1_constant / S²⌋` in `Z/VRF_order`, so that the threshold below needs
only additions and multiplications. The reduction would matter only if
`⌊t1_constant / S²⌋ = 0`, i.e. `S² > t1_constant`; no 64-bit `S` gives it
(`t1_constant > 2^128` in both fields, §2.4), so
`t1_pub = VRF_order − ⌊t1_constant / S²⌋`. Both constants are in `[0, VRF_order)`. `t0`
and `t1_pub` are public inputs of the PoL statement. For the note value `v`:

    threshold = v · (t0 + t1_pub · v) mod VRF_order
              = (v · t0 − v² · ⌊t1_constant / S²⌋) mod VRF_order
    wins      ⇔ ticket_int(ticket) < threshold

with `ticket_int` of §2.4 and the comparison of integers in `[0, VRF_order)`. `v = 0`
gives `threshold = 0`, which no ticket is below. The threshold is an element of
`Z/VRF_order`, the ring the ticket integer lives in (§2.4), and is not clamped: it wraps
once the integer `v · t0 − v² · ⌊t1_constant / S²⌋` becomes negative (at `v ≈ 59.0 · S`
for every 64-bit `S`, far outside the approximation's domain `α ≪ 1`; §4.4). `VRF_order
= p^k` is not the order of the circuit field, so a circuit computes it with multi-limb
arithmetic: the integer identity `v · (t0 + t1_pub · v) = q · VRF_order + r` with `r <
VRF_order` and `q < 2^128`, in multiplication limbs no column of which reaches `p`, and
the comparison in a common radix (§2.6 O3).

### 4.3 Error

Relative error `100 · (estimation − real) / real` of the order-1 (`α · −ln(1−f)`) and
order-2 (`α · (−ln(1−f) − ½ ln²(1−f) α)`) approximations of `φ_f(α)`, real-valued
(it depends on `α` only, not on `S` or `VRF_order`), `f = 1/30`; output of the script:

| stake (%) | order 1 error | order 2 error |
| --- | --- | --- |
| 5% | 0.08% | -0.00005% |
| 10% | 0.17% | -0.00019% |
| 15% | 0.25% | -0.00043% |
| 20% | 0.34% | -0.00077% |
| 25% | 0.42% | -0.00120% |
| 30% | 0.51% | -0.00173% |
| 35% | 0.59% | -0.00235% |
| 40% | 0.68% | -0.00308% |
| 45% | 0.76% | -0.00389% |
| 50% | 0.85% | -0.00481% |
| 55% | 0.94% | -0.00582% |
| 60% | 1.02% | -0.00693% |
| 65% | 1.11% | -0.00814% |
| 70% | 1.19% | -0.00944% |
| 75% | 1.28% | -0.01084% |
| 80% | 1.36% | -0.01234% |
| 85% | 1.45% | -0.01394% |
| 90% | 1.53% | -0.01563% |
| 95% | 1.62% | -0.01743% |
| 100% | 1.70% | -0.01932% |

The statement computes the integer threshold of §4.2, whose floors depend on `S`.
Relative error `(threshold / VRF_order − φ_f(α)) / φ_f(α)` of the integer threshold at
`v = ⌊α · S⌋`, at realistic stakes in LEPTA (§2.4: `3 · 10^18` is the staking target,
`10^19` the hard cap), with `⌊t1_constant / S²⌋` and the wrap point
`t0 / ⌊t1_constant / S²⌋` (§4.4); output of the script:

| field | `S` | `⌊t1_constant / S²⌋` | wrap point | `α = 1/20` | `α = 1/10` | `α = 1` |
| --- | --- | --- | --- | --- | --- | --- |
| Goldilocks | `10^17` | 360718423458415727217 | 58.994350 S | -4.7908e-07 | -1.9171e-06 | -1.9318e-04 |
| Goldilocks | `10^18` | 3607184234584157272 | 58.994350 S | -4.7908e-07 | -1.9171e-06 | -1.9318e-04 |
| Goldilocks | `3 · 10^18` | 400798248287128585 | 58.994350 S | -4.7908e-07 | -1.9171e-06 | -1.9318e-04 |
| Goldilocks | `10^19` | 36071842345841572 | 58.994350 S | -4.7908e-07 | -1.9171e-06 | -1.9318e-04 |
| KoalaBear | `10^17` | 2523639070 | 58.994350 S | -4.7908e-07 | -1.9171e-06 | -1.9318e-04 |
| KoalaBear | `10^18` | 25236390 | 58.994352 S | -4.7906e-07 | -1.9171e-06 | -1.9318e-04 |
| KoalaBear | `3 · 10^18` | 2804043 | 58.994359 S | -4.7896e-07 | -1.9169e-06 | -1.9318e-04 |
| KoalaBear | `10^19` | 252363 | 58.994562 S | -4.7604e-07 | -1.9110e-06 | -1.9312e-04 |

The order-2 approximation error dominates. In the table the floors move the error by at
most `3.1 · 10^-9` at `α = 1/20` and `6.2 · 10^-8` at `α = 1` (KoalaBear, `S = 10^19`;
`≤ 3.5 · 10^-19` on Goldilocks): the relative floor loss is below `S / t0_constant` on
`t0` (`< 2^-86` on KoalaBear, `< 2^-123` on Goldilocks, for every 64-bit `S`) and below
`S² / t1_constant` on the `t1` term (§2.4). At `v = S/20` the integer threshold over
`VRF_order` is within a relative `10^-6` of `φ_f(1/20)` in every suite, at
`S = 23.5 · 10^9` and at each `S` of the table (test; the script asserts it too). With
`k = 2` / `4` the `t1` term was 0 from `S ≈ 4.4 · 10^17` (GL) / `1.1 · 10^17` (KB) and
the error at `α = 1/20` was `+8.5 · 10^-4`.

### 4.4 Corner case: value above the inferred total stake

The approximation holds for `α = v/S ≪ 1`. Over the integers,
`g(v) = v·t0 − v²·⌊t1_constant / S²⌋` is a downward parabola in `v`, with its peak at
`v = t0 / (2⌊t1_constant / S²⌋)` and its second zero, the *wrap point*, at
`v* = t0 / ⌊t1_constant / S²⌋`. Both depend on `S` through the floors of §4.2. With the
orders of §2.4, `v* ≈ 2S / −ln(1−f) ≈ 58.9944 · S`: the floor losses (§2.4, §4.3) move
it by a relative `< 4.0 · 10^-6` up to the hard cap (§4.3 table) and `< 1.4 · 10^-5` for
every 64-bit `S`. The peak is at `≈ 29.5 · S`. (With `k = 2` / `4` the wrap point moved
with `S`: 60.7·S on Goldilocks and 69.9·S on KoalaBear at `S = 10^17`, and 29.5·S once
`⌊t1_constant / S²⌋ = 0`.) No note holds more than the supply, `10^19` LEPTA (§2.4), so
the wrap is reachable only for `S ≤ 10^19 / 58.9944 ≈ 1.7 · 10^17`.

Past `v*`, `g(v)` is negative and the threshold wraps modulo `VRF_order` to `VRF_order`
minus the deficit `−g(v)`. Only just past `v*` is the wrapped threshold close to
`VRF_order`: at the least integer `v > v*`, the deficit is `δ·t0 + δ²·⌊t1_constant / S²⌋`
with `δ = v − v* ∈ (0, 1]`, so a holder of at least `v*` who tunes one note's value to it
wins each slot with probability `≥ 1 − (t0 + ⌊t1_constant / S²⌋) / VRF_order`, which is
`1 − O(c/S)` with `c = −ln(1−f) ≈ 0.034`. Further past `v*` the probability falls: it is
≈ 0.965 at `v = 60 · S`, 0.78 at `65 · S` and 0.56 at `70 · S` (sample points), and as
the deficit keeps growing the threshold keeps wrapping, so the win probability
oscillates between 0 and 1 with `v/S`. No mitigation is applied, as upstream: the PoL
specification (logos-lips, branch `tl/unique_commitments`,
`docs/blockchain/raw/cryptarchia-proof-of-leadership.md`, § "Lottery Approximation",
"Corner Case") analyses this regime (chain halt and partial restart, mass unstaking,
early bootstrap, estimation failure), finds that large notes winning aggressively helps
liveness until `S` catches up, and concludes that no circuit-level mitigation is needed.
A clamp (a win also requiring `v·t0 ≥ v²·⌊t1_constant / S²⌋`) would remove the regime;
it is not part of the statement, which stays equal to upstream and to the circom. The
reference implementation computes the wrap exactly (no panic, no saturation), for every
`v < 2^64`.

## 5. Notes

Reference implementation: `crates/statements/src/notes.rs` and
`crates/statements/src/ledger.rs`. Circom counterparts: repository
`logos-blockchain-circuits`, branch `tl/unique_commitments` (commit `aea1db3`), cited
as `file:line`.

### 5.1 Types

A digest is `F_p^D` (§1.1). A secret key (the nullifier key included), and the
randomness of a nonce, is `F_p^{SE}` with `SE = SECRET_LEN` (3 on Goldilocks, 6 on
KoalaBear: `SE · log2 p` = 191.999999999 and 185.93 bits, §1.1), and a value or slot is
a 64-bit integer, hashed as its limbs `limbs(x)` (§2.1), where the circom uses
one field element for each. Every derivation is one tagged hash (§1.2) or one
compression (§1.4) whose inputs are concatenated in the order of the circom inputs; the
length of each input is fixed by its type, and the sponge binds the total length. A
derivation given an input of another length is not defined (the reference implementation
panics).

### 5.2 Derivations

| Derivation | Definition | Circom |
|---|---|---|
| nullifier key | `nf_key` = the first `SE` elements of `hash(NF_KDF_V1, spending_sk)` | `ledger/notes.circom:8-17` |
| public key | `pk = hash(KDF, sk)`, `sk ∈ F_p^{SE}` | `ledger/notes.circom:19-28` |
| note commitment | `cm = hash(NOTE_CM_V1, limbs(value) ‖ nonce ‖ pk ‖ stake_pk)` | `ledger/notes.circom:30-45` |
| note nullifier | `nf = hash(NOTE_NF_V1, cm ‖ nf_key)` | `ledger/notes.circom:47-58` |
| eligible set leaf | `hash(ELIGIBLE_SET_LEAF_V1, cm_root ‖ nf_root)` | `mantle/pol_lib.circom:83-87`, `:206-210` |
| nonce seed | `seed = hash(NONCE_SEED_V1, nf_0 ‖ … ‖ nf_{n−1} ‖ nonce_randomness)` | `mantle/transfer.circom:101-108` |
| output nonce `i` | `compress(seed, [i, 0, …, 0])` | `mantle/transfer.circom:110-116` |
| lottery ticket | `hash(LEAD_V1, epoch_nonce ‖ limbs(slot) ‖ cm ‖ staking_sk)` | `mantle/pol_lib.circom:12-28`, `:99-103` |
| entropy contribution | `hash(NONCE_CONTRIB_V1, limbs(slot) ‖ cm ‖ staking_sk)` | `mantle/pol_lib.circom:237-244` |
| reward nonce | `hash(REWARD_NONCE_V1, limbs(slot) ‖ reward_randomness)` | `mantle/pol_lib.circom:246-251` |

- **Keys.** `spending_sk`, the nullifier key `nf_key` (circom `nf_sk`), `staking_sk`
  and the PoQ `core_sk` are secrets of `SE` elements, and `public_key` takes a secret of
  `SE` elements only. The public key of a note is derived from its nullifier key,
  `pk = hash(KDF, nf_key)` (`mantle/transfer.circom:41-49`,
  `mantle/pol_lib.circom:56-60`); the staking key from the staking secret key,
  `stake_pk = hash(KDF, staking_sk)` (`mantle/pol_lib.circom:61-62`); the PoQ
  `zk_id = hash(KDF, core_sk)` (`blend/poq.circom:101-102`). The circom computes
  `NF_KDF_V1` and `KDF` as `Compression(dst, sk)`, a 2-to-1 compression of the tag and
  one element; here the tag is in the sponge capacity and the secret is the input, since
  a secret of `SE` elements is not a digest.
- **Nullifier key length.** The nullifier key has `SE` elements, as `staking_sk`, so that
  one secret can be both. The wallet default (logos-lips, branch `tl/unique_commitments`,
  `wallet-technical-standard.md` § "Staking Keys"; `cryptarchia-proof-of-leadership.md`
  1.3.0) is `staking_sk = nf_key`, giving `stake_pk = pk` (cold staking: a node given
  `nf_key` leads with the notes without being able to spend them); and the leader reward
  note has `reward_public_key` as both its keys (§7.4), so it is spendable and stakeable
  only if one secret `k` gives `pk = stake_pk = public_key(k)`. The sponge binds the
  input length (§1.2), so a nullifier key of `D` elements could never share its public
  key with a staking key of `SE` elements. `SE` elements suffice: `nf_key` is a key, not
  a commitment or a nullifier; what it must give is stated under Key security below.
  `SE ≤ D` in every suite (3 ≤ 4, 6 ≤ 9), so the truncation is defined.
- **Key security.** For `public_key` (`KDF`) on keys of `F_p^{SE}`, and for
  `nullifier_key` (`NF_KDF_V1`):
  - *Entropy.* A uniform secret of `SE` elements has `SE · log2 p` bits: `3 · 63.99999999966
    = 191.999999999` (Goldilocks) and `6 · 30.9887 = 185.93` (KoalaBear); exactly these,
    not "at least" a rounder figure. The nullifier key, a truncated sponge output of an
    `SE`-element secret, has about `SE · log2 p − 0.83` bits (the image of a random
    function); the preimage costs below range over all of `F_p^{SE}` and are unaffected.
  - *Preimage, one target.* Recovering a key from its public key (`nf_key` from `pk`,
    `staking_sk` from `stake_pk`, `core_sk` from `zk_id`), or finding another key with the
    same public key, is claimed at 128 bits: the generic search costs `p^{SE}`
    evaluations (192 and 185.9 bits), and 128 bits is the design level of the
    permutations (§1.1), which bounds every claim.
  - *Preimage, T targets.* `pk`, `stake_pk` and `zk_id` share one DST (`KDF`), one input
    length (`SE`) and no salt, so they form one pool of targets. A batch search recovers
    *some* key of `T` after `p^{SE}/T` evaluations: `SE · log2 p − log2 T` bits, 172
    (Goldilocks) and 165.9 (KoalaBear) at `T = 2^20`, 152 and 145.9 at `T = 2^40`. It
    stays above the 128-bit design level for `log2 T < 63.999999999` (Goldilocks) and
    `log2 T < 57.9` (KoalaBear). Algebraic (CICO) attacks work one target at a time, so
    the generic batch search is the binding multi-target attack. Theft is a search for a
    `spending_sk'` with `public_key(nullifier_key(spending_sk'))` among the targets, at 2
    hashes per try: the same bound.
  - *Cold staking.* A node given `nf_key` (`staking_sk = nf_key`, above) leads with the
    note and links its nullifier, by design, but cannot spend: spending needs
    `spending_sk` (§6.2). A delegate holding `T` nullifier keys searches for a
    `spending_sk'` whose nullifier key is one of them, at 1 hash per try: `p^{SE}/T`
    evaluations, the bound of the previous item.
  - *Collision resistance.* `public_key` must be collision resistant on inputs of
    `F_p^{SE}`, since the key owner chooses both keys: two nullifier keys with one `pk`
    give two nullifiers per note (a double spend, and the spent note still leads); two
    staking keys with one `stake_pk` double the win probability; two core keys with one
    `zk_id` double the quota. The domain `p^{SE}` exceeds the birthday bound in both
    fields, so the generic bound is the birthday bound on the digest, `p^{D/2}`:
    127.9999999993 ≈ 128 bits (Goldilocks) and 139.4 bits (KoalaBear, generic), claimed
    at 128. `nullifier_key` needs no collision resistance: two spending keys with one
    nullifier key give one public key and the same nullifiers, which affects only their
    holder, who can already spend with either.
- **Permutation counts.** A hash of `n` elements costs `max(1, ⌈n/R⌉)` permutations
  (§1.2), a compression one (§1.4). With `L` the limbs of a 64-bit integer (§2.1: 2 on
  Goldilocks, 4 on KoalaBear), every derivation of §3–§8:

  | Derivation | DST | `n` | Goldilocks `n` | perms | KoalaBear `n` | perms |
  |---|---|---|---|---|---|---|
  | nullifier key | `NF_KDF_V1` | `SE` | 3 | 1 | 6 | 1 |
  | public key | `KDF` | `SE` | 3 | 1 | 6 | 1 |
  | note commitment | `NOTE_CM_V1` | `L + 3D` | 14 | 2 | 31 | 3 |
  | note nullifier | `NOTE_NF_V1` | `D + SE` | 7 | 1 | 15 | 1 |
  | eligible set leaf | `ELIGIBLE_SET_LEAF_V1` | `2D` | 8 | 1 | 18 | 2 |
  | nullifier IMT leaf (§3.3) | `NULLIFIER_IMT_LEAF_V1` | `2D` | 8 | 1 | 18 | 2 |
  | nonce seed | `NONCE_SEED_V1` | `4D + SE` | 19 | 3 | 42 | 3 |
  | output nonce, Merkle node | compression | `2D` | 8 | 1 | 18 | 1 |
  | lottery ticket | `LEAD_V1` | `2D + L + SE` | 13 | 2 | 28 | 2 |
  | entropy contribution | `NONCE_CONTRIB_V1` | `L + D + SE` | 9 | **2** | 19 | 2 |
  | reward nonce | `REWARD_NONCE_V1` | `L + SE` | 5 | 1 | 10 | 1 |
  | PoW ticket (§8.4) | `""` (`Empty`) | `SE + D` | 7 | 1 | 15 | 1 |
  | selection randomness (§8.4) | `SELECTION_RANDOMNESS_V1` | `SE + 1 + D` | 8 | 1 | 16 | **2** |
  | key nullifier (§8.4) | `KEY_NULLIFIER_V1` | `D` | 4 | 1 | 9 | 1 |

  Against `SE` = 2 / 5 (the earlier secret length), exactly one derivation per field costs one
  more permutation (bold): the entropy contribution on Goldilocks (8 → 9 elements,
  `R = 8`; PoL) and the selection randomness on KoalaBear (15 → 16, `R = 15`; PoQ).
  `crates/statements/tests/permutations.rs` measures every row on the checkers. The
  wallet derivation of `reward_randomness` (§11.3, `REWARD_RANDOMNESS_V1`, `SE + L`
  elements: 5 / 10) costs one permutation; no statement applies it, and the same test
  checks that no checker hashes with its tag.
- **Output nonce.** The circom `Compression(seed, i)` compresses the seed with the
  field element `i`; here the right input is the digest `[i, 0, …, 0]`, `i` the output
  index (`0 ≤ i < 8` in ZKTransfer). Distinct indices `i < p` give distinct nonces (up
  to a compression collision); an index `≥ p` is not defined (the reference
  implementation panics), since `i` and `i + p` are the same field element.
- **Nonce seed.** It hashes the input nullifiers as the statement outputs them, in
  input order: zero for an inactive input (`mantle/transfer.circom:72`, `:105-107`). With
  `I` input slots (§2.6 O2, *Other slot counts*) it hashes `I·D + SE` elements, the
  length in the capacity: `4D + SE` in ZKTransfer.
- The nullifier IMT leaf is §3.3 (`mantle/pol_lib.circom:193-197`).

### 5.3 Ledger

The toy ledger mirrors the Mantle ledger (logos-lips, branch `tl/unique_commitments`,
`docs/blockchain/raw/bedrock-mantle.md` § "Ledger", "Commitment Merkle Mountain Range",
"Nullifier Indexed Merkle Tree"; `cryptarchia-proof-of-leadership.md` § "Eligible
Sets"). It builds honest witnesses; it does not validate transactions.

- **Note set.** A commitment tree of depth 40: the commitments of the set, in append
  order, at leaves `0, 1, …`, every later position zero (§3.2). This is the tree whose
  root the Mantle commitment MMR computes from its peaks; a commitment is proven by a
  path of depth 40. And a nullifier IMT of depth 40 (§3.3); spending a note inserts its
  nullifier.
- **Eligible tree.** Depth 40; leaf `i` is
  `eligible_leaf(cm_root_i, nf_root_i)` of set `i`, every position past the last set
  zero. An empty set has a non-zero leaf (its IMT holds the sentinel). The root
  changes with any append or spend in any set.
- **Aged and latest.** A snapshot of the ledger is the aged state (`eligible_aged`);
  the ledger after later appends and spends is the latest state (`eligible_latest`).
- **Witnesses.** For set `i`: the path of commitment `j` to the set's commitment root;
  the path of leaf `i` to the eligible root, whose selectors are the bits of `i`; and,
  for a nullifier not in the set, its low leaf `(index, low_nf, next_nf)` and the path
  of `imt_leaf(low_nf, next_nf)` to the set's nullifier root (§3.3).

**Ledger invariants (normative for the ledger).** PoL (§7) and PoQ (§8) prove facts
relative to the roots of the ledger's trees; they mean what §7 and §8 say only if the
ledger keeps these invariants. The Mantle ledger keeps them.

- A nullifier is inserted only into the IMT of the set whose commitment tree holds its
  note. P3–P5 (and Q4) prove non-membership in the IMT of the note's own set: a
  nullifier inserted elsewhere would leave a spent note provably unspent.
- Every IMT is well formed: its leaves are the sorted linked list of §3.3 (the sentinel,
  each `next` the least greater nullifier, insertion as §3.3). A low leaf proves
  non-membership only then; leaves whose intervals overlap would let a spent nullifier
  fall between a stale pair.
- Positions in the eligible tree never move: set `i` stays at leaf `i` (Mantle: the
  ledger note set, the SDP note set, then the channels in creation order,
  `cryptarchia-proof-of-leadership.md` § "Eligible Sets"). The aged and the latest paths
  share `set_selectors` (§7.2); if a position moved, a note proven aged in one set could
  be proven unspent against the IMT of another.
- The leader reward note of an uncle never enters the ledger (logos-lips,
  `cryptarchia-protocol.md` § "Uncle References": an uncle is not executed). A PoL does
  not consume the winning note, so a note that wins a slot proves leadership on every
  fork of that slot; only the reward of the block on the chain is paid.
- The zero digest `0^D` is the output of an inactive slot (`N_i`, `C_j`, §6.4) and also
  the IMT sentinel and the empty leaf (§3.2, §3.3). A ledger takes from a ZKTransfer
  only the nullifiers and commitments of the active slots, by the public flags, so a
  zero entry is never inserted as a nullifier nor appended as a commitment. Mantle does:
  the verifier sets the flags from the lengths of the `inputs` and `outputs` lists
  (`bedrock-mantle.md` § "Zero Knowledge Transfer Proof (ZkTransfer)").

## 6. ZKTransfer

Reference implementation: `crates/statements/src/transfer.rs` (`check_transfer`).
Circom counterpart: `mantle/transfer.circom`, instance `zkTransfer(4, 8, 40)`, at the
commit of §5, cited as `:line`. Sizes: `MAX_INPUTS = 4` input slots, `MAX_OUTPUTS = 8`
output slots, commitment paths of `DEPTH = 40` levels (the note set depth, §5.3). Below
`a_i` is input flag `i`, `b_j` output flag `j`, `0^D` the zero digest.

### 6.1 Public inputs

In this order, as the circom `public` list (`:158`):

1. `inputs_active`: 4 bits `a_0 … a_3`.
2. `outputs_active`: 8 bits `b_0 … b_7`.
3. `tx_cm_root`: a digest.
4. `msg`: 32 bytes, the Mantle transaction hash.

The flags are booleans; the circom checks `a(1 − a) = 0` (`:55`, `:123`), a circuit
checks each flag to be a bit. The statement accepts any pattern of flags; upstream the
active slots are a prefix: the nullifiers of the transaction's `inputs` fill the first
input slots and the commitments of its `outputs` the first output slots
(`bedrock-mantle.md` § "Zero Knowledge Transfer Proof (ZkTransfer)"). A ledger therefore
derives the flags from the lengths of the two lists and never reads them from the
transaction (normative for the ledger): the same spent notes in other slots give another
seed and other output commitments, so flags taken from the transaction would give one
transfer several encodings. `msg` is in no constraint: the circom binds it with the
dummy `msg · msg` (`:36-39`); here the proof binds it through the Fiat–Shamir
transcript, which absorbs every public input and output, the statement ID, the suite
and the full configuration before the first challenge (§2.6 O6). The native checker
does not use it.

### 6.2 Witness

| Item | Type | Circom |
|---|---|---|
| per input `i`: `spending_sk_i` | secret `F_p^{SE}` | `inputs_spending_sk` |
| `stake_pk_i`, `nonce_i` | digests | `inputs_stake_pk`, `inputs_nonce` |
| `value_i` | 64-bit integer | `inputs_value` |
| `path_i` | path of 40 levels (§3.1): nodes and selectors | `inputs_path`, `inputs_selectors` |
| per output `j`: `pk'_j`, `stake_pk'_j` | digests | `outputs_pk`, `outputs_stake_pk` |
| `value'_j` | 64-bit integer | `outputs_value` |
| `nonce_randomness` | `F_p^{SE}` | `nonce_randomness` |

The output nonces are not in the witness: the statement derives them. The output
commitments hide their notes only if `nonce_randomness` is uniform and fresh for each
transfer (§11.3 R1). A witness of another shape (paths of other than 40 levels,
digests or secrets of other lengths) is not a witness of the statement; the reference
implementation panics on it.

### 6.3 Outputs

`nullifiers`: 4 digests `N_0 … N_3`; `commitments`: 8 digests `C_0 … C_7`;
`excess_value`: an integer in `[0, 4 · (2^64 − 1)]` (`u128` in the reference
implementation). Circom: `inputs`, `outputs`, `excess_value`. Upstream types the field
`TokenValue`, a 64-bit integer (`bedrock-mantle.md`). A ledger converts `excess_value`
with a check and rejects a transfer whose excess is `≥ 2^64`; it never truncates it
(normative for the ledger). An honest excess is below `2^64`, as the supply is (§2.4).

### 6.4 Derivations

For every input slot, active or not (§5.2 derivations):

| | Definition | Circom |
|---|---|---|
| nullifier key | `nf_key_i = nullifier_key(spending_sk_i)` | `:41-49` |
| public key | `pk_i = public_key(nf_key_i)` | `:41-49` |
| commitment | `cm_i = note_commitment(value_i, nonce_i, pk_i, stake_pk_i)` | `:53-61` |
| nullifier | `nf_i = note_nullifier(cm_i, nf_key_i)` | `:64-68` |
| root | `root_i = path_root(cm_i, path_i)` | `:84-95` |
| output nullifier | `N_i = nf_i` if `a_i`, else `0^D` | `:72` |

Then the outputs:

| | Definition | Circom |
|---|---|---|
| nonce seed | `seed = nonce_seed(N_0, N_1, N_2, N_3, nonce_randomness)` | `:101-108` |
| output nonce | `nonce'_j = output_nonce(seed, j)`, every `j < 8` | `:110-116` |
| commitment | `cm'_j = note_commitment(value'_j, nonce'_j, pk'_j, stake_pk'_j)` | `:124-128` |
| output commitment | `C_j = cm'_j` if `b_j`, else `0^D` | `:131` |

The seed hashes the masked nullifiers `N_i` in slot order, then the randomness, with
the `NONCE_SEED_V1` tag in the sponge capacity (§1.2, §5.2). An inactive input enters
the seed as `0^D`, so its keys, nonce and path do not reach any output.

### 6.5 Constraints

The statement holds iff all of these hold. `check_transfer` checks them in this
order and returns the first violated one; within a check the lowest slot (for C2 the
least pair `(i, j)` in lexicographic order) is reported.

| # | Constraint | Violation | Circom |
|---|---|---|---|
| C1 | `¬a_i ⇒ value_i = 0`, every `i` | `InactiveInputHasValue(i)` | `:70` |
| C2 | `a_i ∧ a_j ⇒ N_i ≠ N_j`, every `i < j` | `DuplicateNullifier(i, j)` | `:75-80` |
| C3 | `a_i ⇒ root_i = tx_cm_root`, every `i` | `InputNotInTree(i)` | `:84-97` |
| C4 | `¬b_j ⇒ value'_j = 0`, every `j` | `InactiveOutputHasValue(j)` | `:130` |
| C5 | `Σ_i value_i ≥ Σ_j value'_j` | `Unbalanced` | `:136-155` |

- **C1, C4** are stated on the integer values. In a circuit they are limb-wise,
  `(1 − a_i) · value_{i,k} = 0` for every limb `k` (and likewise for `b_j`), never on a
  reconstructed value, which on Goldilocks lets an inactive input carry `p` (§2.6 O2).
- **C2** is the circom `DistinctWhenActive` (`misc/comparator.circom:83-104`): only
  pairs of active inputs are compared, so the zero nullifiers of inactive inputs are
  not duplicates. Digests are equal iff every element is equal; a circuit proves
  `N_i ≠ N_j` by an inverse (§2.6 O5).
- **C3**: an inactive input needs no valid path; its root is computed and not
  compared, as in the circom. An active input's root is compared on all `D` elements
  (§2.6 O5). The circom also checks every selector to be a bit (`:86-88`); here a
  selector is a boolean, and a circuit checks it to be a bit.
- **C5**: the sums are integers (below `2^67`, no wrap); `excess_value = Σ_i value_i −
  Σ_j value'_j`. The circom compares them with `SafeLessThan(74)` (`:151-154`) and
  outputs the difference (`:155`). In a circuit C5 is the limb-column equations of
  §2.6 O2, with range-checked signed carries, the last carry 0 and the limbs of
  `excess_value` range-checked; no sum is one field element.
- **Range.** Every value is a 64-bit integer by type, which makes the circom range
  checks implicit. The circom range-checks each output value to 64 bits (`Num2Bits(64)`,
  `:136-140`), and `SafeLessThan(74)` range-checks both of its operands, the input sum
  plus 1 and the output sum, to 74 bits (`Num2Bits(74)`,
  `misc/comparator.circom:69-72`); it does not range-check each input value: it relies
  on the invariant that every commitment under `tx_cm_root` commits to a 64-bit value
  (here: a value with canonical limbs, §2.1). In a circuit, where a value is its limbs
  (§2.1), every limb of every output value and of every input value is range-checked to
  its limb width, so soundness does not depend on that invariant.
- **Precondition (ledger; RFC-588).** The statement accepts a transfer with no active
  input, as the circom does. Output-nonce uniqueness needs at least one: with
  `a = 0000` the seed is `hash(NONCE_SEED_V1, 0^{4D} ‖ nonce_randomness)`, so two such
  transfers with the same `nonce_randomness` and the same outputs give the same
  commitments. With an active input, its nullifier, which the ledger consumes once,
  makes the seeds of distinct transfers distinct, and a duplicate commitment needs a
  hash collision (≈ `2^128`). The ledger enforces it: Mantle's `assert_spendable`
  requires `len(inputs) > 0` (logos-lips, `bedrock-mantle.md` § "Input Notes
  Spendability Validation"), and a PQ ledger keeps that check. It also leaves at most 3
  inactive slots per transfer.

*Note (non-normative).* `build_transfer(rng, n_in, n_out)` builds an honest instance: a
ledger with one note set holding the `n_in` input notes among decoys, inputs active in
slots `0 … n_in − 1`, outputs active in slots `0 … n_out − 1`, uniform 64-bit input
values, output values summing to at most the input sum, and `tx_cm_root` the set's
commitment root. Its inactive inputs have random keys and nonce and a random path.

## 7. PoL

Reference implementation: `crates/statements/src/pol.rs` (`check_pol`). Circom
counterpart: `mantle/pol_lib.circom`, templates `proof_of_leadership` and
`would_win_leadership`, instance `proof_of_leadership(40)` (`mantle/pol.circom:6`), at
the commit of §5, cited as `:line` (of `pol_lib.circom` unless stated). Every path has
`DEPTH = 40` levels: the commitment tree and the nullifier IMT of a note set, and the
eligible tree (§5.3). The aged state is the ledger when the stake distribution was
frozen, the latest state the current ledger (§5.3).

### 7.1 Public inputs

In this order, as the circom `public` list (`mantle/pol.circom:6`):

1. `slot`: a 64-bit integer (circom `sl`).
2. `epoch_nonce`: a digest.
3. `t0`, `t1`: the lottery constants `t0`, `t1_pub` (§4.2), integers.
4. `eligible_aged`: a digest, the eligible root of the aged state.
5. `eligible_latest`: a digest, the eligible root of the latest state.
6. `msg`: 32 bytes, the hash of the header of the proposed block.
7. `reward_value`: a 64-bit integer, the value of the leader reward note.

`t0` and `t1` are in `[0, VRF_order)` (§4.2); a statement with either `≥ VRF_order` is
rejected (P0 below). The circom has no such check: its constants are field elements of
the circuit field, which is the ring of its lottery. Here `VRF_order = p^k` is not the
circuit field, so a circuit takes `t0` and `t1` as limbs and range-checks them (§2.5).
`msg` is in no constraint: the circom binds it with the dummy `msg · msg`
(`:263-266`); here the proof binds it through the Fiat–Shamir transcript, which absorbs
the outputs `entropy_contribution` and `reward_commitment` too (§6.1, §2.6 O6). The
native checker does not use it.

### 7.2 Witness

| Item | Type | Circom |
|---|---|---|
| `nf_key` | secret `F_p^{SE}`: the nullifier key of the note | `nf_sk` |
| `staking_sk` | secret `F_p^{SE}` | `staking_sk` |
| `value` | 64-bit integer | `value` |
| `nonce` | digest | `nonce` |
| `set_selectors` | 40 bits: the position of the note set in the eligible tree | `set_selectors` |
| `cm_aged_path` | path of 40 levels (§3.1): nodes and selectors | `cm_aged_path`, `cm_aged_selectors` |
| `nf_root_aged` | digest: the set's nullifier root in the aged state | `nf_root_aged` |
| `set_aged_path` | 40 digests | `set_aged_path` |
| `low_nf`, `next_nf` | digests: the low leaf (§3.3) | `low_leaf_nf`, `low_leaf_next_nf` |
| `low_leaf_path` | path of 40 levels: nodes and selectors | `low_leaf_path`, `low_leaf_selectors` |
| `cm_root_latest` | digest: the set's commitment root in the latest state | `cm_root_latest` |
| `set_latest_path` | 40 digests | `set_latest_path` |
| `reward_public_key` | digest | `reward_public_key` |
| `reward_randomness` | `F_p^{SE}` | `reward_randomness` |

The witness holds the nullifier key (circom `nf_sk`), not the spending key: the note
public key and nullifier derive from it (§5.2), and the circom does the same
(`:56-60`). The wallet default is `staking_sk = nf_key` (cold staking, §5.2); the
statement does not require it. `reward_randomness` must be unpredictable and never
reused across slots; a wallet should derive it from `staking_sk` and `slot` (§11.3 R3).
The statement takes any value. The two set paths share
`set_selectors`, as in the circom (`:92`, `:215`): the aged and the latest witnesses
are of the same set. A witness of another shape (paths of other than 40 levels, digests
or secrets of other lengths) is not a witness of the statement; the reference
implementation panics on it.

### 7.3 Outputs

`entropy_contribution` and `reward_commitment`: digests. Circom: the outputs of the
same names.

### 7.4 Derivations

With the derivations of §5.2, `path_root` of §3.1, `imt_leaf` of §3.3, `wins` of §4.2,
and `set_path(nodes)` the path with these nodes and the selectors `set_selectors`:

| | Definition | Circom |
|---|---|---|
| public key | `pk = public_key(nf_key)` | `:56-60` |
| staking key | `stake_pk = public_key(staking_sk)` | `:61-62` |
| commitment | `cm = note_commitment(value, nonce, pk, stake_pk)` | `:66-71` |
| aged commitment root | `cm_root_aged = path_root(cm, cm_aged_path)` | `:76-81` |
| aged root | `aged = path_root(eligible_leaf(cm_root_aged, nf_root_aged), set_path(set_aged_path))` | `:83-95` |
| ticket | `ticket = lottery_ticket(epoch_nonce, slot, cm, staking_sk)` | `:99-103` |
| nullifier | `nf = note_nullifier(cm, nf_key)` | `:180-182` |
| latest nullifier root | `nf_root_latest = path_root(imt_leaf(low_nf, next_nf), low_leaf_path)` | `:193-204` |
| latest root | `latest = path_root(eligible_leaf(cm_root_latest, nf_root_latest), set_path(set_latest_path))` | `:206-218` |
| entropy | `entropy_contribution = entropy_contribution(slot, cm, staking_sk)` | `:238-244` |
| reward nonce | `reward_nonce = reward_nonce(slot, reward_randomness)` | `:247-251` |
| reward note | `reward_commitment = note_commitment(reward_value, reward_nonce, reward_public_key, reward_public_key)` | `:255-260` |

The reward note has `reward_public_key` as both its public key and its staking key; it
is free of the winning note. With `reward_public_key = public_key(k)` for a key `k` of
`SE` elements, it is spent with a spending key whose nullifier key is `k` (§6) and leads
with `nf_key = staking_sk = k` (§5.2 Nullifier key length).

### 7.5 Constraints

The statement holds iff all of these hold. `check_pol` checks them in this order and
returns the first violated one: P0 first, then the order of the circom source.

| # | Constraint | Violation | Circom |
|---|---|---|---|
| P0 | `t0 < VRF_order` and `t1 < VRF_order` | `PublicOutOfRange` | none (§7.1) |
| P1 | `aged = eligible_aged` | `NotAged` | `:89-95`, `:119`, `:176` |
| P2 | `wins(ticket, value, t0, t1)` | `LosesLottery` | `:106-119`, `:176` |
| P3 | `latest = eligible_latest` | `NotLatest` | `:212-219` |
| P4 | `low_nf < nf` (digest order, §2.3) | `LowLeafNotBelow` | `:224-227` |
| P5 | `next_nf = 0^D` or `nf < next_nf` | `NextLeafNotAbove` | `:229-234` |

- **P1–P2**: the circom computes both in `would_win_leadership` and checks their
  product, `aged_ok · winning = 1` (`:119`, `:176`); the aged check comes first in its
  source. `wins` is `ticket_int(ticket) < v · (t0 + t1 · v) mod VRF_order` (§4.2),
  where the circom computes the threshold in its field and compares with
  `SafeFullLessThan` (`:106-116`). In a circuit the threshold is the integer identity
  of §2.6 O3, with a residue proven `< VRF_order`, and the comparison is a borrow chain
  after the radix conversion of the ticket; the roots of P1 and P3 are compared on all
  `D` elements (§2.6 O5).
- **P3–P5** are the non-membership of `nf` in the latest nullifier IMT of the set
  (§3.3): the low leaf is a leaf of that IMT, under the same set selectors as the aged
  path, and `nf` falls strictly between `low_nf` and `next_nf` (or above `low_nf` when
  `next_nf = 0^D`, `low_nf` being the greatest nullifier). A spent note fails: once `nf`
  is in the IMT, the leaf `(nf, ·)` fails P4 and the leaf `(·, nf)` fails P5, and a
  witness from before the spend fails P3. The note commitment is not proven under
  `cm_root_latest`: that root only completes the set leaf of the latest state, as in
  the circom (the note is proven aged, P1). P4 and P5 compare canonical elements
  (§2.6 O1), and P5's `next_nf = 0^D` tests all `D` elements (§2.6 O5). They rest on
  the ledger invariants of §5.3.
- **Selectors.** The circom checks every selector to be a bit (`:50-54`, `:185-188`);
  here a selector is a boolean, and a circuit checks it to be a bit.
- **Range.** `slot`, `value` and `reward_value` are 64-bit integers by type; the
  circom, where each is a field element, range-checks none of them. In a circuit,
  where each is its limbs (§2.1), every limb is range-checked to its limb width (for
  `value`, as for the input values of §6.5), and `value` is re-decomposed into
  multiplication limbs for P2 (§2.6 O3).

*Note (non-normative).* `build_pol(rng)` builds an honest instance and returns it with
the latest ledger. The note has a uniform value in `[2^20, 2^40)` and the inferred total
stake `S` is a quarter of it (`α = 4`, §4.4: inside the region where the threshold is
positive), so that a nonce wins with probability ≈ 0.13; the nonce is drawn again until
the note wins. The ledger has three note sets, each with decoy commitments and a spent
nullifier, the note in a random set among decoys. The aged state is a snapshot; then one
more commitment is appended to, and one more nullifier inserted into, every set, so that
every aged root differs from its latest counterpart. The note itself is unspent. The
reward randomness is derived from `staking_sk` and `slot`, the recommended way of
§11.3 R3.

## 8. PoQ

Reference implementation: `crates/statements/src/poq.rs` (`check_poq`). Circom
counterpart: `blend/poq.circom`, instance `ProofOfQuota(20, 20, 40)` (`:212-213`), at
the commit of §5, cited as `:line` (of `poq.circom` unless stated). A node proves that
it may send the `index`-th Blend message of the epoch under one of three roles — a core
node whose key is registered, a node holding a note that would win a slot of the window
under the frozen stake distribution, or a node with a winning PoW nonce — and outputs a
key nullifier, the same for every proof of one key and index. Sizes: the core-node key
tree has `CORE_DEPTH = 20` levels, the index and the quotas `QUOTA_BITS = 20` bits, and
the PoL paths `DEPTH = 40` levels (§5.3).

### 8.1 Public inputs

In this order, as the circom `public` list (`:212`):

1. `core_quota`, `leader_quota`, `pow_quota`: integers (`u32` in the reference), the
   quota of each role.
2. `core_root`: a digest, the root of the core-node key tree.
3. `k_part_one`, `k_part_two`: 16 bytes each, the two halves of the Blend one-time
   signature key.
4. `pol_epoch_nonce`: a digest.
5. `pol_t0`, `pol_t1`: the lottery constants `t0`, `t1_pub` (§4.2), integers.
6. `pol_window_first_slot`, `pol_window_last_slot`: 64-bit integers, the window
   `pol_sl` must lie in.
7. `pol_eligible_aged`: a digest, the eligible root when the stake distribution was
   frozen (§5.3).
8. `pow_blend_difficulty`: an integer, the PoW threshold against `VRF_order`: a PoW
   ticket wins with probability `pow_blend_difficulty / VRF_order` (§8.4).

`pol_t0`, `pol_t1` and `pow_blend_difficulty` are in `[0, VRF_order)`; a statement with
any of them `≥ VRF_order` is rejected (Q0 below), whatever the role. As in §7.1, the
circom has no such check, since its values are elements of the circuit field; here a
circuit takes them as limbs and range-checks them (§2.5). `k_part_one` and `k_part_two`
are in no constraint: the circom binds them with the dummies `K_part_one²`,
`K_part_two²` (`:35-39`); here the proof binds them through the Fiat–Shamir transcript
at their fixed length, with the output `key_nullifier`, as `msg` in §6.1 (§2.6 O6). The
native checker does not use them. Each quota is one element (§2.5). The quotas are
range-checked to 20 bits only through the comparison of the selected role (Q2), as in
the circom; a quota of another role is only required to be an element, `< p` (Q0; it
matters on KoalaBear only, where a `u32` can exceed `p`).

*Difficulty against `VRF_order` (normative).* Upstream states the Blend difficulty as a
target against the BN254 scalar field order `r`, the range of its ticket: logos-lips
(branch `tl/unique_commitments`) `docs/blockchain/raw/proof-of-work.md`, "Puzzle
Target" and `BLEND_DIFFICULTY_BASE = p // 2**19` (its `p` is `r`). Here the PoW ticket
is uniform in `[0, VRF_order)` (§2.4), so `pow_blend_difficulty` is a target against
`VRF_order`. A target `d` stated against another order `N` (upstream: `N = r`) is
re-based proportionally, rounding down:

    pow_blend_difficulty = ⌊d · VRF_order / N⌋

which keeps the win probability `d / N` up to less than `1 / VRF_order`, rounded toward a
harder puzzle, never an easier one. A value not re-based is rejected, not misread:
upstream `r // 2^19 ≈ 2^234.6` exceeds `VRF_order` (`2^192.0`, `2^154.9`), so Q0 fails
with `PublicOutOfRange`, as for every value `≥ VRF_order`
(`crates/statements/tests/poq.rs`, `upstream_difficulty_must_be_rebased`).

*Note (non-normative).* The difficulty constants and clamps belong to the ledger. For
example, upstream's base re-based is exactly `VRF_order // 2^19` (`⌊(r // 2^19) ·
VRF_order / r⌋ = ⌊VRF_order / 2^19⌋` in both fields, equal, not approximately; the test
pins it), and its upper clamp `r − 1` (upstream's `p − 1`) becomes `VRF_order − 1`. The
base is a work calibration that the ledger owns, not only a probability: upstream
calibrates `BLEND_DIFFICULTY_BASE` to about 38 seconds per solution of the BN254
Poseidon2 ticket hash on one core of a Raspberry Pi 5 (`proof-of-work.md`, "Blend
Difficulty"). The PQ hashes cost differently, so a PQ ledger recalibrates its base
against the PQ ticket hash rather than only re-scaling upstream's, and states it against
`VRF_order` (re-stated if `k` changes).

### 8.2 Witness

| Item | Type | Circom |
|---|---|---|
| `role` | `Core`, `Leader` or `Pow` | `selector` (0, 1, 2) |
| `index` | integer (`u32`) | `index` |
| `core_sk` | secret `F_p^{SE}` | `core_sk` |
| `core_path` | path of 20 levels (§3.1): nodes and selectors | `core_path`, `core_path_selectors` |
| `pol_sl` | 64-bit integer | `pol_sl` |
| `nf_key` | secret `F_p^{SE}`: the nullifier key of the note | `pol_nullifier_key` |
| `staking_sk` | secret `F_p^{SE}` | `pol_staking_secret_key` |
| `value` | 64-bit integer | `pol_note_value` |
| `nonce` | digest | `pol_note_nonce` |
| `cm_aged_path` | path of 40 levels | `pol_cm_aged_path`, `pol_cm_aged_selectors` |
| `low_nf`, `next_nf` | digests: the low leaf (§3.3) in the IMT of the set at the freeze | `pol_low_leaf_nf`, `pol_low_leaf_next_nf` |
| `low_leaf_path` | path of 40 levels | `pol_low_leaf_path`, `pol_low_leaf_selectors` |
| `set_aged_path` | 40 digests | `pol_set_aged_path` |
| `set_selectors` | 40 bits: the position of the note set in the eligible tree | `pol_set_selectors` |
| `pow_nonce` | `F_p^{SE}` | `pow_nonce` |

The items from `pol_sl` to `set_selectors` are the PoL branch: the aged side of a PoL
witness (§7.2) and its slot. There is no `nf_root_aged` item: the aged nullifier root
is derived from the low leaf (§8.4), so the low leaf is a leaf of the IMT at the
freeze. The circom checks `selector ∈ {0, 1, 2}` (`:72-75`); here `role` is one of
three values by type, and a circuit encodes it so that only these three are possible
(with the AIR). `pow_nonce` has `SE` elements, as `core_sk` and `staking_sk`: the three
keys share one input of the selection randomness (§8.4), so they have one length. Each
has `SE · log2 p` bits (§5.2 Key security) only if drawn uniformly: the statement
accepts any value, and the sampling rules of §11.3 (R4 distinct secrets per role, R5
`pow_nonce`) make it so. Every branch has the statement's shape whatever the role, as
in the circuit, where every branch is computed: a witness of another shape in any
branch (paths of other than 20 or 40 levels, digests or secrets of other lengths) is
not a witness of the statement; the reference implementation panics on it.

### 8.3 Outputs

`key_nullifier`: a digest. Circom: the output of the same name (`:41`).

### 8.4 Derivations

With the derivations of §5.2, `path_root` of §3.1, `imt_leaf` of §3.3, `ticket_int` of
§2.4, `wins` of §4.2, and `set_path(nodes)` the path with these nodes and the selectors
`set_selectors`. Every branch is derived, whatever the role:

| | Definition | Circom |
|---|---|---|
| core key | `zk_id = public_key(core_sk)` | `:100-102` |
| registered | `registered ⇔ path_root(zk_id, core_path) = core_root` | `:105-115` |
| aged nullifier root | `nf_root_aged = path_root(imt_leaf(low_nf, next_nf), low_leaf_path)` | `:118-132` |
| note | `cm = note_commitment(value, nonce, public_key(nf_key), public_key(staking_sk))` | `:137-153`, `pol_lib.circom:56-71` |
| aged | `aged ⇔ path_root(eligible_leaf(path_root(cm, cm_aged_path), nf_root_aged), set_path(set_aged_path)) = pol_eligible_aged` | `pol_lib.circom:76-95` |
| lottery | `wins_lottery ⇔ wins(lottery_ticket(pol_epoch_nonce, pol_sl, cm, staking_sk), value, pol_t0, pol_t1)` | `pol_lib.circom:99-116` |
| nullifier | `nf = note_nullifier(cm, nf_key)` | `:156-159` |
| unspent at the freeze | `unspent ⇔ low_nf < nf ∧ (next_nf = 0^D ∨ nf < next_nf)` (§2.3) | `:160-171` |
| leader | `leader ⇔ aged ∧ wins_lottery ∧ unspent` | `:172-173`, `pol_lib.circom:119` |
| PoW ticket | `pow_ticket = hash(Empty, pow_nonce ‖ pol_epoch_nonce)` | `:176-179` |
| PoW win | `pow_wins ⇔ ticket_int(pow_ticket) < pow_blend_difficulty` | `:180-182` |

`aged` and `wins_lottery` are `would_win_leadership` (`pol_lib.circom:30-120`), the P1
and P2 of §7.5 at slot `pol_sl`, against `pol_eligible_aged`; the reference shares their
code with `check_pol`. Then, for the selected role, with `L` the number of limbs of a
64-bit integer (§2.1: 2 on Goldilocks, 4 on KoalaBear):

| | Definition | Circom |
|---|---|---|
| key | `core_sk` (Core), `staking_sk` (Leader), `pow_nonce` (Pow) | `:195-198` |
| `x` | `limbs(pol_sl) ‖ 0^{D−L}` (Leader), `pol_epoch_nonce` (Core, Pow) | `:199-200` |
| selection randomness | `sr = hash(SELECTION_RANDOMNESS_V1, key ‖ [index] ‖ x)` | `:191-200` |
| key nullifier | `key_nullifier = hash(KEY_NULLIFIER_V1, sr)` | `:203-208` |

- **Mux.** The circom selects the key, `x`, the quota and the role check with the
  Lagrange polynomials `L1 = [selector = 1]`, `L2 = [selector = 2]` (`:77-82`,
  `misc/constants.circom:8-11`); here they are functions of `role`.
- **Lengths.** The selection randomness has an input of `SE + 1 + D` elements for every
  role: a key of `SE` elements (§8.2), the index as one element, and `x` of `D`
  elements, the slot's limbs padded with zeros. The index is below `2^20 < p` (Q2), so
  distinct indices are distinct elements. In a circuit the zero padding of `x` is
  constant (§2.6 O4).
- **Role separation.** As in the circom, the role is not hashed. The key nullifiers of
  distinct roles are separated by `x`, not by their keys: Leader hashes the slot's limbs
  padded with zeros, Core and Pow the epoch nonce. Up to a hash collision, a Leader key
  nullifier equals a Core or Pow one only if the keys and the indices are equal and
  `pol_epoch_nonce = limbs(pol_sl) ‖ 0^{D−L}`, which an epoch nonce that is a hash
  output meets with probability `≈ p^{−(D−L)}` (`2^-128` on Goldilocks, `2^-154.9` on
  KoalaBear). Core and Pow share `x = pol_epoch_nonce`: a node with `pow_nonce =
  core_sk` gets the same key nullifier from both roles at one index, so it has
  `max(core_quota, pow_quota)` messages, not their sum. Reusing a secret across roles
  merges quotas and never amplifies them; it links the roles, which §11.3 R4 forbids.
- **Tagged hashes.** The circom derives the key nullifier as `Compression(dst, sr)`;
  here the tag is in the sponge capacity and `sr` is the input, as for the keys of
  §5.2. The PoW ticket is the circom `Poseidon2_hash(2)` of the nonce and the epoch
  nonce, with no domain separator: here the `Empty` tag (§1.3).

### 8.5 Constraints

The statement holds iff all of these hold. `check_poq` checks them in this order and
returns the first violated one: Q0 first, then the order of the circom source (window,
quota, role). Of Q3–Q5 only the one of the selected role is checked.

| # | Constraint | Violation | Circom |
|---|---|---|---|
| Q0 | `pol_t0`, `pol_t1`, `pow_blend_difficulty < VRF_order`; the quota of every role but `role` `< p` | `PublicOutOfRange` | none (§8.1) |
| Q1 | `pol_window_first_slot ≤ pol_sl ≤ pol_window_last_slot` | `SlotOutOfWindow` | `:84-88` |
| Q2 | `index < quota(role)`, `index < 2^20` and `quota(role) < 2^20` | `IndexOverQuota` | `:91-97` |
| Q3 | `role = Core ⇒ registered` | `NotRegistered` | `:185-188` |
| Q4 | `role = Leader ⇒ leader` | `NotLeader` | `:185-188` |
| Q5 | `role = Pow ⇒ pow_wins` | `PowNotWinning` | `:185-188` |

- **Q1** holds for every role: the circom range-checks `pol_sl − first` and
  `last − pol_sl` to 64 bits (`Num2Bits(64)`) unconditionally. For 64-bit integers a
  difference is below `2^64` in the circom field iff it is not negative, so this is the
  comparison of 64-bit integers; here the slots are 64-bit integers by type. In a
  circuit each comparison is a borrow chain on the slot limbs: borrow bits, difference
  limbs range-checked to `b` bits, the last borrow 0 (§2.6 O1). Without the final
  borrow, or with unchecked borrows, a slot outside the window passes.
- **Q2** is the circom `SafeLessThan(20)` (`misc/comparator.circom:64-80`) on `index`
  and `quota(role)`, the quota of the selected role (`:92-96`): it range-checks both
  operands to 20 bits (`Num2Bits(20)`) and compares them. A failure of either range
  check or of the comparison is `IndexOverQuota`: a quota of `2^20` or more makes the
  role unusable, as in the circom; this covers a selected quota `≥ p` too. The quotas of
  the other roles take no part beyond Q0.
- **Q3–Q5.** The circom asserts `is_registered + L1·(is_leader − is_registered) +
  L2·(is_winning_pow − is_registered) = 1` (`:185-188`): the bit of the selected role is
  1, and the other two are computed and unconstrained.
- **Q4** is one violation for its four parts, which the circom multiplies into one
  bit (`:173`, `pol_lib.circom:119`): the note is under `pol_eligible_aged` (as P1),
  it wins the lottery at `pol_sl` (as P2), and its nullifier is not in the nullifier
  IMT of its set *at the freeze*: `low_nf < nf` and (`next_nf = 0^D` or
  `nf < next_nf`), as P4–P5, against the IMT whose root `nf_root_aged` enters the aged
  set leaf. It is not checked against the latest state (`:135`): a note spent after
  the freeze still counts. A note spent before the freeze fails: the leaf `(nf, ·)` has
  `low_nf = nf`, the leaf `(·, nf)` has `next_nf = nf`, and a low leaf from before the
  spend is not under `pol_eligible_aged`. In a circuit the lottery part is §2.6 O3, the
  unspent part compares canonical elements (§2.6 O1), and the aged root is compared on
  all `D` elements (§2.6 O5); Q4 rests on the ledger invariants of §5.3.
- **Q5** is strict. The circom compares the Poseidon2 output with
  `pow_blend_difficulty` with `SafeFullLessThan` (`:180-182`); here the ticket integer
  of §2.4, uniform in `[0, VRF_order)`, as the lottery ticket. In a circuit it is the
  radix conversion of the PoW ticket and a borrow chain against the limbs of
  `pow_blend_difficulty`, with no reduction (§2.6 O3).
- **Selectors.** The circom checks every selector to be a bit (`:109`, `:119-121`,
  `pol_lib.circom:50-54`); here a selector is a boolean, and a circuit checks it to be
  a bit.
- **Range.** `pol_sl` and `value` are 64-bit integers by type; the circom range-checks
  `pol_sl` only through Q1 and `value` not at all. In a circuit every limb is
  range-checked to its limb width (as in §7.5); `index` and the selected quota through
  Q2. For `pol_sl` this is a soundness condition: `pol_sl` is private and is
  hashed as its limbs into the lottery ticket and, for the Leader role, into `x`.
  Without the range checks, the limbs of `pol_sl` are bound only by the borrow chains of
  Q1, and many limb vectors pass: e.g. `(v_0 + 2^b, v_1 − 1, …)` for the slot
  `(v_0, v_1, …)`, the same integer, passes both chains when `v_1 ≥ 1`,
  `v_0 < first_0` and `v_0 ≤ last_0` (the limbs of the window). Each such vector has its
  own ticket, which a prover grinds to win, and its own key nullifiers, which give an
  unbounded Leader quota. Negative test (of the AIR): that limb vector, with such a window,
  is rejected.

*Note (non-normative).* `build_poq(rng, role)` builds an honest instance of `role`:
quotas uniform in `[1, 2^20)`, a core tree of four registered keys, the PoL inputs of
`build_pol`'s aged state (§7, the note of value in `[2^20, 2^40)` with `α = 4`, unspent
at the freeze), a window of up to `2^16` slots on each side of the note's slot, a
difficulty of `VRF_order / 16`, random `k_part_*`, and an index uniform below the
role's quota. The selected branch is honest; the other two hold random data of the
statement's shape that fails their checks (a random core key and path; the note's slot
with random keys, note, paths and low leaf; a PoW nonce drawn again until it loses).

## 9. Vectors

Reference implementation: `crates/statements/src/vectors.rs`; generator
`crates/statements/src/bin/gen_vectors.rs`:

    cargo run -p pq-statements --bin gen_vectors -- vectors

writes `vectors/{gl-p2,gl-rpo,kb-p2,kb-rpo}/{pol,transfer,poq}.json` with seed 1. The
mixed suites have no files of their own: their statements are their parent's, and they
read and write the parent's (`gl-rpo`, `kb-rpo`; the reader and the writer key the files
by the statement suite's name, `Suite::STATEMENT_NAME`).

**Content.** Per suite, honest instances with their outputs (`check_*` of the instance):
PoL (`build_pol`, §7), ZKTransfer with 4 active inputs and 8 active outputs
(`build_transfer(4, 8)`, §6), and PoQ, one instance per role in the order `Core`,
`Leader`, `Pow` (`build_poq`, §8). Each relation draws from its own
`Xoshiro256PlusPlus::seed_from_u64(1)` (rand 0.10, as locked in `Cargo.lock`); the three
PoQ instances draw in turn from one generator. The files are thus a function of the
builders, the generator and its samplers: a change to any of them changes the vectors,
which a test detects (below).

**Supplementary vectors.** In files of their own next to these, from the same seed
(`crates/statements/src/vectors/supplement.rs`, written by the same generator):

- `transfer_inactive.json` (relation `transfer_inactive`): two honest ZKTransfers with 2
  active inputs and 3 active outputs, with their outputs (`0^D` in an inactive slot). In
  the first the active slots are a prefix; in the second they are not (`a = 0101`,
  `b = 01001010`), which the statement accepts and no ledger makes (§6.1).
- `pol_rejected.json`, `transfer_rejected.json` and `poq_rejected.json` (relations of the
  same names): instances that the statement rejects, one for each violation of §7.5
  (six), §6.5 (five) and §8.5 (six), in the order of the checks. Each is an honest
  instance changed so that its first violated constraint is the one named: a root whose
  last element only differs (`NotAged`, `NotLatest`, `NotRegistered`, `NotLeader`), a
  lottery constant equal to `VRF_order` (`PublicOutOfRange`), the low leaf of a spent
  note (`LowLeafNotBelow`, `NextLeafNotAbove`), `index = quota` (`IndexOverQuota`), an
  input spent twice (`DuplicateNullifier(0, 1)`), and so on. A case has the key
  `violation` instead of `outputs`: the violation's name, with its slots where it has
  some, as the tables of §6.5, §7.5 and §8.5 write it.

They test the statements. The negative tests of §2.6 are about traces and proofs, which
these files do not hold.

**Format.** Each file is a JSON object `{"suite", "relation", "seed", "cases"}`, with
`suite` the name of the suite whose statements they are (§1.1; a mixed suite's parent),
`relation` the file's name without `.json` and `cases` a list. In `pol.json`,
`transfer.json` and `poq.json` a case is `{"public", "witness", "outputs"}` (one case
for PoL and ZKTransfer, three for PoQ); the supplementary files hold the cases listed
above, with `violation` in place of `outputs` in the rejected ones. The keys of the
public inputs, witness and outputs are the field names of the reference types, which
follow §6–§8; object keys are written sorted. Encodings:

- A field element is the decimal string of its canonical integer `[x] ∈ [0, p)`
  (§2), written by the crate's own encoding, not by Plonky3's serde, which writes the
  internal form (Montgomery on KoalaBear). A digest, a secret or randomness is an array
  of elements.
- An integer — 64-bit values and slots, quotas, the index, the excess value, the
  lottery constants and the difficulty, the seed — is a canonical decimal string:
  digits only, no sign, no leading zero. A 64-bit integer is written as the integer,
  not as its limbs (§2.1).
- A path is `{"nodes": [digests], "selectors": [booleans]}`; flags and selectors are
  JSON booleans; bytes (`msg`, `k_part_*`) are lowercase hex; the role is `"core"`,
  `"leader"` or `"pow"`.
- A violation is a string, e.g. `"InputNotInTree(2)"`.
- Outputs: PoL `{entropy_contribution, reward_commitment}`, ZKTransfer
  `{nullifiers, commitments, excess_value}`, PoQ the key nullifier (a digest).

**Reading** (`read_vectors` for `pol.json`, `transfer.json` and `poq.json`,
`read_supplement` for the supplementary files) rejects, as invalid data: a file of
another suite or relation; an unknown or missing key; a value that is not a canonical
decimal string (or lowercase hex of the right length for bytes); an integer outside its
type; a field element `≥ p`, which is not reduced (§2); another number of cases; seeds
that differ between the files it reads; and, in `read_vectors`, PoQ roles out of order.
A witness of another shape (lengths) is read as is, and the checkers reject it (§5.1).
`read_supplement` reads a violation as any string: the checkers confirm it.

**Checks** (`crates/statements/tests/vectors.rs`): every committed vector checks under
its suite and reproduces its outputs; the `gl-p2` vectors checked as `gl-rpo` (same
field, other permutation) fail every relation, and the reader of one suite refuses the
files of another; an element `≥ p` (`p`, `p + 1`, `2^64 − 1`, `2^64`) is rejected
while `p − 1` is read; the committed elements are the canonical integers; and
regenerating with seed 1 reproduces the files byte for byte, the supplementary ones
included. Every supplementary honest case checks and reproduces its outputs, and every
rejected case is rejected with the violation it names.

## 10. Correspondence

Every constraint of the three circom statements, at the commit of §5, and where this
specification states its counterpart. "Constraint" covers every `===` and every
`<==` that defines a signal reaching a check or an output; signal declarations map to
the public inputs, witness and outputs of each section. Shared gadgets come first.
Where a circom form is sound only in its own field (the 254-bit BN254 scalar field holds
a 64-bit value and a sum without wrapping, and is the ring of its lottery), the row
cites the obligation of §2.6 that replaces it.

### 10.1 Gadgets

Tests are in `crates/circuit/tests/` unless named otherwise; each runs in the four suites.

| Circom | Constraint | Here | Circuit (`crates/circuit`) and tests |
|---|---|---|---|
| `hash_bn/poseidon2_hash.circom` `Poseidon2_hash` | sponge hash, DST as first input | §1.2 tagged sponge, DST in the capacity (§1.3); the length, tag, initial-rate and padding lanes are constants (§2.6 O4) | `CircuitBuilder::hash` on the embedded `pq_air::HashAir` (constraints 1–6; every data lane bound: `tests/hash.rs` `no_unbound_lane`); `tests/hash.rs` `hash_matches_native`, `crates/air/tests/hash.rs` (N4) |
| `hash_bn/poseidon2_perm.circom:204` `Compression` | 2-to-1 compression | §1.4 Jive, lanes `2D..W` constant zero (§2.6 O4); key derivations as tagged hashes (§5.2) | `CircuitBuilder::compress` (Jive on `HashAir`); `tests/hash.rs` `hash_matches_native`; `tests/transfer.rs` `nonce_padding_lane_rejected` |
| `misc/constants.circom:13-88` | the DST constants | §1.3 `Dst` | the tags in `HashAir`'s preprocessed initial capacity; `tests/hash.rs` `hash_matches_native` (every derivation of §5.2) |
| `misc/constants.circom:8-11` `INV_2` | `1/2` for the Lagrange selectors | §8.4 Mux | no inverse needed: the role flags are one-hot bits, the muxes products and `gadgets::select` (`statements::poq`); `tests/poq.rs` `role_flags`, `role_flag_mix_rejected` |
| `hash_bn/merkle.circom:9-29` `compute_merkle_root` | the root from a leaf, nodes and selectors | §3.1 `path_root`; the Jive lanes constant (§2.6 O4) | `CircuitBuilder::merkle_root` (levels chained by `Link`, the bit boolean and held); `tests/hash.rs` `merkle_root_matches_native_40`, `link_tamper_rejected`, `bit_not_boolean_rejected`, `bit_hold_attack_rejected` |
| `hash_bn/merkle.circom:34-55` `proof_of_membership` | `out = [root computed = root]` | §3.1 (a path valid for a root); the roots compared on all `D` elements (§2.6 O5) | C3 gates (`statements::transfer`), `gadgets::assert_digest_eq` (P1, P3), `gadgets::digest_eq_bit_wires` (Q3, Q4); `tests/transfer.rs` `root_last_element_rejected`, `root_first_element_rejected`; `tests/pol.rs` `aged_root_element_rejected`, `latest_root_element_rejected`; `tests/poq.rs` `core_root_element_rejected`, `aged_root_element_rejected`; `tests/gadgets.rs` `digest_eq_bit_full_width` |
| `misc/comparator.circom:10-60` `SafeFullLessThan` | strict order of two field elements, each decomposed canonically (`Num2Bits_strict`, `:15-16`) | §2.3 digest order; §2.4, §4.2 ticket integers: canonical decomposition (§2.6 O1); for the ticket against the threshold or the difficulty, radix conversion and a borrow chain, since neither is a field element here (§2.6 O3) | `gadgets::canonical_limbs`, `assert_digest_lt` (P4), `digest_lt_bit_canonical` (P5, Q4); `gadgets::ticket_int_wires`, `assert_wins` (P2), `wins_bit` (Q4, Q5); `tests/gadgets.rs` `canonical_accepts_p_minus_1`, `canonical_rejects_x_plus_p`, `digest_lt_matches_native`, `digest_lt_later_index_rejected`, `next_nf_alias_rejected`; `tests/lottery.rs` `wins_matches_native`, `ticket_alias_rejected`; `tests/pol.rs` `spent_note_aliased_next_rejected`, `ticket_element_plus_p_rejected` |
| `misc/comparator.circom:64-80` `SafeLessThan(n)` | both operands `< 2^n`, then `in[0] < in[1]` | §6.5 C5 and Range: limb columns with bounded carries, not one field element (§2.6 O2); §8.5 Q2: one element `< 2^20` (§2.6 O1) | C5: the limb columns of `statements::transfer` with `gadgets::range_signed` carries; Q2: `CircuitBuilder::range_bits` (`statements::poq`); `tests/transfer.rs` `field_carries_p_rejected`, `field_carries_plus_one_rejected`, `last_carry_rejected`, `extreme_values`; `tests/poq.rs` `boundaries`; `tests/gadgets.rs` `range_signed_bounds` |
| `misc/comparator.circom:83-104` `DistinctWhenActive` | active entries pairwise distinct | §6.5 C2, by an inverse (§2.6 O5) | `gadgets::assert_distinct_when` via `statements::transfer::assert_active_nullifiers_distinct`; `tests/gadgets.rs` `distinct_when`; `tests/transfer.rs` `duplicate_nullifiers_rejected`, `nullifiers_differing_in_one_element_accepted` |
| `misc/arithmetic.circom:4-16` `Sum64` | sum of the values | §6.5 C5 (integer sums): column sums of limbs, never one field element (§2.6 O2) | C1, C4, C5 limb-wise in `statements::transfer` (no sum as one element); `tests/transfer.rs` `inactive_input_aliasing_p_rejected`, `field_carries_p_rejected`, `extreme_values` |
| `ledger/notes.circom:8-17` | nullifier key | §5.2; constant lanes (§2.6 O4) | the input slots of `statements::transfer` (`NF_KDF_V1`, first `SE` digest elements); `tests/transfer.rs` `vectors_check`, `nullifier_key_reads_first_se` |
| `ledger/notes.circom:19-28` | public key | §5.2; constant lanes (§2.6 O4) | `statements::transfer`, `statements::pol` (`aged_note`, shared with PoQ); `tests/{transfer,pol,poq}.rs` `vectors_check` |
| `ledger/notes.circom:30-45` | note commitment | §5.2; constant lanes (§2.6 O4) | `statements::transfer`, `aged_note`, the PoL reward note; `tests/{transfer,pol,poq}.rs` `vectors_check` |
| `ledger/notes.circom:47-58` | note nullifier | §5.2; constant lanes (§2.6 O4) | `statements::transfer`, `statements::pol`, `statements::poq` (`NOTE_NF_V1`); `tests/{transfer,pol,poq}.rs` `vectors_check` |

### 10.2 `mantle/transfer.circom`, `zkTransfer(4, 8, 40)`

| Lines | Constraint | Here |
|---|---|---|
| `:12-34` | inputs and outputs of the template | §6.1, §6.2, §6.3; absorbed by the transcript (§2.6 O6) |
| `:36-39` | `dummy = msg²` | §6.1 (`msg` bound by Fiat–Shamir, at its fixed length, §2.6 O6) |
| `:41-49` | nullifier key and public key of each input | §6.4; constant lanes (§2.6 O4) |
| `:55` | `a_i` is a bit | §6.1 (flags are booleans) |
| `:56-61` | input commitment | §6.4; constant lanes (§2.6 O4) |
| `:64-68` | input nullifier | §6.4; constant lanes (§2.6 O4) |
| `:70` | `(1 − a_i) · value_i = 0` | §6.5 C1, limb-wise: `(1 − a_i) · value_{i,k} = 0` for every limb (§2.6 O2); on a reconstructed value it admits `p` on Goldilocks |
| `:72` | `N_i = nf_i · a_i` | §6.4 output nullifier |
| `:75-80` | active nullifiers distinct | §6.5 C2 |
| `:86-88` | input path selectors are bits | §6.5 C3 note; §3.1 |
| `:90-95` | input root | §6.4 root; the Jive lanes constant (§2.6 O4) |
| `:97` | `a_i · (root_i − tx_cm_root) = 0` | §6.5 C3, for every one of the `D` elements (§2.6 O5) |
| `:101-108` | nonce seed | §6.4; §5.2; constant lanes (§2.6 O4) |
| `:110-116` | output nonces | §6.4; §5.2; the padding of `[i, 0, …, 0]` and the Jive lanes constant (§2.6 O4) |
| `:123` | `b_j` is a bit | §6.1 |
| `:124-128` | output commitment | §6.4; constant lanes (§2.6 O4) |
| `:130` | `(1 − b_j) · value'_j = 0` | §6.5 C4, limb-wise (§2.6 O2) |
| `:131` | `C_j = b_j · cm'_j` | §6.4 output commitment |
| `:136-140` | each output value `< 2^64` | §6.5 Range |
| `:142-149` | input and output sums | §6.5 C5: limb columns with carries (§2.6 O2) |
| `:151-154` | `Σ value' < Σ value + 1`, both `< 2^74` | §6.5 C5 and Range: the carries range-checked, the last carry 0, the limbs of `excess_value` range-checked (§2.6 O2) |
| `:155` | `excess_value = Σ value − Σ value'` | §6.3; §6.5 C5 (its limbs `e_k`, §2.6 O2) |
| `:158` | public list and instance | §6, §6.1; absorbed by the transcript (§2.6 O6) |

### 10.3 `mantle/pol_lib.circom`, `mantle/pol.circom`

| Lines | Constraint | Here |
|---|---|---|
| `:12-28` | lottery ticket | §5.2; §7.4 ticket; constant lanes (§2.6 O4) |
| `:30-48` | inputs and outputs of `would_win_leadership` | §7.2; §8.4 |
| `:50-54` | set and commitment selectors are bits | §7.5 Selectors; §8.5 Selectors |
| `:58-62` | public key from `nf_sk` (here `nf_key`), staking key from `staking_sk` | §7.4; §8.4 note; constant lanes (§2.6 O4) |
| `:66-71` | note commitment | §7.4; §8.4 note; constant lanes (§2.6 O4) |
| `:76-81` | aged commitment root | §7.4; §8.4 aged; the Jive lanes constant (§2.6 O4) |
| `:83-87` | aged set leaf | §7.4; §5.2; constant lanes (§2.6 O4) |
| `:89-95` | `aged_ok`: the set leaf under `eligible_aged` | §7.5 P1; §8.4 aged; the Jive lanes constant (§2.6 O4); all `D` elements (§2.6 O5) |
| `:99-103` | ticket | §7.4; §8.4 lottery; constant lanes (§2.6 O4) |
| `:107-110` | threshold `v · (t0 + t1 · v)` | §4.2 (modulo `VRF_order`); §7.5 P2; the integer identity with a canonical residue and a bounded quotient, in multiplication limbs (§2.6 O3) |
| `:114-116` | `ticket < threshold` | §7.5 P2; §8.4 lottery; radix conversion and a borrow chain (§2.6 O1, O3) |
| `:119` | `out = aged_ok · winning` | §7.5 P1–P2; §8.4 leader |
| `:125-155` | inputs and outputs of `proof_of_leadership` | §7.1, §7.2, §7.3; absorbed by the transcript (§2.6 O6) |
| `:159-176` | `would_win_leadership(…).out = 1` | §7.5 P1, P2 |
| `:180-182` | note nullifier | §7.4; constant lanes (§2.6 O4) |
| `:186-188` | low leaf selectors are bits | §7.5 Selectors |
| `:193-197` | IMT leaf | §3.3; §7.4; constant lanes (§2.6 O4) |
| `:199-204` | latest nullifier root | §7.4; the Jive lanes constant (§2.6 O4) |
| `:206-210` | latest set leaf | §7.4; constant lanes (§2.6 O4) |
| `:212-219` | latest set leaf under `eligible_latest` | §7.5 P3; the Jive lanes constant (§2.6 O4); all `D` elements (§2.6 O5) |
| `:224-227` | `low_nf < nf` | §7.5 P4; canonical elements (§2.6 O1) |
| `:229-234` | `next_nf = 0` or `nf < next_nf` | §7.5 P5; canonical elements, the zero test on all `D` elements (§2.6 O1, O5) |
| `:237-244` | entropy contribution | §7.3; §7.4; §5.2; constant lanes (§2.6 O4) |
| `:246-251` | reward nonce | §7.4; §5.2; constant lanes (§2.6 O4) |
| `:254-260` | reward commitment | §7.3; §7.4; constant lanes (§2.6 O4) |
| `:263-266` | `dummy = msg²` | §7.1 (`msg` bound by Fiat–Shamir, §2.6 O6) |
| `pol.circom:6` | public list and instance `proof_of_leadership(40)` | §7, §7.1; absorbed by the transcript (§2.6 O6) |

### 10.4 `blend/poq.circom`, `ProofOfQuota(20, 20, 40)`

| Lines | Constraint | Here |
|---|---|---|
| `:20-32`, `:212-213` | public inputs, public list and instance | §8, §8.1; absorbed by the transcript (§2.6 O6) |
| `:35-39` | `dummy_one = K_part_one²`, `dummy_two = K_part_two²` | §8.1 (bound by Fiat–Shamir, at their fixed length, §2.6 O6) |
| `:41` | output `key_nullifier` | §8.3; absorbed by the transcript (§2.6 O6) |
| `:44-69` | private inputs | §8.2 |
| `:72-75` | `selector ∈ {0, 1, 2}` | §8.2 (`role` by type) |
| `:77-82` | Lagrange selectors `L1`, `L2` | §8.4 Mux |
| `:84-88` | `pol_sl − first`, `last − pol_sl` `< 2^64` | §8.5 Q1: borrow chains on range-checked limbs (§2.6 O1) |
| `:91-97` | `index < quota(role)`, both `< 2^20` | §8.5 Q2 (§2.6 O1) |
| `:100-102` | `zk_id` | §8.4 core key; constant lanes (§2.6 O4) |
| `:105-115` | `zk_id` under `core_root` (with `:109` selectors are bits) | §8.4 registered; §8.5 Q3, Selectors; the Jive lanes constant (§2.6 O4); all `D` elements (§2.6 O5) |
| `:118-121` | low leaf selectors are bits | §8.5 Selectors |
| `:122-132` | aged nullifier root from the low leaf | §8.4 aged nullifier root; the Jive lanes constant (§2.6 O4) |
| `:137-153` | `would_win_leadership` against `pol_eligible_aged` | §8.4 note, aged, lottery; §10.3; constant lanes (§2.6 O4) |
| `:156-159` | note nullifier | §8.4 nullifier; constant lanes (§2.6 O4) |
| `:160-171` | `low_nf < nf`, `next_nf = 0` or `nf < next_nf` | §8.4 unspent at the freeze (§2.6 O1, O5) |
| `:172-173` | `is_leader = would_win · unspent_at_freeze` | §8.4 leader; §8.5 Q4 |
| `:176-179` | PoW ticket | §8.4 PoW ticket; constant lanes (§2.6 O4) |
| `:180-182` | `pow_ticket < pow_blend_difficulty` | §8.4 PoW win; §8.5 Q5; radix conversion and a borrow chain (§2.6 O3) |
| `:185-188` | the selected role's bit is 1 | §8.5 Q3–Q5 |
| `:191-200` | selection randomness | §8.4; the zero padding of the Leader `x` constant (§2.6 O4) |
| `:203-208` | key nullifier | §8.3; §8.4; its padding lanes constant (§2.6 O4) |

Checks that have no circom counterpart: the range checks of `t0`, `t1` and
`pow_blend_difficulty` below `VRF_order` (§7.5 P0, §8.5 Q0), since `VRF_order` is not
the circuit field here; the range check of the quotas of the other roles below `p`
(§8.5 Q0), since a quota is a `u32` natively; and, in a circuit, the range checks of the
limbs of every 64-bit integer and of every public value (§2.1, §2.5, §6.5, §7.5, §8.5),
since a value is its limbs here. The canonical decompositions (§2.6 O1) are the
counterpart of the circom `Num2Bits_strict` of `SafeFullLessThan`. The other obligations
of §2.6 (O2–O6) have no circom counterpart either: in the circom the BN254 scalar field
holds every value and sum without wrapping and is the ring of the lottery, a digest is
one element, `Poseidon2_hash` and `Compression` fix their own lanes, and the verifier
takes every public signal, outputs included.

## 11. Privacy

What each statement makes public, what it keeps hidden, under which conditions, and the
sampling rules these conditions need. A statement hides its witness only if its proof
is zero-knowledge; the proof system's conditions (hiding commitments and salts, mask
randomness, lookups) belong to the proof system (§12 for prover B) and are not restated here. This section states
what the statements add: which public values are functions of which secrets, and how
much entropy these secrets must carry. Bits are classical; as in §1.2, every figure
above 128 is a generic figure, claimed at 128, the design level of the permutations.
Reference implementation: `reward_randomness` in `crates/statements/src/notes.rs`. The
builders (`build_transfer`, `build_pol`, `build_poq`) follow §11.3, drawing from the
caller's generator (seeded for the vectors of §9, hence neither secret nor fresh
there).

### 11.1 Public and hidden

| Statement | Public: inputs and outputs | Hidden: the witness |
|---|---|---|
| ZKTransfer (§6) | the number of inputs and of outputs (the flags; Mantle sets them from the lengths of its lists, §5.3), `tx_cm_root`, `msg`; the input nullifiers, the output commitments, `excess_value` | which notes are spent (commitments, positions, keys, nonces) and their values, except their sum less the output sum (`excess_value`, §11.4); the values, keys and nonces of the outputs, except that sum; `nonce_randomness` and the seed |
| PoL (§7) | `slot`, `epoch_nonce`, `t0`, `t1`, `eligible_aged`, `eligible_latest`, `msg`, `reward_value`; `entropy_contribution`, `reward_commitment`; and that some aged, unspent note wins `slot` | the note (commitment, value, nonce, keys), its note set and position, its nullifier; `nf_key`, `staking_sk`; `reward_public_key`, `reward_randomness` |
| PoQ (§8) | the three quotas, `core_root`, `k_part_one`, `k_part_two`, `pol_epoch_nonce`, `pol_t0`, `pol_t1`, the window, `pol_eligible_aged`, `pow_blend_difficulty`; `key_nullifier` | the role and `index`; Core: `core_sk` and its position; Leader: the note, its set, `pol_sl` within the window, `nf_key`, `staking_sk`; Pow: `pow_nonce` |

Every public output that is a hash of the witness has a secret input of `SE` elements:
a nullifier (`nf_key`), an output commitment (`nonce_randomness`, through the seed and
the keyed Jive of §1.4), the entropy contribution (`staking_sk`), the reward commitment
(`reward_randomness`; `reward_value` is public), the key nullifier (`core_sk`,
`staking_sk` or `pow_nonce`). An observer who guesses the secret recomputes the output
and links it; the claims below are the cost of that guess. The one public output that
depends on the witness and is not a hash is the ZKTransfer's `excess_value`, an
integer: `Σ value_i − Σ value'_j` in the clear (§11.4).

### 11.2 Claims and hiding conditions

`SE · log2 p` is 192 (191.999999999) on Goldilocks and 185.9 on KoalaBear (§5.2 Key
security). *One target*: the cost of linking one given output. *T targets*: the cost of
linking some output of `T`, where one guess can be tested against all `T` (§5.2: `pk`,
`stake_pk` and `zk_id` are one pool), `SE · log2 p − log2 T`: 172 / 165.9 at
`T = 2^20`, at least 128 for `log2 T < 63.999999999` (Goldilocks) and `< 57.9`
(KoalaBear).

| Claim | Rests on | One target | T targets | Conditions |
|---|---|---|---|---|
| Output commitments hide their notes (value, keys) | `nonce_randomness` | `SE · log2 p`, claimed 128 (the PRF bound of §1.4) | no amortization: the seed hashes the transfer's input nullifiers, which no other transfer shares (§6.5 Precondition, at least one active input), so a guess of `nonce_randomness` tests one transfer | R1, R2 |
| The reward commitment hides `reward_public_key` | `reward_randomness`: uniform, or derived from `staking_sk` (R3) | `SE · log2 p` (derived: the truncated output, about 0.83 bit less, as `nf_key`, §5.2), claimed 128; the slot is in the reward nonce, so a guess tests one slot | derived: through `staking_sk`, the bound of §5.2; uniform and fresh: no amortization | R3 |
| A nullifier is unlinkable to its commitment, and the spent note stays hidden | `nf_key` | `SE · log2 p`, claimed 128 | `SE · log2 p − log2 T` (§5.2) | `nf_key` secret; the cold-staking node links (§11.4) |
| PoL: the note, its set, value and keys stay hidden; entropy contributions are unlinkable across slots and to the note | `staking_sk` (the entropy contribution; no other output depends on the note) | `SE · log2 p`, claimed 128 | `SE · log2 p − log2 T` (§5.2) | `staking_sk` secret; the cold-staking node links (§11.4) |
| PoQ Core and Leader: the key nullifier is unlinkable to the key; the role and `index` stay hidden | `core_sk` (Core), `staking_sk` (Leader) | `SE · log2 p`, claimed 128 | Core: against the `M` registered keys (the `zk_id` under `core_root` are public), `SE · log2 p − log2 M`, 172 / 165.9 at `M = 2^20`. Leader: against the `stake_pk` pool, the bound of §5.2; a guess tested against `T` observed key nullifiers directly needs their `index` and `pol_sl` too, so it costs no less | R4 |
| PoQ Pow: the same | `pow_nonce` | `SE · log2 p`, claimed 128 | against `N` Pow-role nodes: `SE · log2 p − log2 N` | R4, R5; without R5 the entropy of `pow_nonce` is unspecified |

The role is never hashed (§8.4): a key nullifier reveals its role only to a holder of
its key. The figures are those of a generic search; algebraic (CICO) attacks work one
target at a time and are bounded by the 128-bit design level (§5.2).

### 11.3 Sampling rules (normative)

The statements accept any value of these witnesses; the claims of §11.2 hold only if
wallets and nodes follow these rules. "Uniform" means drawn from a cryptographically
secure source (the OS entropy, or a CSPRNG seeded from it).

- **R1. `nonce_randomness`** is uniform on `F_p^{SE}` and fresh for every ZkTransfer,
  never reused, constant or derived from public data. With constant or low-entropy
  randomness, every output nonce follows from the public nullifiers, and an observer
  who knows a recipient's `pk` finds the 64-bit value by search. (Wallet standard,
  logos-lips branch `tl/unique_commitments`, `wallet-technical-standard.md` § "Transfer
  Output Nonces".)
- **R2. Nonces.** The sender gives each receiver the nonce of its own output only,
  never the seed and never another output's nonce: the seed yields every output nonce,
  and a nonce with its note opens the commitment. The prover's trace holds the seed and
  every nonce; it is hidden only by the proof's zero-knowledge.
- **R3. `reward_randomness`** of the leader reward note must be unpredictable to
  anyone without the wallet's secret and must never be reused across slots (MUST):
  `reward_value` is public, so a known `reward_randomness` reveals `reward_public_key`
  to a search over candidate keys, and a repeated one lets one leak or one guess open
  every reward commitment that shares it (repetition alone reveals nothing, since the
  slot is in the reward nonce). A wallet SHOULD derive it, as the
  wallet standard recommends, from the staking secret key it leads with and the slot of
  the PoL:

      reward_randomness(staking_sk, slot) = the first SE elements of
                                            hash(REWARD_RANDOMNESS_V1, staking_sk ‖ limbs(slot))

  the native port of the wallet standard's `zkhash(REWARD_RANDOMNESS_V1, staking_sk,
  slot)` (hash mode; § "Leader Reward Notes"): the tag in the capacity (§1.3), the
  inputs in its order, the slot as its limbs (§2.1), and `SE` elements, truncated as
  the nullifier key (§5.2), since `reward_randomness` is a secret of `SE` elements here
  (§7.2). One permutation (§5.2). It stays secret as long as `staking_sk` does, is a
  fresh value for every slot, and lets a wallet recovered from its seed find its
  reward notes deterministically (the wallet standard's reason). A value uniform on
  `F_p^{SE}` and fresh for every slot is equally acceptable for hiding (§11.2), but
  the wallet then has to keep it to find the note again.
- **R4. Distinct secrets per role.** A node's `core_sk`, `staking_sk` and `pow_nonce`
  are independent secrets. `core_sk` is uniform on `F_p^{SE}` and serves only as the
  core key: never a spending key, a nullifier key, a staking key or a `pow_nonce`.
  `public_key` takes one tag (`KDF`) for `pk`, `stake_pk` and `zk_id` (§5.2), so a
  `core_sk` reused as a nullifier or staking key gives `zk_id = pk` or `zk_id =
  stake_pk`, which links the core node, whose `zk_id` is public under `core_root`, to
  its notes; and `pow_nonce = core_sk` gives the Core and the Pow role one key
  nullifier per index (§8.4). The one sharing allowed is the wallet default
  `staking_sk = nf_key` (cold staking, `stake_pk = pk`, §5.2), which links the note to
  its staking key by design; it is the reason `pk` and `stake_pk` share `KDF`.
  (A separate DST for `zk_id` would also separate them; this specification keeps the
  circom derivation and makes the separation a sampling rule.)
- **R5. `pow_nonce`** is uniform on `F_p^{SE}` for every attempt of the PoW search:
  either `SE` fresh uniform elements per attempt, or attempt `j` is `s + [j, 0, …, 0]`
  for one start `s` uniform on `F_p^{SE}` and `0 ≤ j < p` (so every attempt is uniform
  and the attempts are distinct). Never a counter from a fixed or low-entropy start.
  Then each attempt has `SE · log2 p` bits (192 / 185.9, at least 128), and an observer
  who enumerates nonces hits a given node's winning nonce with probability
  `≤ q/p^{SE}` after `q` hashes, `≤ q · N/p^{SE}` against `N` nodes. Without the rule
  an observer enumerates the node's range, keeps the winners, computes their key
  nullifiers for every `index < pow_quota` and matches them: this reveals the Pow role,
  links the node's messages and lets the observer use up its quota.
- **Keys.** `spending_sk`, `staking_sk` and `core_sk` are uniform on `F_p^{SE}`, or
  derived from a seed by a function indistinguishable from uniform; the bounds of §5.2
  assume it. Each of the `SE` elements is sampled, from a uniform or a seed-derived
  (e.g. HD) bit string, either by reducing at least `log2 p + 64` uniform bits modulo
  `p` (128 bits on Goldilocks, 95 on KoalaBear), which is within statistical distance
  `2^-64` of uniform per element, or by rejection sampling (draw `⌈log2 p⌉` bits, 64 on
  Goldilocks and 31 on KoalaBear, and redraw while the value is `≥ p`), which is
  exactly uniform. Reducing only `⌈log2 p⌉` bits modulo `p` is not allowed: on
  KoalaBear it makes the values below `2^31 − p` twice as likely. The same applies to
  every element this section calls uniform.

### 11.4 Not hidden, and trust assumptions

- **Multi-target.** The figures of §11.2 marked one target are single-target; against
  many targets the bound of §5.2 Key security applies (`SE · log2 p − log2 T`).
- **Cold staking.** A node given `nf_key = staking_sk` (§5.2) computes the note's
  nullifier, its entropy contributions, its Leader key nullifiers and, if derived as
  R3 recommends, its reward randomness, so it links the note's spend, leadership and
  rewards, by design.
- **Sender and receiver.** The sender of a ZkTransfer knows every output it creates
  (value, keys, nonce), but not their nullifiers, which need the receiver's `nf_key`;
  a receiver knows its own outputs only (R2).
- **Key nullifiers.** A key nullifier is the same for every proof of one key, index
  and `x` (§8.4): reusing an index links the messages, by design, since that is how
  the quota is enforced.
- **Excess value.** A ZkTransfer publishes `excess_value = Σ value_i − Σ value'_j`
  (§6.3), the difference of its value sums, by design: it pays the fees of the Mantle
  transaction (logos-lips `bedrock-mantle.md` § "TRANSFER"). With no active output it
  is the whole input sum; with one active input and no output, that note's value.
- **Leadership.** A PoL shows that some aged, unspent note wins `slot`; over many slots
  the frequency of wins reflects the stake (§4), by design of the lottery.
- **Root choice.** `tx_cm_root` is public (§6.1). A wallet should prove against the
  commitment root a fixed number of blocks below its tip, the same number for every
  wallet (for example 4), or the root of the latest immutable block if that is
  shallower, and should not spend a note younger than that root: a younger root would
  reveal when the note was created (logos-lips `wallet-technical-standard.md` § "Note
  Tracking"). The exception is a note created earlier in the same Mantle Transaction
  (e.g. by a proof-of-work claim followed by the transfer that spends its note): it is
  spent at once, since the proof is against that same root extended with the
  commitment buffer of the note set (`bedrock-mantle.md` § "Validation"), which names
  no younger root.
- **Ledger-created notes** (a reward or a service note: logos-lips `bedrock-mantle.md`
  § "Note Commitment and Nullifier") take a nonce derived from the public identifier of
  the Operation that creates them and their output number, so their commitments hide
  nothing the Operation does not state, by upstream design. The leader reward note is
  not one of them: its nonce derives from the slot and `reward_randomness` (R3).
- **Proof level.** Every claim assumes the zero-knowledge of the proof, which the proof
  system establishes (§1.5 for prover A's randomness, §12.6 for prover B).

## 12. Prover B

### 12.1 Scope

Prover B proves the AIR of each statement with its own protocol. The AIR is prover A's,
the `pq-circuit` AIR: its constraints, its periodic and preprocessed columns, and its bus
interactions. The proof hash (leaf sponge and node compression), the transcript (the
duplex), the salts, the RNG hedge and the bulk-generator construction are those of §1.5;
which generators an attempt forks, and from what, is B's own (§12.5), not §1.5's list
for A. Several
candidate protocols share §12.2–§12.6 and differ in the low-degree test (the IOPP); each
candidate has its own subsection (§12.7 FRI, §12.8 STIR, §12.9 WHIR). The statement IDs are those of
§2.6 O6: an A proof and a B proof of one statement prove the same relation under the same ID, and
their transcripts part at the first element after item 2 (§12.2).

### 12.2 Binding

B's transcript is the duplex of §1.5. Before any prover message it absorbs §2.6 O6
items 1–5, in the layout of O6 (each item length-prefixed: a byte string `b` as
`[|b|] ‖ bytes_to_elems(b)`, `|b|` its *byte* length as one element; a list as its
element count, then its elements), with two changes:

- **Protocol string.** Between items 2 and 3 it absorbs the candidate's protocol
  string, an ASCII byte string `b = "logos-pq/prover-b/<candidate>/v1"`, as
  `[|b|] ‖ bytes_to_elems(b)`: `"logos-pq/prover-b/fri/v1"` (24 bytes),
  `"logos-pq/prover-b/stir/v1"` and `"logos-pq/prover-b/whir/v1"` (25 bytes each). They are `PROVER_B_PROTOCOLS` of `pq-primitives`.
- **Configuration.** Item 3 is B's list, an integer below `p` as one element each, in
  this order, prefixed by its element count `13 + n_iopp`:

  `[protocol, k, log_blowup, num_queries, pow_lookup, pow_ood, pow_batch, pow_commit,
  pow_query, batching, salt_elems, cap_height, n_iopp, iopp_params…]`

  - `protocol`: the candidate, `1` = FRI, `2` = STIR, `3` = WHIR; it
    names the candidate of the protocol string;
  - `k`: the extension degree; `log_blowup`: `log2` of the blowup; `num_queries`: the
    number of queries;
  - `pow_lookup`, …, `pow_query`: the proof-of-work bits of each grinding site, in
    transcript order (lookup, out-of-domain, batch, commit, query); `pow_commit`
    applies to every commit round of the IOPP;
  - `batching`: `0` if a random linear combination takes the powers `1, α, α², …` of one
    challenge `α`, `1` if it takes independent challenges, one per term. It applies to
    both the constraint combination and the DEEP batch (§12.6);
  - `salt_elems`: `SALT_ELEMS`, the salt elements of each leaf of a private tree
    (§12.3); `cap_height`: the Merkle cap height `c` (§12.3);
  - `n_iopp`, then `iopp_params`: the candidate's own parameter list and its length
    (FRI: `[log_arity, log_final_len, input_coset_leaves]`, `n_iopp = 3`, §12.7;
    `input_coset_leaves` is `0` or `1`, §12.3. STIR: `[log_first_folding, log_folding,
    log_final_len, ood_samples, t_1, …, t_M]`, `n_iopp = 4 + M` with `M ≥ 1` its round
    count, §12.8. WHIR: `[log_first_folding, log_folding, log_final_len, ood_samples,
    t_0, …, t_{M−1}]`, `n_iopp = 4 + M` with `M ≥ 1` its fold count, §12.9).

  The order `salt_elems, cap_height` is the reverse of A's (`cap_height, SALT_ELEMS`,
  O6 item 3). This is harmless: the two lists are never read as one another, since the
  protocol string precedes B's list only, and their lengths differ as well (13 in A,
  `13 + n_iopp` in B, 16 for FRI and at least 18 for STIR and for WHIR).

*The challenge field.* Item 3 binds the extension by its degree `k` alone, so this table
fixes, for each permitted `k`, the field `EF` that a prover and a verifier of such a
proof build: the base field, the minimal polynomial of `X` over it, and the basis in
which every `EF` element of a committed row and of an opening is read and in which the
randomizer's `k` base columns are combined (§12.3, §12.6).

| Base field | `k` | `EF` | Minimal polynomial of `X` | Basis, in order |
|---|---|---|---|---|
| Goldilocks | 3 | GL³ | `X³ − X − 1` | `1, X, X²` |
| Goldilocks | 5 | GL⁵ | `X⁵ − 3` | `1, X, X², X³, X⁴` |
| KoalaBear | 5 | KB⁵ | `X⁵ + X² − 1` | `1, X, X², X³, X⁴` |
| KoalaBear | 6 | KB⁶ | `X⁶ + X³ + 1` | `1, X, …, X⁵` |
| KoalaBear | 8 | KB⁸ | `X⁸ − 3` | `1, X, …, X⁷` |

Every basis is the power basis `1, X, …, X^{k−1}` in that order, which is Plonky3's
`BasedVectorSpace` order at the pinned revision; the polynomials are its own for GL³,
GL⁵, KB⁵ and KB⁸. No other `k`, and no other polynomial of a permitted `k`, is a
challenge field of B: a configuration naming one is refused at configuration time,
before any commitment.

Provers A and A2 do not take KB⁶: their challenge extensions are GL³, GL⁵, KB⁵ and KB⁸
(A2: §13.6, *Refusals*), so a KB⁶ configuration is refused there as GL² and KB⁴ are.
KB⁶'s multiplicative group has a larger power-of-two subgroup than KoalaBear's (`2^25`
against `2^24`), which changes no limit of §12.6: `H`, `H′`, the LDE coset `K` and the
prover's quotient domain all lie in the base field `F`, so the two-adicity that bounds
them is `F`'s whatever the extension.

Items 4 and 5 are O6's: B's circuit digest is A's for the same statement and suite (the
same AIR), and the verifier rejects a byte input of another length before absorbing
anything. As in A, the prover and the verifier build the binding from the statement ID,
the suite, the configuration, the AIR and the byte inputs, never from the proof. B's own
absorptions follow, in the order of §12.6.

*Separation from prover A.* For one statement and suite, A and B absorb the same items 1
and 2. The element after item 2 is `13` in A (item 3's element count: A's item 3 is a
list of 13 elements) and `|b|` in B, and every B protocol string has `|b| ≠ 13` (24 or
25). Items 1–2 are length-prefixed, so two bindings of different statements or suites
already differ within them. The binding is absorbed before any sample, so the first
duplex that absorbs the differing element has different inputs in A and B (the blocks
before it are equal), and a B transcript never equals an A transcript. The protocol
strings are also distinct from the statement IDs and the suite names
(`protocol_strings_are_disjoint_from_statement_ids` of `pq-prover` checks both claims
in every suite). Item 2 is the suite's own name in B as in A, the mixed suites' included:
a `kb-rpo-p2` binding differs from a `kb-rpo` one within item 2, although the two suites
share the statements and the AIR.

### 12.3 Commitments

A *round* commits several matrices of one height `N` (a power of two) in one Merkle
tree; the matrices of each round and their order are fixed (§12.6). Row `i` of a
committed matrix holds its values at the `i`-th point of its evaluation domain in
natural order, `s · ω^i`, with `ω` of order `N` and the shift `s` of §12.6. An extension
element in a row is its `k` coordinates in Plonky3's basis order (`BasedVectorSpace`).

The *input trees* are the trees whose columns enter the DEEP batch, which the IOPP's
queries open at its input (§12.6): the preprocessed tree (public, from the verifying key)
and the attempt's private trees, i.e. round 1 (the main trace and the randomizer
polynomial's `k` base columns, one tree), the LogUp trace (if the AIR has bus
interactions) and the quotient chunks. The IOPP's own trees (§12.7–§12.9) are not input
trees.

- **Leaves.** Leaf `i` (`0 ≤ i < N`) is the proof-leaf sponge of §1.5 (capacity
  `[len, tag(PROOF_LEAF_V1)]`) over the concatenation, in the round's matrix order, of
  each matrix's row `i`, followed by the leaf's `SALT_ELEMS` salt elements (§12.5). A
  public tree (the preprocessed columns) has no salt: its leaf is the rows alone.
- **Coset leaves.** Every leaf of an input tree has `a` rows, `a` the IOPP's input
  leaf arity (§12.6): for FRI `2^{log_arity}` with `input_coset_leaves = 1` and `1`
  with `input_coset_leaves = 0` (§12.2, §12.7); for STIR `k_0`, its first fold's arity
  (§12.8); for WHIR `2^{k_0}`, its first fold's arity (§12.9). At `a = 1` every leaf is one row, as above. At `a > 1` every input tree has
  `N/a` leaves: leaf `j` (`0 ≤ j < N/a`) holds the `a` rows `j, j + N/a, …, j + (a −
  1)·N/a`, whose points are the first fold coset of row `j`'s point (they have the same
  `a`-th power), in bit-reversed order: position `u` holds row `j + rev(u)·N/a`, `rev`
  the reversal of `log2 a` bits, so positions `2v` and `2v + 1` are a pair `±x`. The
  leaf is the sponge over the `a` row concatenations in position order, then one salt
  of `SALT_ELEMS` elements (none in a public tree). The IOPP's own trees have leaves of
  this form too, of their own arity (§12.7–§12.9).
- **Nodes.** A tree of `L` leaves (a power of two) has levels `0, …, log2 L`: level `0`
  is the leaf digests, and node `m` of level `ℓ + 1` is `compress(n_ℓ(2m),
  n_ℓ(2m + 1))`, the node compression of §1.5 (Jive_2 with lane `2D` set to `1`).
- **Cap.** The commitment is the cap of height `c' = min(c, log2 L)` (the configured
  `cap_height` clamped to the tree height): the `2^{c'}` nodes of level `log2 L − c'`,
  in index order (the root at `c' = 0`). The transcript observes it as its digests in
  order (§1.5).
- **Multi-opening.** The opened leaves are a sorted, deduplicated set of leaf indices
  (query positions that fall in one leaf are opened once). The prover sends:
  1. the leaves' contents and salts (each leaf its rows, then its salt; no salt in a
     public tree), in index order;
  2. then the minimal set of sibling digests, level by level from the leaves (level
     `0`) up to level `log2 L − c' − 1`, and within a level in index order. The *path
     set* of a level is its nodes that are opened leaves or ancestors of one; a node of
     the level is sent iff its parent has exactly one child on the path set and the node
     is the other child.

  The verifier hashes the leaves, recomputes the path set level by level from them and
  the siblings, and accepts iff the nodes it reaches at level `log2 L − c'` equal the
  cap's entries at their indices.

### 12.4 Proof encoding

A proof is a byte string: the prover's messages in the order of §12.6, each encoded as
follows.

- **Elements.** A base element is its canonical integer `[x]`, little-endian, at a fixed
  width: 8 bytes on Goldilocks, 4 bytes on KoalaBear. The decoder rejects `[x] ≥ p`. An
  extension element is its `k` coordinates in `BasedVectorSpace` order, a digest its `D`
  elements, a cap its digests in order, and a proof-of-work witness one base element.
  Every grinding site of §12.6's order has its witness in every proof, also at `0` bits,
  where it must be `0` (the verifier rejects any other value, §1.5).
- **Lengths.** A variable length is an unsigned LEB128 integer (7 bits per byte, low
  group first, the high bit set on every byte but the last), in its minimal form: the
  decoder rejects a non-minimal one (a last byte `0x00` after another byte) and one
  whose value does not fit 64 bits. A length that the statement and the configuration
  fix (row widths, from the AIR; `SALT_ELEMS`; the number of grinding witnesses; the
  IOPP's layer, round, out-of-domain reply and final-polynomial counts) is not
  encoded. The lengths
  that depend on the query positions (the number of opened leaves and of sibling
  digests of each multi-opening) are encoded, each just before the list it counts: a
  multi-opening is `[#leaves] ‖ (contents ‖ salt)* ‖ [#siblings] ‖ siblings`, the
  leaves in index order, each leaf its contents then its salt (no salt in a public
  tree), the siblings in the order of §12.3. A cap is not length-prefixed: it is
  exactly `2^{c'}` digests, `c' = min(c, log2 L)` (§12.3), and the decoder reads exactly
  that many.
- **Rejections.** The decoder rejects trailing bytes and any length that disagrees with
  the configuration (more opened leaves than `num_queries`, more siblings than
  `num_queries · (log2 L − c')`; an IOPP tree opened at another number of indices has
  its own bound, §12.8, §12.9). A verifier decodes the whole proof before absorbing
  anything. Once it has sampled the query positions, it rejects unless each encoded
  count *equals* the count those positions give: the number of distinct opened leaves,
  and the number of nodes the sibling rule of §12.3 selects.

Every proof thus has one encoding (canonical elements, minimal lengths, no trailing
bytes), and a malformed proof is rejected before any transcript permutation.

### 12.5 Randomness of an attempt

The attempt root is the hedge stream of §1.5 (*RNG hedge*), over `binding ‖ [a] ‖
public values ‖ witness ‖ bytes_to_elems(e)` as there. B's hedge `binding` is B's O6
items 1–5 exactly as its transcript absorbs them (§12.2), the protocol string included;
the public values are those B absorbs (§12.6). The root is used only for the forks
below: B forks, in this order, five bulk generators (§1.5, *Bulk randomness*), each
seeded with the next 32 bytes of the root's `fill_bytes`. This list replaces, for B,
§1.5's *Generators of an attempt*, which is prover A's: its hiding-MMCS, FRI-MMCS and PCS
generators and their forks do not exist in B.

1. trace masks: the main trace and the LogUp trace randomizers;
2. quotient masks;
3. the randomizer polynomial;
4. Merkle salts of the private input trees (§12.3; the preprocessed tree has none);
5. Merkle salts of the IOPP's trees.

Each generator serves its purpose only, in a fixed draw order stated per purpose: the
masks and the randomizer polynomial in the order of §12.6; the salts tree by tree in
commitment order, within a tree leaf by leaf in index order, `SALT_ELEMS` successive
elements per leaf. The choice between counter-mode Poseidon2 and ChaCha12 is a prover
setting per suite, not bound, as in A. A retry is a new attempt (counter `a + 1`, fresh
`e`), so all five forks are fresh.

B therefore has five bulk generators per attempt: the per-attempt count of §1.5's
computational terms (one per bulk generator; A has three) is five for B. B has no
ChaCha12 inside a PCS, so the hiding-PCS term of §1.5 does not apply to B. The
preprocessed tree is unsalted, being public, so B has no public root and no verifying-key
generator.

### 12.6 Protocol and zero knowledge

B's protocol is a DEEP-ALI STARK made zero knowledge after Haböck–Al Kindi, "A note on
adding zero-knowledge to STARK", ePrint 2024/1037 (revision of February 20, 2025; *HAK*
below), with HAK's four measures: trace polynomials randomized over the base field,
the masked quotient decomposition, a randomizer polynomial in the DEEP batch, and
salted trees. Every candidate shares this subsection; the low-degree test of the DEEP
polynomial is the candidate's IOPP (§12.7 FRI, §12.8 STIR, §12.9 WHIR).

**Notation.** `F` is the base field, `EF` the extension of degree `k` (§12.2), and `H =
⟨g⟩` the trace domain of `|H|` rows (`g` of order `|H|`). The *tested degree* is `T =
2·|H|` (`log_degree = log2 |H| + 1`), and `H′ = ⟨ω_T⟩ ⊇ H`. Every committed matrix is
evaluated on the *LDE coset* `K = s·⟨ω_K⟩` of `|K| = T · 2^{log_blowup}` points, `s` the
multiplicative generator of `F` (`F::GENERATOR`; `K ∩ H′ = ∅`), with the row order and
leaves of §12.3; `a ≥ 1` is the IOPP's input leaf arity (§12.7: `2^{log_arity}` with
`input_coset_leaves = 1`, else `1`; §12.8: `k_0`; §12.9: `2^{k_0}`). `D` is the largest constraint degree,
the AIR's and LogUp's, counted with a trace cell, a periodic column and the selectors `L_0`,
`L_{|H|−1}` and `X − g^{−1}` each of degree 1 (in units of `|H|`). `Z_H = X^{|H|} − 1`.

#### The construction, step by step against HAK

| B (this subsection) | HAK | Code |
|---|---|---|
| Trace columns randomized over `F`: `ŵ = w + Z_H·r`, `r ←$ F[X]_{<h_w}` | §3, Protocol 3 (`ŵ_i = w_i + v_H·r_i`); Lemma 1 | `zk/masks.rs` (`mask_trace`) |
| Trace mask degree `2·(k + n_D) ≤ h_w ≤ |H|` | §4.1, eq. (10), with `e = k`, `n_F = 1`; Lemma 4 | `zk/mod.rs` (`Masks`) |
| Quotient split `q = Σ X^{i·k̂} q_i`, masked by `t_i ←$ EF[X]_{<h_q}` | §4.1, eqs. (7)–(8) (canonical decomposition); Theorem 7 | `zk/masks.rs` (`split_quotient`) |
| Quotient mask degree `h_q ≥ 1 + n_D` | §4.1, eq. (9) | `zk/mod.rs` (`Masks`) |
| Randomizer `R_EF ←$ EF[X]_{<T}` added to the DEEP batch | §2, Protocol 2, step 1 and eq. (2); Lemma 2, Remark 3 | `zk/randomizer.rs`, `stark/deep.rs` (`deep`) |
| `ζ ∉ H′ ∪ K`, else a restart | Protocol 1, step 2 (`z ∉ D ∪ H`); Theorem 7's simulator | `zk/retry.rs` (`zeta_ok`) |
| The query bound `n_D` | Lemma 1 (`Q_D`), Remark 2 (zero knowledge against query bound `n_D`) | `iopp/mod.rs` (`revealed_functionals`) |
| LogUp's zero fingerprint: a restart, a statistical term | Appendix A (incompleteness of the permutation argument) | `stark/prove.rs` (`attempt`), `arith/logup.rs` |
| Salted trees | none: HAK is stated for oracles; salts make the compiled commitments hiding (§1.5, D4) | `merkle.rs` |

HAK's §3 decomposes the quotient FFT-style (eq. (5)), which cannot be masked; B uses
the canonical decomposition of §4.1 instead, which HAK masks and proves (Lemma 4,
Theorem 7). HAK's Protocol 2 tests the degree `|H| + h − 1`; B tests the power of two
`T ≥ |H| + h_w`, which changes nothing in Lemma 2 (`R_EF` is uniform over a space that
contains the DEEP polynomial, and `|K| > T`). HAK treats one round of witness columns;
B's LogUp columns (round 2) are witness columns committed after the LogUp challenges,
masked by the same rule with masks drawn independently of the challenges, so
HAK's lemmas apply to them unchanged.

#### Masks and the leakage budget (normative)

Let `n_D` be the IOPP's `revealed_functionals` (§12.7–§12.9): an upper bound on the
number of distinct points of `K` at which its queries open the input trees (FRI:
`num_queries · a`; STIR: `t_0 · k_0`; WHIR: `t_0 · 2^{k_0}`). B's masks cover exactly these functionals:

- **Trace masks** (every column of the main trace, and every base coordinate of every
  LogUp column), degree `h_w = 2·(k + n_D)`. They cover the Galois closure of `ζ` and
  of `ζ·g` (`2k` base functionals) and the points `x` and `x·g` of every opened input
  point `x` (`2·n_D`). The factor 2 on `n_D` is load-bearing: the quotient chunks opened
  at `x` give the quotient's value there, which reads the trace at `x·g`.
- **Quotient masks**, degree `h_q = 1 + n_D` over `EF`: one `EF` value of each chunk at
  `ζ`, and its value at each of the `n_D` input points.
- **The randomizer** `R_EF` covers the DEEP polynomial and everything the IOPP reveals
  about it (HAK Lemma 2): the IOPP's own layers, queries and final polynomial need no
  mask, and `revealed_functionals` does not count them.

`Prepared::new` refuses the configuration (`LeakageBudget`) unless `2·(k + n_D) ≤ |H|`
(HAK's `h ≤ |H|`; then `h_q < h_w ≤ |H|` as well). It also refuses, at configuration
time:

- **Salts (D4).** `⌊SALT_ELEMS · log2 p⌋ ≥ 128 + log2 L`, `L` every leaf of every
  private tree of one proof: round 1, the LogUp trace and the quotient chunks (`|K|/a`
  leaves each) and every leaf of the IOPP's own trees (FRI's layers, STIR's and WHIR's round
  trees).
- **Proof of work.** Every site's bits `g` satisfy `⌊(p − 1)/2^g⌋ + 1
  ≥ 89`, so that a grind has a witness except with probability below `2^{−128}`: at most
  24 bits on KoalaBear and 57 on Goldilocks.
- **Blowup.** `log_blowup ≥ 1`, so that `|K| > T` (Lemma 2 above relies on it, and at
  `|K| = T` a low-degree test is vacuous).
- **Domains.** `|K|` and the prover's quotient domain within the two-adicity of `F`; on
  KoalaBear, `log2(|K|/a) ≤ 24` (query indices, §1.5).
- **LogUp multiplicities.** `|H| · Σ_i w_i < p`, `w_i` the AIR's declared per-row bound
  of interaction `i`'s multiplicity (`count_weight`): the multiplicity of any tuple
  summed over the trace is then below `p` in absolute value, so the LogUp sum being zero
  implies the multiset relation over the integers.

The mask degrees, `T`, the quotient chunking below and the domains are functions of
the configuration list (§12.2, item 3) and of the AIR (item 4), so item 3 carries no
mask field: the binding already fixes them.

#### LogUp (normative)

The LogUp challenges are `α_L` then `β_L`, each one `EF` sample, in that order.
Interaction `i` (bus index `b_i`, its order of first use in the AIR; tuple `f_{i,1..w}`;
multiplicity `m_i`) has the fingerprint `d_i = α_L − (b_i + Σ_j β_L^j·f_{i,j})`. The
interactions are grouped, in AIR order, into fraction columns `G_j` (a group grows while
its constraint degree stays within `max(AIR degree, 2)`), each with the constraint
`g_j·Π_{i∈G_j} d_i − Σ_{i∈G_j} m_i·Π_{k∈G_j,k≠i} d_k = 0`. The accumulator `φ` is
*exclusive*: `φ(row 0) = 0`, `φ(row r + 1) = φ(row r) + Σ_j g_j(row r)`. Its constraints,
on every row of `H` (the next row of the last being row 0):

- the transition `φ(g·x) − φ(x) − Σ_j g_j(x) = 0`. Out of the last row it compares the
  whole running sum with `φ(row 0)`, so summed over `H` it holds iff `Σ_rows Σ_j g_j =
  0`: **soundness rests on this transition**;
- the boundary `L_0(x)·φ(x) = 0`, which only normalizes `φ` (the transition alone fixes
  `φ` up to an additive constant); it is not the closing check.

`φ(row |H| − 1) = −Σ_j g_j(row |H| − 1)`, in general not 0, and no partial sum is
published (a published terminal would fingerprint the private range-checked limbs). The LogUp columns are `EF` columns, opened at `ζ`; the accumulator also
at `ζ·g`. The constraints are appended after the AIR's: the fraction columns', the
transition, the boundary. If a fingerprint is zero on some row, the prover restarts
(below). An AIR without bus interactions draws no LogUp challenge and commits no
LogUp trace, but keeps the lookup grinding site: its witness is in the proof, ground at
`pow_lookup` bits (a configuration sets 0 there).

#### The quotient (normative)

Let `K_q = D·(|H| + h_w − 1) − |H| + 1`, a bound on the number of coefficients of the
quotient `q = (Σ_c a_c·C_c)/Z_H` (`C_c` the constraints, AIR then LogUp, on the masked
polynomials). With `k̂ = T − h_q` and `d = ⌈K_q / k̂⌉` (fixed by the configuration, not by
the actual degree), `q = Σ_{i<d} X^{i·k̂}·q_i`, `q_i ∈ EF[X]_{<k̂}` the coefficient ranges.
With masks `t_0, …, t_{d−2} ←$ EF[X]_{<h_q}` the committed chunks are

`q̂_0 = q_0 + X^{k̂}·t_0`, `q̂_i = q_i + X^{k̂}·t_i − t_{i−1}` (`0 < i < d − 1`),
`q̂_{d−1} = q_{d−1} − t_{d−2}`

(`q̂_0 = q_0` if `d = 1`), each in `EF[X]_{<T}`, with `Σ_i X^{i·k̂}·q̂_i = q`. The verifier
accepts the constraints iff `Σ_c a_c·C_c(ζ) = Z_H(ζ)·Σ_i ζ^{i·k̂}·q̂_i(ζ)`, the left side
from the openings, the public values, the periodic columns and the selectors at `ζ`.

#### Protocol order (normative)

1. The binding (§12.2).
2. **Round 1**: the masked main trace and the randomizer's `k` base columns
   `R_0, …, R_{k−1} ←$ F[X]_{<T}` (`R_EF = Σ_i e_i·R_i`, `e_i` the basis of
   `BasedVectorSpace`), in this matrix order, one tree, salted.
3. Absorb the public values (in the AIR's order, one element each), then the
   preprocessed cap (from the key; omitted if the AIR has no preprocessed column), then
   the round-1 cap.
4. Lookup grinding (`pow_lookup`), then `α_L`, `β_L` (with bus interactions).
5. The LogUp trace (fraction columns, then `φ`), masked, as `EF` columns, salted; absorb
   its cap.
6. The constraint challenges: with `batching = 0` one `α` (coefficient `α^c` for
   constraint `c`), with `batching = 1` one challenge per constraint, in constraint
   order.
7. The quotient chunks `q̂_0, …, q̂_{d−1}`, as `EF` columns, salted; absorb the cap.
8. Out-of-domain grinding (`pow_ood`), then `ζ`.
9. If `ζ^T = 1` (`ζ ∈ H′`) or `(ζ/s)^{|K|} = 1` (`ζ ∈ K`), the prover restarts; a
   verifier rejects.
10. The openings, each one `EF` value, absorbed in this order: at `ζ`, every
    preprocessed column, every main column, every LogUp column, every quotient chunk;
    then at `ζ·g`, the preprocessed columns the AIR reads on the next row, the main
    columns it reads on the next row (ascending), and `φ`. An `EF` column's value is that
    of its `EF` polynomial (`Σ_i e_i` times its coordinates' values).
11. Batch grinding (`pow_batch`), then the DEEP coefficients `γ_j`, one per opening of
    step 10 in its order: `γ^j` of one `γ` with `batching = 0`, independent with
    `batching = 1`.
12. The DEEP polynomial `f = Σ_j γ_j·(c_j − v_j)/(X − z_j) + R_EF`, `c_j` the opened
    polynomial, `v_j` its value at `z_j ∈ {ζ, ζ·g}`; `f ∈ EF[X]_{<T}`.
13. The IOPP on `f` over `K` with degree bound `T` (§12.7–§12.9); it returns the query
    positions, leaf indices of the input trees (leaves of `a` rows, §12.3).
14. The multi-openings of every input tree at those positions (sorted, deduplicated):
    the preprocessed tree (unsalted), round 1, the LogUp trace, the quotient chunks.
    The verifier computes `f` at each opened point from them and hands the values to the
    IOPP's verifier.

The proof (§12.4) is: the round-1 cap, the lookup witness, the LogUp cap (with bus
interactions), the quotient cap, the out-of-domain witness, the values of step 10, the
batch witness, the IOPP's proof, then the multi-openings of step 14 in that order.

#### Restarts

An attempt restarts (counter `a + 1`, fresh entropy, so all five forks of §12.5 are
fresh) exactly when a LogUp fingerprint is zero on a row of `H` (step 4), or when `ζ ∈
H′ ∪ K` (step 9). After `MAX_ATTEMPTS = 8` rejected attempts the prover returns an error
(`TooManyRetries`); it never releases a proof of a rejected attempt.

- `ζ ∈ H` would open the unmasked trace (`Z_H(ζ) = 0`) and `ζ ∈ K` makes the DEEP
  quotient undefined at an evaluation point; HAK takes `z ∉ D ∪ H` (Protocol 1). B rejects
  all of `H′ ∪ K` (as prover A), with probability `(T + |K|)/|EF|` per attempt.
  The simulator samples `ζ` from the same good set, so the restart costs only the abort
  term `Pr[bad]^8`.
- A zero LogUp fingerprint makes the trace unprovable (HAK, Appendix A): the restart
  reveals that `α_L` avoids the witness fingerprints, a witness-dependent event of
  probability at most `|H|·max(Σ_i w_i, I) / |EF|`, `I` the interactions per row,
  counted in the statistical zero-knowledge total. A zero fingerprint restarts whatever
  its multiplicity, and an interaction may declare `w_i = 0` (the byte table's side), so
  `Σ_i w_i` alone is not a bound.
- **No restart on a challenge** `α` **or** `γ`. HAK's Lemma 4 and
  Theorem 7 hold for every fixed constraint challenge, and Lemma 2 for every fixed
  batching randomness: `R_EF` is a uniform element of `EF[X]_{<T}`, added with
  coefficient 1, not base columns combined by a challenge. Prover A's retry on a
  batching challenge in a proper subfield (Plonky3's randomizer is base columns combined
  by the FRI challenge, so a challenge in a proper subfield masks a subspace only) has
  no counterpart in B.

#### Randomness (refines §12.5)

The generators of §12.5 draw, each element the next of its stream:

1. trace masks: the main trace's, coefficient by coefficient (`j = 0, …, h_w − 1`),
   each over the main columns in order; then the LogUp trace's likewise, over its base
   coordinates (`EF` column `j`'s coordinate `i` at position `j·k + i`);
2. quotient masks: `t_0, …, t_{d−2}`, each coefficient by coefficient, each coefficient
   its `k` coordinates;
3. the randomizer: the values of `R_0, …, R_{k−1}` on `H′` in natural order, point by
   point, each point the `k` columns in order (uniform values on `H′` are a uniform
   polynomial of degree `< T`);
4. the input salts: round 1, the LogUp trace, the quotient chunks (§12.5);
5. the IOPP's salts, as the candidate draws them (§12.7–§12.9).

#### The IOPP contract

A candidate (§12.7–§12.9) defines its protocol string and parameter list (§12.2), its
input leaf arity `a`, `revealed_functionals` (`n_D` above, an upper bound on the distinct input
points its queries open), the leaf counts of its own salted trees (for D4), its own
configuration checks, its prover (given `f` on `K`, it returns its proof and the query
positions) and its verifier (given a callback that returns `f` at the points of the
positions it asks for, `a` values per position in leaf order, from the input
openings), and its proof's encoding, inside the proof after the batch witness.

### 12.7 Candidate 1: FRI

The first candidate's IOPP is FRI (Ben-Sasson, Bentov, Horesh, Riabzev, "Fast
Reed–Solomon Interactive Oracle Proofs of Proximity", ICALP 2018) on the DEEP polynomial
`f` of §12.6, with protocol string `"logos-pq/prover-b/fri/v1"` and protocol element `1`
(§12.2). The STARK layer hands it `f` on `K` (`N_0 = |K|` points, stored order) and the
degree bound `T = 2^{log_degree}`.

**Parameters** (`iopp_params`, §12.2, in this order):

- `log_arity ≥ 1`: the fold arity is `2^{log_arity}`;
- `log_final_len`: the final polynomial has `2^{log_final_len}` coefficients;
- `input_coset_leaves ∈ {0, 1}`: whether the input trees' leaves are the first fold's
  cosets (§12.3).

**Fold schedule.** With `ℓ = log_degree`: while `ℓ > log_final_len`, the next fold has
log-arity `r = min(log_arity, ℓ − log_final_len)` and `ℓ ← ℓ − r`. The folds `r_0, …,
r_{R−1}` are full (`r_i = log_arity`) except possibly the last; their sum is `log_degree
− log_final_len`. Examples:

| `log_degree` | `log_arity` | `log_final_len` | `r_0, …, r_{R−1}` |
|---|---|---|---|
| 10 | 1 | 0 | 1, 1, 1, 1, 1, 1, 1, 1, 1, 1 |
| 10 | 2 | 0 | 2, 2, 2, 2, 2 |
| 10 | 3 | 0 | 3, 3, 3, 1 |
| 10 | 4 | 0 | 4, 4, 2 |
| 10 | 3 | 3 | 3, 3, 1 |
| 10 | 4 | 5 | 4, 1 |
| 13 | 3 | 5 | 3, 3, 2 |
| 14 | 4 | 0 | 4, 4, 4, 2 |
| 14 | 4 | 3 | 4, 4, 3 |
| 16 | 3 | 5 | 3, 3, 3, 2 |
| 6 | 4 | 5 | 1 |
| 5 | 1 | 5 | none (refused below) |

`pq_prover_b::iopp::fri::fold_schedule` computes it; the calculator uses that function,
not a copy.

**Layers and folds.** `f_0 = f` on `K_0 = K = s_0·⟨ω_{N_0}⟩`, `s_0 = s`. Fold `i` has
arity `a_i = 2^{r_i}` and maps `f_i` on `K_i = s_i·⟨ω_{N_i}⟩` to `f_{i+1}` on `K_{i+1}
= s_{i+1}·⟨ω_{N_{i+1}}⟩`, with `N_{i+1} = N_i/a_i`, `s_{i+1} = s_i^{a_i}` and
`ω_{N_{i+1}} = ω_{N_i}^{a_i}`. Writing `f_i(X) = Σ_{e<a_i}
X^e·f_{i,e}(X^{a_i})`, `f_{i+1} = Σ_{e<a_i} β_i^e·f_{i,e}`, `β_i ∈ EF` the fold
challenge. At a point `y` of `K_{i+1}`, `f_{i+1}(y)` is the value at `β_i` of the
polynomial of degree `< a_i` that interpolates `f_i` on the fold coset `{x ∈ K_i :
x^{a_i} = y}`; equivalently, `r_i` binary folds `g'(x²) = (g(x) + g(−x))/2 + β·(g(x) −
g(−x))/(2x)` with `β = β_i, β_i², β_i⁴, …` in turn. The point of natural index `j` of
`K_{i+1}` is the `a_i`-th power of the points of natural indices `j + t·N_{i+1}` (`t <
a_i`) of `K_i`: the fold coset of `K_{i+1}`'s point `j` is the coset leaf `j` of §12.3 in
a tree of height `N_i` with leaves of `a_i` rows. If `f` has degree `< T`, `f_R` has
degree `< 2^{log_final_len}`.

**Commitments.** Layer `i` (`0 ≤ i < R`) is committed, except layer `0` with
`input_coset_leaves = 1`: `f_i` on `K_i` as one `EF` column (its `k` coordinates,
§12.3), in a tree of `N_i/a_i` coset leaves of `a_i` rows (leaf `j` the fold coset of
`K_{i+1}`'s point `j`), salted (`SALT_ELEMS` elements per leaf), with cap height
`min(c, log2(N_i/a_i))`. The salts come from the IOPP's generator (§12.5, item 5), tree
by tree in layer order, leaf by leaf in index order. With `input_coset_leaves = 1`, the
input trees' leaves are the first fold's cosets, `a = 2^{r_0} = 2^{log_arity}` (§12.3),
and the verifier computes `f_0` on a whole fold coset from the input openings; layer `0`
needs no tree of its own.

**Transcript** (§12.6, step 13). For each fold `i = 0, …, R − 1`: absorb layer `i`'s cap
(if committed), commit grinding (`pow_commit`), then `β_i` (one `EF` sample). Then absorb
the final polynomial: the `2^{log_final_len}` coefficients of `f_R`, ascending, each one
`EF` element. Then query grinding (`pow_query`) and `num_queries` query indices, each
`sample_index(log2(|K|/a))` (§1.5): leaf indices of the input trees, in draw order (a
repeated index is a repeated query). They are the positions FRI returns to the STARK
layer.

**Openings.** Query `j` opens, for each fold `i`, the leaf `j_{i+1} = j_i mod
(N_i/a_i)` of layer `i`, starting from `j_0 = j` (with `input_coset_leaves = 1`, `j` is
already a leaf index of layer `0`, `j_1 = j`). Each committed layer is opened once, at
the sorted, deduplicated leaves of all queries (§12.3).

**Proof** (§12.4, inside B's proof after the batch witness). For each fold `i`: layer
`i`'s cap (if committed), then its commit witness; the final polynomial's coefficients;
the query witness; then the multi-opening of each committed layer, in layer order. The
counts of caps, witnesses and coefficients follow from the configuration and are not
encoded; each multi-opening has at most `num_queries` leaves and `num_queries ·
(log2(N_i/a_i) − c'_i)` siblings.

**Verifier.** It replays the transcript, checks each grinding witness and receives `f`
at the queried input points from the STARK layer (§12.6, step 14). It checks each
committed layer's multi-opening against its cap, then, for each query `j`:

1. the values of `f_0` on fold coset `j_1`: with `input_coset_leaves = 1` the `a`
   input values of leaf `j`; without, the opened leaf `j_1` of layer `0`, whose position
   `rev_{r_0}(⌊j / N_1⌋)` must equal the input value `f(x_j)` (positions as in §12.3);
2. for each fold `i`: the value of `f_{i+1}` at `K_{i+1}`'s point `j_{i+1}` is the fold
   by `β_i` of `f_i` on the coset; if layer `i + 1` is committed (`i + 1 < R`), it must
   equal position `rev_{r_{i+1}}(⌊j_{i+1} / N_{i+2}⌋)` of the opened leaf `j_{i+2}`,
   which is the next coset;
3. the value of `f_R` at point `j_R` of `K_R` must equal the final polynomial there,
   at `s_R·ω_{N_R}^{j_R}`.

Any failed witness, rejected multi-opening or unequal value rejects.

**The IOPP contract** (§12.6). The input leaf arity is `a = 2^{log_arity}` with
`input_coset_leaves = 1`, else `1`. `revealed_functionals = num_queries · a`: each query
opens the input trees at the `a` points of one leaf. The layers' openings and the final
polynomial concern `f` alone, which `R_EF` masks (HAK Lemma 2), and are not counted.
The leaf counts of FRI's own trees (D4) are `N_i/a_i` for each committed layer.

**Configuration checks** (FRI's own, at configuration time): `log_arity ≥ 1`;
`log_arity ≤ log_degree` (the schedule would clamp a larger arity anyway; refusing it
keeps every parameter far below `p`, so that no two configurations share a binding
through the reduction of `iopp_params` modulo `p`, §12.2); `log_final_len < log_degree`
(at least one fold); with `input_coset_leaves = 1`, a full first fold, `log_degree −
log_final_len ≥ log_arity`. The proof-of-work cap, the salt rule, the blowup and the
domains are §12.6's. `pq_prover_b::iopp::fri::check` makes these checks; the
calculator calls it, so it refuses exactly the configurations FRI refuses.

### 12.8 Candidate 2: STIR

The second candidate's IOPP is STIR (Arnon, Chiesa, Fenzi, Yogev, "STIR: Reed–Solomon
Proximity Testing with Fewer Queries", ePrint 2024/390, revision of January 27, 2025;
*STIR* below), Construction 5.2 with the disjoint domains of Remark 5.3, on the DEEP
polynomial `f` of §12.6, with protocol string `"logos-pq/prover-b/stir/v1"` and protocol
element `2` (§12.2). The STARK layer hands it `f` on `K` (stored order) and the degree
bound `T = 2^{log_degree}`. STIR's field is `EF`; its verifier's random points are
transcript samples.

#### STIR step by step against the paper

| STIR (ePrint 2024/390) | B (this subsection) | Code |
|---|---|---|
| Construction 5.2, initial function `f_0 : L_0 → F`, `f̂_0 ∈ F_{<d_0}[X]` | `f` on `L_0 = K`, `d_0 = T` (*Rounds*, *Domains*) | `iopp/stir/mod.rs` (`rounds`, `domain`) |
| Initial folding: `r_0^fold`; `Fold(f, k, α)` (Def 4.8), which keeps the distance (Lemma 4.9) | *Transcript* 1; §12.7's coset fold | `iopp/fold.rs` (`fold_coset`, `fold_word`) |
| Round `i`, step 1: `g_i` on `L_i`, `ĝ_i = PolyFold(f̂_{i−1}, k_{i−1}, r_{i−1}^fold)` (Def 4.7) | *Prover*; *Commitments* | `iopp/stir/poly.rs` (`poly_fold`), `iopp/stir/prove.rs` |
| Steps 2–3: out-of-domain samples `r_{i,1..s}^out ← F \ L_i` and replies `β_{i,j} = ĝ_i(r_{i,j}^out)` (Lemma 4.5) | *Transcript* 2 | `iopp/stir/ood.rs` |
| Step 4, the round message: `r_i^fold`, `r_i^comb` and `r_{i,1..t_{i−1}}^shift ← L_{i−1}^{k_{i−1}}` | *Transcript* 2 | `iopp/stir/prove.rs`, `iopp/stir/verify.rs` |
| Step 5 and verifier step 1b: `G_i`, `Ans_i`, `Quotient` and `PolyQuotient` (Defs 4.2–4.3); quotienting by a wrong value is far (Lemma 4.4) | *Prover*; *Verifier* | `iopp/stir/poly.rs` |
| The degree correction `DegCor(d_i, r_i^comb, ·, d_i − \|G_i\|)` (Def 4.12, Lemma 4.13) | *Prover*; *Verifier* (the virtual value) | `iopp/stir/poly.rs` |
| Final round: `p̂ = Fold(f̂_M, k_M, r_M^fold)`; verifier step 2, the final queries `r_{1..t_M}^fin ← L_M^{k_M}` | *Rounds*; *Transcript* 3; *Verifier* | `iopp/stir/prove.rs`, `iopp/stir/verify.rs` |
| Remark 5.3: with `L_{i−1}^{k_{i−1}} ∩ L_i = ∅`, no `Fill_i` oracle and no consistency check with `Ans_i` (verifier step 3) | *Domains* | `iopp/stir/mod.rs` (`domain`) |
| The proof strings (§5.1, *Complexity parameters*) | *Openings and proof* | `iopp/stir/proof.rs` |

Where the paper leaves a choice open or states two bounds, B fixes it as follows; each
choice is restated in its paragraph below.

- **The final polynomial** has `d_M/k_M` coefficients. Construction 5.2's final round
  says "`d_M` coefficients", but `p̂ = Fold(f̂_M, k_M, r_M^fold)` has degree `< d_M/k_M`
  (Def 4.7), which is what §5.1's proof length and Remark 5.3 count (`d/∏_{i≤M} k_i`).
- **The folds.** The first fold has its own arity `k_0 = 2^{log_first_folding}`; the
  later ones follow §12.7's schedule: full folds of `k = 2^{log_folding}`, the last
  possibly partial. Construction 5.2 takes independent folding parameters `k_0, …, k_M`
  (powers of two), and Lemma 5.4 bounds the soundness error for any of them; §5.3 takes
  one `k` and `M = ⌊log_k(d/d_stop)⌋`.
- **The folding factor** of the later folds is at least 4, as in Theorem 5.1 and §5.3,
  ingredient (e); the first fold may be any power of two from 2 on, and the last,
  partial fold may be binary, which Construction 5.2 and Lemma 5.4 allow.
- **At least one round** (`M ≥ 1`): with `M = 0`, STIR is one FRI fold and a final
  polynomial.
- **The domains** are cosets, since `L_0 = K` is one: §5.3, setting (d) takes `L_i =
  ω·⟨ω²⟩` for subgroups, and B shifts each `L_i` alike (*Domains*), keeping Remark 5.3's
  disjointness.
- **`G_i` is a set.** Out-of-domain samples that collide with a domain point, with the
  folded previous domain or with each other are drawn again, and repeated shift indices
  count once (*Transcript*); the paper is silent on collisions.
- **`|G_i| < d_i`**, as Lemma 4.4 needs. Construction 5.2's `t_{i−1} + 1 ≤ d_i` allows
  `|G_i| = d_i` at `s = 1`; B refuses it (*Configuration checks*).
- **Input leaves** are fold cosets of `k_0` rows: the verifier reads `f` on whole cosets
  (verifier step 1a), which §5.1 groups into one symbol.

**Parameters** (`iopp_params`, §12.2, in this order):

- `log_first_folding ≥ 1`: the first fold has arity `k_0 = 2^{log_first_folding}`;
- `log_folding ≥ 2`: the later full folds have arity `k = 2^{log_folding}`;
- `log_final_len`: the final polynomial has `2^{log_final_len}` coefficients;
- `ood_samples = s ≥ 0`: the out-of-domain samples of each round;
- `t_1, …, t_M`, each `≥ 1`: `t_i` (`i < M`) is the number of shift queries of round
  `i + 1`, `t_M` the number of final queries. `t_0`, round 1's shift queries (the
  queries to the input), is `num_queries` (§12.2).

`n_iopp = 4 + M`. The round count `M` follows from `log_degree`, `log_first_folding`,
`log_folding` and `log_final_len` (*Rounds*), so the list's length is fixed by the
configuration.

**Rounds.** The first fold is `r_0 = min(log_first_folding, log_degree −
log_final_len)`, which is `log_first_folding` in every configuration STIR accepts
(*Configuration checks*). The folds `r_1, …, r_M` are §12.7's fold schedule of the
remaining degree `2^{log_degree − r_0}` down to `2^{log_final_len}` coefficients with
`log_arity = log_folding`: all full (`r_i = log_folding`) except possibly the last.
That is `M + 1` folds and `M` rounds. Fold `i` (`0 ≤ i ≤ M`) tests the degree `d_i =
2^{log_degree − Σ_{j<i} r_j}` (`d_0 = T`) and folds by `k_i = 2^{r_i}`, so `d_{i+1} =
d_i/k_i`, and the final polynomial has `d_M/k_M = 2^{log_final_len}` coefficients. With
`log_first_folding = log_folding` the folds are §12.7's schedule of `T` itself.
Examples:

| `log_degree` | `log_first_folding` | `log_folding` | `log_final_len` | `r_0, …, r_M` | `M` | `log2 d_1, …, log2 d_M` |
|---|---|---|---|---|---|---|
| 14 | 4 | 4 | 6 | 4, 4 | 1 | 10 |
| 17 | 4 | 4 | 6 | 4, 4, 3 | 2 | 13, 9 |
| 17 | 4 | 4 | 0 | 4, 4, 4, 4, 1 | 4 | 13, 9, 5, 1 |
| 17 | 3 | 3 | 6 | 3, 3, 3, 2 | 3 | 14, 11, 8 |
| 12 | 2 | 2 | 4 | 2, 2, 2, 2 | 3 | 10, 8, 6 |
| 14 | 1 | 4 | 6 | 1, 4, 3 | 2 | 13, 9 |
| 14 | 2 | 4 | 6 | 2, 4, 2 | 2 | 12, 8 |
| 17 | 1 | 4 | 6 | 1, 4, 4, 2 | 3 | 16, 12, 8 |
| 17 | 2 | 4 | 6 | 2, 4, 4, 1 | 3 | 15, 11, 7 |
| 10 | 4 | 4 | 6 | 4 | 0 | none (refused: no round) |
| 10 | 1 | 1 | 0 | none | none | none (refused: `log_folding < 2`) |

`pq_prover_b::iopp::stir::rounds` computes them from `pq_prover_b::iopp::fri::fold_schedule`;
the calculator uses that function, not a copy.

**Domains.** `L_0 = K = s_0·⟨ω_{N_0}⟩`, `N_0 = |K|`, `s_0 = s` (§12.6). For `i ≥ 1`,
`L_i = s_i·⟨ω_{N_i}⟩` with `N_i = N_{i−1}/2`, `ω_{N_i} = ω_{N_{i−1}}²` and
`s_i = s_{i−1}^{k_{i−1}}·ω_{N_{i−1}}`, so `|L_i| = |K|/2^i`; point `j` of `L_i` is
`s_i·ω_{N_i}^j` (natural order, §12.3). `L_{i−1}^{k_{i−1}} =
s_{i−1}^{k_{i−1}}·⟨ω_{N_{i−1}}^{k_{i−1}}⟩`, and the quotient of a point of `L_i` by a point of `L_{i−1}^{k_{i−1}}` is
`ω_{N_{i−1}}^{1 + 2u − k_{i−1}·v}`, an odd power of `ω_{N_{i−1}}` (every `k_{i−1} ≥ 2`
is even, whichever fold it is), never `1` since `ω_{N_{i−1}}` has even order: `L_i ∩
L_{i−1}^{k_{i−1}} = ∅`. The argument uses only that `k_{i−1}` is even, so it holds for a
first fold other than the later ones. Every shift point therefore lies outside `L_i`, so
B has no `Fill_i` oracle and no consistency check with `Ans_i` (Remark 5.3). No `L_i`
contains `0`, and `|L_i|/d_i = 2^{log_blowup + Σ_{j<i} r_j − i} ≥ 2^{log_blowup}` (every
`r_j ≥ 1`), so every round's rate is at most §12.6's and `|L_i| > d_i` (Construction
5.2); a first fold of 2 keeps round 1's rate at `ρ_0`. `pq_prover_b::iopp::stir::domain`
gives `L_i`.

**Commitments.** For `i = 1, …, M`, `g_i` on `L_i` is one `EF` column (its `k`
coordinates, §12.3), in a tree of `|L_i|/k_i` coset leaves of `k_i` rows: leaf `j` holds
`g_i` on the `k_i` points of `L_i` whose `k_i`-th power is point `j` of `L_i^{k_i}`, in
§12.3's position order. Each tree is salted (`SALT_ELEMS` elements per leaf) with cap
height `c'_i = min(c, log2(|L_i|/k_i))`. The salts come from the IOPP's generator (§12.5,
item 5), tree by tree in round order, leaf by leaf in index order. The input trees'
leaves are `K`'s fold cosets of `a = k_0` rows (§12.3): the verifier reads `f` on whole
cosets from the input openings, and `f` has no tree of its own.

**Transcript** (§12.6, step 13), in this order:

1. Commit grinding (`pow_commit`), then `r_0^fold` (one `EF` sample).
2. For each round `i = 1, …, M`:
   1. absorb `g_i`'s cap;
   2. draw the out-of-domain points `r_{i,1}^out, …, r_{i,s}^out`, each one `EF` sample.
      A sample in `L_i` (`(x/s_i)^{|L_i|} = 1`), in `L_{i−1}^{k_{i−1}}`
      (`(x/s_{i−1}^{k_{i−1}})^{|L_{i−1}|/k_{i−1}} = 1`) or equal to an earlier point of
      the round is discarded and the next sample drawn in its place, by the prover and
      the verifier alike;
   3. absorb the replies `β_{i,1}, …, β_{i,s}`, one `EF` element each;
   4. commit grinding (`pow_commit`), then `r_i^fold` and `r_i^comb` (one `EF` sample
      each, in this order);
   5. `t_{i−1}` shift indices, each `sample_index(log2(|L_{i−1}|/k_{i−1}))` (§1.5):
      index `j` names the shift point `y_j`, point `j` of `L_{i−1}^{k_{i−1}}`, and leaf
      `j` of `g_{i−1}`'s tree (of the input trees at `i = 1`).
3. Absorb the final polynomial: `p̂`'s `2^{log_final_len}` coefficients, ascending, each
   one `EF` element. Then query grinding (`pow_query`) and `t_M` final indices, each
   `sample_index(log2(|L_M|/k_M))`: index `j` names point `j` of `L_M^{k_M}` and leaf `j`
   of `g_M`'s tree.

Round 1's shift indices, in draw order (a repeated index is a repeated query), are the
positions STIR returns to the STARK layer. Commit grinding precedes `r_0^fold` and each
round message, query grinding the final indices; the out-of-domain samples have no
grinding site of their own (§12.2 has five).

**Prover** (honest; it fixes the values the verifier checks). `f̂_0` is `f`'s polynomial.
For `i = 1, …, M`:

- `ĝ_i = PolyFold(f̂_{i−1}, k_{i−1}, r_{i−1}^fold)`: writing `f̂_{i−1}(X) = Σ_{e<k_{i−1}}
  X^e·f̂_{i−1,e}(X^{k_{i−1}})`, `ĝ_i = Σ_e (r_{i−1}^fold)^e·f̂_{i−1,e}`, §12.7's fold;
  `g_i` is `ĝ_i` on `L_i`, and `β_{i,j} = ĝ_i(r_{i,j}^out)`;
- `G_i` is the set of the `s` out-of-domain points and the shift points `y_j` of the
  distinct shift indices, so `|G_i| ≤ s + t_{i−1}`;
- `f̂_i = DegCor(d_i, r_i^comb, PolyQuotient(ĝ_i, G_i), d_i − |G_i|) = PolyQuotient(ĝ_i,
  G_i)·Σ_{ℓ=0}^{|G_i|}(r_i^comb·X)^ℓ`, of degree `< d_i`; `PolyQuotient(ĝ, G) = (ĝ −
  Âns)/V̂_G`, `Âns` the polynomial of degree `< |G|` that equals `ĝ` on `G`, `V̂_G =
  Π_{x∈G}(X − x)`.

The final polynomial is `p̂ = PolyFold(f̂_M, k_M, r_M^fold)`.

**Openings and proof.** Round `i`'s tree (`i < M`) is opened at round `i + 1`'s shift
indices, round `M`'s at the final indices, each tree once at the sorted, deduplicated
leaves (§12.3). The proof (§12.4, inside B's proof after the batch witness) is: the first
commit witness; for each round `i = 1, …, M`, `g_i`'s cap, the replies `β_{i,1..s}` and
the round's commit witness; the final polynomial's coefficients; the query witness; then
the multi-openings of `g_1`'s, …, `g_M`'s trees, in round order. The counts of rounds,
caps, replies, witnesses and coefficients follow from the configuration and are not
encoded. Round `i`'s multi-opening has at most `t_i` leaves and `t_i·(log2(|L_i|/k_i) −
c'_i)` siblings (`t_M` for round `M`'s): these bounds replace §12.4's `num_queries` bound
for STIR's trees, and the counts must then equal those the indices give (§12.4).

**Verifier.** It replays the transcript, checks each grinding witness, receives `f` at
round 1's shift positions from the STARK layer (§12.6, step 14; `k_0` values per
position, in leaf order) and checks each round tree's multi-opening against its cap.
For `i ≥ 1`, the *virtual value* `f_i(x)` at a point `x ∈ L_i` is computed from `g_i(x)`
(an opened row): with `e = |G_i|`, `r = r_i^comb`, `Âns_i` the polynomial of degree
`< e` that equals `Ans_i` on `G_i` (`Ans_i(r_{i,j}^out) = β_{i,j}`, `Ans_i(y_j)` below)
and `q = (g_i(x) − Âns_i(x))/V̂_{G_i}(x)`,

`f_i(x) = q·(1 − (x·r)^{e+1})/(1 − x·r)` if `x·r ≠ 1`, and `f_i(x) = q·(e + 1)` if
`x·r = 1`

(Defs 4.2 and 4.12; `V̂_{G_i}(x) ≠ 0`, since `x ∈ L_i` is neither an out-of-domain point
(*Transcript*) nor a shift point (*Domains*)). Then:

1. for each round `i = 1, …, M` and each distinct shift index `j`: the `k_{i−1}` values
   of `f_{i−1}` on the fold coset of `y_j` (at `i = 1` the input values of position `j`;
   at `i > 1` the virtual values of `f_{i−1}` at the rows of the opened leaf `j` of
   `g_{i−1}`'s tree), folded at `r_{i−1}^fold` by §12.7's coset fold, give `Ans_i(y_j)`;
2. for each distinct final index `j`: the virtual values of `f_M` at the rows of the
   opened leaf `j` of `g_M`'s tree, folded at `r_M^fold`, must equal `p̂` at point `j` of
   `L_M^{k_M}`, `s_M^{k_M}·ω_{N_M}^{k_M·j}`.

Any failed witness, rejected multi-opening or unequal value rejects.

**The IOPP contract** (§12.6). The input leaf arity is `a = k_0 = 2^{log_first_folding}`.
`revealed_functionals = t_0·k_0`: round 1's `t_0` shift queries each open the input trees
at the `k_0` points of one leaf, and no other query reaches them. The leaf counts of
STIR's own trees (D4) are `|L_i|/k_i`, `i = 1, …, M`. **Zero knowledge.** `R_EF` (§12.6)
is the random masking codeword of Aurora (Ben-Sasson, Chiesa, Riabzev, Spooner, Virza,
Ward, "Aurora: Transparent Succinct Arguments for R1CS", ePrint 2018/828, Protocol 8.6,
step 1, by which Theorem 8.5 admits any low-degree test, zero knowledge or not), as in
HAK's Protocol 2 (step 1). STIR's whole transcript, its round trees and out-of-domain
replies included, is a function of `f`, the public challenges and generator 5's salts,
and only its input points count against the masks (`n_D`). That this combination, STIR
with HAK's masking and Aurora's masking codeword, is zero knowledge is this
specification's claim: no published work proves it, and its proof is owed.

**Configuration checks** (STIR's own, at configuration time):

- `log_first_folding ≥ 1` (Construction 5.2 takes any power of two as `k_0`, and Lemma
  5.4 is stated for it);
- `log_folding ≥ 2` (Theorem 5.1 and §5.3, ingredient (e) take `k ≥ 4`); the last
  fold may be binary;
- `log_folding ≤ log_degree`, which keeps every parameter far below `p`, so that no two
  configurations share a binding (§12.2; `log_first_folding` is bounded by the next
  check);
- `log_final_len < log_degree`, and `log_first_folding + log_final_len < log_degree`:
  at least one later fold, so `r_0 = log_first_folding` and `M ≥ 1` (at least one round);
- the list holds `M` queries `t_1, …, t_M`;
- every `t_i` (`0 ≤ i ≤ M`) is at least 1 and at most `2^24`, far below `p` (§12.2);
- for every round `i = 1, …, M`, `t_{i−1} + s < d_i` (computed without overflow; `d_1 =
  d_0/k_0`): then `|G_i| < d_i`, as Lemma 4.4 needs;
- `|K| = 2^{log_blowup}·T` and `|K| > T` (§12.6's LDE coset and blowup, repeated so
  that the checks stand alone).

The proof-of-work cap, the salt rule, the leakage budget and the domains are §12.6's.
`pq_prover_b::iopp::stir::check` makes these checks; the calculator calls it, so it
refuses exactly the configurations STIR refuses.

### 12.9 Candidate 3: WHIR

The third candidate's IOPP is WHIR (Arnon, Chiesa, Fenzi, Yogev, "WHIR: Reed–Solomon
Proximity Testing with Super-Fast Verification", ePrint 2024/1586, revision of November
21, 2024; *WHIR* below), Construction 5.1 on the unconstrained Reed–Solomon code, with
protocol string `"logos-pq/prover-b/whir/v1"` and protocol element `3` (§12.2). The STARK
layer hands it the DEEP polynomial `f` of §12.6 on `K` (stored order) and the degree
bound `T = 2^{log_degree}`. WHIR's field is `EF` (WHIR assumes `char(F) ≠ 2`, footnote 5,
which both fields meet); its verifier's random points are transcript samples.

`f` is read as a multilinear polynomial (WHIR, Definition 4.2): with `m = log_degree`
variables and `pow(x, m) = (x, x², x⁴, …, x^{2^{m−1}})`, `f(x) = f̂(pow(x, m))`, where
`f̂ ∈ EF[X_1, …, X_m]` is multilinear and its coefficient of `Π_{j∈S} X_j` is `f`'s
coefficient of `x^e`, `e = Σ_{j∈S} 2^{j−1}`. So `f̂`'s coefficients in the order of `e`
are `f`'s univariate coefficients, ascending.

#### WHIR step by step against the paper

| WHIR (ePrint 2024/1586) | B (this subsection) | Code |
|---|---|---|
| Definitions 4.1–4.2, smooth `RS[F, L, m]`: `L` a coset of power-of-two order, `d = 2^m` | `f` on `L_0 = K`, `m_0 = log_degree` (*Rounds*, *Domains*) | `iopp/whir/mod.rs` (`rounds`, `domain`) |
| Definition 4.5, `CRS[F, L, m, ŵ, σ]`, and its remark `CRS[F, L, m, 0, 0] = RS[F, L, m]` | The tested code: `ŵ_0 = 0`, `σ_0 = 0` (*Round 0*) | `iopp/whir/mod.rs` |
| Construction 5.1, ingredients: `M`, `k_0, …, k_{M−1}`, `L_1, …, L_{M−1}`, `m_i = m − Σ_{j<i} k_j` | *Parameters*, *Rounds*, *Domains* | `iopp/whir/mod.rs` |
| Item 1, the initial sumcheck: `ĥ_{0,ℓ}`, `α_{0,ℓ}` | No message, `k_0` folding challenges (*Round 0*; *Transcript* 1) | `iopp/whir/prove.rs`, `iopp/whir/verify.rs` |
| Item 2a, `f_i` on `L_i`, `f̂_i = f̂_{i−1}(α_{i−1}, ·)` (Claim 4.15) | *Commitments*; *Prover* | `iopp/whir/prove.rs`, `iopp/fold.rs` |
| Items 2b–2c, out-of-domain sample and reply; Lemma 4.25 | `s` samples per round (*Transcript* 2.2–2.3) | `iopp/stir/ood.rs` (`sample`) |
| Item 2d, shift points `z_{i,j} ← L_{i−1}^{(2^{k_{i−1}})}` and `γ_i` | *Transcript* 2.4 | `iopp/whir/prove.rs`, `iopp/whir/verify.rs` |
| Item 2e, sumcheck rounds `ĥ_{i,ℓ}`, `α_{i,ℓ}`, and the weight `ŵ_i` | *Transcript* 2.5; *Prover*; the weight | `iopp/whir/sumcheck.rs`, `iopp/whir/weight.rs` |
| Items 3–4, the final polynomial `f̂_M` and the final points `r^fin ← L_{M−1}^{(2^{k_{M−1}})}` | *Transcript* 3 | `iopp/whir/prove.rs` |
| Decision phase, checks 1–3, with `Fold` of Definition 4.14 | *Verifier* | `iopp/whir/verify.rs`, `iopp/fold.rs` |
| Theorem 5.2, round-by-round soundness | The calculator (`pq_security::prover_b_whir`) | `crates/security` |
| Corollary 4.11 (unique decoding), Conjecture 4.12 (Johnson bound, up to capacity); the Johnson bound proved by BCGM26 (ePrint 2025/2051, Theorem 9.2) | *Regimes* | `crates/security` |
| *Complexity parameters*: `t_0` input queries over the alphabet `F^{2^{k_0}}` | *The IOPP contract* | `iopp/whir/mod.rs` (`input_leaf_arity`, `revealed_functionals`) |

Where the paper leaves a choice open or B departs from it, B fixes it as follows; each
choice is restated in its paragraph below.

- **No constraint.** B tests `RS[EF, K, m] = CRS[EF, K, m, 0, 0]` (Definition 4.5): the
  initial sumcheck sends nothing (*Round 0*).
- **Several out-of-domain samples.** Construction 5.1 draws one sample `z_{i,0}` per
  round (item 2b). B draws `s ≥ 1`, each with its own reply and its own power of
  `γ_i` (*Transcript*, the weight). Lemma 4.25 is stated for `s` samples; with `s = 1`
  B is Construction 5.1 exactly.
- **Repetition indices.** Construction 5.1's ingredients list `t_1, …, t_M`, but its
  protocol and Theorem 5.2 use `t_{i−1}` shift points in iteration `i` and `t_{M−1}`
  final points. B follows the protocol: `t_0, …, t_{M−1}`.
- **The domains** halve each round (§2.1.1: the domain decreases from `n` to `n/2`) and
  are cosets shifted as STIR's (§12.8), disjoint from the previous folded domain.
  Construction 5.1 allows any smooth `L_i` with `|L_i| ≥ 2^{m_i}`.
- **The folds.** The first fold has its own arity `2^{k_0}`; the later ones follow
  §12.7's schedule: full folds of `2^k`, the last possibly smaller, so that the final
  polynomial has `2^{log_final_len}` coefficients. Construction 5.1 takes any `k_0, …,
  k_{M−1}` with `Σ k_i ≤ m`.
- **The combination randomness** is the powers of one challenge `γ_i` per round, as in
  Construction 5.1, whatever `batching` (§12.2) says: `batching` applies to the STARK's
  combinations only.
- **Out-of-domain samples avoid** `L_i`, `L_{i−1}^{(2^{k_{i−1}})}` and the round's
  earlier samples, by resampling as STIR's (§12.8). Lemma 4.25 samples from all of `F`;
  WHIR needs no exclusion, since it divides by nothing, and B keeps STIR's rule so that
  every point of a round's weight is distinct from its shift points. `ε^out_i` is
  derived for this distribution (*Out-of-domain samples*, below).
- **Grinding** mirrors STIR's sites (§12.8): commit grinding precedes every folding
  challenge `α_{i,ℓ}` and every round's shift message (`γ_i` and the shift indices, as
  STIR's precedes its round message `r_i^fold`, `r_i^comb` and its shift indices), query
  grinding the final points; the out-of-domain samples have none. Each witness is
  absorbed before the challenge it protects, and the calculator credits exactly these
  sites (*Grinding sites*, below).
- **The final check** evaluates the weight on the hypercube directly (decision phase,
  check 3c): `2^{log_final_len}` points.
- **No bound on `t_{i−1} + s`.** STIR refuses `t_{i−1} + s ≥ d_i` (§12.8) because it
  divides by the vanishing polynomial of its answer set, which Lemma 4.4 needs of
  degree below `d_i`. WHIR has no quotient: each out-of-domain and shift point is one
  more term of the weight (item 2e), a constraint of the sumcheck, and neither
  Construction 5.1 nor Theorem 5.2 ties `t_{i−1} + s` to `2^{m_i}`. B follows the paper
  and refuses no such configuration: a round may carry more constraints than `f̂_i` has
  coefficients, repeated shift points included (*Out-of-domain samples*, item 4: the
  shift term's degree in `γ_i` is `s + t_{i−1}` whatever `2^{m_i}`). B therefore no
  longer implies Construction 5.1's `t_i ≤ |L_i|`, nor `t_{i−1} ≤ |L_{i−1}|/2^{k_{i−1}}`
  (the points the shift indices are drawn from), and needs neither: the shift indices
  are drawn independently, with replacement (*Transcript* 2.4), so the shift term's
  `(1 − δ_{i−1})^{t_{i−1}}` holds as written (a tuned proven-UDR row, PoL at blowup 2 on
  gl-rpo GL³, draws `t_1 = 273` shift indices from `f_1`'s 256 leaves).

**Parameters** (`iopp_params`, §12.2, in this order):

- `log_first_folding = k_0 ≥ 1`: the first fold folds `k_0` variables; the input trees'
  leaves hold `2^{k_0}` rows;
- `log_folding = k ≥ 1`: each later full fold folds `k` variables;
- `log_final_len`: the final polynomial has `2^{log_final_len}` coefficients
  (`m_M = log_final_len`);
- `ood_samples = s ≥ 1`: the out-of-domain samples of each round `i = 1, …, M − 1`;
- `t_0, …, t_{M−1}`, each `≥ 1`: `t_{i−1}` (`i < M`) is the number of shift points of
  round `i`, `t_{M−1}` the number of final points. `t_0`, the queries to the input, also
  equals `num_queries` (§12.2), which bounds the input trees' openings (§12.4).

`n_iopp = 4 + M`. `M` follows from `log_degree`, `k_0`, `k` and `log_final_len`
(*Rounds*), so the list's length is fixed by the configuration.

**Rounds.** The folds are `k_0` and then §12.7's fold schedule of the remaining
`m − k_0` variables down to `log_final_len` with `log_arity = k`: all full (`k_i = k`)
except possibly the last. That is `M` folds `k_0, …, k_{M−1}`; fold `i` folds `f_i` on
`L_i`, a function of `m_i = m − Σ_{j<i} k_j` variables, and `m_{M−1} − k_{M−1} =
log_final_len`. Iteration `i` (`1 ≤ i ≤ M − 1`) commits `f_i`; the final polynomial
`f̂_M` has `m_M = log_final_len` variables. At `M = 1` (`k_0 + log_final_len =
log_degree`) WHIR folds once and sends the final polynomial, with no round tree.
Examples:

| `log_degree` | `k_0` | `k` | `log_final_len` | `k_0, …, k_{M−1}` | `M` | `m_0, …, m_{M−1}` |
|---|---|---|---|---|---|---|
| 13 | 1 | 4 | 6 | 1, 4, 2 | 3 | 13, 12, 8 |
| 14 | 1 | 4 | 6 | 1, 4, 3 | 3 | 14, 13, 9 |
| 17 | 1 | 4 | 6 | 1, 4, 4, 2 | 4 | 17, 16, 12, 8 |
| 17 | 2 | 4 | 6 | 2, 4, 4, 1 | 4 | 17, 15, 11, 7 |
| 12 | 4 | 1 | 5 | 4, 1, 1, 1 | 4 | 12, 8, 7, 6 |
| 14 | 3 | 4 | 11 | 3 | 1 | 14 |
| 10 | 4 | 4 | 7 | none | none | none (refused: the first fold does not fit) |
| 10 | 1 | 0 | 0 | none | none | none (refused: `log_folding = 0`) |

`pq_prover_b::iopp::whir::rounds` computes them from
`pq_prover_b::iopp::fri::fold_schedule`; the calculator uses that function, not a copy.

**Domains.** `L_0 = K = s_0·⟨ω_{N_0}⟩`, `N_0 = |K|`, `s_0 = s` (§12.6). For `i ≥ 1`,
`L_i = s_i·⟨ω_{N_i}⟩` with `N_i = N_{i−1}/2`, `ω_{N_i} = ω_{N_{i−1}}²` and `s_i =
s_{i−1}^{2^{k_{i−1}}}·ω_{N_{i−1}}`, so `|L_i| = |K|/2^i`; point `j` of `L_i` is
`s_i·ω_{N_i}^j`. These are §12.8's domains with STIR's `k_{i−1}` replaced by
`2^{k_{i−1}}`, and §12.8's argument shows `L_i ∩ L_{i−1}^{(2^{k_{i−1}})} = ∅`
(`2^{k_{i−1}}` is even). No `L_i` contains `0`, and `|L_i|/2^{m_i} = 2^{log_blowup +
Σ_{j<i} k_j − i} ≥ 2^{log_blowup}` (every `k_j ≥ 1`), so every round's rate is at most
§12.6's and `|L_i| ≥ 2^{m_i}` (Construction 5.1). `pq_prover_b::iopp::whir::domain`
gives `L_i`.

**Commitments.** For `i = 1, …, M − 1`, `f_i` on `L_i` is one `EF` column (§12.3), in
a tree of `|L_i|/2^{k_i}` coset leaves of `2^{k_i}` rows: leaf `j` holds `f_i` on
`Block(L_i, k_i, z)` (Definition 4.16), `z` point `j` of `L_i^{(2^{k_i})}`, in §12.3's
position order. Each tree is salted (`SALT_ELEMS` elements per leaf) with cap height
`c'_i = min(c, log2(|L_i|/2^{k_i}))`. The salts come from the IOPP's generator (§12.5,
item 5), tree by tree in round order, leaf by leaf in index order. The input trees'
leaves are `K`'s fold cosets of `a = 2^{k_0}` rows (§12.3), and `f` has no tree of its
own.

**Round 0.** Definition 4.5 gives `CRS[F, L, m, 0, 0] = RS[F, L, m]`, so B tests `f`
against `CRS[EF, K, m, ŵ_0, σ_0]` with `ŵ_0 = 0` and `σ_0 = 0`. Construction 5.1 then
sends nothing in its initial sumcheck (item 1):

- `d* := 1 + deg_Z(ŵ_0) + max_i deg_{X_i}(ŵ_0) = 1` (ingredients), so each `ĥ_{0,ℓ}` is
  in `F^{<1}[X]`, a constant `c_ℓ`;
- decision check 1a, `Σ_{b∈{0,1}} ĥ_{0,1}(b) = σ_0`, reads `2·c_1 = 0`, so `c_1 = 0`
  (`char(F) ≠ 2`); check 1b, `Σ_{b∈{0,1}} ĥ_{0,ℓ}(b) = ĥ_{0,ℓ−1}(α_{0,ℓ−1})`, reads
  `2·c_ℓ = c_{ℓ−1}`, so every `c_ℓ = 0`. The honest prover's `ĥ_{0,ℓ}`, a sum of
  `ŵ_0 = 0`, is `0` too;
- every accepting transcript therefore has `ĥ_{0,ℓ} = 0`: B's prover sends nothing, and
  B's verifier uses `0` for each (a message with one accepted value is no message), so
  that check 2c at `i = 1` reads `ĥ_{0,k_0}(α_{0,k_0}) = 0`;
- the verifier still samples `α_{0,1}, …, α_{0,k_0}` (item 1b), straight from the
  transcript, as FRI's first fold does, and `ŵ_1 = Z·Σ_j γ_1^{j}·eq(·)` has no term from
  round 0 (`ŵ_0(Z, α_0, ·) = 0`).

Theorem 5.2's terms are unchanged: `ε^fold_{0,s} ≤ d*·ℓ_{0,s−1}/|F| + err*(C^{(0,s)}_RS,
2, δ_0)` with `d* = 1`.

**The weight.** Every `ŵ_i` (Construction 5.1, item 2(e)i) is `Z·W_i(X_1, …, X_{m_i})`
with `W_0 = 0` and

`W_i(X) = W_{i−1}(α_{i−1}, X) + Σ_{j=1}^{s} γ_i^j·eq(pow(o_{i,j}, m_i), X) + Σ_{j=1}^{t_{i−1}} γ_i^{s+j}·eq(pow(z_{i,j}, m_i), X)`,

`o_{i,j}` the out-of-domain points and `z_{i,j}` the shift points of round `i`, `eq(a, x)
= Π_l (a_l·x_l + (1 − a_l)(1 − x_l))`. With `s = 1` it is Construction 5.1's (`γ^{j+1}`
for `j = 0, …, t_{i−1}`, `z_{i,0}` the out-of-domain point). `W_{i−1}(α_{i−1}, X)` fixes
the first `k_{i−1}` variables of every earlier term to `α_{i−1}` (Claim 4.15's order:
`X_1` is folded first). Repeated shift indices are kept, each with its own power of
`γ_i`.

**Transcript** (§12.6, step 13), in this order:

1. For `ℓ = 1, …, k_0`: commit grinding (`pow_commit`), then `α_{0,ℓ}` (one `EF` sample).
2. For each iteration `i = 1, …, M − 1`:
   1. absorb `f_i`'s cap;
   2. draw the out-of-domain points `o_{i,1}, …, o_{i,s}`, each one `EF` sample. A
      sample in `L_i`, in `L_{i−1}^{(2^{k_{i−1}})}` or equal to an earlier point of the
      round is discarded and the next sample drawn in its place, by the prover and the
      verifier alike (§12.8's rule);
   3. absorb the replies `y_{i,1}, …, y_{i,s}`, one `EF` element each;
   4. commit grinding (`pow_commit`), then `γ_i` (one `EF` sample), then `t_{i−1}` shift
      indices, each `sample_index(log2(|L_{i−1}|/2^{k_{i−1}}))` (§1.5): index `j` names
      the shift point, point `j` of `L_{i−1}^{(2^{k_{i−1}})}`, and leaf `j` of
      `f_{i−1}`'s tree (of the input trees at `i = 1`);
   5. for `ℓ = 1, …, k_i`: absorb `ĥ_{i,ℓ}(0)` and `ĥ_{i,ℓ}(2)` (one `EF` element each,
      in this order), then commit grinding (`pow_commit`), then `α_{i,ℓ}` (one `EF`
      sample).
3. Absorb the final polynomial: `f̂_M`'s `2^{log_final_len}` coefficients in the order
   given above (`f`'s univariate order, ascending), each one `EF` element. Then query grinding
   (`pow_query`) and `t_{M−1}` final indices, each `sample_index(log2(|L_{M−1}|/
   2^{k_{M−1}}))`: index `j` names point `j` of `L_{M−1}^{(2^{k_{M−1}})}` and leaf `j`
   of `f_{M−1}`'s tree (of the input trees at `M = 1`).

The input positions WHIR returns to the STARK layer are iteration 1's shift indices (the
final indices at `M = 1`), in draw order (a repeated index is a repeated query).

**Grinding sites.** Each witness is absorbed before the challenges it protects, and
Theorem 5.2's terms are credited to these sites and no others:

| Site (§12.2) | Witness absorbed before | Term credited (Theorem 5.2) | STIR's site (§12.8) |
|---|---|---|---|
| `pow_commit` | `α_{0,ℓ}`, `ℓ = 1, …, k_0` (step 1) | `ε^fold_{0,ℓ}` | before `r_0^fold`: `ε_fold` |
| `pow_commit` | `γ_i` and round `i`'s shift indices (step 2.4) | `ε^shift_i`, whole | before the round message and shift indices: `ε_shift_i`, whole |
| `pow_commit` | `α_{i,ℓ}`, `ℓ = 1, …, k_i` (step 2.5) | `ε^fold_{i,ℓ}` | (STIR has no sumcheck) |
| `pow_query` | the final indices (step 3) | `ε^fin` | before the final indices: `ε_fin` |
| none | the out-of-domain points (step 2.2) | `ε^out_i` is met by `s` alone | none |

The out-of-domain points follow the cap with no witness between them, as in STIR, so
no grinding is credited to `ε^out_i`. §12.2 has five sites; WHIR uses two of them.

**Prover** (honest; it fixes the values the verifier checks). `f̂_0 = f̂`. Each
sumcheck round `ℓ` of iteration `i` sends `ĥ_{i,ℓ}(0)` and `ĥ_{i,ℓ}(2)` of

`ĥ_{i,ℓ}(X) = Σ_{b∈{0,1}^{m_i−ℓ}} f̂_i(α_{i,<ℓ}, X, b)·W_i(α_{i,<ℓ}, X, b)`,

of degree at most 2 (`d = max{d*, 3}`, Construction 5.1). For `i ≥ 1`, `f̂_i =
f̂_{i−1}(α_{i−1}, ·)` (item 2a; in univariate terms the binary fold of Definition 4.14,
`k_{i−1}` times), `f_i` is `f̂_i` on `L_i`, `y_{i,j} = f̂_i(pow(o_{i,j}, m_i))` (`f_i`'s
univariate polynomial at `o_{i,j}`). The final polynomial is `f̂_M = f̂_{M−1}(α_{M−1},
·)`.

**Openings and proof.** Iteration `i`'s tree (`i < M − 1`) is opened at iteration `i +
1`'s shift indices, `f_{M−1}`'s at the final indices, each tree once at the sorted,
deduplicated leaves (§12.3). The proof (§12.4, inside B's proof after the batch witness)
is: the `k_0` commit witnesses of round 0; for each iteration `i = 1, …, M − 1`, `f_i`'s
cap, the replies `y_{i,1..s}`, the commit witness before `γ_i`, then for each `ℓ = 1, …, k_i` the two
values `ĥ_{i,ℓ}(0)`, `ĥ_{i,ℓ}(2)` and the commit witness; the final polynomial's
coefficients; the final query witness; then the multi-openings of `f_1`'s, …,
`f_{M−1}`'s trees, in round order. The counts of rounds, caps, replies, sumcheck values,
witnesses and coefficients follow from the configuration and are not encoded.
Iteration `i`'s multi-opening has at most `t_i` leaves and `t_i·(log2(|L_i|/2^{k_i}) −
c'_i)` siblings: these bounds replace §12.4's `num_queries` bound for WHIR's trees, and
the counts must then equal those the indices give (§12.4).

**Verifier.** It replays the transcript, checks each grinding witness, receives `f` at
iteration 1's shift positions (the final positions at `M = 1`) from the STARK layer
(§12.6, step 14; `2^{k_0}` values per position, in leaf order) and checks each round
tree's multi-opening against its cap. It keeps a running claim `σ`, `0` after round 0.
Then:

1. for each iteration `i = 1, …, M − 1`: the value `g_{i−1}(z_{i,j})` of each shift point
   is `Fold(f_{i−1}, α_{i−1})` (Definition 4.14) of the `2^{k_{i−1}}` values of leaf `j`
   (input values at `i = 1`, opened rows of `f_{i−1}`'s tree after); the claim becomes
   `σ + Σ_j γ_i^j·y_{i,j} + Σ_j γ_i^{s+j}·g_{i−1}(z_{i,j})` (check 2c); then for each
   sumcheck round, with `h(1) = σ − h(0)` and `h` the polynomial of degree `≤ 2` through
   `h(0), h(1), h(2)`, the claim becomes `h(α_{i,ℓ})` (checks 2c–2d, which hold by
   construction of `h(1)`);
2. for each final index `j`: `Fold(f_{M−1}, α_{M−1})` of the opened leaf `j` of
   `f_{M−1}`'s tree must equal `f̂_M` at the point, `f̂_M(pow(r, m_M))` with `r` point `j`
   of `L_{M−1}^{(2^{k_{M−1}})}` (check 3a);
3. `Σ_{b∈{0,1}^{m_M}} W_{M−1}(α_{M−1}, b)·f̂_M(b)` must equal the claim (check 3c).

Any failed witness, rejected multi-opening or unequal value rejects.

**The IOPP contract** (§12.6). The input leaf arity is `a = 2^{k_0}`.
`revealed_functionals = t_0·2^{k_0}`: iteration 1's `t_0` shift queries (the final
queries at `M = 1`) each open the input trees at the `2^{k_0}` points of one leaf, and
no other query reaches them (WHIR, *Complexity parameters*: input query complexity `t_0`
over the alphabet `F^{2^{k_0}}`). The leaf counts of WHIR's own trees (D4) are
`|L_i|/2^{k_i}`, `i = 1, …, M − 1`. WHIR reads `f` on the first `T` points of `K` only (`codeword_len = T`, as STIR): the coset `s·⟨ω_T⟩` its first fold folds.

**Zero knowledge.** B makes WHIR zero knowledge as it does FRI and STIR: HAK's masking
(§12.6) with the randomizer `R_EF`, Aurora's masking codeword (ePrint 2018/828,
Protocol 8.6, step 1). WHIR's whole transcript is a function of `f`, the public
challenges and generator 5's salts: the round functions `f_i` and the final polynomial
are folds of `f̂` at public challenges, the out-of-domain replies their values at public
points, and the sumcheck values sums of products of `f̂_i` with the public weight. Only
the input points count against the masks (`n_D = t_0·2^{k_0}`), and every leaf of every
round tree is salted. That this combination, WHIR with HAK's masking and Aurora's
masking codeword, is zero knowledge is this specification's claim: no published work
proves it, and its proof is owed. Chiesa, Fenzi, Weissenberg (ePrint 2026/391) prove
zero knowledge for their own masked WHIR (Construction 11.1, Theorem 10.2) composed
with a front end that is itself zero knowledge in their framework, which B's DEEP
polynomial, a virtual oracle over the STARK's trees, is not; B does not use it.

**Parameters and refusals** (WHIR's own, at configuration time), in this order:

- `log_first_folding ≥ 1` and `log_folding ≥ 1` (Construction 5.1 folds `k_i ≥ 1`
  variables per iteration, §2.1.1);
- `log_folding ≤ log_degree`, which keeps every parameter far below `p`, so that no two
  configurations share a binding (§12.2);
- `log_final_len ≤ log_degree`, and `log_first_folding + log_final_len ≤ log_degree`
  (the first fold fits; then `M ≥ 1`);
- `|K| = 2^{log_blowup}·T` and `|K| > T` (§12.6's LDE coset and blowup, repeated so that
  the checks stand alone);
- `1 ≤ s ≤ 2^24`;
- the list holds `M` counts `t_0, …, t_{M−1}`, each in `1..=2^24`, far below `p`
  (§12.2), and `t_0 = num_queries`;
- the domains within the two-adicity of `F`, and on KoalaBear every tree's query
  indices, the input trees' and the round trees', of at most 24 bits (§12.6; since
  KoalaBear's two-adicity is 24, the second follows from the first).

Unlike STIR (§12.8), WHIR refuses no configuration for `t_{i−1} + s ≥ 2^{m_i}`: it
divides by no vanishing polynomial (*No bound on `t_{i−1} + s`*, above). The
proof-of-work cap, the salt rule, the leakage budget and `|K|`'s two-adicity are
§12.6's. `pq_prover_b::iopp::whir::check` makes the field-free checks and
`pq_prover_b::iopp::whir::check_for` adds the field's; the calculator calls them, so it
refuses exactly the configurations WHIR refuses.

**Regimes** (the calculator, `pq_security::prover_b_whir`), with Theorem 5.2's terms
`ε^fold`, `ε^out`, `ε^shift` and `ε^fin`, `|F| = |EF|`:

- **proven-UDR:** Corollary 4.11: `δ_i < (1 − ρ_i)/2` with `ℓ = 1` and `err*(C, 2, δ) =
  2^m/(ρ·|F|)`, i.e. `(|L_i|/2^s)/|F|` for `C^{(i,s)}_RS`. The bound is open, so the
  calculator takes `δ_0` as FRI's, `1 − (1 + ρ⁺)/2` (§12.6), and `δ_i = (1 − ρ_i −
  1/|L_i|)/2` for `i ≥ 1`. Proved.
- **proven-JB:** mutual correlated agreement up to the Johnson bound is Conjecture 4.12,
  item 1, in WHIR. B's proven-JB rests on its proof by Bordage, Chiesa, Guan, Manzur
  (*BCGM26*: CCC 2026, LIPIcs 24; full version ePrint 2025/2051, revision of May 19,
  2026), Theorem 9.2 with Lemma 9.3 and Definition 9.1. For `C = RS[F, D, k]` (degree
  `< k`, Definition 3.8), `n = |D|`, `ρ = k/n` and an integer `m ≥ 3`, the univariate
  powers generator `x ↦ (1, x, …, x^d)` has mutual correlated agreement (Definition
  3.14) for `C` with error

  `ε_MCA(δ) = (m + ½)^7/(3ρ^{3/2})·d·n²/|F|` for `δ ≤ 1 − (1 + 1/(2m))·√ρ`,

  over any field and any domain `D ⊆ F`. WHIR's generator `Gen(2; α) = (1, α)` is the
  case `d = 1`, so for fold `(i, s)`, `C^{(i,s)}_RS = RS[F, L_i^{(2^s)}, m_i − s]` with
  `n = |L_i|/2^s` and `ρ = ρ_i = 2^{m_i}/|L_i|` for every `s`:

  `err*(C^{(i,s)}_RS, 2, δ_i) = (m'_i + ½)^7/(3ρ_i^{3/2})·(|L_i|/2^s)²/|F|`,
  `δ_i = 1 − (1 + 1/(2m'_i))·√ρ_i`,

  `m'_i ∈ [3, 1000]` the round's multiplicity (`m'_0` the STARK's, as §12.8's `m_0`). The
  error holds at `δ = 1 − (1 + 1/(2m))·√ρ` itself, so Theorem 5.2's requirement `δ_i < 1
  − B*` is met with any `B*` in `((1 + 1/(2m'_i))·√ρ_i, 1)`. The list sizes `ℓ_{i,s}` at
  `δ_i` are §12.8's Johnson list size `m'_i/ρ_i` (ePrint 2024/390, Theorem 3.4, at `η =
  √ρ_i/(2m'_i)`), the same for every `s` of a round as the rate is. The STARK-level terms
  are §12.8's (BCIKS20 on Goldilocks, DKT26 on KoalaBear). Proved and peer-reviewed.

  Next to every proven-JB figure the calculator reports the level with Ben-Sasson,
  Carmon, Haböck, Kopparty, Saraf (*BCHKS25*: ePrint 2025/2055, revision of November 6,
  2025; ECCC TR25-169), Theorem 4.6, in place of BCGM26 for WHIR's folds, labelled
  "preprint, proof sketched" (its proof is a sketch that defers to an unpublished
  analysis), as the BCIKS20 level is shown next to DKT26's on KoalaBear. For
  `RS_k[F, D, k]` of dimension `k + 1`, `ρ = k/n` and `γ ∈ (0, 1 − √ρ)`, the exceptional
  set of `u_0 + z·u_1 + … + z^M·u_M` has

  `|E| ≤ M·[(2(μ + ½)^5 + 3(μ + ½)·γρ)/(3ρ^{3/2})·n + (μ + ½)/√ρ]`,
  `μ = max(⌈√ρ/(1 − √ρ − γ)⌉, 3)`,

  so with `M = 1`, `k = 2^{m_i − s} − 1` (its `ρ` is `(2^{m_i−s} − 1)/n`, below `ρ_i`:
  the bound grows as `ρ` falls, so the nominal rate would understate it), `n = |L_i|/2^s`
  and `γ = δ_i`: `err*(C^{(i,s)}_RS, 2, δ_i) = |E|/|F|`. Radii and list sizes are
  BCGM26's. For example, `|L_i| = 2^{21}`, `ρ_i = 2^{−4}`, `s = 1`, `m'_i = 3`: BCGM26
  gives `err* = 2^{57.1}/|F|`, BCHKS25 (`μ = 6`) `2^{38.9}/|F|`.
- **conjectured:** a random-words analogue of Theorem 5.2, derived as STIR's is (§12.8,
  `pq_security::prover_b_stir`). Not a proof.
- **baseline:** STIR's baseline rule: rate 1/8, every query count 38, one out-of-domain
  sample, 16 bits of grinding at the commit and query sites.

**Out-of-domain samples.** Theorem 5.2 has one sample per round (`s = 1`); B's `s ≥ 1`
changes `ε^out_i` and `ε^shift_i` only, derived here from Lemma 4.25 and from the proof
of Theorem 5.2 (§5.1, items 2 and 3). Write `ℓ = ℓ_{i,0}` for the list size of
`C^{(i,0)}_RS = RS[F, L_i, m_i]` at `δ_i`, and `E_i = |L_i| + |L_{i−1}|/2^{k_{i−1}}`.

1. *The bad event.* As in item 2 of the proof, the state turns to 1 at the samples only
   if two distinct `u, u′` in the list of `f_i` agree at every sample: `û(pow(o_{i,j},
   m_i)) = û′(pow(o_{i,j}, m_i))` for `j = 1, …, s` (Lemma 4.25's middle event).
2. *One pair.* For fixed distinct `u ≠ u′`, `x ↦ û(pow(x, m_i)) − û′(pow(x, m_i))` is
   the univariate polynomial `u − u′` (Definition 4.2), non-zero of degree `< 2^{m_i}`,
   so it has fewer than `2^{m_i}` roots. B's sample `o_{i,j}` is uniform on `F` minus
   `L_i`, `L_{i−1}^{(2^{k_{i−1}})}` and the round's earlier samples (*Transcript*, 2.2),
   at least `|F| − E_i − s` points, whatever the earlier samples were. So each sample is
   a root with probability at most `2^{m_i}/(|F| − E_i − s)` given the earlier ones, and
   all `s` are with probability at most `(2^{m_i}/(|F| − E_i − s))^s`.
3. *All pairs.* A union bound over the `C(⌊ℓ⌋, 2) ≤ ℓ²/2` pairs gives

   `ε^out_i ≤ C(⌊ℓ⌋, 2)·(2^{m_i}/(|F| − E_i − s))^s`,

   `0` when `ℓ = 1`. With `E_i + s = 0` it is Lemma 4.25's bound with `ℓ²/2` replaced by
   `C(⌊ℓ⌋, 2)`, and at `s = 1` Theorem 5.2's. It is §12.8's `ε_out_i` with STIR's degree
   `d_i` replaced by `2^{m_i}`.
4. *The shift message.* In item 3 of the proof (Claim 5.4), each `u` in the list that
   fails a constraint makes `Σ_b ŵ_i(û(b), b) − σ_i` a non-zero polynomial in `γ_i`
   whose coefficients are `u`'s discrepancies: the earlier claim at `γ_i^0`, the `s`
   out-of-domain replies at `γ_i^1, …, γ_i^s` and the `t_{i−1}` shift values at
   `γ_i^{s+1}, …, γ_i^{s+t_{i−1}}` (*The weight*). Its degree is at most `s + t_{i−1}`,
   so it vanishes at uniform `γ_i` with probability at most `(s + t_{i−1})/|F|`; over
   the list, `ℓ·(t_{i−1} + s)/|F|`. The shift points are drawn as Construction 5.1
   draws them, so the first term is unchanged:

   `ε^shift_i ≤ (1 − δ_{i−1})^{t_{i−1}} + ℓ_{i,0}·(t_{i−1} + s)/|F|`,

   Theorem 5.2's at `s = 1`. Repeated shift indices keep their own powers of `γ_i`, so
   the degree is `s + t_{i−1}` whatever the repeats.

The calculator computes these two terms as written, with `|F|` floored to a power of two
as every term (§12.8). It reports one fold term per iteration `i`, the largest of
`ε^fold_{i,1}, …, ε^fold_{i,k_i}` (`d* = 1` at `i = 0`, `d = 3` after), since every
`ε^fold_{i,s}` is credited the same commit grinding.

## 13. Prover A2

### 13.1 Scope

Prover A2 proves the AIR of each statement, the `pq-circuit` AIR of prover A and prover
B (§12.1), with Plonky3's polynomial commitment scheme as it stands at the revision of
§1.1, unpatched: `TwoAdicFriPcs` (`fri/src/two_adic_pcs.rs`) commits the input trees
(`commit`), opens them with its DEEP batch and FRI (`open`) and checks the opening proof
(`verify`); the input trees are `MerkleTreeHidingMmcs` trees, FRI's layers an
`ExtensionMmcs` over a `MerkleTreeHidingMmcs`; the constraints are evaluated by
`p3_batch_stark::prover::quotient_values` (prover) and the folders of
`p3_batch_stark::folder` (verifier); the LogUp argument is `p3_lookup::LogUpGadget`.
Around these pieces A2 has its own prover and verifier: the masks, the randomizer, the
quotient chunks, the transcript up to the opening, the restarts and the proof encoding.
They follow prover B (§12.3–§12.6) wherever Plonky3's opening permits it, and this
section states where they differ. The proof hash (leaf sponge and node compression), the
transcript (the duplex), the salts, the RNG hedge and the bulk generators are those of
§1.5; which generators an attempt forks is A2's own (§13.5).

*Against prover A.* A2 runs neither `p3-batch-stark`'s prover and verifier nor Plonky3's
hiding PCS (`HidingFriPcs`): it has no random codewords and no ChaCha12 inside a PCS.
The trace, the LogUp trace and the quotient are masked after Haböck–Al Kindi (ePrint
2024/1037, as in §12.6); the randomizer is `k` base columns of the quotient tree, not a
tree of its own; the quotient is `d` masked chunks in one matrix, not Plonky3's chunks
on their own domains; every tree holds one matrix, so each leaf carries one salt; the
proof has a canonical encoding (§13.4).

*Against prover B with FRI (§12.7).* A2 keeps Plonky3's DEEP batch and FRI: one power of
the batching challenge per committed base column and opening point; every column of a
matrix opened at every point of that matrix, so that an `EF` column is opened as its `k`
base columns, each at `ζ` (and `ζ·g`), every main column at `ζ·g` as well as at `ζ`,
and the randomizer's `k` base columns at `ζ` (B never opens its randomizer at `ζ`); the
batching challenge drawn inside `open`; FRI's first layer
committed in a tree of its own and `2^r − 1` sibling values sent per query and layer of
arity `2^r`; committed rows in bit-reversed order. Its LogUp is Plonky3's (§13.6), its
quotient masks are wider (§13.6), and its batching challenge restarts an attempt when it
lies in a proper subfield (§13.5). The statement IDs are those of §2.6 O6: an A2 proof
proves the same relation as an A or a B proof of the statement, and their transcripts
part at the first element after item 2 (§13.2).

### 13.2 Binding

A2's transcript is the duplex of §1.5. Before any prover message it absorbs §2.6 O6
items 1–5, in the layout of O6, with three changes:

- **Protocol string.** Between items 2 and 3 it absorbs the ASCII byte string
  `b = "logos-pq/prover-a2/v1"` (21 bytes) as `[|b|] ‖ bytes_to_elems(b)`. It is
  `PROVER_A2_PROTOCOL` of `pq-primitives`.
- **Configuration.** Item 3 is A2's list, an integer below `p` as one element each, in
  this order, prefixed by its element count `12`:

  `[k, log_blowup, num_queries, pow_lookup, pow_ood, pow_batch, pow_commit, pow_query,
  log_arity, log_final_len, cap_height, salt_elems]`

  - `k`: the extension degree; `log_blowup`: `log2` of the blowup; `num_queries`: FRI's
    number of queries;
  - `pow_lookup`, …, `pow_query`: the proof-of-work bits of each grinding site, in
    transcript order (§13.6): lookup, out-of-domain, batch (Plonky3's
    `batch_proof_of_work_bits`), commit (`commit_proof_of_work_bits`, every FRI round),
    query (`query_proof_of_work_bits`);
  - `log_arity`: Plonky3's `max_log_arity`; `log_final_len`: its `log_final_poly_len`;
  - `cap_height`: the Merkle cap height `c` of every tree; `salt_elems`: `SALT_ELEMS`.

  It is A's list (O6 item 3) without the number of random codewords. The mask degrees,
  `T`, the quotient chunking, the domains, the LogUp packing and FRI's fold schedule are
  functions of this list and of the AIR (§13.6), so the list carries no field for them.
- **Circuit digest.** Item 4 is A2's circuit digest: the leaf sponge of §1.5 (capacity
  `[len, tag(PROOF_LEAF_V1)]`) over O6's *circuit digest serialization*, items 1–6,
  followed by

  7. the *constraint fingerprint*, `k` elements (below).

  The rest of the binding is O6's: item 5 the byte inputs at their fixed length,
  rejected at another length before anything is absorbed.

*The constraint fingerprint (normative).* Let `c_A` be O6's circuit digest of the
statement and suite (prover A's and prover B's item 4, `D` elements; in this section `D`
is always the digest length of §1.5, and the largest constraint degree is `D_C`, §13.6).
The *fingerprint stream* is `b_0 ‖ b_1 ‖ …`, `b_i` the leaf sponge of §1.5 over the `D +
1` elements `c_A ‖ [i]`, `D` elements per block. It yields, in this order, each base
value one stream element and each `EF` value `k` successive elements in
`BasedVectorSpace` order: the main row and the main next row (`w_main` `EF` values
each), the preprocessed row and the preprocessed next row (`w_prep` `EF` values each; a
next row is drawn whether or not the AIR reads it), the periodic values (`n_per` `EF`
values), the public values (`n_pub` base values), the selectors `is_first_row`,
`is_last_row` and `is_transition` (one `EF` value each), the LogUp challenges `α_L` and
`β_L`, the LogUp row and the LogUp next row (`n_L + 1` `EF` values each, §13.3), and a
folding challenge `γ` (`EF`); an AIR without preprocessed columns or bus interactions
has no such values. The fingerprint is the `k` coordinates of the value of A2's
constraints (§13.6, *Constraints and the quotient*: the AIR's, then the LogUp gadget's
with the per-lookup challenges laid out from `α_L`, `β_L` and the terminal `0`) at these
values, folded by `γ` exactly as A2's verifier folds them at `ζ` with `α_c` (§13.6).

It is a polynomial in the values drawn. Another list of constraint polynomials (a
constraint changed, removed, added or moved, or another LogUp packing) gives another
fingerprint except with probability at most `δ/|EF|` over the stream (its blocks
modelled as random-oracle outputs), `δ` the total degree of the difference. It depends
on `k`, so A2's circuit digest is one per statement, suite and extension. A's and B's
circuit digests have no such item (§2.6 O6).

*Separation.* For one statement and suite, A, B and A2 absorb the same items 1 and 2.
The element after item 2 is `13` in A (its item 3's element count), `|b| ∈ {24, 25}` in
B (§12.2) and `21` in A2. The binding is absorbed before any sample, so the first duplex
that absorbs this element has different inputs in A2 than in A or in B (the blocks
before it are equal), and an A2 transcript equals neither an A nor a B transcript. The
protocol string differs from every statement ID, suite name and protocol string of B.
Two bindings of A2 for different statements or suites differ within items 1–2 (each
length-prefixed); for different configurations, AIRs or byte inputs within items 3–5,
every configuration value being below `p` (§13.6, *Refusals*). As in A and B, the prover
and the verifier build the binding from the statement ID, the suite, the configuration,
the AIR and the byte inputs, never from the proof.

### 13.3 Commitments

Notation of §12.6: `F`, `EF` of degree `k`, `H = ⟨g⟩` the trace domain of `|H|` rows,
`T = 2·|H|`, `H′ = ⟨ω_T⟩ ⊇ H`, the LDE coset `K = s·⟨ω_K⟩` of `|K| = T·2^{log_blowup}`
points with `s = F::GENERATOR`, and `Z_H = X^{|H|} − 1`. `w_main`, `w_prep`, `n_per`,
`n_pub` are the AIR's widths and counts (O6's serialization, item 1); `n_L` is the
number of packed lookups (§13.6, *LogUp*).

Every committed matrix holds polynomials of degree `< T`, handed to
`TwoAdicFriPcs::commit` as their evaluations on `H′` (the domain
`natural_domain_for_degree(T)`); `commit` extends them to `K` and commits the rows in
bit-reversed order: row `r` holds the values at `s·ω_K^{rev(r)}`, `rev` the reversal of
`log2 |K|` bits. Each tree holds exactly one matrix, of height `|K|`, so every input
tree has `|K|` leaves and one committed height, and an FRI query index names one leaf of
each. An `EF` value in a row is its `k` coordinates in `BasedVectorSpace` order.

- **Leaves.** Leaf `r` is the proof-leaf sponge of §1.5 over row `r` followed by its
  `SALT_ELEMS` salt elements (`MerkleTreeHidingMmcs`); every tree is salted, the
  preprocessed tree with public salts.
- **Nodes and cap.** Nodes are the node compression of §1.5, two children each, as in
  §12.3. The commitment is the cap of height `c' = min(c, log2 L)`, `L` the tree's
  leaves: the `2^{c'}` nodes of level `log2 L − c'` in index order, which the transcript
  observes as its digests in order.

The input trees, in commitment order:

1. **Preprocessed** (from the verifying key; absent if the AIR has none): the `w_prep`
   preprocessed columns' polynomials (degree `< |H|`). Its salts are public: the stream
   of the hedge generator seeded with the first 32 bytes of the `fill_bytes` of the
   *public root*, the hedge stream of `[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖
   bytes_to_elems(suite)` (the statement ID and the suite name as in O6 items 1–2), as
   for prover A's verifying key (§1.5). A verifier rebuilds the key, its cap included,
   from the statement, the suite and the configuration. These salts hide nothing (the
   columns are public); one input commitment scheme serves every input tree, and
   Plonky3's verifier reads them from the proof (§13.4).
2. **Main**: `[ŵ_0, …, ŵ_{w_main−1}]`, the masked main trace, `w_main` columns.
3. **LogUp** (with bus interactions): the masked LogUp trace's `n_L + 1` `EF` columns as
   `k·(n_L + 1)` base columns: `EF` column `j` (`j = 0` the accumulator, `j = 1 + l` the
   fraction column of packed lookup `l`, the gadget's order) has its coordinate `i` at
   base column `j·k + i`.
4. **Quotient**: `[q̂_0, …, q̂_{d−1} ‖ R_0, …, R_{k−1}]`, the `d` masked chunks (§13.6)
   as `d·k` base columns, chunk `i`'s coordinate `j` at base column `i·k + j`, then the
   randomizer's `k` base columns (§13.6) at `d·k, …, d·k + k − 1`: `(d + 1)·k` columns.

The trees 2–4 and FRI's layer trees are private; their salts come from the attempt's
generators (§13.5). FRI's layer trees are Plonky3's commit-phase trees (§13.6).

### 13.4 Proof encoding

A proof is a byte string: the prover's messages in the order below, encoded as in §12.4:
base elements at a fixed width (8 bytes on Goldilocks, 4 on KoalaBear), little-endian,
canonical (the decoder rejects `[x] ≥ p`); an `EF` element its `k` coordinates, a digest
its `D` elements, a cap exactly `2^{c'}` digests with no length; a proof-of-work witness
one base element, present at every grinding site in every proof and `0` at `0` bits
(§1.5); a variable length an unsigned minimal LEB128 integer of at most 64 bits. Lengths
that the statement and the configuration fix are not encoded: row widths, `SALT_ELEMS`,
`num_queries`, the number of FRI rounds and their arities, the final polynomial's
length, the number of witnesses.

1. The main cap.
2. The lookup witness.
3. The LogUp cap (with bus interactions).
4. The quotient cap.
5. The out-of-domain witness.
6. The opened values: for each opened matrix in the order of §13.6, step 10
   (preprocessed, main, LogUp, quotient), for each of its points in order, one `EF`
   value per base column, in column order.
7. The batch witness.
8. For each FRI round `i = 0, …, R − 1`: the cap of layer `i`, then its commit witness.
9. The final polynomial: its `2^{log_final_len}` coefficients, ascending, each one `EF`
   element.
10. The query witness.
11. The input openings, one per input tree in the order of item 6: for each query, in
    draw order, the opened row (the tree's width in base elements) then its salt
    (`SALT_ELEMS` elements); then the number of sibling digests and the digests, in
    Plonky3's order for a pruned multi-opening (level 0 first, then up; within a level,
    by parent index; this is the order of §12.3 for a binary tree).
12. The layer openings, one per FRI round in round order: for each query, in draw order,
    the `2^{r_i} − 1` sibling values of the queried leaf (`EF` elements, in Plonky3's
    order) then the leaf's salt; then the number of sibling digests and the digests, as
    in item 11.

Items 7–12 are Plonky3's `FriProof` (`fri/src/proof.rs`), the multi-openings with their
salts (`MerkleTreeHidingMmcs::MultiProof`) and pruned sibling lists; the encoding is a
bijection onto those structures at the configuration's shape. A repeated query index
repeats its row and salt (Plonky3's multi-opening is per query).

**Rejections.** The decoder rejects trailing bytes, a non-minimal or over-long LEB128
integer, a non-canonical element, and a sibling count above `num_queries·(log2 L − c')`
for a tree of `L` leaves. A verifier decodes the whole proof before absorbing anything.
After sampling the queries, Plonky3's multi-opening check rejects unless each sibling
count equals the one the query indices select and every repeated query carries the same
row and salt. Every proof therefore has one encoding, and a malformed proof is rejected
before any transcript permutation.

### 13.5 Randomness of an attempt

The attempt root is the hedge stream of §1.5 over `binding ‖ [a] ‖ public values ‖
witness ‖ bytes_to_elems(e)`, A2's `binding` being its items 1–5 exactly as its
transcript absorbs them (§13.2, the protocol string included) and the public values
those it absorbs (§13.6). The root serves only the forks below: A2 forks, in this order,
six bulk generators (§1.5, *Bulk randomness*), each seeded with the next 32 bytes of the
root's `fill_bytes`. This list replaces, for A2, §1.5's *Generators of an attempt*
(prover A's).

1. Main trace masks: coefficient by coefficient (`j = 0, …, h_w − 1`), each over the
   main columns in order.
2. LogUp trace masks: coefficient by coefficient, each over the base coordinates of the
   LogUp columns (`EF` column `j`'s coordinate `i` at position `j·k + i`).
3. Quotient masks: `t_0, …, t_{d−2}`, each coefficient by coefficient, each coefficient
   its `k` coordinates.
4. The randomizer: the values of `R_0, …, R_{k−1}` on `H′` in natural order, point by
   point, each point the `k` columns in order (uniform values on `H′` are a uniform
   polynomial of degree `< T`).
5. The salts of the private input trees: the generator of the input
   `MerkleTreeHidingMmcs`, which draws `SALT_ELEMS` successive elements per row of each
   committed matrix, in committed (bit-reversed) row order, trees in commitment order
   (main, LogUp, quotient).
6. The salts of FRI's layer trees: the generator of the `MerkleTreeHidingMmcs` under
   FRI's `ExtensionMmcs`, layer by layer in round order, leaf by leaf.

Each generator serves its purpose only. No clone of either commitment scheme or of the
PCS is made while proving (Plonky3's clone of a hiding scheme forks a child generator,
`merkle-tree/src/hiding_mmcs.rs:99-106`). The choice between counter-mode Poseidon2 and
ChaCha12 is a prover setting per suite, not bound, as in A and B. A2 therefore has six
bulk generators per attempt, six computational terms of §1.5 per released proof, and no
ChaCha12 inside a PCS. The preprocessed tree's public generator (§13.3) serves the key
only and is never drawn from while proving or verifying.

**Restarts (normative).** An attempt restarts (counter `a + 1`, fresh `e`, all six forks
fresh) exactly when:

1. a LogUp fingerprint is zero on a row of `H` (§13.6, step 5), checked before the
   gadget builds the LogUp trace (it inverts the fingerprints);
2. `ζ = 0` or `ζ ∈ H′ ∪ K` (step 9), checked before `open` (which inverts `ζ` and
   `ζ − x` for every `x ∈ K`);
3. the batching challenge `α` of `open` lies in a proper subfield of `EF` (step 11).

So the prover never divides by zero and never catches a panic. It learns `α` by
replaying `open`'s whole transcript, as a verifier would, on a copy of the duplex taken
before the call: Plonky3's `PcsVerifierTranscript` over `PcsShape::from_claims` of step
10's claims, then `claimed_openings`, `batch_phase` with the batch witness (which
returns `α`), `delegate` of `verify_fri` on the FRI proof, and `finish`. The replay
always runs to `finish`: Plonky3's transcript panics when dropped unfinished. After
`MAX_ATTEMPTS = 8` rejected attempts the prover returns an error (`TooManyRetries`); it
never releases a proof of a rejected attempt. Per attempt:

- `ζ`: probability `(1 + T + |K|)/|EF|`, independent of the witness. `ζ ∈ H` would open
  the unmasked trace, `ζ ∈ K` makes the DEEP quotient undefined at an evaluation point,
  and Plonky3's `open` divides by `ζ` (`ζ·g ∈ H′ ∪ K` iff `ζ ∈ H′ ∪ K`, as `g ∈ H ⊂ H′ ⊂
  ⟨ω_K⟩`). The simulator samples `ζ` from the good set, so the restart costs only the
  abort term.
- `α`: probability `Σ_q p^{k/q}/p^k` over the primes `q` dividing `k` (each maximal
  proper subfield is fixed by the Frobenius `x ↦ x^{p^{k/q}}`), independent of the
  witness. The randomizer enters the batch as `S_R = Σ_j α^{o_R + j}·R_j`, `o_R` the
  index of `R_0`'s term (§13.6, *Zero knowledge*: `o_R = o_Q + d·k`), which is uniform
  in `EF[X]_{<T}` iff `1, α, …, α^{k−1}` span `EF` over `F`, i.e. iff `α` lies in no
  proper subfield. The simulator samples `α` from the good set: the restart costs only
  the abort term.
- A zero LogUp fingerprint: probability at most `|H|·I/|EF|`, `I` the tuples per row
  over all packed lookups (for a fixed row and tuple, `α_L` uniform and independent of
  `β_L` hits it with probability `1/|EF|`). It depends on the witness and is counted in
  the statistical zero-knowledge total, as in B (§12.6, *Restarts*).
- The abort: `Pr[bad]^8`, `Pr[bad]` the sum of the three, added to the statistical
  total.

### 13.6 Protocol and zero knowledge

A2's protocol is a DEEP-ALI STARK made zero knowledge with HAK's four measures (§12.6:
trace polynomials randomized over `F`, the masked canonical quotient decomposition, a
randomizer in the DEEP batch, salted trees), on Plonky3's opening. The table of §12.6
(*The construction, step by step against HAK*) applies with the changes below.

#### Masks and the leakage budget (normative)

`n_D = num_queries`: each query opens one leaf, one point of `K`, of every input tree;
FRI's layer openings concern the DEEP polynomial alone.

- **Trace masks** `ŵ = w + Z_H·r`, `r ←$ F[X]_{<h_w}`, `h_w = 2·(k + n_D)`, on every
  main column and every base coordinate of every LogUp column. Each such column is
  opened at `ζ` and `ζ·g` as one `EF` value each, which fixes it at the conjugates (at
  most `k`) of each point (its coefficients lie in `F`): at most `2k` points; and at `x`
  and `x·g` for every opened input point `x` (`2·n_D`), as in §12.6.
- **Quotient masks** `t_i ←$ EF[X]_{<h_q}`, `h_q = k + n_D`. Plonky3 opens each of a
  chunk's `k` base columns at `ζ`; their coefficients lie in `F`, so the `k` values fix
  `q̂_i` at the conjugates (at most `k`) of `ζ`, and conversely. B opens `q̂_i(ζ)` alone
  and needs `h_q = 1 + n_D` (§12.6); A2 covers the conjugates (at most `k`), plus each
  input point.
- **The randomizer** `R_0, …, R_{k−1} ←$ F[X]_{<T}`, the last `k` columns of the
  quotient matrix. The proof reveals of each `R_j` its value at `ζ` (`k` base
  functionals) and its values at the `n_D` input points; the budget gives `k + n_D < T`,
  so these values are uniform.

`2·(k + n_D) ≤ |H|` is refused otherwise (`LeakageBudget`); then `h_q < h_w ≤ |H|` and
`T ≥ |H| + h_w`.

#### LogUp (normative)

The AIR's lookups, packed as prover A packs them for zero knowledge (Plonky3's
`pack_same_bus_with_degree` with the degree budget of A's zero-knowledge configuration),
argued by Plonky3's `LogUpGadget`. After the lookup grinding the transcript yields `α_L`
then `β_L`, one `EF` sample each. As `p3-batch-stark` lays them out, packed lookup `l`
reads the pair `(π_{b_l}, β_L)`, `π_b = α_L + (b + 1)·β_L^W` (`p3_lookup::Challenges`),
`W` the width of the widest tuple of all packed lookups, at least 1, and `b_l` the bus
index of lookup `l`, assigned in lookup order (a global bus its index at its name's
first use, a local lookup a fresh index). A tuple `(e_0, …, e_{v−1})` of lookup `l` has
the fingerprint `π_{b_l} − Σ_j e_j·β_L^{v−1−j}`.

The LogUp trace has `n_L + 1` `EF` columns: the accumulator `φ`, then one fraction
column `f_l` per packed lookup. Its constraints are the gadget's: for each lookup
`U_l·f_l − V_l = 0` on every row (`V_l/U_l` the lookup's sum of multiplicities over
fingerprints on the row); `φ(row 0) = 0`; on the transition `φ(next) − φ − Σ_l f_l = 0`;
on the last row `τ − φ − Σ_l f_l = 0` with the terminal `τ` fixed to `0`. The terminal
is neither sent nor absorbed: the last-row constraint closes the sum. The prover checks
every fingerprint of every tuple on every row of `H`, whatever its multiplicity, before
the gadget's `generate_permutation` builds the trace; a zero restarts the attempt
(§13.5). The LogUp columns are opened at `ζ` and `ζ·g`, each as its `k` base columns. An
AIR without bus interactions draws no LogUp challenge and commits no LogUp tree, but
keeps the lookup grinding site and its witness.

#### Constraints and the quotient (normative)

The constraints are the AIR's, then the LogUp gadget's (above), in Plonky3's order
(`get_constraint_layout`), combined by the powers of one challenge `α_c` exactly as
Plonky3's folders combine them: the prover through `quotient_values`, the verifier
through `VerifierConstraintFolderWithLookups`, with the selectors of `H`, the next row
at `x·g`, the periodic columns, the public values, the per-lookup challenges and the
terminal `0`. `D_C` is their largest degree (§12.6's `D`), counted as in §12.6 (a trace
cell, a periodic column and each selector of degree 1, in units of `|H|`).

`K_q = D_C·(|H| + h_w − 1) − |H| + 1`, `k̂ = T − h_q`, `d = ⌈K_q/k̂⌉`, the split `q =
Σ_{i<d} X^{i·k̂}·q_i` and the masked chunks `q̂_i` are those of §12.6 with A2's `h_q`.
The prover evaluates the masked polynomials on the quotient domain `s·⟨ω_Q⟩`, `Q =
2^{max(⌈log2(K_q + |H|)⌉, log2 T)}`, runs `quotient_values` there, interpolates `q`, and
returns `Unsatisfied` (no proof) if a coefficient of index `≥ K_q` is non-zero. The
verifier computes `q(ζ) = Σ_{i<d} ζ^{i·k̂}·q̂_i(ζ)`, `q̂_i(ζ) = Σ_j e_j·v_{i,j}` from
the opened values `v_{i,j}` of chunk `i`'s base columns (`e_j` the basis of
`BasedVectorSpace`), and accepts the constraints iff their combination at `ζ` equals
`Z_H(ζ)·q(ζ)`.

#### Protocol order (normative)

1. The binding (§13.2).
2. **The main tree**: the masked main trace (§13.3), committed.
3. Absorb the public values (in the AIR's order, one element each), then the
   preprocessed cap (from the key; omitted if the AIR has no preprocessed column), then
   the main cap.
4. Lookup grinding (`pow_lookup`), then `α_L`, `β_L` (with bus interactions).
5. The zero-fingerprint check (§13.5); the LogUp trace (`generate_permutation`), masked,
   committed; absorb its cap.
6. The constraint challenge `α_c`, one `EF` sample.
7. **The quotient tree**: the masked quotient chunks and the randomizer's `k` columns
   (§13.3), committed; absorb its cap.
8. Out-of-domain grinding (`pow_ood`), then `ζ`.
9. If `ζ = 0`, `ζ^T = 1` (`ζ ∈ H′`) or `(ζ/s)^{|K|} = 1` (`ζ ∈ K`), the prover restarts;
   a verifier rejects.
10. `TwoAdicFriPcs::open` on the input trees in this order, each with its points: the
    preprocessed tree at `ζ`, and at `ζ·g` if the AIR reads a preprocessed column on the
    next row; the main tree at `ζ` and `ζ·g`; the LogUp tree at `ζ` and `ζ·g`; the
    quotient tree at `ζ`. `ζ·g` is the next point of `H` (`g` of order `|H|`). `open`
    evaluates every column of each matrix at each of the matrix's points, then runs its
    own transcript on the duplex, as Plonky3 runs it at the revision of §1.1: the seed
    of its PCS transcript (`"p3-fri-pcs"`, whose pattern fingerprint covers the opening
    shape), the opened values in tree, matrix, point and column order, batch grinding
    (`pow_batch`), the batching challenge `α`, then FRI under its own seed (`"p3-fri"`):
    for each round the layer's cap, commit grinding (`pow_commit`) and the folding
    challenge; the final polynomial; query grinding (`pow_query`); `num_queries` query
    indices of `log2 |K|` bits each (§1.5). The fold schedule is Plonky3's
    `fold_schedule([log2 |K|], log_final_len + log_blowup, log_arity)`, i.e. §12.7's
    with `log_degree = log2 T`. §2.6 O6's acceptance of Keccak-256 in Plonky3's seeds
    covers these two seeds; A2 has no batch-STARK seed.
11. The prover recovers `α` (§13.5) and restarts if it lies in a proper subfield.

Before it releases a proof, the prover runs the verifier's constraint check at `ζ`
(below) on its own opened values and returns an error, not a proof, if it fails. The
check absorbs and samples nothing and is not a restart.

The DEEP polynomial is Plonky3's reduced opening: `f = Σ_n α^n·(c_n(X) − c_n(z_n))/(X −
z_n)`, `n` running over the (base column, point) pairs of step 10 in its order, `c_n`
the column's polynomial and `z_n` the point; FRI tests `f` on `K` against degree `T`.
Plonky3 counts one batched term per pair: `w_prep·n_P + 2·w_main + 2·k·(n_L + 1) + (d +
1)·k` terms, `n_P ∈ {1, 2}` the preprocessed tree's points, at one committed height,
which the soundness calculator (`pq-security`) takes as A2's shape.

The verifier decodes the proof (§13.4), builds the binding, replays steps 3–8 with the
proof's caps and witnesses (each witness checked as in §1.5), rejects at step 9, checks
the constraints at `ζ` from the opened values (the main matrix as the main row, the
LogUp values recombined as `Σ_i e_i·v_i` per `EF` column, the quotient from the quotient
matrix's first `d·k` columns as above), then runs `TwoAdicFriPcs::verify` on the same
duplex with the claims of step 10: every tree's cap, the domain `H′` of every matrix,
and the proof's opened values. Any failed witness, check or rejection of `verify`
rejects. The verifier does not test whether `α` lies in a proper subfield of `EF`: the
prover's restart at step 11 serves zero knowledge, not soundness (§13.5), and the
batching error counts `α` over all of `EF`, subfields included.

#### Zero knowledge

A2's masks and restarts are those above; its salted trees are §12.6's (D4, below). The
masking of the trace and the quotient follows HAK (Lemmas 1 and 4, Theorem 7) with A2's
budget. The randomizer differs from B's in form, not in role: B adds `R_EF` to the DEEP
polynomial with coefficient 1 and never opens it at `ζ`; A2's randomizer is `k` base
columns of the quotient matrix, weighted by powers of `α` and opened at `ζ`.

Let `o_Q` be the index of the quotient matrix's first term in step 10 and `o_R = o_Q +
d·k` that of `R_0`. The randomizer enters `f` as `(S_R(X) − S_R(ζ))/(X − ζ)`, `S_R = Σ_j
α^{o_R+j}·R_j`. With `α` in no proper subfield, `(R_0, …, R_{k−1}) ↦ S_R` is an
`F`-linear bijection onto `EF[X]_{<T}` (§13.5), so `S_R` is uniform. The proof reveals
`R_j(ζ)` and `R_j(x)` for every input point `x`, i.e. `S_R` on the set `A` of the
conjugates of `ζ` (at most `k`; the `R_j` have coefficients in `F`) and the input
points, `|A| ≤ k + n_D < T`. Given these values, `S_R = S_0 + Z_A·U` with `U` uniform in
`EF[X]_{<T−|A|}`, so the randomizer's term is a fixed polynomial plus `Z_A(X)/(X −
ζ)·U(X)`, which ranges over every polynomial of degree `< T − 1` vanishing on `A \ {ζ}`.
Hence, given every opened value, `f` is uniform among the polynomials of degree `< T −
1` that take on `A \ {ζ}` the values the openings fix: at an input point the value the
verifier computes from the input openings, at another conjugate `σ(ζ)` the value fixed
by the openings at `ζ` and `ζ·g` (every committed column has coefficients in `F`, so
`c(σ(ζ)) = σ(c(ζ))`, and `σ(ζ) ≠ ζ·g` as `g` has order `|H| > k`). This is HAK Lemma 2's
situation: what FRI reveals (its layer openings, final polynomial and salted layer
trees) is a function of `f`, the public challenges and fork 6's salts, simulated from a
uniform such polynomial; the input points are those `n_D` counts. The written proof of
A2's zero knowledge on this argument is owed, as B's is.

*Accounting (D4).* The salt rule `⌊SALT_ELEMS·log2 p⌋ ≥ 128 + log2 L`, `L` every leaf of
every private tree of one proof (the main, LogUp and quotient trees, `|K|` leaves each,
and FRI's layer trees, `|K|/2^{r_0 + … + r_{i}}` leaves for layer `i`), as in §12.6. The
statistical total holds the salt term, the LogUp zero-fingerprint term and the abort
term of §13.5; the six bulk generators are the computational terms of §1.5.

#### Refusals (normative)

At configuration time, before any commitment, in this order: a value of the
configuration list (§13.2) not below `p`; an extension other than GL³, GL⁵ (Goldilocks),
KB⁵, KB⁸ (KoalaBear); `log_blowup = 0`; `num_queries = 0`; a grinding site whose bits
`g` give `⌊(p − 1)/2^g⌋ + 1 < 89` (above 24 bits on KoalaBear, 57 on Goldilocks, §12.6);
`log_arity = 0` or `log_arity > log2 T`, and `log_final_len ≥ log2 T` (at least one
fold); `|K|` or the quotient domain beyond the two-adicity of `F`; on KoalaBear
`log2 |K| > 24` (query indices, §1.5); the leakage budget; the salt rule; a `salt_elems`
other than the suite's `SALT_ELEMS` (§1.5: 3 on Goldilocks, 5 on KoalaBear), even where
the salt rule holds; the LogUp multiplicities `|H|·Σ_i w_i ≥ p` (§12.6). The calculator
(`pq-security`) refuses exactly the configurations A2 refuses.

## 14. Prover C

### 14.1 Scope

Prover C proves the same three statements as provers A, A2 and B, written as a rank-1
constraint system instead of an execution trace. Its protocol is the zero-knowledge
reduction from R1CS and the zero-knowledge interactive oracle proof of proximity of
Chiesa, Fenzi and Weissenberg, "Zero-Knowledge IOPPs for Constrained Interleaved Codes",
ePrint 2026/391 (revision of November 16, 2026; *CFW* below): its Construction 12.3
followed by its Construction 11.1 over Reed–Solomon codes. There is no AIR, no execution
trace, no LogUp, no quotient and no out-of-domain batching step; C commits one oracle per
stage and nothing else, and its verifier reads the whole constraint system.

C reuses, unchanged, the proof hash and the duplex transcript of §1.5, the salted Merkle
trees of §12.3, the canonical proof encoding of §12.4, the hedged per-attempt randomness
of §12.5 and the challenge-field table of §12.2. The statement identifiers are those of
§2.6 O6: an A proof, a B proof and a C proof of one statement prove the same relation
under the same identifier.

This section is normative: it says what a prover and a verifier of C do, not what any
program does today. Code builds all of it: the R1CS form of the circuits (*The constraint
system* below) is the `r1cs` module of `crates/circuit`, and the binding, the reduction,
the stages and the prover and verifier of a statement are `crates/prover-c`.

### 14.2 Binding

C's transcript is the duplex of §1.5. Before any prover message it absorbs §2.6 O6 items
1–5, in the layout of O6 (each item length-prefixed: a byte string `b` as `[|b|] ‖
bytes_to_elems(b)`, `|b|` its *byte* length as one element; a list as its element count,
then its elements), with three changes.

- **Protocol string.** Between items 2 and 3 it absorbs C's protocol string, the ASCII
  byte string `b = "logos-pq/prover-c/v1"` (20 bytes), as `[|b|] ‖ bytes_to_elems(b)`.
- **Configuration.** Item 3 is C's list, an integer below `p` as one element each, in
  this order, prefixed by its element count `12 + 3·n`:

  `[k, d_r1cs, d_s, n, a_1, salt_elems, cap_height, pow_zero, pow_ood, pow_batch,
  pow_query, pow_fold, k_1, …, k_n, log_m_1, …, log_m_n, t_1, …, t_n]`

  - `k`: the extension degree, read through the table of §12.2, which fixes `EF`, the
    minimal polynomial and the basis `θ_0 = 1, θ_1, …, θ_{k−1}`;
  - `d_r1cs`: the reduction's masking degree, always `6`; `d_s`: the stages' masking
    degree, always `3`;
  - `n ≥ 1`: the number of stages; `a_1 ≥ 0`: the auxiliary block of a stage-1 row;
  - `salt_elems`: `SALT_ELEMS`, the salt elements of every leaf (§1.5: 3 on Goldilocks, 5
    on KoalaBear); `cap_height`: the Merkle cap height `c` (§12.3);
  - `pow_zero`, `pow_ood`, `pow_batch`, `pow_query`, `pow_fold`: the proof-of-work bits
    of each grinding site, in this order, whatever the order of their occurrences
    (*Protocol order* below); `pow_fold` is the site before every fold challenge
    `γ_{i,j}`, of every stage;
  - `k_i ≥ 1`: stage `i`'s folding parameter; `log_m_i`: `log2` of stage `i`'s evaluation
    domain; `t_i ≥ 1`: stage `i`'s query count, which is also its seed length.

- **Circuit digest.** Item 4 is C's own circuit digest, a list of `D` elements: the leaf
  sponge of §1.5 (capacity `[len, tag(PROOF_LEAF_V1)]`) over the *R1CS digest
  serialization* below, `len` its number of elements. Items 4 of A, B and A2 digest the
  AIR instead.

Item 5 is O6's: the verifier rejects a byte input of another length before absorbing
anything. O6 also asks the binding to carry the commitment to the verifying key's
preprocessed columns; C has none, the constraint system being read in full by the
verifier, so item 4 alone is C's verifying key. As in A and B, the prover and the verifier
build the binding from the statement identifier, the suite, the configuration, the
constraint system and the byte inputs, never from the proof. The public values are
absorbed next, one element each, in the order they occupy in `z` (its entries `1` to
`num_public`, which is the order of §2.6 and of §2.5's encodings), before any prover
message: every public value enters `z`, but no row fixes `msg`, `k_part_*` or PoQ's quotas
of the two unselected roles, so only the transcript binds those. C's own absorptions
follow, in the order of §14.6.

*R1CS digest serialization (normative).* A list of elements, every integer (all `< p`) as
one element and every field element as itself, in this order. `W`, `D`, `α`, the linear
layers and the round constants are those of the statement permutation `P` (§1.1), so a
mixed suite has its statement suite's string and hashes it with its own proof
permutation. The wires, variables, rows and hash calls are those of *The constraint
system* (§14.6).

1. the version: `bytes_to_elems("R1CS_V1")` (§2.2) without a length prefix, 1 element on
   Goldilocks and 3 on KoalaBear;
2. the counts `[n_row, n_var, n_pub, n_gate, n_call]`: the rows before the zero rows, the
   variables before the padding, the public values without the leading `1`, the gates and
   byte checks together (a byte check counts once here and nine times in `n_row`), and
   the hash calls (each level of a Merkle path is one call);
3. the permutation's header `[W, D, α, n_layer, n_step]`: the numbers of its distinct
   linear layers and of its steps (items 4 and 5);
4. the distinct linear layers, numbered from `0` in the order of their first use: for
   each, its `W × W` matrix, row by row, the entry in row `u` and column `v` being the
   coefficient of input lane `v` in output lane `u`. Poseidon2 has two: the external layer
   (`0`), the block matrix `circ(2K, K, …, K)` on blocks of four lanes with `K = circ(2, 3,
   1, 1)` (`circ` of a first row), and the internal layer (`1`), the all-ones matrix plus
   the instance's diagonal (§1.1). RPO has one, `MDS` (`0`);
5. the steps, in the order the permutation applies them, each one of

   | Step | Elements |
   |---|---|
   | apply linear layer `j` | `[0, j]` |
   | add `c_0, …, c_{m−1}` to lanes `0, …, m − 1` | `[1, m, c_0, …, c_{m−1}]` |
   | `x ↦ x^α` on lanes `0, …, m − 1` | `[2, m]` |
   | `x ↦ x^{1/α}` on lanes `0, …, m − 1` | `[3, m]` |

   where the `m` of an addition is the least that covers every non-zero constant of the
   round (trailing zero constants are left out). Poseidon2 is the external layer, then for
   each round the addition, the S-box and a linear layer: `R_F/2` full rounds (`[2, W]`,
   the external layer), `R_P` partial rounds (one constant, `[2, 1]`, the internal layer)
   and `R_F/2` full rounds, so `n_step = 1 + 3·(R_F + R_P)`. RPO is, for each round `r`,
   `MDS`, the addition of `ARK[2r]`, `[2, W]`, `MDS`, the addition of `ARK[2r + 1]`,
   `[3, W]`; on `kb-rpo` then `MDS` and the addition of `ARK[16]`. So `n_step` is 42 on
   `gl-rpo` and 50 on `kb-rpo`;
6. the gates and byte checks, in declaration order: a gate `q_m·w0·w1 + Σ_u q_u·w_u + q_c =
   0` is `[0, q_m, q_0, q_1, q_2, q_3, q_c]` followed by the pairs of `w0`, `w1`, `w2`,
   `w3` (15 elements); a byte check of `w` is `[1]` followed by the pair of `w` (3
   elements);
7. the hash calls, in *schedule order*: the order in which the statement's circuit declares
   them, where the first level of a Merkle path comes right after the call of its leaf and
   each later level right after the level below it. A sponge `hash(dst, x)` of `m` elements
   is `[0, m]`, the `D − 1` elements of `tag(dst)` (§1.3), then the pairs of `x_0, …,
   x_{m−1}`; a compression is `[1]`, then the pairs of its `D` left inputs and of its `D`
   right inputs; a Merkle level is `[2]`, then the pairs of its `D` sibling elements and of
   its bit (its other input is the digest of the call before it).

A wire is a pair of elements:

| Wire | Pair |
|---|---|
| the constant `c` | `[0, c]` |
| public value `i`, from `0` (entry `1 + i` of `z`) | `[1, i]` |
| variable `j`, from `0` (entry `ℓ + j` of `z`) | `[2, j]` |
| element `e` of the digest of hash call `m`, calls numbered from `0` in schedule order | `[3, D·m + e]` |

A gate *reads* `w_u` if `q_u ≠ 0`, and `w0` and `w1` also if `q_m ≠ 0`; the pair of a slot
that the gate does not read is `[0, 0]`. Nothing follows item 7. Every length is fixed by
the elements before it, so the string is read in one way, and the system of §14.6 is a
function of it.

The string records the gates, the hash calls and their order as the statement's circuit
declares them. The constraints of §6.5, §7.5 and §8.5 do not fix that choice: two circuits
of one statement that differ in it have different digests.

*Separation from A, B and A2.* For one statement and suite, the four provers absorb the
same items 1 and 2. The element after item 2 is `13` in A (its item 3 is a list of 13
elements), `|b|` in B (24 or 25), `21` in A2 and `20` in C, so the first duplex that
absorbs the differing element has different inputs in C than in the others, and no C
transcript equals one of theirs. C's protocol string is distinct from every statement
identifier, suite name and protocol string of B and A2.

### 14.3 Commitments

C commits one Merkle tree per stage and nothing else: the constraint system is public and
the verifier reads it, so C has no preprocessed tree and no public root. Every tree is
private and salted.

- **Leaves.** Stage `i`'s tree has `m_i` leaves. Leaf `x` (`0 ≤ x < m_i`) is the
  proof-leaf sponge of §1.5 (capacity `[len, tag(PROOF_LEAF_V1)]`) over, in this order:
  the column `f_i(x)`, that is the value at `x` of each of the `2^{k_i}` rows in row order
  (stage 1: one base element per row; a later stage: the `k` coordinates of an `EF`
  element per row, in the basis order of §12.2); then, at `i = n` only, the `k`
  coordinates of the base-case mask row's value `g(x)`; then the leaf's `SALT_ELEMS` salt
  elements.
- **Points.** Row `b`'s value at `x` is the value at the `x`-th point of `L_i` of that
  row's polynomial (*The stage layout*, §14.6). `L_i = s·⟨ω_i⟩` with `ω_i` of order `m_i =
  2^{log_m_i}` and `s` the multiplicative generator of `F` (`F::GENERATOR`), in natural
  order: point `x` is `s·ω_i^x`. Every domain lies in the base field, whatever `EF`.
- **Nodes, cap, multi-opening.** Exactly §12.3's: nodes by the 2-to-1 compression of §1.5,
  the commitment the cap of height `c' = min(c, log2 m_i)`, and a multi-opening the sorted
  deduplicated leaves (contents then salt) followed by the minimal sibling set, level by
  level, the verifier recomputing the path set and comparing with the cap.

A leaf is a whole column, so a stage's query count `t_i` is also its number of opened
leaves, and the leaf arity of §12.3 does not arise: C never opens a coset of rows.

*The base-case mask.* The mask row `g` is sent together with the last oracle and committed
in the same tree, as one more row of leaf `x`. CFW allows it (§11, *Security*: sending `g`
with `f_n` leaves both analyses unchanged, since `g` is sampled independently of every
earlier message and is fixed before `γ_⋆`). The verifier never reads `g(x)` from the
proof: it recomputes it from the base-case equation and hashes it into the leaf, so `g`
costs no proof byte beyond the leaf it shares (§14.6, *The base case*).

### 14.4 Proof encoding

§12.4 applies verbatim, with C's message list (§14.6, *Protocol order*): base elements
little-endian at a fixed width with `[x] ≥ p` rejected, an `EF` element its `k`
coordinates in the basis order of §12.2, a digest its `D` elements, a cap exactly `2^{c'}`
digests, a proof-of-work witness one base element present at every site even at 0 bits
(where it must be `0`): `3n + 1 + k_1 + … + k_n` witnesses in all, each `pow_fold` witness
just after the two coefficients of its round. The only LEB128 lengths are, in each
multi-opening, the number of opened leaves and the number of sibling digests, each just
before the list it counts; every other length is fixed by the configuration and the
constraint system. The decoder rejects
a non-minimal length, trailing bytes, more opened leaves than `t_i` and more siblings than
`t_i·(log2 m_i − c')`; a verifier decodes the whole proof before absorbing anything, and
once it has sampled the query positions it rejects unless each encoded count equals the
count those positions give.

### 14.5 Randomness of an attempt

The attempt root is the hedge stream of §1.5 (*RNG hedge*), over `binding ‖ [a] ‖ public
values ‖ witness ‖ bytes_to_elems(e)` as there, with C's binding (§14.2, items 1–5 and the
protocol string) and C's public values. The root is used only to fork bulk generators
(§1.5, *Bulk randomness*), each seeded with the next 32 bytes of the root's `fill_bytes`,
in this order:

1. the reduction's masks: the inner masks `ξ̄`, then the outer mask `ξ`;
2. for `i = 1, …, n`: stage `i`'s mask tuple `σ_i` and its seeds;
3. for `i = 1, …, n − 1`: stage `i`'s code-switch pad;
4. the base-case mask row `g`;
5. the Merkle salts.

That is `2n + 2` generators per attempt, one per purpose and stage, each serving its
purpose only, in the draw order of §14.6 (*Randomness*). The per-attempt count of §1.5's
computational terms is therefore `2n + 2` for C. A restart is a new attempt (counter `a +
1`, fresh `e`), so every fork is fresh: no mask, seed or pad is ever shared between two
stages or between an attempt and its restart. The choice between counter-mode Poseidon2
and ChaCha12 is a prover setting per suite, not bound, as in A and B.

### 14.6 Protocol and zero knowledge

**Notation.** `F` is the base field and `EF` the extension of degree `k` (§12.2), with
basis `θ_0 = 1, θ_1, …, θ_{k−1}`. The challenge set is all of `EF`, which is a strong
sampling set containing `{0, 1}`. `ℓ = 2^log_witness` is the half-length of the constraint
system's vector `z` (so `z` has `2ℓ` entries and the sumcheck of the reduction has
`log_witness + 1` variables); `ℓ_i`, `a_i`, `p_i`, `t_i` and `m_i` are stage `i`'s
main-block, auxiliary-block, mask, seed and domain lengths, and `ℓ = 2^{k_1}·ℓ_1`.
`eq(x, y) = Π_u (x_u·y_u + (1 − x_u)·(1 − y_u))`, `ev(w, X) = Σ_j
w_j·X^j`, and `Fold(f, γ)` is CFW's interleaved fold (Definition 3.32): `Fold(f,
γ)_c(x) = Σ_b f_{(b,c)}(x)·eq(b, γ)`, folding the leading bits of the row index.

**Binary indices.** There are two kinds.

- The row of an oracle, and a position within one half of `z`: `b = (b_1, …, b_j)` stands
  for the integer `Σ_{u=1}^{j} b_u·2^{j−u}`, so `b_1` is the most significant bit.
  `bits(i)` is the tuple of `log_witness` bits of a position `i < ℓ`.
- An entry of `z`, and a row or a column of the matrices `A`, `B`, `C`, all of which have
  `2ℓ` values: `b = (b_1, …, b_{log_witness+1})` stands for

  `idx(b) = b_{log_witness+1}·ℓ + Σ_{u=1}^{log_witness} b_u·2^{log_witness−u}`.

  This is CFW's convention (§12, *Notation*): the *last* coordinate selects the half, `0`
  the input half `(1, publics, 0, …)` and `1` the witness half `(variables, 0, …)`, and the
  first `log_witness` coordinates are the position within the half. The last coordinate is
  thus the most significant bit of the index, and `b_1` the most significant bit of the
  position. For `i < ℓ`, `idx(bits(i), 0) = i` and `idx(bits(i), 1) = ℓ + i`.

#### The construction, step by step against CFW

| CFW (ePrint 2026/391) | C (this subsection) |
|---|---|
| Definition 12.1, R1CS over a ring, `ℓ = n_0`, `z = (v, w)`, matrices of size `2ℓ` | *The constraint system*, with `z = (1, publics, 0…; variables, 0…)` |
| Theorem 12.2, `d_R1CS ≥ 6`, outer mask length `(log ℓ + 2)(d_R1CS − 1)`, auxiliary part `a ≥ 3 + ℓzk_out` | `d_r1cs = 6`, `ℓzk_out = 5·(log_witness + 2)`, auxiliary block `2^{k_1}·a_1 ≥ k·(3 + ℓzk_out)` base coordinates (*The first oracle*) |
| Construction 12.3, items 1–8 | *The reduction* |
| Construction 11.1, layout and Equation (10), with `a_1 = 0` | *The stage layout*, with `a_1 > 0` and `p_1 = 2k`: *The first oracle* |
| Construction 11.1, items 1–3 | *The stages*, steps a–c |
| Construction 11.1, item 4 (code switch, out-of-domain, in-domain, batching) | *The stages*, step d |
| Construction 11.1, item 5, and Construction 7.2 | *The base case* |
| §11, Reed–Solomon codes: `ev(r, X) + s_0·X^t + s_1·X^{t+1} + X^{t+2}·ev(w, X)`, seeds `r_i = t_i` | *The stage layout*; stage 1 over `F` with `2k` mask coordinates (*The first oracle*) |
| §11, *Merkle commitments*, and Appendix B: `t_i + 1` seed coordinates, unsalted leaves | not used: `t_i` seed coordinates, salted leaves (§14.3) |
| Lemma 3.29, a `t`-query perfect zero-knowledge encoding with spare coordinates | the row encodings of every stage |
| Definition 6.1 and Lemma 6.2, the mask polynomial and its uniform transcripts | the reduction's `ξ` and every stage's `σ_i` |
| Lemma 9.4, a private zero-evader by a uniform pad | the code switch's pad and out-of-domain answer |
| Theorem 9.12 (stages `i < n`), Theorem 8.1 (stage `n`), Theorem 4.7 (composition) | *Zero knowledge* |
| Theorem 10.2 and §10.1, the stand-alone instantiation with `a_1 = 0` | not followed: C's first oracle carries the reduction's masks |
| Theorems 12.2, 10.2, 8.1, 9.12 round-by-round errors; Corollary 2 | the security calculator |

#### The constraint system (normative)

The circuits of §§6–8 are compiled a second time, from the same recorded gates, byte checks
and hash calls as the AIR, into three square matrices `A`, `B`, `C` of size `2ℓ` over `F`
and the vector

`z = (1, publics, 0, …, 0 ; variables, 0, …, 0)`

of two halves of `ℓ = 2^log_witness` elements; the system holds iff `Az ∘ Bz = Cz`.
`log_witness` is the least exponent with `2^log_witness` at least the number of variables,
the number of public values plus one, and half the number of rows. Rows after the last
constraint are zero.

A wire is a linear form of `z`: a public value, a constant (a multiple of `z_0`), one
variable, or a digest element, which like every permutation state is a sum of earlier
forms — linear layers, round constants, absorptions, the sponge's capacity and Jive's
feed-forward cost no row and no variable, and every use of a wire reads the same form, so
no copy equality needs a row. A wire nothing reads is no variable.

*Variables*, in this order: the witness and hint wires that are read, in declaration
order; eight bits per byte check, least significant first, in declaration order; then the
cells of the hash calls in schedule order — for a Merkle level its `D` left inputs, then,
permutation by permutation, the cells of each S-box (`x²`, `y` for `α = 3`; `x²`, `x³`,
`x⁶`, `y` for `α = 7`, the inverse S-boxes checked forwards, the last cell always the
S-box output).

*Rows*, in this order, written `A · B = C`: the gates and byte checks in declaration order
— a gate is `q_m·w0 · w1 = −(Σ_u q_u·w_u + q_c)`, with the `A` and `B` rows zero when
`q_m = 0`; a byte check of `w` is `b_u · b_u = b_u` for its eight bits and then `0 · 0 = w
− Σ_u 2^u·b_u` — then the hash calls in schedule order: a Merkle level first `bit · bit =
bit` and then, for `u < D`, `bit · (sibling_u − acc_u) = l_u − acc_u` with `acc` the
previous call's digest, the compression's inputs being `l` and `r_u = acc_u + sibling_u −
l_u`; then each permutation, S-box by S-box.

Item 4 of the binding digests the system through its *R1CS digest serialization* (§14.2),
of which it is a function.

#### The first oracle (normative)

CFW's reduction outputs a message with an auxiliary part, while the first stage of
Construction 11.1 is written with `a_1 = 0` and no claim on an auxiliary block. The two
are joined at Theorem 10.2, which already carries an auxiliary linear form `sl_a` on
`2^{k_1}·a_1` coordinates; §11 sets `a_1 = 0` only because there the input oracle is a
plain encoding of a witness. C takes `a_1 > 0`, and the reduction's output relation and
the first stage's input relation are then the same constrained-code relation (CFW
Definition 5.7) on the same oracle, with the same message and the same randomness. The
layout equations of §11 and Theorem 10.2 hold for every `a_1`; nothing in Construction
6.4, Theorem 9.12 or Theorem 8.1 assumes `a_1 = 0`, and the stage claim of Equation 11
carries `⟨d_i, v_i⟩` at every stage. The only consequences are that the recurrence for the
later auxiliary blocks starts from `a_1 > 0` and that stage 1's claim has a `d_1`.

**The message.** The first oracle encodes `2^{k_1}` rows. Its message, flat, is the main
block followed by the auxiliary block:

- the main block is the witness half of `z`: the `num_witness` variables, then zeros, `ℓ =
  2^{k_1}·ℓ_1` coordinates in all;
- the auxiliary block is `2^{k_1}·a_1` coordinates: first the three inner masks `ξ̄_A`,
  `ξ̄_B`, `ξ̄_C`, then the outer mask `ξ`, then zeros.

The masks are elements of `EF` and the oracle holds base elements, so each is written as
its `k` coordinates in the basis `θ_0, …, θ_{k−1}`: `3k` coordinates for `ξ̄` and `k·ℓzk_out`
for `ξ`, where `ℓzk_out = (log_witness + 2)·(d_r1cs − 1) = 5·(log_witness + 2)`. The outer
mask is indexed by pairs `(u, e)` with `u ∈ {0, …, log_witness + 1}` and `e ∈ {0, …, 4}`,
in lexicographic order of `(u, e)`, each entry its `k` coordinates. So the auxiliary block
must satisfy

`2^{k_1}·a_1 ≥ k·(3 + 5·(log_witness + 2)) = k·(5·log_witness + 13)`,

and a configuration with a smaller `a_1` is refused. Row `b ∈ {0,1}^{k_1}` holds the main
coordinates `[b·ℓ_1, (b+1)·ℓ_1)` and the auxiliary coordinates `[b·a_1, (b+1)·a_1)`, in
binary order of `b` (CFW Definition 3.31); the leading `k_1` bits of a position in the
witness half are therefore its row.

**The randomness, and why a stage-1 mask is `2k` coordinates.** The encoding randomness of
the first oracle is the mask tuple `σ_1 ∈ (EF^2)^{k_1+1}` and the seeds. Row `b`'s mask is
`s_b = (ŝ_0(b), ŝ_1(b)) ∈ EF^2`, where `ŝ_e(X_1, …, X_{k_1}) = Σ_{j=0}^{k_1}
σ_{1,j,e}·X_{j+1}···X_{k_1}` (CFW Definition 6.1 with `d_s = 3`, `d_M = 1`), and row `b`'s
seed is `r_b ∈ F^{t_1}`. The masks must be `EF` elements: stage 1's sumcheck sends `EF`
round polynomials, and the mask polynomial `U_1 = ŝ_0 + ŝ_1·(X_1 + … + X_{k_1})` is what
hides them. A row holds base elements, so each of the two mask coordinates is again
written as its `k` coordinates: **a stage-1 row has `p_1 = 2k` mask slots**, not the two of
the one-line Reed–Solomon layout of §11, which counts one slot per `EF` coordinate. For a
later stage `p_i = 2`, as in §11, because those rows hold `EF` elements.

**The row encoding.** Row `b`'s polynomial is

`ev(r_b, X) + Σ_{u<2} Σ_{j<k} s_{b,u,j}·X^{t_1 + u·k + j} + X^{t_1 + 2k}·ev(msg_b, X)`,

where `s_{b,u,j}` is the `j`-th coordinate of `s_{b,u}` and `msg_b` is row `b`'s message
(its `ℓ_1` main coordinates then its `a_1` auxiliary ones). All coefficients are in `F`.
The row's codeword is its values on `L_1`, so the stage-1 code `RS_1` is `RS[F, L_1, ℓ_1
+ a_1 + 2k + t_1]` and the first oracle is its `2^{k_1}`-interleaving. By CFW Lemma 3.29 this is a
`t_1`-query perfect zero-knowledge encoding of message length `ℓ_1 + a_1 + 2k` with
randomness `t_1`, hence (Definition 3.25) a `t_1`-query perfect zero-knowledge encoding
with `2k` spare coordinates.

**The base field, and what the extension is for.** CFW states its theorems with one ring
for the witness, the masks and the challenges. C instead commits the witness over `F` and
draws every challenge from `EF`: taken literally, a single ring would put every witness
element in `EF`, multiply the first oracle by `k`, and make the circuits owe extra
constraints that their inputs lie in `F`. Everything after the first oracle is CFW as
written, over `EF`. Three points carry the difference, and **this step is C's own, not
CFW's**; the text below states each, and C claims no more than this.

1. *The code.* Let `RS_1^EF = RS[EF, L_1, ℓ_1 + a_1 + 2k + t_1]` be the same code with
   coefficients in `EF`; `L_1 ⊆ F`, so `RS_1` is exactly the set of base-field codewords
   of `RS_1^EF`, both have minimum relative distance `δ_1 = 1 − (ℓ_1 + a_1 + 2k + t_1 −
   1)/m_1`, and the encoding, whose generating matrix has entries in `F`, extends from one
   to the other. The analysis of the whole protocol is read over `EF` with `RS_1^EF` in
   place of `RS_1`.
2. *Soundness.* The committed word is a word of base elements: §14.4's decoder accepts no
   other, and §14.3's leaf holds one base element per row of stage 1. Every proximity
   parameter the calculator may use lies below `δ_1`, and every `RS_1^EF`-codeword at
   relative distance *less than* `δ_1` from a base-field word is itself a base-field
   codeword, so the extracted message is a base-field witness. A witness
   element outside `F` is therefore never accepted through the first oracle.
3. *Zero knowledge.* The masks are uniform over `EF` precisely because their base
   coordinates are drawn uniformly over `F`, and the queried answers of the first oracle
   are uniform over `F` by Lemma 3.29 over `F`, which is what a simulator produces.

#### The stage layout (normative)

There are `n ≥ 1` stages. Stage `i` has folding parameter `k_i ≥ 1`, main block `ℓ_i`,
auxiliary block `a_i`, mask length `p_i`, seed length `t_i`, domain `L_i` of `m_i =
2^{log_m_i}` points, and query count `t_i`. The lengths are

- `p_1 = 2k` and `p_i = 2` for `2 ≤ i ≤ n`;
- `ℓ = 2^{k_1}·ℓ_1` and `ℓ_i = 2^{k_{i+1}}·ℓ_{i+1}` for `i < n`, so `ℓ_n = 2^{log_witness −
  (k_1 + … + k_n)} ≥ 1`;
- `a_1` from the configuration, and for `i < n`

  `a_{i+1} = ⌈(a_i + p_i + t_i + 1) / 2^{k_{i+1}}⌉`,
  `r_ood,i = 2^{k_{i+1}}·a_{i+1} − (a_i + p_i + t_i) ≥ 1`,

  which is CFW's Equation 10, `a_i + p_i + t_i + r_ood,i = 2^{k_{i+1}}·a_{i+1}`, with its
  §11 rounding and with `p_1 = 2k` in place of `p`;
- the row degree bound is `deg_i = ℓ_i + a_i + p_i + t_i`, and `m_i ≥ deg_i`.

Stage `i`'s code is `RS[F, L_i, deg_i]` for `i = 1` and `RS[EF, L_i, deg_i]` for `i ≥ 2`,
and the oracle is its `2^{k_i}`-interleaving. A row with message `msg_b` (main then
auxiliary), mask slots `s_b` and seed `r_b` is the values on `L_i` of

`ev(r_b, X) + Σ_{j<p_i} s_{b,j}·X^{t_i + j} + X^{t_i + p_i}·ev(msg_b, X)`.

Seeds have `t_i` coordinates, one per query, not `t_i + 1`: C salts its Merkle leaves
(§14.3) by the rule of §1.5, so the extra seed coordinate and the unsalted leaves of CFW
§11 (*Merkle commitments*) and Appendix B are not used, and no claim of this section rests
on Lemma B.1 or Lemma B.2. The alternative would save about one salt per query and would
need its residual-entropy bound redone for a base-field first oracle, where a column
carries `k` times less entropy per row than over `EF`.

**The claim.** Stage `i` enters with `μ_i = ⟨c_i, f_i⟩ + ⟨d_i, v_i⟩ ∈ EF`, where `f_i` is
the flat main message (`2^{k_i}·ℓ_i` coordinates), `v_i` the flat auxiliary message
(`2^{k_i}·a_i`), and `c_i`, `d_i` are coefficient vectors over `EF` that both parties
maintain. The reduction supplies `μ_1`, `c_1` and `d_1`.

#### The reduction (normative)

CFW Construction 12.3 with `d_r1cs = 6`, `R = EF`, `M = EF`, `m = (1)`, the challenge set
`EF`, and the zero-evader `ze(ρ) = (1, ρ, ρ², ρ³)`, whose coordinates are indexed `A`, `B`,
`C`, `s`. Write `nvar = log_witness + 1` for the number of sumcheck variables and `α = (α_1,
…, α_nvar)` for the challenge vector.

1. The prover samples the inner masks `ξ̄_A, ξ̄_B, ξ̄_C ← EF` and the outer mask `ξ ←
   EF^{ℓzk_out}`, builds the first oracle's message and randomness (*The first oracle*),
   and sends the oracle's cap and

   `µ̃ = Σ_{b ∈ {0,1}^nvar} U^ξ(b) ∈ EF`,

   where `U^ξ = Σ_{e=0}^{4} ŝ_e·pow_e`, `ŝ_e(X_1, …, X_nvar) = Σ_{u=0}^{nvar} ξ_{u,e}·X_{u+1}···X_nvar`,
   `pow_0 = 1` and `pow_e(X) = X_1^e + … + X_nvar^e`.
2. After a proof of work of `pow_zero` bits (§1.5) the verifier samples `ε ← EF` and then
   `β_1, …, β_nvar ← EF`.
3. For `j = 1, …, nvar`: the prover sends the coefficients of `ĥ_j ∈ EF[X]_{<6}` of degrees
   `0, 2, 3, 4, 5`, in that order; the verifier *defines* the coefficient of degree 1 by
   `ĥ_j(0) + ĥ_j(1) = ĥ_{j−1}(α_{j−1})` (for `j = 1`, by `ĥ_1(0) + ĥ_1(1) = µ̃`), so the
   round's check is consumed and rejects nothing. It then samples `α_j ← EF`,
   and for `j = nvar` it resamples while the value is `0` or `1`, at most 8 draws in all
   (*Restarts*). In the honest case

   `ĥ_j(X) = Σ_{a ∈ {0,1}^{nvar−j}} ( U^ξ(α_{<j}, X, a) + ε·ĝ(α_{<j}, X, a)·eq(β, (α_{<j}, X, a)) )`,

   with `ĝ = F̂_A·F̂_B − F̂_C`, `F̂_M(X) = Σ_{b ∈ {0,1}^nvar} f̂_M(X, b)·f̂_z(b) + ξ̄_M·(X_nvar² −
   X_nvar)`. Here `f̂_M(X, Y)`, for `M ∈ {A, B, C}`, is the multilinear polynomial in `2·nvar`
   variables with `f̂_M(a, b) = M[idx(a), idx(b)]` for `a, b ∈ {0,1}^nvar` (row, then
   column), and `f̂_z` the one in `nvar` variables with `f̂_z(b) = z[idx(b)]`, that is

   `f̂_z(X_1, …, X_nvar) = f̂_v(X_1, …, X_{log_witness})·(1 − X_nvar) + f̂_w(X_1, …,
   X_{log_witness})·X_nvar`,

   with `f̂_v` and `f̂_w` the multilinear extensions of the input half `v = (1, publics, 0,
   …)` and of the witness half `w = (variables, 0, …)`: `f̂_v(bits(i)) = z[i]` and
   `f̂_w(bits(i)) = z[ℓ + i]` for `i < ℓ`. Each `ĥ_j` has degree at most 5, so `d_r1cs = 6`
   leaves the mask a free coefficient in every round.
4. The prover sends `v_A, v_B, v_C ∈ EF` (`v_M = F̂_M(α)` honestly). The verifier computes
   `u_M = Σ_{b ∈ {0,1}^{log_witness}} f̂_M(α, b, 0)·f̂_v(b)`, the columns of the input half,
   from the matrices and the public values alone.
5. After a proof of work of `pow_batch` bits the verifier samples `ρ ← EF`. Both parties set

   `μ_1 = Σ_M ze(ρ)_M·(v_M − u_M) + ze(ρ)_s·( ĥ_nvar(α_nvar) − ε·(v_A·v_B − v_C)·eq(β, α) )`,

   `c_1[j] = Σ_M ze(ρ)_M·f̂_M(α, bits(j), 1)` for `j < ℓ`, the columns of the witness half
   (column `ℓ + j` of the matrices for variable `j`), and `d_1` on the auxiliary
   block: `d_1` is `ze(ρ)_M·(α_nvar² − α_nvar)·θ_j` at the `j`-th base coordinate of `ξ̄_M`,
   `ze(ρ)_s·pow_e(α)·α_{u+1}···α_nvar·θ_j` at the `j`-th base coordinate of `ξ_{u,e}`, and
   zero on the padding.

Both `c_1` and the values `u_M` are the row-weighted transposes of the matrices at the
weights `eq(α, ·)`: let `λ ∈ EF^{2ℓ}` have the entry `eq(α, a)` at the row `idx(a)`, for `a ∈
{0,1}^nvar`. The vector `τ = Σ_M ze(ρ)_M·(Mᵀ·λ)`, in the order of `z`, has `τ[idx(b)] = Σ_M
ze(ρ)_M·f̂_M(α, b)`. So `c_1[j] = τ[ℓ + j]` is its second half, the witness half, and
`Σ_M ze(ρ)_M·u_M = Σ_{i<ℓ} τ[i]·z[i]` is the inner product of its first half with `(1,
publics, 0, …)`. This is the one place where the verifier reads the whole
constraint system; its cost is linear in the number of nonzero entries.

The last challenge `α_nvar` is never `0` or `1`. There the inner masks would vanish (`α_nvar² −
α_nvar = 0`), `v_M` would be the unmasked `Σ_b f̂_M(α, b)·f̂_z(b)`, and the witness would leak
(CFW's value claim needs `α_nvar² − α_nvar` invertible).

#### The stages (normative)

For `i = 1, …, n`, CFW Construction 11.1 with `d_s = 3`, `t_ood,i = 1` and the challenge
set `EF`. Write `Γ_i = γ_{i,1} + … + γ_{i,k_i}` and let `slU_i` be the coefficient vector
of the mask part of the claim: at stage 1 `slU_1 = (θ_0, …, θ_{k−1}, θ_0·Γ_1, …,
θ_{k−1}·Γ_1)`, one coefficient per mask slot in the order of the slots (the `k` coordinates
of `s_{b,0}`, then those of `s_{b,1}`), and `slU_i = (1, Γ_i)` at a later stage. (At stage 1
the fold of the `2k` base mask coordinates determines the fold of the two `EF` mask
coordinates, each as the same `θ`-combination, which is how the `EF` form `(1, Γ_1)` becomes
this one.)

a. **Mask sum.** The prover sends `µ̃_i = Σ_{b ∈ {0,1}^{k_i}} U_i(b) ∈ EF`, where `U_i =
   ŝ_{i,0} + ŝ_{i,1}·(X_1 + … + X_{k_i})` is the mask polynomial of `σ_i`.
b. **Batching randomness.** The verifier samples `ε_i ← EF`.
c. **Sumcheck.** For `j = 1, …, k_i` the prover sends the constant and quadratic
   coefficients of the round polynomial, in that order, and the verifier recovers the
   linear one from `ĥ_{i,j}(0) + ĥ_{i,j}(1) = ĥ_{i,j−1}(γ_{i,j−1})` (for `j = 1`, from
   `µ̃_i + μ_i·ε_i`); after a proof of work of `pow_fold` bits it then samples `γ_{i,j} ←
   EF`. Every round of every stage, the last included, has this proof of work. The
   polynomial summed is

   `H_i(X) = U_i(X) + ( ⟨c_i(X, ·), f_i(X, ·)⟩ + ⟨d_i(X, ·), v_i(X, ·)⟩ )·ε_i`,

   of degree at most two per variable. Let `μ'_i = ĥ_{i,k_i}(γ_{i,k_i})` and let `f̄_i`,
   `v̄_i`, `s̄_i`, `r̄_i` be the folds of the main message, the auxiliary message, the masks
   and the seeds through `γ_i`; `c'_i[j] = ε_i·Σ_b c_i[(b, j)]·eq(b, γ_i)` and likewise
   `d'_i`, so that `μ'_i = ⟨c'_i, f̄_i⟩ + ⟨d'_i, v̄_i⟩ + ⟨slU_i, s̄_i⟩`.
d. **Code switch**, if `i < n`. The prover samples a pad `pad_i ← EF^{r_ood,i}` and forms
   the next oracle's message

   `f_{i+1} = f̄_i`  (`ℓ_i` coordinates),
   `v_{i+1} = (v̄_i, s̄_i, r̄_i, pad_i)`  (`a_i + p_i + t_i + r_ood,i = 2^{k_{i+1}}·a_{i+1}`),

   arranged into the main and auxiliary blocks of `2^{k_{i+1}}` rows in binary order,
   samples a fresh `σ_{i+1} ∈ (EF^2)^{k_{i+1}+1}` and fresh seeds, and sends the cap of
   oracle `i + 1` (which also carries the mask row `g` when `i + 1 = n`). Then:

   - *Out of domain.* After a proof of work of `pow_ood` bits the verifier samples `z_i ←
     EF` and `β_i ← EF^{r_ood,i}`, resampling `β_i` while it is zero (at most 8 draws). The
     prover sends

     `y_i = ev(f_{i+1}, z_i) + z_i^{ℓ_i}·ev((v̄_i, s̄_i, r̄_i), z_i) + ⟨β_i, pad_i⟩ ∈ EF`.

     This is CFW's zero-evader of §11, `(r_ood,i, 0)`-private by Lemma 9.4: the pad makes
     `y_i` uniform and independent of the rest and nothing is divided by a vanishing
     polynomial, so `z_i` needs no exclusion (§12.8 needs one, and §12.9 keeps its rule).
   - *In domain.* After a proof of work of `pow_query` bits the verifier samples `t_i`
     indices `x_1, …, x_{t_i}` in `[m_i]`, independently and with replacement, each a bit
     sample of `log_m_i` bits (§1.5). A query at `x` opens the leaf holding the column `f_i(x)`,
     which the verifier folds to `f̄_i(x) = Σ_b f_i(x)_b·eq(b, γ_i)`.
   - *Batching.* After a proof of work of `pow_batch` bits the verifier samples `ρ_i ← EF`
     and sets `ν = (1, ρ_i, …, ρ_i^{t_i+1})`. With the three families of linear forms on the message
     `(f_{i+1}, v_{i+1})` of the next oracle —

     the sumcheck form, `c'_i` on `f_{i+1}` and `(d'_i, slU_i, 0^{t_i}, 0^{r_ood,i})` on
     `v_{i+1}`, with target `μ'_i`;
     the out-of-domain form, `z_i^j` on `f_{i+1}[j]`, `z_i^{ℓ_i+j}` on `v_{i+1}[j]` for `j
     < a_i + p_i + t_i` and `β_i[j]` on the pad, with target `y_i`;
     and, for each sampled index `x`, with `h = s·ω_i^x` the point of `L_i` it names
     (§14.3), the consistency form `h^{t_i+p_i+j}` on `f_{i+1}[j]`, `h^{t_i+p_i+ℓ_i+j}` on
     the `v̄_i` part, `h^{t_i+j}` on the `s̄_i` part, `h^j` on the `r̄_i` part and `0` on the
     pad, with target `f̄_i(x)`, which states that `f̄_i(x)` is the stage-`i` encoding of `(f_{i+1}, v̄_i)` with `(s̄_i, r̄_i)` at `x` —

     both parties take the `ν`-combination of the three families, in that order, giving
     `c_{i+1}`, `d_{i+1}` and `μ_{i+1}` for the next stage.

#### The base case (normative)

At `i = n`, after step c, CFW Construction 11.1 item 5 with Construction 7.2. The mask row
`g` was sent with oracle `n` (with oracle 1 when `n = 1`): it is one more codeword of
stage `n`'s code read over `EF`, in the row layout of *The stage layout*, of message `(f_⋆,
v_⋆)` and randomness `(s_⋆, r_⋆)`, all four uniform over `EF`. For `n ≥ 2` that is stage
`n`'s own code. At `n = 1` it is `RS_1^EF` (*The first oracle*, point 1): the rows of the
first oracle hold base elements, the mask row `EF` elements. The prover sends

`μ_⋆ = ⟨c'_n, f_⋆⟩ + ⟨d'_n, v_⋆⟩ + ⟨slU_n, s_⋆⟩`,

after a proof of work of `pow_batch` bits the verifier samples `γ_⋆ ← EF`, and the prover
discloses

`(f*, v*, s*, r*) = (f_⋆, v_⋆, s_⋆, r_⋆) + (f̄_n, v̄_n, s̄_n, r̄_n)·γ_⋆`,

that is `ℓ_n + a_n + p_n + t_n` elements of `EF`. After a proof of work of `pow_query` bits
the verifier samples `t_n` indices in `[m_n]` as in a code switch, and checks

`⟨c'_n, f*⟩ + ⟨d'_n, v*⟩ + ⟨slU_n, s*⟩ = μ_⋆ + μ'_n·γ_⋆`

and, at each sampled `x`, that the leaf opens correctly with `g(x)` taken to be

`g(x) = Enc_n((f*, v*), (s*, r*))(x) − f̄_n(x)·γ_⋆`,

`Enc_n` being the row encoding of stage `n`, over `EF`, at the `x`-th point of `L_n` and
`f̄_n(x)` the fold of the opened column. The mask row is thus authenticated rather than
transmitted. The verifier evaluates the encoding only at the `t_n` sampled points.

#### Protocol order (normative)

Every value below is absorbed in the duplex of §1.5 in this order, and every challenge is
sampled after every earlier prover message, so each depends on all of them. An opened
Merkle leaf is not absorbed: it is determined by the cap, which is absorbed, and by the
query indices, and the verifier authenticates it.

1. The binding (§14.2), then the public values.
2. The cap of oracle 1 — which also carries the mask row `g` when `n = 1`.
3. `µ̃`.
4. The `pow_zero` witness; then `ε`, then `β_1, …, β_nvar`.
5. For `j = 1, …, nvar`: the five coefficients of `ĥ_j`, then `α_j` (for `j = nvar`, resampled
   out of `{0, 1}`).
6. `v_A`, `v_B`, `v_C`.
7. The `pow_batch` witness; then `ρ`.
8. For `i = 1, …, n`:
   a. `µ̃_i`; then `ε_i`.
   b. For `j = 1, …, k_i`: the two coefficients of the round polynomial; the `pow_fold`
      witness; then `γ_{i,j}`.
   c. If `i < n`: the cap of oracle `i + 1` (carrying `g` when `i + 1 = n`); the `pow_ood`
      witness, then `z_i` and `β_i`; `y_i`; the `pow_query` witness, then the `t_i` query
      indices; the `pow_batch` witness, then `ρ_i`.
   d. If `i = n`: `μ_⋆`; the `pow_batch` witness, then `γ_⋆`; the `ℓ_n + a_n + p_n + t_n`
      disclosed elements, in the order `f*`, `v*`, `s*`, `r*`; the `pow_query` witness,
      then the `t_n` query indices.

The proof (§14.4) carries, in this order: the cap of oracle 1; `µ̃`; the `pow_zero`
witness; the coefficients of `ĥ_1, …, ĥ_nvar`; `v_A`, `v_B`, `v_C`; the `pow_batch` witness;
then, for each stage `i` in order, `µ̃_i`, its `k_i` rounds in order (each the two
coefficients of the round polynomial, then the round's `pow_fold` witness), and
either (`i < n`) the cap of oracle `i + 1`, the `pow_ood` witness, `y_i`, the `pow_query`
witness, the `pow_batch` witness and the multi-opening of oracle `i`, or (`i = n`) `μ_⋆`,
the `pow_batch` witness, the disclosure, the `pow_query` witness and the multi-opening of
oracle `n`. A proof holds `3n + 1 + k_1 + … + k_n` proof-of-work witnesses, a count the
configuration fixes.

#### Restarts

C restarts an attempt only when a resampling runs out: the last reduction challenge `α_nvar`
drawn in `{0, 1}` eight times in a row, or a zero `β_i` eight times in a row. The
probabilities are `(2/|EF|)^8` and `|EF|^{−8·r_ood,i}`, both far below `2^{−128}`, and
both events are independent of the witness, so they cost no zero knowledge beyond the
abort term. A restart is a new attempt (counter `a + 1`, fresh entropy, all `2n + 2` forks
fresh); after `MAX_ATTEMPTS = 8` rejected attempts the prover returns an error and never
releases a proof of a rejected attempt. A verifier repeats the same resampling rule and
rejects a proof whose transcript needs a ninth draw.

Nothing else restarts: C has no LogUp fingerprint, no `ζ` to keep out of a domain and no
batching challenge whose subfield matters, the randomizer of §12.6 and §13.6 having no
counterpart here.

#### Randomness (refines §14.5)

The generators of §14.5 draw, each element the next of its stream:

1. the reduction's masks: `ξ̄_A`, `ξ̄_B`, `ξ̄_C`, then `ξ` in the order `(u, e)` of *The
   first oracle*; each `EF` element as its `k` base coordinates in basis order;
2. stage `i`: `σ_i` in the order `(j, e)` for `j = 0, …, k_i` and `e ∈ {0, 1}`, each as
   its `k` base coordinates at stage 1 and as one `EF` element later; then the seeds row
   by row in binary order of the row, `t_i` elements per row;
3. stage `i`'s pad `pad_i`, in index order;
4. the base-case mask row: `f_⋆`, `v_⋆`, `s_⋆`, `r_⋆`, in that order;
5. the salts, tree by tree in commitment order, within a tree leaf by leaf in index
   order, `SALT_ELEMS` successive elements per leaf.

#### Zero knowledge

C is zero knowledge in every configuration; there is no mode without it.

CFW's argument composes, subject to what C owes itself: stage 1's encoding is over `F` where
these theorems take one ring, and Theorem 12.2 is proven by a sketch (*What is CFW's and
what is C's own*, below). Theorem 12.2 gives the reduction, honest-verifier zero knowledge
with the error of the first oracle's encoding and with fresh output (Definition 4.5);
Theorem 9.12 gives each stage `i < n` and Theorem 8.1 the last; Theorem 4.7 composes them,
adding the errors. With Reed–Solomon codes and Lemma 3.29 every encoding error is zero, so
under that proviso the composite is perfect honest-verifier zero knowledge on fresh inputs.
The reduction's encoding randomness is exactly the first oracle's mask tuple and seeds, drawn uniformly and
used nowhere else, which is what makes its output a fresh input of the first stage. Three
pieces carry the hiding: the outer mask `ξ`, which by Lemma 6.2 makes the reduction's
`(µ̃, ĥ_1, …, ĥ_nvar)` uniform over the consistent transcripts whatever the witness; the inner
masks `ξ̄`, which make `(v_A, v_B, v_C)` uniform because `α_nvar² − α_nvar` is invertible; and
each stage's `σ_i`, which does the same for `(µ̃_i, ĥ_{i,1}, …, ĥ_{i,k_i})`.

*Omitting a coefficient.* The prover sends `d_r1cs − 1` of the `d_r1cs` coefficients of a
reduction round polynomial and two of the three of a stage round polynomial, the verifier
recovering the linear one from the round's own check. CFW states this for Construction
11.1 (§11, *Security*): the check determines that coefficient from the others, so neither
analysis changes. The same holds in the reduction, whose check has the same shape; and the
free parameters of the set of consistent transcripts in Lemma 6.2 are exactly `µ̃` and the
coefficients other than the linear one, so the simulator samples precisely what is sent.

*Accounting.* The salt rule of §12.6 (D4): `⌊SALT_ELEMS·log2 p⌋ ≥ 128 + log2 L`, `L` every
leaf of every tree of one proof, that is `L = m_1 + … + m_n`. The statistical total holds
the salt term and the abort term of *Restarts*; the `2n + 2` bulk generators are the
computational terms of §1.5. C has no leakage budget of the kind §12.6 computes: it has no
masked trace, no quotient and no randomizer, and no committed polynomial is opened at a
verifier-chosen point outside the protocol above.

#### What is CFW's and what is C's own

Everything above is CFW as written, over `EF`, except the following, which this
specification owes a proof of and does not claim from CFW.

- **The base-field first oracle.** Stage 1's code, encoding, oracle and Merkle leaves are
  over `F` while the protocol's ring is `EF` (*The first oracle*, points 1–3): the masks
  written as base coordinates, the extracted codeword shown to be base-field, and the
  queried answers uniform over `F`. CFW's theorems assume one ring throughout. Everything
  from the first fold onwards is `EF` and is CFW's.
- **Salted leaves in place of Appendix B.** Seeds of `t_i` coordinates and salted leaves,
  by the rule of §1.5, rather than CFW's `t_i + 1` coordinates and unsalted leaves.
- **The non-interactive compilation.** The duplex of §1.5, the grinding sites above and
  the restarts turn CFW's honest-verifier zero-knowledge interactive protocol into an
  argument, as for provers A, A2 and B.
- **The joining of the reduction and the first stage** with `a_1 > 0` and a stage-1 claim
  `d_1`, which Theorem 10.2 carries but §11's instantiation sets to zero.

CFW's own proof of the reduction (Theorem 12.2) is a sketch, and this section says so
rather than treating it as complete.

#### Refusals (normative)

At configuration time, before any commitment, in this order: a value of the configuration
list (§14.2) not below `p`; an extension other than GL³, GL⁵ (Goldilocks), KB⁵, KB⁶, KB⁸
(KoalaBear); `d_r1cs ≠ 6`; `d_s ≠ 3`; `n < 1`; `k_i < 1` for some `i`; `k_1 + … + k_n >
log_witness` (which would leave `ℓ_n < 1`); `t_i < 1` for some `i`; a `salt_elems` other
than the suite's `SALT_ELEMS`; a grinding site whose bits `g` give `⌊(p − 1)/2^g⌋ + 1 <
89` (above 24 bits on KoalaBear, 57 on Goldilocks, §12.6); `2^{k_1}·a_1 < k·(5·log_witness
+ 13)`, the reduction's masks not fitting the auxiliary block; `r_ood,i < 1` for some `i <
n`; `m_i < deg_i` for some `i`; `log_m_i` beyond the two-adicity of `F`, and on KoalaBear
`log_m_i > 24` (query indices, §1.5); the salt rule `⌊SALT_ELEMS·log2 p⌋ ≥ 128 + log2(m_1 +
… + m_n)` failing. The calculator (`pq-security`) refuses, of the configurations it can
express, exactly those C refuses; it derives `a_1` and the `log_m_i` itself, so it expresses
only some of them.

*Security level (normative).* A configuration whose composed security is below 128.00 bits,
never rounded up, in the regime it is stated for must not be used. This is not one of the
refusals above: the level depends on the soundness regime, which is no part of the
configuration (§14.2), so the calculator reports it, and neither the prover nor the
verifier checks it. The verifier therefore uses a configuration fixed in advance, never one
taken from a proof or chosen by the prover.

*The calculator's bounds.* The calculator takes one term per coordinate of the
round-by-round errors of Theorems 12.2, 9.12 and 8.1, each credited the grinding of the
site that precedes its challenge in *Protocol order*: the fold entries of stage `i`
(second coordinate, before each `γ_{i,j}`) are credited `pow_fold`, and the mask entry
(first coordinate, before `ε_i`) no site. Write `C_i` for stage `i`'s code over `EF`
(`RS_1^EF` at stage 1, *The first oracle*) and `δ(C_i) = 1 − (deg_i − 1)/m_i`. Two bounds
are not CFW's:

- *Interleaved agreement.* The fold entry of round `j` charges the mutual correlated
  agreement error of `C_i^{≡2^{k_i−j}}`. Jo26 (S. Jo, *Interleaving Stability for Mutual
  Correlated Agreement and Curve Decodability*, ePrint 2026/891, Theorem 4.4 and
  Corollary 4.5) proves that for an `F_q`-additive code and a generator of at most `q`
  seeds the error of every interleaving equals that of the code; its Definition 2.6 is
  CFW's Definition 3.19. Here `q = |EF|`: `γ_{i,j}` is drawn from all of `EF`
  (*Notation*), `C_i` is `EF`-linear, and the fold's `(1 − γ, γ)` has the error of `(1,
  γ)` (CFW, after Definition 3.19). Every round is charged `ϵ_mca(C_i, δ_i)`, not CFW
  Lemma 3.20's `2^{k_i−j}·ϵ_mca(C_i, δ_i)`.
- *Interleaved list size.* Every list size the errors carry is that of an interleaved
  code, `Λ(C_i^{≡K}, δ_i)`. In the proven Johnson regime the calculator bounds it by the
  alphabet-independent Johnson bound (V. Guruswami, *List Decoding of Error-Correcting
  Codes*, LNCS 3282, 2004, Chapter 3), `δ(C_i)/((1 − δ_i)² − (1 − δ(C_i)))`, which reads
  only the relative distance, the same for every `K`, and holds only where `(1 − δ_i)² >
  1 − δ(C_i)`; a configuration outside that range has no proven Johnson level. CFW Lemma
  3.18 is not used. The out-of-domain entry is Lemma 9.1's union bound over the
  `C(⌊Λ⌋, 2)` pairs of a list, with `⌊Λ⌋` computed exactly. A list holds one codeword
  below unique decoding, and in the conjectured regime by its heuristic; the out-of-domain
  entry is then zero.
