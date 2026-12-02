# Classical Error-Correcting Code Bounds and the Perfect `[7, 4, 3]` Hamming Code

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `94B65` (Bounds on codes), `94B05` (Linear codes, general), `94B35` (Decoding), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`323` LOC, `19` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ErrorCorrectingCodesHammingCore.lean`](./ErrorCorrectingCodesHammingCore.lean)

## Summary of Verified Results

Formalizes Hamming metric geometry, classical upper and lower bounds on block codes, and the binary `[7, 4, 3]` perfect Hamming code with an explicit single-error-correcting syndrome decoder:

- **Hamming Geometry & Unique Decoding:** Defines `hammingSphere`, `hammingBall`, `hammingBallVol`, and `HasMinDist`, proving exact sphere and ball cardinalities (`card_hammingSphere`, `card_hammingBall`), strict nearest-neighbor separation (`nearest_neighbor_strict_of_minDist`), unique decoding within radius `t` for minimum distance `2 * t + 1` (`unique_decoding_of_minDist`), and pairwise disjointness of radius-`t` decoding balls (`hammingBall_disjoint_of_minDist`).
- **Classical Coding-Theory Bounds:** Proves the sphere-packing / Hamming upper bound (`hamming_bound`), the Singleton upper bound `C.card ≤ q ^ (n - d + 1)` (`singleton_bound`), the Gilbert–Varshamov greedy-packing existence lower bound (`gilbert_varshamov_bound`) over arbitrary finite alphabets, and the binary Plotkin upper bound `C.card * (2 * d - n) ≤ 2 * d` for `n < 2 * d` (`plotkin_bound`).
- **Binary `[7, 4, 3]` Perfect Hamming Code & Syndrome Decoder:** Establishes the equivalence between minimum distance and minimum nonzero Hamming weight for binary linear codes (`linear_minDist_iff_minWeight`), defines the `3 × 7` binary parity-check matrix `hamming74H`, kernel subspace `hamming74`, and codeword finset `hamming74Finset`, and verifies cardinality `16` (`card_hamming74`), minimum weight and distance `3` with a weight-3 witness (`hamming74_minWeight`, `hamming74_hasMinDist`, `hamming74_exists_weight_three`), exact Hamming-bound perfection (`hamming74_perfect_equality`), and full-space radius-1 ball covering (`hamming74_perfect_covering`). Defines `hamming74Syndrome` and `decodeHamming74`, proving zero syndrome on codewords (`hamming74Syndrome_codeword`), column identification of single-bit errors (`hamming74Syndrome_single_error`), and exact single-error correction (`decodeHamming74_correct`).

## Honest Scope Notice

The Hamming, Singleton, and Gilbert–Varshamov bounds hold over arbitrary finite alphabets, and the Plotkin bound is formalized for binary codes (`Fin n → Bool`). The concrete perfect code and syndrome decoder instantiate the binary `[7, 4, 3]` Hamming code over `ZMod 2`; general `[2^r - 1, 2^r - r - 1, 3]` Hamming families, Golay codes, and Elias–Bassalygo / MacWilliams identities are out of scope for this self-contained core.

## Reproduction

```bash
lake env lean -DwarningAsError=true ErrorCorrectingCodesHammingCore.lean
```
