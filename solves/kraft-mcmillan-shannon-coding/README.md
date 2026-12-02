# Kraft–McMillan Inequalities and Shannon's Noiseless Source Coding Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `94A24` (Coding theorems), `94A29` (Source coding), `94A17` (Measures of information, entropy), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`376` LOC, `21` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`KraftShannonCodingCore.lean`](./KraftShannonCodingCore.lean)

## Summary of Verified Results

Formalizes finite-alphabet variable-length coding inequalities and single-letter noiseless source coding:

- **Kraft & McMillan Inequalities:** Bridges indexed codes with Mathlib's `InformationTheory.IsPrefixFree` API (`kraft_inequality_prefixFree`, `isPrefixFree_isUniquelyDecodable`), proves McMillan's inequality for uniquely decodable codes via the `m`-th power expansion (`mcmillan_power_bound`, `mcmillan_inequality`), and proves the Kraft converse constructing a prefix-free code from any length sequence satisfying `∑ D^{-ℓ_i} ≤ 1` (`kraft_converse_finset`, `kraft_converse`).
- **Shannon Noiseless Source Coding Theorem:** Proves the base-`D` entropy lower bound on expected codeword length from the Kraft sum (`entropyD_le_avgLength_of_kraft`, `shannon_source_coding_lower_bound`), constructs Shannon–Fano prefix-free lengths achieving `< H_D(p) + 1` (`shannon_fano_kraft`, `shannon_source_coding_upper_bound`), and packages both bounds into `shannon_noiseless_source_coding` and its positive-support form `shannon_noiseless_source_coding_on_support`.

## Honest Scope Notice

The Kraft converse (`kraft_converse`) is a classical existence proof by counting available words at each depth rather than a computable algorithm. This module formalizes single-letter symbol coding bounds `H_D(p) ≤ L < H_D(p) + 1`; block-length asymptotic compression (`n → ∞`) and Huffman optimality are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true KraftShannonCodingCore.lean
```
