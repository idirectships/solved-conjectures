# Prüfer Bijection, Cayley's Formula, and Multinomial Fixed-Degree Tree Enumeration

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C05` (Trees), `05C30` (Enumeration in graph theory), `05A15` (Exact enumeration problems), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`459` LOC, `26` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PruferTreeBijectionCore.lean`](./PruferTreeBijectionCore.lean)

## Summary of Verified Results

Formalizes the canonical Prüfer correspondence between labeled trees on `Fin (n + 2)` and length-`n` words `Fin n → Fin (n + 2)`:

- **Leaf Deletion & Prüfer Encoding/Decoding:** Establishes tree leaf-deletion invariants (`tree_erase_leaf_isTree`, `degree_leaf`, `degree_off`) and constructs the inverse Prüfer encoding and decoding maps (`pruferDecode_pruferEncode`, `pruferEncode_pruferDecode`).
- **Degree-Multiplicity Identities:** Proves that each vertex `v` appears exactly `deg(v) - 1` times in the Prüfer code (`pruferEncode_count_eq_degree_sub_one`) and is absent if and only if it is a leaf (`pruferEncode_not_mem_iff_degree_eq_one`).
- **Cayley's Formula & Multinomial Degree-Sequence Counts:** Proves Cayley's labeled-tree formula `(n + 2)^n` (`cayley_formula`) and the multinomial enumeration of labeled trees with a prescribed degree sequence (`tree_count_fixed_degree_sequence`, `tree_count_fixed_degree_sequence_div`).

## Honest Scope Notice

This module covers labeled trees on `n + 2 ≥ 2` vertices (`Fin (n + 2)`); degenerate graphs on fewer than 2 vertices are outside scope. Definitions and theorems in the `noncomputable section` use classical decidability for `SimpleGraph.degree` and `Finset` operations.

## Reproduction

```bash
lake env lean -DwarningAsError=true PruferTreeBijectionCore.lean
```
