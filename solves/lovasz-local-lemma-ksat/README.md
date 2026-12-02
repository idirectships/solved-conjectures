# The Lovász Local Lemma on Finite Spaces, Hypergraph Two-Colorability, and k-SAT

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05D40` (Probabilistic methods in extremal combinatorics), `60C05` (Combinatorial probability), `05C65` (Hypergraphs), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`502` LOC, `31` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`LovaszLocalLemmaCore.lean`](./LovaszLocalLemmaCore.lean)

## Summary of Verified Results

Formalizes the asymmetric and symmetric Lovász Local Lemma on finite discrete probability spaces together with Boolean-cube coordinate-support independence and its two classical combinatorial applications:

- **Asymmetric & Symmetric Lovász Local Lemma:** Proves the inductive relative avoidance-probability bound (`asymmetric_lll_relative`, `asymmetric_lll_invariant`), the positive-probability lower bound (`asymmetric_lll_lower_bound`, `asymmetric_lll_exists`), and the symmetric specializations with both the classical `e · p · (d + 1) ≤ 1` (`symmetric_lll_exp`) and elementary `4 · p · d ≤ 1` (`symmetric_lll_four`) criteria.
- **Boolean Cube Coordinate-Support Independence:** Proves that events depending on disjoint coordinate supports under the uniform product distribution on `Fin n → Bool` are mutually independent (`prob_inter_of_disjoint_support`, `mutuallyIndepOutside_of_support`, `exists_avoiding_of_support`).
- **Combinatorial Applications:**
  - **Hypergraph 2-Colorability:** Proves `hypergraph_two_colorable_lll` for `k`-uniform hypergraphs whose edges meet at most `d` other edges whenever `e (d + 1) ≤ 2^{k - 1}`.
  - **Boolean `k`-SAT:** Proves `ksat_satisfiable_lll` for `k`-CNF formulas in which every clause shares a variable with at most `d` other clauses whenever `e (d + 1) ≤ 2^k`.

### Scope Note

This module formalizes the finite-space probabilistic existence proof of the asymmetric and symmetric Lovász Local Lemma and its hypergraph 2-coloring and `k`-SAT consequences. Algorithmic Moser–Tardos resampling, lopsided LLL, and infinite measure-theoretic spaces are outside the scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true LovaszLocalLemmaCore.lean
```
