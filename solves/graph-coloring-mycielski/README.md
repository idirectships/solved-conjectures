# Graph Coloring Bounds, Degeneracy Coloring, and Mycielski's Triangle-Free Construction

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C15` (Coloring of graphs and hypergraphs), `05C69` (Vertex subsets with special properties), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`274` LOC, `18` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`GraphColoringMycielskiCore.lean`](./GraphColoringMycielskiCore.lean)

## Summary of Verified Results

Formalizes fundamental lower and upper chromatic bounds alongside Mycielski's iterative triangle-free graph construction:

- **Clique & Independence Lower Bounds:** Proves clique-number lower bounds (`clique_card_le_of_coloring`, `clique_card_le_chromaticNumber`, `cliqueNum_le_of_colorable`) and independence-number bounds `|V| ≤ k · α(G)` (`colorClass_isIndepSet`, `card_le_mul_indep_of_coloring`, `card_le_mul_indepNum_of_colorable`).
- **Degeneracy & Degree Upper Bounds:** Formalizes greedy coloring along a `d`-degeneracy ordering (`color_prefix`, `colorable_of_isDegenerate`), deducing the `Δ + 1` coloring bound (`colorable_maxDegree_add_one`) and the sharpened `Δ` bound for connected non-regular graphs (`colorable_maxDegree_of_connected_exists_lt`).
- **Mycielski's Construction:** Proves that the Mycielskian preserves triangle-freeness (`mycielski_cliqueFree_three`) and strictly increases the chromatic number (`not_colorable_mycielski`), yielding finite triangle-free graphs with arbitrarily large chromatic number (`exists_triangleFree_not_colorable`).

## Honest Scope Notice

This module proves the connected non-regular `Δ`-coloring bound rather than full Brooks' theorem for regular graphs (`Δ ≥ 3`, non-complete, non-odd-cycle). High-girth graphs of arbitrarily large chromatic number (Erdős's probabilistic construction) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true GraphColoringMycielskiCore.lean
```
