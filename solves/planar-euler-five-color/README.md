# Combinatorial Core of the Five-Color, Six-Color, and Triangle-Free Four-Color Theorems

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C15` (Coloring of graphs and hypergraphs), `05C10` (Planar graphs; geometric and topological aspects of graph theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`460` LOC, `34` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PlanarFiveColorCore.lean`](./PlanarFiveColorCore.lean)

## Summary of Verified Results

Formalizes the combinatorial Euler-bound, low-degree degeneracy, and Kempe-chain core of graph coloring theorems for finite simple graphs:

- **Euler Edge Bounds & Non-Planarity Obstructions:** Derives `e ≤ 3n - 6` and `e ≤ 2n - 4` from Euler's formula (`euler_edge_bound_of_formula`, `euler_triangle_free_edge_bound_of_formula`), proves existence of a vertex of degree at most `5` under `EulerPlanar` (`exists_degree_le_five`) and at most `3` under `EulerPlanarTriangleFree` (`exists_degree_le_three`), and verifies the classical obstructions `not_eulerPlanar_K5` and `not_eulerPlanarTriangleFree_K33`.
- **Kempe-Chain Swaps:** Defines alternating two-color Kempe-chain swaps and proves validity, endpoint preservation, and color-freeing (`kempeSwap_valid`, `kempeSwap_self`, `kempeSwap_of_not_reachable`, `kempeSwap_of_ne_colors`, `kempe_free_color`).
- **Coloring Theorems:** Proves the 6-color theorem (`six_color_theorem`, `chromaticNumber_le_six`), the triangle-free 4-color theorem (`triangle_free_four_color_theorem`, `chromaticNumber_le_four_of_triangleFree`), and the 5-color theorem under `EulerPlanar` and `NonCrossingKempe` (`five_color_theorem`, `chromaticNumber_le_five`).

## Honest Scope Notice

Planarity is not modeled topologically in this file: neither embeddings into `ℝ²` nor the Jordan curve theorem are formalized here. Instead, planarity is represented by the combinatorial predicates `EulerPlanar G` (every induced subgraph on `n ≥ 3` vertices has at most `3n - 6` edges; strictly weaker than topological planarity), `EulerPlanarTriangleFree G` (at most `2n - 4` edges), and `NonCrossingKempe G` (existence of a fixed neighbor ordering at every degree-5 vertex preventing simultaneous crossing `(0, 2)` and `(1, 3)` Kempe chains). All coloring theorems are conditional on these combinatorial hypotheses.

## Reproduction

```bash
lake env lean -DwarningAsError=true PlanarFiveColorCore.lean
```
