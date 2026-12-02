# Bipartite Matching Duality: Hall–Ore, Kőnig–Egerváry, Regular Edge-Colorings, and Birkhoff–von Neumann

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C70` (Edge subsets with special properties: factorization, matching, partitioning, covering and packing), `05C15` (Coloring of graphs and hypergraphs), `15B51` (Stochastic matrices), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`429` LOC, `18` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`HallKonigBipartiteCore.lean`](./HallKonigBipartiteCore.lean)

## Summary of Verified Results

Develops classical bipartite matching duality and its combinatorial and matrix-theoretic consequences on top of Mathlib's Hall marriage criterion (`Finset.all_card_le_biUnion_card_iff_exists_injective`):

- **Hall's Marriage & Hall–Ore Deficiency Formula:** Proves Hall's marriage theorem for finite bipartite relations (`hall_marriage`) and Ore's deficiency formula `ν = |ι| - δ` (`hall_ore_deficiency`).
- **Kőnig–Egerváry Duality:** Proves weak duality (`matching_card_le_vertexCover_card`) and the Kőnig–Egerváry min–max theorem `ν = τ` (`exists_matching_eq_vertexCover`, `konig_egervary`).
- **Regular Bipartite Matchings & Edge-Colorings:** Proves bipartition equality (`regular_bipartite_card_eq`), existence of a perfect matching (`regular_bipartite_perfect_matching`), and `k`-edge-colorability of `k`-regular finite bipartite graphs (`regular_bipartite_edge_coloring`).
- **Birkhoff–von Neumann Theorem:** Proves permutation-support existence (`doublyStochastic_exists_perm_support`) and the Birkhoff–von Neumann decomposition of doubly stochastic matrices into convex combinations of permutation matrices via Hall's criterion and support-cardinality induction (`birkhoff_von_neumann_scaled`, `birkhoff_von_neumann`, `birkhoff_von_neumann_convexHull`).

## Honest Scope Notice

All results are formalized for finite bipartite relations (`[Fintype ι] [Fintype κ]`) and finite doubly stochastic matrices over `ℝ`. The Birkhoff–von Neumann proof here is an independent support-induction derivation from Hall's criterion (separate from Mathlib's `doublyStochastic_eq_convexHull_permMatrix`). Infinite bipartite graphs, general non-bipartite Tutte–Berge matching, and Menger's theorem are outside the scope of this module.

## Reproduction

```bash
lake env lean -DwarningAsError=true HallKonigBipartiteCore.lean
```
