# Minimum Spanning Trees: Tarjan's Cut and Cycle Rules, Cycle-Optimality Equivalence, and Uniqueness

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C05` (Trees), `05C85` (Graph algorithms), `90C27` (Combinatorial optimization), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`347` LOC, `22` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MinimumSpanningTreeCore.lean`](./MinimumSpanningTreeCore.lean)

## Summary of Verified Results

Formalizes the structural exchange theory of real-weighted minimum spanning trees on finite simple graphs:

- **Existence & Tree-Cut Exchange:** Proves existence of a minimum spanning tree on every finite connected graph (`exists_isMST`), two-component reachability partitioning upon deleting a tree edge (`tree_cut_components`), and the edge-swap weight and tree-preservation lemmas (`tree_cut_swap`, `treeWeight_swapEdge`, `tree_cut_exchange`, `spanningTree_exchange`, `path_exchange`).
- **Cut & Cycle Properties:** Proves Tarjan's strict and weak cut rules (`cut_property_strict`, `cut_property_weak`) and the strict cycle rule (`cycle_property_strict`).
- **Cycle-Optimality Equivalence & Uniqueness:** Proves the full biconditional characterization of minimum spanning trees via path-weight optimality (`isMST_iff_cycle_optimal`) and uniqueness under injective edge weights (`eq_of_isMST_of_injOn`, `unique_isMST_of_injOn`, `unique_isMST_of_injOn_edgeFinset`).

## Honest Scope Notice

This module provides a structural, existence-style formalization of MST optimality and uniqueness for real-weighted finite simple graphs (`Sym2 V → ℝ`). Executable implementations and complexity analyses of Kruskal's, Prim's, or Borůvka's algorithms are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true MinimumSpanningTreeCore.lean
```
