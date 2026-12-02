# Alon–Boppana Spectral Lower Bounds, Nilli's Rayleigh Method, and Infinite Regular Tree Walks

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra), `05C48` (Expander graphs), `05C05` (Trees), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`1,168` LOC, `72` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`AlonBoppanaCore.lean`](./AlonBoppanaCore.lean)

## Summary of Verified Results

Formalizes the infinite `d`-regular tree closed-walk lower bound and Nilli's explicit finite-diameter Alon–Boppana spectral lower bounds for finite `d`-regular graphs:

- **Infinite `d`-Regular Tree & Catalan Walk Lower Bound:** Constructs the `d`-regular infinite tree via outward address words (`regularTree_regular`, `regularTree_infinite`, `regularTree_isTree`), establishes a ballot-based Catalan lower bound on closed tree walks (`catalan_tree_lower_bound`), relates adjacency matrix powers to closed walks (`adjMatrix_pow_nat`, `trace_closed_walks`), and proves the universal tree-walk domination `tree_walk_lower_bound`, `tree_walk_trace`, and `catalan_trace_lower_bound`.
- **Second Adjacency Eigenvalue Variational Characterization:** Proves the Hermitian spectral expansion of the adjacency operator on finite `d`-regular graphs (`adjOp_symmetric`, `adjacency_spectral_expansion`, `adjOp_centered_eigenvector`) and characterizes the second-largest eigenvalue `λ₂` as the exact maximum of the Rayleigh quotient on the zero-mean subspace (`lambda2_rayleigh`, `lambda2_attained`, `lambda2_isGreatest`).
- **Nilli's Finite-Diameter Alon–Boppana Bounds:** Constructs radial test vectors supported on two separated balls (`closed_balls_separated`, `radial_rayleigh`) and proves both Nilli's edge-centered bound (`nilli_edge_test`, `nilli_edges`) and vertex-centered bound (`nilli_vertex_test`, `nilli_vertices_add_four`, `nilli_vertices`, `nilli_vertices_zero`) giving explicit `2√(d - 1) - O(1 / k)` lower bounds on `λ₂(G)` in terms of the graph diameter.

## Honest Scope Notice

This module proves the finite-diameter Nilli edge and vertex Alon–Boppana bounds and the Catalan closed-walk trace lower bound for finite `d`-regular graphs. Asymptotic `liminf` statements along infinite families of `d`-regular graphs, Friedman's second-eigenvalue theorem for random regular graphs, and Ramanujan graph constructions (Lubotzky–Phillips–Sarnak, Marcus–Spielman–Srivastava) are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true AlonBoppanaCore.lean
```
