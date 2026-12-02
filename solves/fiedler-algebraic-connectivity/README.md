# Graph Laplacian Spectrum and Fiedler's Algebraic Connectivity

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra), `05C40` (Connectivity), `15A42` (Inequalities involving eigenvalues and eigenvectors), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`391` LOC, `38` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FiedlerLaplacianCore.lean`](./FiedlerLaplacianCore.lean)

## Summary of Verified Results

Formalizes the combinatorial graph Laplacian, its Dirichlet energy, kernel-component multiplicity, and Fiedler's algebraic connectivity `a(G) = λ₂(L(G))` on finite simple graphs (including disconnected graphs):

- **Dirichlet Energy & Positive Semidefiniteness:** Proves the edge-difference quadratic form identity (`dirichlet_energy`), positive semidefiniteness (`lapMatrix_posSemidef`, `eigenvalues_nonneg`), constant nullvector `L · 1 = 0` (`lapMatrix_mulVec_one`), and increasing eigenvalue ordering with `λ₁ = 0` (`lapEigenvalue_monotone`, `lapEigenvalue_zero`).
- **Kernel Dimension & Connectivity Criterion:** Characterizes `ker L` as functions constant on connected components (`ker_iff_forall_adj`, `ker_iff_forall_reachable`), proves `dim(ker L) = #components` (`finrank_ker_lapMatrix_eq_card_components`, `connected_iff_finrank_ker_lapMatrix_eq_one`), and derives Fiedler's connectivity theorem `a(G) > 0 ↔ G.Connected` (`fiedlerVal_pos_iff_connected`).
- **Variational Formula, Degree Upper Bounds & Complete Graph Spectrum:** Establishes the Rayleigh quotient characterization of `a(G)` on zero-sum vectors (`fiedlerVal_le_rayleigh`, `exists_fiedler_eigenvector`, `fiedler_rayleigh_attained`, `fiedlerVal_eq_sInf`), proves Fiedler's vertex-degree and minimum-degree upper bounds `a(G) ≤ (n / (n - 1)) δ(G)` (`fiedlerVal_le_degree_bound`, `fiedlerVal_le_minDegree_bound`), and evaluates the complete graph spectrum `a(K_n) = n` (`fiedlerVal_complete`, `lapEigenvalue_complete`).

## Honest Scope Notice

This module covers the unweighted combinatorial Laplacian of finite simple graphs, kernel-component multiplicity, the variational characterization of `a(G)`, Fiedler's degree upper bound, and the complete graph spectrum. Fiedler's nodal domain theorem, vertex-connectivity inequalities `a(G) ≤ κ(G)`, and weighted or normalized Laplacians are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true FiedlerLaplacianCore.lean
```
