# Kirchhoff's Matrix-Tree Theorem, Cauchy–Binet, and Cayley's Spanning-Tree Formulas

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C05` (Trees), `05C30` (Enumeration in graph theory), `05C50` (Graphs and linear algebra), `15A15` (Determinants, permanents, traces, other special matrix functions), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`547` LOC, `33` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`KirchhoffMatrixTreeCore.lean`](./KirchhoffMatrixTreeCore.lean)

## Summary of Verified Results

Formalizes Cauchy–Binet for rectangular matrices, Kirchhoff's matrix-tree theorem for finite simple graphs, and exact spanning-tree counts for complete and complete bipartite graphs:

- **Cauchy–Binet Formula:** Proves `cauchy_binet`, `cauchy_binet_attach`, `cauchy_binet_mul_transpose`, and nonnegativity `det_mul_transpose_nonneg` over commutative rings.
- **Incidence Factorization & Unimodular Tree Minors:** Factors the combinatorial graph Laplacian as `L = B Bᵀ` (`lapMatrix_eq_inc_mul_transpose`, `reduced_lapMatrix_eq`), proves that every spanning-tree reduced incidence minor has determinant `±1` (`incidenceMinor_abs_of_isTree`, `incidenceMinor_sq_of_isTree`), and proves that non-tree edge selections have determinant `0` (`incidenceMinor_det_of_not_isTree`).
- **Kirchhoff's Matrix-Tree Theorem & Exact Evaluations:** Proves that every principal `(n - 1) × (n - 1)` cofactor of `L(G)` equals the number of spanning trees of `G` (`matrix_tree`, `principal_cofactors_eq`), establishes the scalar-plus-constant determinant identity `det_scalar_add_constant`, and evaluates Cayley's formula `n^(n - 2)` for `K_n` (`cayley_succ`, `cayley`) and `m^(n - 1) n^(m - 1)` for `K_{m,n}` (`completeBipartite_last_det`, `completeBipartite_count`, `completeBipartite_reduced_det`).

## Honest Scope Notice

This module proves the unweighted matrix-tree theorem for finite simple graphs together with Cayley's formula and complete bipartite spanning-tree counts. Edge-weighted spanning-tree polynomials, multigraphs, and Tutte's directed matrix-tree theorem (arborescences) are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true KirchhoffMatrixTreeCore.lean
```
