# Adjacency Spectra, Bipartite Spectral Symmetry, and the Hoffman–Singleton Moore Bound

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra), `05E30` (Association schemes, strongly regular graphs), `05C35` (Extremal problems in graph theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`544` LOC, `39` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SpectralGraphBipartiteMooreCore.lean`](./SpectralGraphBipartiteMooreCore.lean)

## Summary of Verified Results

Formalizes foundational spectral graph theory for finite simple graphs `G`, culminating in the Hoffman–Singleton degree restriction for diameter-two Moore graphs:

- **Degree–Spectral Sandwich:** Proves `minDegree ≤ avgDegree ≤ maxEigenvalue ≤ maxDegree` (`degree_spectral_sandwich`), `|λ| ≤ maxDegree` (`abs_eigenvalue_le_maxDegree`), and `maxEigenvalue = d` for `d`-regular graphs (`regular_maxEigenvalue_eq`).
- **Bipartite Spectral Symmetry & Converse:** Proves diagonal sign conjugation `D A D = -A` (`bipartite_diagonal_conjugation`) and symmetry of the adjacency spectrum under `t ↦ -t` (`bipartite_spectrum_symmetric`) for bipartite graphs, together with the converse that a connected `d`-regular graph admitting eigenvalue `-d` is bipartite (`regular_connected_neg_d_eigenvalue_imp_bipartite`).
- **Moore Bound & Hoffman–Singleton Degree Restriction:** Establishes the upper and lower diameter-two Moore bounds (`1 + d + d(d - 1) = d² + 1`, `moore_upper_bound`, `moore_lower_bound`), proves girth `≥ 5` and the matrix equation `A² + A - (d - 1) I = J` for diameter-two Moore graphs (`moore_graph_hasGirthGeFive`, `moore_graph_matrix_eq`), and derives the Hoffman–Singleton necessary degree restriction `d ∈ {2, 3, 7, 57}` for `d ≥ 2` (`hoffman_singleton_degree_restriction`, `hoffman_singleton_degree_restriction_ge_two`).

## Honest Scope Notice

The Hoffman–Singleton theorem proved here is the necessary degree condition `d ∈ {2, 3, 7, 57}` for diameter-two Moore graphs (`d ≥ 2`). Explicit constructions/uniqueness of `C_5`, the Petersen graph, and the Hoffman–Singleton graph are not formalized in this module, and the existence of a `57`-regular Moore graph on `3,250` vertices remains a famous open problem.

## Reproduction

```bash
lake env lean -DwarningAsError=true SpectralGraphBipartiteMooreCore.lean
```
