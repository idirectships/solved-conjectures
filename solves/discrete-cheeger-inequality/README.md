# Discrete Cheeger Inequality for Regular Graphs

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra: matrices, eigenvalues, etc.), `05C48` (Expander graphs), `05C40` (Connectivity), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`701` LOC, `36` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`DiscreteCheegerInequalityCore.lean`](./DiscreteCheegerInequalityCore.lean)

## Summary of Verified Results

Formalizes both directions of the discrete Cheeger inequality for finite `d`-regular simple graphs, relating the `d`-normalized edge conductance `h(G) = inf { |∂S| / (d|S|) : 0 < |S| ≤ |V|/2 }` to the combinatorial Laplacian spectral gap `gap = λ₂(L)` via the Rayleigh quotient:

- **Dirichlet Energy, Conductance & Cheeger Constant:** Defines `dirichletEnergy`, `l2Energy`, `rayleighQuotient`, `edgeBoundary`, `boundarySize`, `conductance`, `validCuts`, and `cheegerConstant`, proving nonnegativity (`dirichletEnergy_nonneg`, `l2Energy_nonneg`, `cheegerConstant_nonneg`), shift invariance (`dirichletEnergy_shift`), and attainment on a valid cut (`validCuts_nonempty`, `exists_validCut_cheegerConstant`).
- **Easy Cheeger Inequality (`gap / d ≤ 2 h(G)`):** Constructs the mean-zero centered indicator `centeredIndicator S`, computes its exact `L²` and Dirichlet energies (`centeredIndicator_sum`, `centeredIndicator_l2Energy`, `centeredIndicator_dirichletEnergy`), and proves `easyCheeger_cut_sharp`, `easyCheeger_cut`, and `easyCheeger`.
- **Sweep Cuts, Coarea Formulas & Edge Cauchy–Schwarz:** Defines vertex sorting (`sortedVertices`, `sortedVertices_monotone`) and threshold sweep cuts (`sweepCut`, `sweepCut_valid`), establishes exact discrete coarea identities for `L²` energy (`coarea_l2Energy`) and edge boundaries (`coarea_edges`), proves the degree-weighted edge Cauchy–Schwarz bound (`edge_cauchySchwarz`), and derives the sweep-cut conductance bound (`exists_sweepCut`, `sweepCut_cheeger`, `cheeger_half_supported`).
- **Median Shift & Hard Cheeger Inequality (`h(G)² / 2 ≤ gap / d`):** Defines the vertex-value median (`median`) and positive/negative truncations (`fPlus`, `fMinus`), proves half-support (`median_supports`), edge contraction (`edge_contraction`, `truncations_dirichletEnergy`), and mean-zero `L²` shift monotonicity (`shift_l2Energy_of_sum_zero`, `shift_l2Energy_ge`), yielding the hard Cheeger inequality (`hardCheeger`) and the combined two-sided bound (`discreteCheeger`: `cheegerConstant G d ^ 2 / 2 ≤ gap / d ∧ gap / d ≤ 2 * cheegerConstant G d`).
- **Concrete Control (`C₄`):** Verifies 2-regularity (`cycle4_regular`), exact spectral gap `λ₂(L(C₄)) = 2` (`cycle4_gap_lower`, `cycle4_gap_attained`), exact Cheeger constant `h(C₄) = 1/2` (`cycle4_cheegerConstant`), and the instantiated two-sided Cheeger inequality (`cycle4_two_sided`).

## Honest Scope Notice

All definitions and theorems apply to finite `d`-regular simple graphs (`SimpleGraph V` with `[Fintype V]` and `G.IsRegularOfDegree d`). Extensions to non-regular graphs via volume-weighted conductance, higher-order Cheeger inequalities (`λ_k` vs `k`-way expansion), and continuous Riemannian Cheeger inequalities are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true DiscreteCheegerInequalityCore.lean
```
