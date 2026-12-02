# Equiangular Lines, Real and Complex Gerzon Bounds, and the Welch–Rankin ETF Characterization

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `52C17` (Packing and covering in $n$ dimensions), `15A03` (Vector spaces, linear dependence, rank, lineability), `42C15` (General harmonic expansions, frames), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`656` LOC, `44` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`EquiangularLinesGerzonCore.lean`](./EquiangularLinesGerzonCore.lean)

## Summary of Verified Results

Formalizes the real and complex Gerzon upper bounds on equiangular line systems, the Welch–Rankin relative bound, its equiangular tight frame (ETF) equality characterization, and explicit sharp witnesses:

- **Real Gerzon Bound (`N ≤ d(d + 1)/2`):** Establishes linear independence of rank-one symmetric projectors via strict positivity of their Frobenius Gram matrix (`frobInner_realProj`, `realProj_gram`, `realProj_linearIndependent`) inside the `d(d + 1)/2`-dimensional real symmetric matrix subspace (`finrank_symMat`), proving `gerzon_real`.
- **Complex Gerzon Bound (`N ≤ d²`):** Proves linear independence of rank-one Hermitian projectors over `ℝ` (`cfrobInner_hermProj`, `hermProj_gram`, `hermProj_linearIndependent`) inside the `d²`-dimensional real subspace of Hermitian matrices (`finrank_hermMat`), proving `gerzon_complex`.
- **Welch–Rankin Relative Bound & ETF Characterization:** Derives the centered frame-operator identity (`centered_norm_identity`, `centered_norm_balance`), proves `N (1 - d α²) ≤ d (1 - α²)` (`relative_bound`, `relative_bound_fractional`), characterizes equality on nonempty families as equiangular tight frames (`relative_equality_iff_tight`, `tight_iff_empty_or_relative_equality`), and exhibits the empty-family edge cases (`empty_relative_counterexample`, `empty_equality_counterexample`).
- **Tight Witnesses:** Verifies that the 3 Mercedes-Benz lines in `ℝ²` (`α = 1/2`) and the 6 icosahedral lines in `ℝ³` (`α = 1/√5`) attain both the real Gerzon bound and the Welch–Rankin ETF bound (`mercedesBenz_equiangular`, `mercedesBenz_gerzon`, `mercedesBenz_etf`, `icosahedralLines_equiangular`, `icosahedralLines_gerzon`, `icosahedralLines_etf`).

## Honest Scope Notice

This module proves the absolute real and complex Gerzon bounds, the Welch–Rankin relative bound and ETF characterization, and explicit tight witnesses in `ℝ²` and `ℝ³`. It does not formalize Zauner's conjecture (existence of SIC-POVMs / `d²` complex equiangular lines for all `d`), Lemmens–Seidel fixed-angle bounds, or the Jiang–Tidor–Yao–Zhang–Zhao asymptotic fixed-angle theorem.

## Reproduction

```bash
lake env lean -DwarningAsError=true EquiangularLinesGerzonCore.lean
```
