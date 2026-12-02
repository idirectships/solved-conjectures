# Convex Optimization, Fenchel Conjugation, and Polyak–Łojasiewicz Linear Convergence

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `90C25` (Convex programming), `26B25` (Convexity of real functions of several variables), `49N15` (Duality theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`337` LOC, `32` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ConvexOptimizationFenchelCore.lean`](./ConvexOptimizationFenchelCore.lean)

## Summary of Verified Results

Formalizes finite-dimensional convex first-order optimality, Fenchel conjugation, and gradient-descent convergence on `EuclideanSpace ℝ (Fin n)`:

- **Subgradients & First-Order Optimality:** Proves Fermat's optimality equivalence (`isSubgrad_zero_iff_isMinOn`, `hasGradientAt_eq_zero_iff_isMinOn`), gradient-to-subgradient inclusion (`hasGradientAt_isSubgrad`), and subgradient/gradient monotonicity (`isSubgrad_monotone`, `hasGradientAt_monotone`).
- **Fenchel Conjugate & Fenchel–Young Duality:** Proves convexity of `fenchelDom f` and `fenchelConj f` (`fenchelDom_convex`, `fenchelConj_convexOn`), the Fenchel–Young inequality and equality characterization (`fenchel_young`, `fenchel_young_eq_iff`), antitonicity (`fenchelConj_antitone`), and the one-directional biconjugate bound `f** ≤ f` (`restrictedBiconj_le`, `fenchel_biconj_le_of_dom_univ`).
- **Strong Convexity, PL Inequality & Linear Convergence:** Proves strict monotonicity (`isStronglyConvex_strict_monotone`), quadratic growth (`isStronglyConvex_quadratic_growth`), uniqueness of minimizers (`isStronglyConvex_unique_min`), the Polyak–Łojasiewicz inequality (`isStronglyConvex_polyak_lojasiewicz`), per-step descent (`gdStep_descent`), and geometric linear convergence of gradient descent iterates under `μ`-strong convexity and `L`-smoothness (`gdStep_linear_convergence`, `gdIterate_linear_convergence`).

## Honest Scope Notice

Objectives are global real-valued functions `f : EuclideanSpace ℝ (Fin n) → ℝ` rather than extended-real (`EReal` / `+∞`) functions. Only the one-directional biconjugate inequality `f** ≤ f` is proved; Fenchel–Moreau equality (`f** = f`) and lower-semicontinuity theory are outside scope. `IsStronglyConvex` and `IsLSmooth` are defined directly as quadratic lower and upper models with a first-order oracle `g` rather than derived from Lipschitz continuity of `∇f`.

## Reproduction

```bash
lake env lean -DwarningAsError=true ConvexOptimizationFenchelCore.lean
```
