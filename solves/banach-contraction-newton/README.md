# Banach Contraction Mapping, Perturbation Stability, and Newton–Raphson Quadratic Convergence

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `47H10` (Fixed-point theorems), `54E50` (Complete metric spaces), `65H05` (Numerical computation of solutions to single equations), `26A24` (Differentiation of real functions of one variable), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`742` LOC, `38` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BanachContractionNewtonCore.lean`](./BanachContractionNewtonCore.lean)

## Summary of Verified Results

Formalizes quantitative contraction fixed-point theory on complete metric spaces together with second-order Taylor remainder analysis, local quadratic and doubly-exponential convergence of Newton–Raphson iteration on `ℝ`, and its specialization to Heron's square-root method:

- **Banach Contraction Mapping Theorem & Perturbation Stability:** Defines `IsContraction f k` for `k ∈ [0, 1)` on a pseudo-metric space, establishes iterate contraction bounds (`dist_iterate_le`, `dist_iterate_succ`, `dist_iterate_fixedPoint_le`), quantitative a priori (`apriori_bound`) and a posteriori (`aposteriori_bound`) error bounds, global iterate convergence (`tendsto_iterate_fixedPoint`), and bundles existence, explicit fixed-point uniqueness `(∀ y, f y = y → y = x_star)`, convergence, and both error bounds on any nonempty complete metric space (`banach_contraction_theorem`). Also proves pointwise and uniform fixed-point perturbation stability `dist x_f x_g ≤ ε / (1 - k)` (`contraction_fixedPoint_perturbation_at`, `contraction_fixedPoint_perturbation`) and the Bryant/Banach iterate-contraction corollary (`iterate_contraction_unique_fixedPoint`).
- **Second-Order Taylor Remainder & Newton–Raphson Quadratic Convergence:** Proves the exact second-order Lagrange remainder identity via Cauchy's Mean Value Theorem (`taylor_lagrange_remainder_order_two`) and uniform quadratic remainder bound (`taylor_quadratic_bound`), the one-step quadratic error bound `|newtonStep f f' x - r| ≤ (M / (2 * m)) * |x - r| ^ 2` (`newtonStep_quadratic_error_bound`), inductive trapping in `[r - δ, r + δ]` (`newtonIter_mem_Icc_and_bound`), the doubly-exponential bound `|x_n - r| ≤ (2 * m / M) * q ^ (2 ^ n)` (`newtonIter_doubly_exponential_bound`), and convergence to `r` (`newtonIter_tendsto_root`).
- **Heron Square-Root Application (`f(x) = x² - a`):** Shows `heronStep_eq_newtonStep`, proves the exact quadratic error recurrence `x_{n+1} - √a = (x_n - √a)² / (2 * x_n)` (`heronIter_sub_sqrt_succ`), derives the exact Cayley-transform doubly-exponential identity (`heronIter_relative_error_exact`) and global convergence for every `x₀ > 0` (`heronIter_tendsto_sqrt`), and directly instantiates the general Newton–Raphson theorem to `f(x) = x² - a` (`heron_via_newton_quadratic_convergence`).

## Honest Scope Notice

The Banach contraction results apply to self-maps of complete metric spaces with global contraction factor `k ∈ [0, 1)` (the iterate-contraction corollary covers the Bryant/Banach special case where a single iterate `f^[m]` is a contraction, rather than Weissinger's full summable-series criterion). The Newton–Raphson convergence theorems treat scalar functions `f : ℝ → ℝ` with explicit continuity and differentiability hypotheses on `[r - δ, r + δ]` and `(r - δ, r + δ)`, a uniform lower bound `|f'(t)| ≥ m > 0`, and a uniform upper bound `|f''(t)| ≤ M`; multidimensional Newton–Kantorovich theory on Banach spaces and multiple roots (`f'(r) = 0`) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true BanachContractionNewtonCore.lean
```
