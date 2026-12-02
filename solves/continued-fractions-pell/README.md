# Continued Fractions, Dirichlet Approximation, and Pell's Equation

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11A55` (Continued fractions), `11J04` (Homogeneous approximation to one number), `11D09` (Quadratic and bilinear Diophantine equations), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`1,113` LOC, `44` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ContinuedFractionsPellCore.lean`](./ContinuedFractionsPellCore.lean)

## Summary of Verified Results

Formalizes three foundational pillars of Diophantine approximation and quadratic Diophantine equations in a single self-contained Lean 4.35.0 module:

- **Simple Continued Fractions & Convergent Determinant Identity:** Defines convergent recurrences `cfNum` (`p_n`) and `cfDen` (`q_n`) alongside their `2 × 2` matrix product representation `cfMatrix`, proves the determinant / Cassini-style identity `(p_{n+1} : ℤ) * q_n - p_n * q_{n+1} = (-1)^n`, deduces coprimality `Nat.Coprime p_n q_n`, proves alternating bracketing of even/odd convergents, convergence to a unique real limit `α` with `|α - p_n / q_n| < 1 / (q_n * q_{n+1}) ≤ 1 / q_n^2`, and realization of any irrational `α ≥ 0` via the Gauss-map expansion.
- **Dirichlet's Diophantine Approximation Theorem:** Proves by pigeonhole on fractional parts `{k * α} ∈ [0, 1)` that for every `α : ℝ` and `N : ℕ` (`1 ≤ N`), there exist integers `p, q` with `1 ≤ q ≤ N` and `|q * α - p| < 1 / N` (`dirichlet_approximation`), together with the corollary that every irrational `α` admits infinitely many reduced rationals `p / q` satisfying `|α - p / q| < 1 / q^2`.
- **Pell's Equation `x^2 - d * y^2 = 1`:** Proves Brahmagupta–Fibonacci norm multiplicativity, equips `PellSol d` with a `CommGroup` structure (identity `(1, 0)`, inverse `(x, -y)`), derives infinite strictly increasing positive solution families from any nontrivial positive solution when `d > 0`, establishes minimal positive solutions (in `y`) and infinite families for `d = 2, 3, 5, 7` (including `pell_d3_fund_minimal` certifying `2 ≤ u.x ∧ 1 ≤ u.y`), and proves the perfect-square obstruction `x^2 - k^2 * y^2 ≠ 1` for `k ≠ 0`, `y > 0` (`pell_no_positive_solution_of_sq`).

## Honest Scope Notice

The Pell equation section proves the group structure, power-generated infinite families from a positive witness, minimal positive solutions (in `y`) for `d = 2, 3, 5, 7`, and the perfect-square obstruction. General existence of a nontrivial solution for arbitrary non-square `d > 0` (Lagrange's theorem on periodic continued fractions of `√d`) and the cyclic generation theorem (`PellSol d ≃ ℤ × ℤ/2ℤ`) are not formalized in this module.

## Reproduction

```bash
lake env lean -DwarningAsError=true ContinuedFractionsPellCore.lean
```
