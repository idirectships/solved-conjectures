# Complex Analysis Core: Cauchy Integral Theory, Liouville, Maximum Modulus, and Schwarz Lemma

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `30E20` (Integration, integrals of Cauchy type, integral representations of analytic functions), `30C80` (Maximum principle, Schwarz's lemma, Lindelöf principle), `30D15` (Special classes of entire functions and growth estimates), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`492` LOC, `31` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ComplexAnalysisCauchyLiouvilleCore.lean`](./ComplexAnalysisCauchyLiouvilleCore.lean)

## Summary of Verified Results

Formalizes foundational theorems of one-variable complex analysis over `ℂ`, together with concrete analytic and Möbius non-vacuity controls on the unit disk:

- **Cauchy Integral Theorem, Cauchy Integral Formula, & Mean Value Property:** Vanishing of circle integrals for functions complex-differentiable on closed disks (`cauchy_integral_theorem_closedBall`), the Cauchy Integral Formula on open disks (`cauchy_integral_formula_disk`), and the Mean Value Property in both circle-average and angular-integral form (`mean_value_property_circleAverage`, `mean_value_property_angular`).
- **Cauchy Derivative Estimates & Liouville's Theorem:** Upper bounds on `‖iteratedDeriv n f c‖` and `‖deriv f c‖` on closed disks (`cauchy_estimate_iteratedDeriv`, `cauchy_estimate_deriv`), Liouville's theorem for bounded entire functions (`liouville_constant`, `liouville_exists_const`), polynomial-growth Liouville theorems (`liouville_polynomial_growth_pointwise`, `liouville_polynomial_growth`), and affine rigidity for entire functions of linear growth (`liouville_linear_growth_eq_affine`, `liouville_linear_growth_affine`).
- **Fundamental Theorem of Algebra, Maximum Modulus Principle, & Schwarz Lemma (Inequality Form):** Proof of the Fundamental Theorem of Algebra via Liouville's theorem (`fundamental_theorem_of_algebra_via_liouville`), the Maximum Modulus Principle for local maxima on preconnected open sets (`maximum_modulus_principle_localMax`), and the inequality form of the Schwarz Lemma (`schwarz_lemma_norm_le`, `schwarz_lemma_deriv_le_one`, combined in `schwarz_lemma`).
- **Concrete Non-Vacuity Controls (14 theorems):** Explicit evaluations of circle integrals, Cauchy integral formulas, mean values, and derivatives for `z ↦ z²` (`control_sq_circleIntegral`, `control_sq_cauchy_formula`, `control_sq_mean_value`, `control_sq_deriv_zero`, `control_sq_iteratedDeriv_two_zero`), `Complex.exp` (`control_exp_circleIntegral`, `control_exp_cauchy_formula_zero`, `control_exp_mean_value_zero`, `control_exp_iteratedDeriv_zero`), and the Möbius map `z ↦ z / (2 - z)` (`control_mobius_differentiableOn_closedBall`, `control_mobius_norm_le_one`, `control_mobius_schwarz`, `control_mobius_deriv_zero`, `control_mobius_cauchy_formula` for `w` in the open unit disk integrated over the unit circle).

## Honest Scope Notice

The Schwarz Lemma is formalized in its inequality form (`‖f z‖ ≤ ‖z‖` on the open unit disk and `‖deriv f 0‖ ≤ 1`); the equality-case rigidity characterization (`f(z) = c z` with `|c| = 1`) is out of scope. Residue calculus for meromorphic functions with poles, the Argument Principle, Rouché's theorem, and the Riemann Mapping Theorem are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true ComplexAnalysisCauchyLiouvilleCore.lean
```
