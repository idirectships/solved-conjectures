# Second-Moment Method, Rademacher Khintchine Bound, and Finite-`n` Triangles in `G(n, p)`

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `60C05` (Combinatorial probability), `05C80` (Random graphs), `60E15` (Inequalities; stochastic orderings), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`758` LOC, `60` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SecondMomentRandomGraphCore.lean`](./SecondMomentRandomGraphCore.lean)

## Summary of Verified Results

Develops finite-space second-moment inequalities and applies them to Rademacher sums and triangle counts in the Erdős–Rényi random graph `G(n, p)`:

- **Finite Probability Inequalities:** Proves Markov's inequality (`markov_mul`, `markov`), weighted Cauchy–Schwarz (`weighted_cauchy_schwarz`), Chebyshev's inequality (`chebyshev_inequality`), Cantelli's one-sided inequality (`cantelli_inequality`, `cantelli_inequality_pos`), the Paley–Zygmund inequality (`paley_zygmund`), and three forms of the second-moment method (`second_moment_method`, `second_moment_variance_sharp`, `second_moment_variance`) on finite `Fintype` spaces with `ℝ≥0` weights.
- **Rademacher Sums & Khintchine Lower Bound:** Establishes exact second and fourth moments on `Fin n → Bool` (`rademacherSum_expect_sq`, `rademacherSum_expect_pow_four`), the fourth-moment comparison `E[S⁴] ≤ 3 (E[S²])²` (`rademacherSum_hypercontractive`), and the `L¹`/`L²` Khintchine lower bound with constant `1 / √3` (`khintchine_l1_l2_lower_bound`).
- **Erdős–Rényi `G(n, p)` Triangle Counts:** Computes the exact triangle expectation `C(n, 3) p³` and exact triangle variance `C(n, 3) p³ (1 - p³) + 12 C(n, 4) p⁵ (1 - p)`, yielding the finite-`n` first- and second-moment bounds `P(X ≥ 1) ≤ C(n, 3) p³ ≤ (n p)³ / 6` and `P(X = 0) ≤ 1 / E[X] + 18 / (n² p)`.

## Honest Scope Notice

All probability spaces are finite (`Fintype` with `ℝ≥0` weights); `G(n, p)` is represented directly as `Edge n → Bool` rather than Mathlib's `SimpleGraph`. The Khintchine lower bound establishes the non-sharp constant `1 / √3` (not Szarek's sharp `1 / √2`) and does not include upper `L^p` bounds. The `0`- and `1`-statements of the `n⁻¹` triangle threshold follow from the proved finite-`n` bounds, but asymptotic `Filter.Tendsto` limits are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true SecondMomentRandomGraphCore.lean
```
