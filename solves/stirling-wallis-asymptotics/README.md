# Wallis Integrals, Central Binomial Asymptotics, and Robbins–Stirling Factorial Bounds

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `41A60` (Asymptotic approximations, asymptotic expansions), `33B15` (Gamma, beta and polygamma functions), `05A16` (Asymptotic enumeration), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`482` LOC, `30` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`StirlingWallisAsymptoticsCore.lean`](./StirlingWallisAsymptoticsCore.lean)

## Summary of Verified Results

Formalizes Wallis's sine-power integrals, exact and asymptotic bounds for central binomial coefficients, Robbins's (1955) sharp two-sided Stirling factorial inequalities (*"A remark on Stirling's formula"*, Amer. Math. Monthly 62 (1955), 26–29), and Stirling's asymptotic formula:

- **Wallis Integrals & Wallis Product:** Defines `wallisIntegral n = ∫ x in 0..(π / 2), sin x ^ n`, proving base evaluations (`wallisIntegral_zero`, `wallisIntegral_one`, `wallisIntegral_two`, `wallisIntegral_three`, `wallisIntegral_four`), the two-step recurrence (`wallisIntegral_add_two`), positivity and monotonicity (`wallisIntegral_pos`, `wallisIntegral_antitone_step`), the consecutive product identity `(n + 1) * W(n + 1) * W(n) = π / 2` (`wallisIntegral_mul_succ`), ratio bounds (`wallisIntegral_ratio_lower`, `wallisIntegral_ratio_upper`), the even-to-odd ratio limit (`tendsto_wallisIntegral_even_div_odd`), and the convergence of the Wallis infinite product to `π / 2` (`tendsto_wallis_product`).
- **Central Binomial Bounds & Asymptotic:** Expresses `wallisIntegral (2 * n)` and `wallisIntegral (2 * n + 1)` in terms of `Nat.choose (2 * n) n` (`wallisIntegral_two_mul`, `wallisIntegral_two_mul_add_one`), establishes explicit two-sided bounds `4^n / sqrt(π * (n + 1 / 2)) ≤ Nat.choose (2 * n) n ≤ 4^n / sqrt(π * n)` (`centralBinom_lower`, `centralBinom_upper`, with small-index checks `centralBinom_bounds_one`, `centralBinom_bounds_two`, `centralBinom_bounds_three`), and derives the asymptotic limit `Nat.choose (2 * n) n * sqrt(π * n) / 4^n → 1` (`tendsto_centralBinom_asymptotic`).
- **Robbins–Stirling Inequalities & Stirling's Formula:** Defines the logarithmic Stirling error `stirlingLogErr n = log (Nat.factorial n) - (n + 1 / 2) * log n + n`, proves strict monotonicity of the two Robbins-corrected sequences on `n ≥ 1` (`stirlingLogErr_sub_upper_strictMonoOn`, `stirlingLogErr_sub_lower_strictAntiOn`), identifies the limiting constant `sqrt(2 * π)` via the central-binomial doubling identity (`exp_stirlingLogErr_limit`), and establishes Robbins's (1955) strict two-sided factorial bounds `sqrt(2 * π * n) * (n / e)^n * exp(1 / (12 * n + 1)) < Nat.factorial n < sqrt(2 * π * n) * (n / e)^n * exp(1 / (12 * n))` (`robbins_stirling_lower`, `robbins_stirling_upper`, with small-index checks `robbins_stirling_bounds_one`, `robbins_stirling_bounds_two`, `robbins_stirling_bounds_three`) and Stirling's asymptotic equivalence (`tendsto_stirling_asymptotic`).

## Honest Scope Notice

All factorial bounds apply to natural-number factorials `Nat.factorial n` for `n ≥ 1`, paired with real Wallis integrals and central binomial asymptotics. Complex or real Gamma-function Stirling asymptotics and higher-order Bernoulli–Stirling asymptotic series beyond the Robbins `1 / (12 * n + 1)` to `1 / (12 * n)` envelope are out of scope for this self-contained core.

## Reproduction

```bash
lake env lean -DwarningAsError=true StirlingWallisAsymptoticsCore.lean
```
