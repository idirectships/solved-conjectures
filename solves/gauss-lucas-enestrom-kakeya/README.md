# Location of Polynomial Roots: Gauss–Lucas, Cauchy, Fujiwara, and Eneström–Kakeya Theorems

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `30C15` (Zeros of polynomials, rational functions, and other analytic functions), `26C10` (Real polynomials: location of zeros), `12D10` (Polynomials over real and complex fields: location of zeros), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`355` LOC, `22` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PolynomialRootsLocationCore.lean`](./PolynomialRootsLocationCore.lean)

## Summary of Verified Results

Formalizes classical complex and real polynomial root-location theorems:

- **Logarithmic Derivative & Gauss–Lucas Theorem:** Proves the partial-fraction identity `P'(z) / P(z) = ∑ (z - r)⁻¹` over roots with multiplicity (`logDeriv_eq_sum_roots`) and derives the Gauss–Lucas theorem (`gauss_lucas`) via barycentric `Finset.centerMass`, together with real-rooted derivative localization corollaries (`real_rooted_derivative_roots_in_Icc`, `real_rooted_derivative_is_real`, `real_splits_derivative_roots_in_Icc`).
- **Cauchy & Fujiwara Root Bounds:** Proves Cauchy's upper, monic, and reciprocal lower bounds (`cauchy_root_bound_sup_lt`, `cauchy_root_bound`, `cauchy_monic_root_bound`, `cauchy_lower_root_bound_lt`) and uniform Fujiwara-type root bounds (`fujiwara_root_bound_lt`, `fujiwara_root_bound`).
- **Eneström–Kakeya Annulus Localization:** Proves the Eneström–Kakeya theorem (`enestrom_kakeya`), its reversed coefficient form (`enestrom_kakeya_reversed`), and the two-sided annulus bound (`enestrom_kakeya_annulus`).

## Honest Scope Notice

This module covers univariate polynomials over `ℂ` and `ℝ`. Rouché's theorem, Grace–Walsh–Szegő apolarity, and the Routh–Hurwitz / Schur–Cohn stability criteria are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true PolynomialRootsLocationCore.lean
```
