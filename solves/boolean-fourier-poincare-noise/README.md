# Boolean Fourier Analysis, Discrete Poincaré Inequality, and Bonami–Beckner Noise Stability

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `42C10` (Fourier series in special orthogonal functions), `06E30` (Boolean functions), `60C05` (Combinatorial probability), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`431` LOC, `44` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BooleanFourierInfluenceCore.lean`](./BooleanFourierInfluenceCore.lean)

## Summary of Verified Results

Formalizes Walsh–Fourier analysis on the Boolean cube `{false, true}^n` under the uniform probability measure (`1 / 2^n` per point, sign convention `false ↦ 1`, `true ↦ -1`):

- **Walsh Orthonormality & Fourier Expansion:** Proves character orthonormality (`walsh_orthonormal`, `walsh_dual_orthogonality`), exact Walsh–Fourier expansion (`fourier_expansion`), Plancherel's identity (`plancherel`), Parseval's identity (`parseval`, `parseval_boolean`), and the spectral variance formula (`variance_eq_sum_nonempty`).
- **Coordinate Influences & Discrete Poincaré Inequality:** Connects Boolean coordinate influence to flip disagreement probability (`influence_eq_probDisagree_of_boolean`), computes the Walsh–Fourier spectrum of discrete derivatives (`discreteDeriv_walsh`, `fourierCoeff_discreteDeriv`), proves the spectral formulas for coordinate and total influence (`influence_eq_sum`, `totalInfluence_eq_sum`), and establishes the discrete Poincaré inequality `Var(f) ≤ I(f)` together with its degree-`≤ 1` equality characterization (`poincare_inequality`, `poincare_eq_iff`).
- **Bonami–Beckner Noise Operator & Noise Stability:** Proves the Fourier multiplier formula (`fourierCoeff_noiseOp`), semigroup composition (`noiseOp_comp`), the spectral noise-stability expansion (`noiseStability_eq_sum`), the balanced Boolean noise-stability bound `Stab_ρ(f) ≤ ρ` (`noiseStability_le_rho_of_balanced_boolean`), and its level-`1` / dictator equality characterization (`noiseStability_eq_rho_iff_of_balanced_boolean`, `noiseStability_walsh_singleton`).

## Honest Scope Notice

This module covers uniform-measure finite Boolean cube Walsh–Fourier analysis, the discrete Poincaré inequality, and the linear noise-stability ceiling `Stab_ρ(f) ≤ ρ` for balanced functions. Hypercontractivity (Bonami–Beckner `(p, q)` norm inequalities), KKL, Friedgut's junta theorem, biased `p`-cube measures, and Majority-is-Stablest are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true BooleanFourierInfluenceCore.lean
```
