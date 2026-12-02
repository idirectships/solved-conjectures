# Boolean Fourier Analysis, Discrete Poincaré Inequality, Noise Stability, and `(2, 4)` Bonami–Beckner Hypercontractivity

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `42C10` (Fourier series in special orthogonal functions), `06E30` (Boolean functions), `60C05` (Combinatorial probability), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`925` LOC across `2` modules, `89` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BooleanFourierInfluenceCore.lean`](./BooleanFourierInfluenceCore.lean) (`431` LOC, `44` theorems/lemmas)
  - [`BonamiHypercontractivityCore.lean`](./BonamiHypercontractivityCore.lean) (`494` LOC, `45` theorems/lemmas)

## Summary of Verified Results

### 1. Influences, Discrete Poincaré & Balanced Noise Stability (`BooleanFourierInfluenceCore.lean`)

Formalizes Walsh–Fourier analysis on the Boolean cube `{false, true}^n` under the uniform probability measure (`1 / 2^n` per point, sign convention `false ↦ 1`, `true ↦ -1`):

- **Walsh Orthonormality & Fourier Expansion:** Proves character orthonormality (`walsh_orthonormal`, `walsh_dual_orthogonality`), exact Walsh–Fourier expansion (`fourier_expansion`), Plancherel's identity (`plancherel`), Parseval's identity (`parseval`, `parseval_boolean`), and the spectral variance formula (`variance_eq_sum_nonempty`).
- **Coordinate Influences & Discrete Poincaré Inequality:** Connects Boolean coordinate influence to flip disagreement probability (`influence_eq_probDisagree_of_boolean`), computes the Walsh–Fourier spectrum of discrete derivatives (`discreteDeriv_walsh`, `fourierCoeff_discreteDeriv`), proves the spectral formulas for coordinate and total influence (`influence_eq_sum`, `totalInfluence_eq_sum`), and establishes the discrete Poincaré inequality `Var(f) ≤ I(f)` together with its degree-`≤ 1` equality characterization (`poincare_inequality`, `poincare_eq_iff`).
- **Bonami–Beckner Noise Operator & Noise Stability:** Proves the Fourier multiplier formula (`fourierCoeff_noiseOp`), semigroup composition (`noiseOp_comp`), the spectral noise-stability expansion (`noiseStability_eq_sum`), the balanced Boolean noise-stability bound `Stab_ρ(f) ≤ ρ` (`noiseStability_le_rho_of_balanced_boolean`), and its level-`1` / dictator equality characterization (`noiseStability_eq_rho_iff_of_balanced_boolean`, `noiseStability_walsh_singleton`).

### 2. `(2, 4)` Bonami–Beckner Hypercontractivity, Khintchine & Anticoncentration (`BonamiHypercontractivityCore.lean`)

- **`(2, 4)` Hypercontractivity:** Proves the two-point `(2, 4)` inequality (`bonami_two_point_sq`, `bonami_two_point`) and inducts on dimension via single-coordinate decomposition and Cauchy–Schwarz to establish `‖T_ρ f‖₄ ≤ ‖f‖₂` for `|ρ| ≤ 1 / √3` (`bonami_beckner_2_4_sq`, `bonami_beckner_2_4`).
- **Degree-`d` Moment Bound & Khintchine Inequality:** Derives `E[f⁴] ≤ 9^d (E[f²])²` for degree-`≤ d` Boolean functions (`bonami_degree_le`), the exact Rademacher fourth moment (`khintchine_fourth_moment_exact`), and the sharp `L⁴ / L²` Khintchine bound (`khintchine_L4_L2`).
- **Anticoncentration & Support Lower Bound:** Proves the `1 / 9^d` anticoncentration probability bound (`bonami_anticoncentration_prob`) and the `2^n / 9^d` support cardinality lower bound for nonzero degree-`≤ d` functions (`bonami_support_card_lower_bound`).

## Honest Scope Notice

These modules cover uniform-measure finite Boolean cube Walsh–Fourier analysis, the discrete Poincaré inequality, the linear noise-stability ceiling `Stab_ρ(f) ≤ ρ` for balanced functions, and the `(2, 4)` Bonami–Beckner hypercontractive inequality with its Khintchine and anticoncentration corollaries. General `(p, q)` hypercontractivity for arbitrary `1 < p < q < ∞`, KKL, Friedgut's junta theorem, biased `p`-cube measures, and Majority-is-Stablest are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true BooleanFourierInfluenceCore.lean
lake env lean -DwarningAsError=true BonamiHypercontractivityCore.lean
```
