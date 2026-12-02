# Eigenvalue Localization: Gershgorin Discs, Levy–Desplanques, and Brauer's Ovals of Cassini

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A18` (Eigenvalues, singular values, and eigenvectors), `15A42` (Inequalities involving eigenvalues and eigenvectors), `15A60` (Norms of matrices, numerical range, applications of functional analysis to matrix theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`336` LOC, `29` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`GershgorinSpectralCore.lean`](./GershgorinSpectralCore.lean)

## Summary of Verified Results

Formalizes classical row, column, and pairwise eigenvalue localization and norm bounds for finite-dimensional matrices:

- **Gershgorin's Disc Theorem:** Proves row and column eigenvector and determinant forms over `ℂ`, along with real and real-symmetric (`IsHermitian`) specializations (`gershgorin_row_eigenvector`, `gershgorin_col_eigenvector`, `gershgorin_row_det`, `gershgorin_col_det`, `gershgorin_real_eigenvector`, `gershgorin_real_symmetric_eigenvalues`).
- **Levy–Desplanques Nonsingularity & Positive Definiteness:** Proves that strictly diagonally dominant matrices are nonsingular (`levy_desplanques_no_zero_eigenvalue`, `levy_desplanques_det_ne_zero`, `levy_desplanques_isUnit`, `levy_desplanques_col_isUnit`) and that real symmetric strictly diagonally dominant matrices with positive diagonal are positive definite (`real_symm_sdd_eigenvalues_pos`, `real_symm_sdd_posDef`, `real_symm_sdd_quadForm_pos`).
- **Brauer's Ovals of Cassini:** Proves row and column Cassini oval localization for `2 ≤ Fintype.card n` (`brauer_cassini_row_eigenvector`, `brauer_cassini_row_det`, `brauer_cassini_col_det`) and inclusion of the Brauer oval union inside the union of Gershgorin discs (`brauer_oval_subset_gershgorin_union`, `cassini_oval_subset_closedBalls`).
- **Per-Eigenvalue Matrix-Norm Bounds:** Bounds `‖λ‖` for every eigenvalue `λ` by the `∞`-norm, `1`-norm, and Frobenius norm (`spectral_radius_le_infNorm`, `spectral_radius_le_oneNorm`, `spectral_radius_le_frobeniusNorm`).

## Honest Scope Notice

This module covers finite-dimensional matrices indexed by a `Fintype`. Brauer's Ovals of Cassini require `2 ≤ Fintype.card n` so a distinct index pair exists; the per-eigenvalue norm bounds bound `‖λ‖` directly rather than Mathlib's `spectralRadius`; Gershgorin's second theorem (connected-component multiplicity counting) and Ostrowski's ovals are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true GershgorinSpectralCore.lean
```
