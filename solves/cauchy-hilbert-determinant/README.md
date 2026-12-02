# Cauchy and Hilbert Determinants, Positive Definiteness, and Gram Integral Representation

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A15` (Determinants, permanents, traces, other special matrix functions), `15B48` (Positive matrices and their generalizations), `15B05` (Toeplitz, Cauchy, and related matrices), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`320` LOC, `27` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CauchyHilbertDetCore.lean`](./CauchyHilbertDetCore.lean)

## Summary of Verified Results

Formalizes the exact Cauchy determinant formula, positive definiteness of symmetric Cauchy matrices, and the determinant, positive definiteness, and `L²[0, 1]` Gram representation of the Hilbert matrix (using 0-based `Fin n` indexing):

- **Cauchy Determinant Formula & Invertibility:** Proves the exact product formula `det (1 / (x_i + y_j))` (`det_cauchyMatrix`) over fields and characterizes invertibility via injectivity of `x` and `y` (`det_cauchyMatrix_ne_zero_iff`, `isUnit_cauchyMatrix_iff`).
- **Symmetric Cauchy Positive Definiteness:** Proves that for positive injective (or strictly monotone) real nodes, the symmetric Cauchy matrix `1 / (x_i + x_j)` has strictly positive determinant and is positive definite (`cauchyMatrix_isHermitian_self`, `det_cauchyMatrix_self_pos`, `cauchyMatrix_self_posDef`, `cauchyMatrix_self_posDef_of_strictMono`).
- **Hilbert Matrix Determinant, Positive Definiteness & Gram Integral:** Identifies `hilbertMatrix n` as a Cauchy matrix (`hilbertMatrix_eq_cauchyMatrix`), proves its closed-form determinant (`det_hilbertMatrix`, `det_hilbertMatrix_pos`, plus explicit evaluations for `n = 1, 2, 3`), establishes positive definiteness and invertibility (`hilbertMatrix_posDef`, `isUnit_hilbertMatrix`), and proves the exact `L²[0, 1]` monomial Gram integral representation (`hilbertMatrix_entry_eq_integral`, `hilbertMatrix_quadForm_eq_integral`).

## Honest Scope Notice

This module proves exact finite-dimensional determinant, invertibility, positive-definiteness, and Gram-integral identities for Cauchy and Hilbert matrices. Asymptotic condition-number growth `κ(H_n) ~ (1 + √2)^(4n) / √n`, the infinite Hilbert operator norm `π` on `ℓ²`, and total positivity of Cauchy matrices beyond principal positive definiteness are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true CauchyHilbertDetCore.lean
```
