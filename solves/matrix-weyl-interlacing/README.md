# Variational Eigenvalue Inequalities for Real Symmetric Matrices (Courant–Fischer, Weyl, and Cauchy Interlacing)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A42` (Inequalities involving eigenvalues and eigenvectors), `15A18` (Eigenvalues, singular values, and eigenvectors), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`425` LOC, `40` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MatrixWeylInterlacingCore.lean`](./MatrixWeylInterlacingCore.lean)

## Summary of Verified Results

Formalizes the core variational eigenvalue theory for real symmetric (`IsHermitian` over `ℝ`) `n × n` matrices with decreasing eigenvalue indexing (`eigVal hA 0` largest):

- **Rayleigh Quotient & Courant–Fischer Principles:** Proves spectral expansion of the quadratic form and Rayleigh quotient (`quadratic_spectral_expansion`, `rayleigh_spectral_expansion`) and both Courant–Fischer max-min and min-max principles with explicit attaining subspaces (`courant_fischer_max_min`, `courant_fischer_min_max`).
- **Weyl Inequalities & Operator Norm:** Proves Weyl monotonicity, eigenvalue sum inequalities, Euclidean operator-norm spectral radius identity `‖A‖ = max |λ₀| |λₙ₋₁|` (`opNorm_eq_max_abs_eigVal`), and Weyl perturbation bounds (`weyl_perturbation`, `weyl_perturbation_eigenvalues`).
- **Cauchy Interlacing:** Proves Cauchy interlacing for principal submatrices (`cauchy_interlacing`, `cauchy_interlacing_delete`, `cauchy_interlacing_delete_eigenvalues`).

## Honest Scope Notice

This module covers finite-dimensional real symmetric (`IsHermitian` over `ℝ`) `n × n` matrices. Complex Hermitian matrices, infinite-dimensional compact self-adjoint operators, Lidskii–Wielandt majorization, and Hoffman–Wielandt Frobenius-norm bounds are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true MatrixWeylInterlacingCore.lean
```
