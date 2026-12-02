# Determinant Inequalities for Real Matrices (Hadamard, Determinant Monotonicity, and Fischer)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A15` (Determinants, permanents, traces, other special matrix functions), `15A45` (Miscellaneous inequalities involving matrices), `15B48` (Positive matrices and their generalizations), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`248` LOC, `15` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`HadamardFischerCore.lean`](./HadamardFischerCore.lean)

## Summary of Verified Results

Formalizes classical determinant inequalities for finite real matrices `Matrix (Fin n) (Fin n) ℝ`:

- **Determinant–Trace AM–GM & Hadamard's Inequality:** Proves `det A ≤ (trace A / n) ^ n` (`psd_det_le_trace_div_pow`) and `det A ≤ ∏ i, A i i` (`psd_hadamard_det_le_prod_diag`) for positive semidefinite `A`, and derives row- and column-norm Hadamard bounds `(det M)² ≤ ∏ i, ∑ j, (M i j)²` for arbitrary real matrices (`hadamard_det_sq_le_prod_row_norm_sq`, `hadamard_det_sq_le_prod_col_norm_sq`).
- **Hadamard's Maximal Determinant Bound:** Proves `(det M)² ≤ n ^ n` and `|det M| ≤ n ^ (n / 2)` for real matrices with entries satisfying `|M i j| ≤ 1` (`hadamard_maximal_det_sq`, `hadamard_maximal_det_abs`).
- **Determinant Monotonicity & Fischer's Inequality:** Proves `det X ≤ det (X + Z)` for positive semidefinite `X, Z` (`det_le_det_add_of_posSemidef`), positive semidefiniteness of the Schur complement (`schurComplement_posSemidef`), block determinant factorization (`det_fromBlocks_eq_det_mul_schur`), and Fischer's inequality `det (fromBlocks A B Bᵀ C) ≤ det A * det C` (`fischer_inequality_posDef`, `fischer_inequality`).

## Honest Scope Notice

This module is formalized for finite real matrices (`ℝ`) indexed by `Fin n`. Complex Hermitian matrices, arbitrary non-leading principal-submatrix partitions (which follow by permutation), Koteljanskii's inequality, Oppenheim's inequality, and equality characterizations (such as constructing Hadamard matrices) are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true HadamardFischerCore.lean
```
