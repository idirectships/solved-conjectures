# Perron–Frobenius Theory for Strictly Positive Real Matrices (Collatz–Wielandt)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15B48` (Positive matrices and their generalizations), `15A18` (Eigenvalues, singular values, and eigenvectors), `15A42` (Inequalities involving eigenvalues and eigenvectors), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`479` LOC, `45` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PerronFrobeniusCore.lean`](./PerronFrobeniusCore.lean)

## Summary of Verified Results

Formalizes Perron's theorem and the Collatz–Wielandt variational characterization for entrywise strictly positive real `n × n` matrices (`IsEntrywisePos`):

- **Collatz–Wielandt Existence & Min–Max Characterization:** Maximizes the lower Collatz–Wielandt quotient `cwMin` over the image of the probability simplex to construct a strictly positive Perron eigenpair (`exists_perron_eigenpair`, `perronRoot_pos`, `perronVec_pos`, `mulVec_perronVec`), proves the row-sum sandwich (`rowSum_sandwich`), and establishes the Collatz–Wielandt min–max characterization (`collatz_wielandt`, `collatz_wielandt_minmax`).
- **Complex & Real Spectral Dominance:** Proves that every complex eigenvalue satisfies `‖λ‖ ≤ ρ` with strict dominance `‖λ‖ < ρ` for all `λ ≠ ρ` (`complex_spectral_bound_and_rigidity`, `complex_strict_dominance`, `real_spectral_bound`, `real_strict_dominance`).
- **Geometric Simplicity, Uniqueness & Monotonicity:** Proves geometric simplicity `finrank ker (A - ρ • I) = 1` (`real_eigenspace_simple`, `perron_eigenspace_finrank`), uniqueness of the nonnegative eigenpair (`nonneg_eigenpair_unique`, `perronRoot_eq_of_pos_eigenvector`), and entrywise weak and strict monotonicity of the Perron root (`perronRoot_mono`, `perronRoot_strict_mono`).

## Honest Scope Notice

This module covers entrywise strictly positive real matrices (`0 < A i j`) only. Irreducible nonnegative (Frobenius) matrices, primitive matrices, and algebraic simplicity (characteristic-polynomial root multiplicity `1`) are not formalized; simplicity here refers to geometric simplicity (`finrank = 1` of the Perron eigenspace).

## Reproduction

```bash
lake env lean -DwarningAsError=true PerronFrobeniusCore.lean
```
