# Majorization, Karamata's Inequality, and Schur's Diagonal–Eigenvalue Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A42` (Inequalities involving eigenvalues and eigenvectors), `15B51` (Stochastic matrices), `26D15` (Inequalities for sums, series and integrals), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`426` LOC, `39` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MajorizationSchurHornCore.lean`](./MajorizationSchurHornCore.lean)

## Summary of Verified Results

Formalizes finite-vector majorization, Karamata's convex inequality, the Hardy–Littlewood–Pólya doubly stochastic implication, and Schur's forward diagonal–eigenvalue theorem for real symmetric matrices:

- **Decreasing Rearrangement & Majorization:** Defines decreasing rearrangement (`sortDesc`) and majorization (`Majorizes y x`), proving reflexivity, transitivity, permutation invariance, and the subset-sum characterization (`majorizes_iff_forall_finset_sum_le`).
- **Karamata's Inequality (1932):** Establishes monotone left-secant supporting slopes for globally convex functions `f : ℝ → ℝ` (`leftSlope_mono`, `leftSlope_support`) and proves Karamata's inequality (`karamata`), along with `|· - c|` and quadratic corollaries (`karamata_abs_sub`, `karamata_sq`).
- **Hardy–Littlewood–Pólya & Schur's Theorem (1923):** Proves that multiplying by a doubly stochastic matrix produces a majorized vector (`majorizes_of_doublyStochastic`, `sum_convex_mulVec_le`, `majorizes_uniform`), constructs the orthostochastic matrix from the spectral eigenbasis of a real symmetric matrix (`isDoublyStochastic_orthostochasticMatrix`, `diag_eq_orthostochasticMatrix_mulVec`), and proves Schur's theorem `A.diag ≺ eigVal hA` (`schur_majorizes_diag`, `schur_majorizes_eigenvalues_diag`) and its convex trace inequalities (`schur_convex_diag_le`, `schur_sum_diag_sq_le`, `schur_sum_diag_abs_sub_le`).

## Honest Scope Notice

Only the forward Schur direction (`diag ≺ eigenvalues`) and the forward Hardy–Littlewood–Pólya implication (doubly stochastic implies majorization) are formalized here. Horn's converse (1954), complex Hermitian matrices, and convex functions defined only on a proper subinterval of `ℝ` are outside scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true MajorizationSchurHornCore.lean
```
