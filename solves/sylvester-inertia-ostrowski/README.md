# Sylvester's Law of Inertia, Ostrowski's Congruence Theorem, and Real Symmetric Classification

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A18` (Eigenvalues, singular values, and eigenvectors), `15A42` (Inequalities involving eigenvalues and eigenvectors), `15A63` (Quadratic and bilinear forms, inner products), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`697` LOC, `57` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SylvesterInertiaCore.lean`](./SylvesterInertiaCore.lean)

## Summary of Verified Results

Formalizes spectral inertia, Courant–Fischer variational principles, Ostrowski's quantitative congruence bounds, and Sylvester's law of inertia for real symmetric `Fin n × Fin n` matrices (including `n = 0`):

- **Ordered Eigenvalues & Variational Subspaces:** Indexes eigenvalues in decreasing order (`eigVal_antitone`), proves quadratic spectral expansion and Courant–Fischer max-min / min-max characterizations (`quadratic_spectral_expansion`, `max_min_bound`, `min_max_bound`), and establishes `posInertia_add_negInertia_add_zeroInertia`, maximal positive/negative subspace dimension characterizations (`posInertia_eq_max_pos_subspace`, `negInertia_eq_max_neg_subspace`), kernel dimension (`zeroInertia_eq_finrank_ker`), and definiteness equivalences (`posDef_iff_posInertia_eq`, `posSemidef_iff_negInertia_eq_zero`).
- **Ostrowski's Quantitative Congruence Theorem:** Proves that for real symmetric `A` and invertible `S`, the eigenvalues of `Sᵀ A S` are sandwiched by the extreme eigenvalues of `Sᵀ S` (`ostrowski_congruence`, `ostrowski_congruence_of_nonneg`, `ostrowski_congruence_of_nonpos`, `ostrowski_congruence_min_max`).
- **Sylvester's Law of Inertia & Canonical Classification:** Proves invariance of positive, negative, and zero inertia and signature under invertible congruence (`posInertia_congruence`, `negInertia_congruence`, `zeroInertia_congruence`, `signature_congruence`), constructs congruence to the canonical `(+1, -1, 0)` diagonal signature matrix (`congruent_canonicalSignatureMatrix`), and proves the complete classification `congruent_iff_same_inertia`.

## Honest Scope Notice

This module treats finite-dimensional real symmetric matrices over `ℝ` (`Fin n × Fin n`). Complex Hermitian matrices (`Sᴴ A S`), non-invertible (rectangular) congruence extensions, and inertia over general ordered fields are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true SylvesterInertiaCore.lean
```
