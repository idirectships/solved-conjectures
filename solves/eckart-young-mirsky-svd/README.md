# Singular Values and Eckart–Young–Mirsky Best Low-Rank Approximation

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A18` (Eigenvalues, singular values, and eigenvectors), `15A42` (Inequalities involving eigenvalues and eigenvectors), `15A60` (Norms of matrices, numerical range, applications of functional analysis to matrix theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`439` LOC, `43` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`EckartYoungSVDCore.lean`](./EckartYoungSVDCore.lean)

## Summary of Verified Results

Formalizes singular values, truncated right-singular projection, one-sided singular-value interlacing, and Eckart–Young–Mirsky best low-rank approximation in both spectral (`ℓ²` operator) and Frobenius norms for real rectangular `m × n` matrices:

- **Gram Eigenbasis & Singular Values:** Defines `gram M = Mᵀ * M`, establishes symmetry and nonnegativity of its ordered eigenvalues (`gram_isHermitian`, `gram_eigVal_antitone`, `gram_eigVal_nonneg`), constructs an ordered orthonormal right singular basis `rightSingularBasis M` on `EuclideanSpace ℝ (Fin n)`, and defines decreasing singular values `singularValue M i = √(gram_eigVal M i)` (`singularValue_nonneg`, `singularValue_antitone`, `norm_sq_apply_eq_sum`, `inner_apply_rightSingularBasis`, `norm_apply_rightSingularBasis`).
- **Frobenius Norm, Operator Norm, and Rank:** Proves `frobeniusNormSq_eq_trace_gram`, basis invariance (`frobeniusNormSq_eq_sum_norm_sq_orthonormalBasis`), `frobeniusNormSq_eq_sum_singularValue_sq`, leading singular value attainment of the Euclidean operator norm (`opNorm_eq_singularValue_zero`, `iSup_unit_norm_apply_eq_singularValue_zero`), and `rank_eq_card_pos_singularValue`.
- **Truncation & Exact Residual Errors:** Defines `truncatedSVD M k` as `M` composed with the orthogonal projection onto the first `k` right singular vectors, proving `rank_truncatedSVD_le`, `opNorm_sub_truncatedSVD` (`‖M - M_k‖₂ = σ_k` for `k < n`), `sub_truncatedSVD_eq_zero_of_le`, and `frobeniusNormSq_sub_truncatedSVD` (`‖M - M_k‖_F² = ∑_{i ≥ k} σ_i²`).
- **One-Sided Interlacing & Eckart–Young–Mirsky Optimality:** Uses a three-subspace codimension argument (`intersection_dimension`) to prove one-sided Weyl / singular-value interlacing under rank-`≤ k` perturbations (`singularValue_le_singularValue_sub_of_rank_le`), yielding spectral lower bounds and optimality (`eckart_young_spectral_unit_witness`, `eckart_young_spectral`, `eckart_young_spectral_optimal`) and Frobenius lower bounds and optimality (`eckart_young_frobenius_sq`, `eckart_young_frobenius`, `eckart_young_frobenius_sq_optimal`, `eckart_young_frobenius_optimal`).

## Honest Scope Notice

This module constructs right singular vectors via a chosen ordered orthonormal eigenbasis of the real Gram matrix `Mᵀ M`; no left singular basis `U` or full factorization `M = U Σ Vᵀ` is constructed. Singular values are indexed by `Fin n` in decreasing order including trailing zeros (so at least `n - m` vanish when `m < n`). The truncated approximant `truncatedSVD M k` depends on the chosen eigenbasis when singular values repeat, whereas its spectral and Frobenius approximation errors are basis-independent. Norms are the local entrywise Frobenius norm and the `ℓ²` operator norm of `toEuclideanLin M` for finite real rectangular matrices; complex matrices, infinite-dimensional compact operators, and general unitarily invariant norms (Mirsky's full theorem) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true EckartYoungSVDCore.lean
```
