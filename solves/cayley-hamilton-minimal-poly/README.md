# Cayley–Hamilton Theorem, Minimal Polynomials, and Matrix Identities

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `15A24` (Matrix equations and identities), `15A18` (Eigenvalues, singular values, and eigenvectors), `15A09` (Theory of matrix inversion and generalized inverses), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`326` LOC, `45` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CayleyHamiltonMinimalPolyCore.lean`](./CayleyHamiltonMinimalPolyCore.lean)

## Summary of Verified Results

Formalizes general Cayley–Hamilton and minimal-polynomial structure theorems, spectral and trace properties of nilpotent, idempotent, and involutory matrices, explicit `2 × 2` and `3 × 3` expansions including the `3 × 3` Newton–Girard trace identity, and concrete matrix witnesses:

- **General Cayley–Hamilton, Minimal Polynomials & Polynomial Inversion:** Establishes `cayley_hamilton`, divisibility and degree bounds (`minpoly_dvd_charpoly`, `minpoly_natDegree_le_card`), eigenvalue root properties (`IsEigenvalue`, `aeval_mulVec_of_eigenvalue`, `isRoot_minpoly_of_eigenvalue`, `isRoot_charpoly_of_eigenvalue`), and explicit polynomial representations of matrix inverses over commutative rings (`exists_inverse_polynomial_of_isUnit_det`) and fields with degree strictly below both the dimension and minimal-polynomial degree (`exists_inv_eq_aeval`, `exists_inv_eq_aeval_lt_minpoly`).
- **Nilpotent, Idempotent & Involutory Matrices:** Proves that nilpotent matrices have minimal polynomial `X^k` and vanish at the matrix dimension (`minpoly_dvd_X_pow_of_pow_eq_zero`, `minpoly_eq_X_pow_of_nilpotent`, `pow_card_eq_zero_of_nilpotent`); that idempotent matrices satisfy `minpoly K A ∣ X^2 - X`, have eigenvalues in `{0, 1}`, and satisfy the trace-equals-rank identity `A.trace = finrank K (range A.toLin')` over arbitrary fields and `ℚ` (`minpoly_dvd_of_idempotent`, `eigenvalue_of_idempotent`, `trace_eq_finrank_range_of_idempotent`, `rational_trace_eq_rank`); and that involutions satisfy `minpoly K A ∣ X^2 - 1`, have eigenvalues in `{1, -1}`, are self-inverse, and satisfy `A.det ^ 2 = 1` (`minpoly_dvd_of_involution`, `eigenvalue_of_involution`, `inv_eq_self_of_involution`, `det_sq_of_involution`).
- **Explicit `2 × 2` and `3 × 3` Formulas & `3 × 3` Newton–Girard:** Derives the `2 × 2` characteristic polynomial, Cayley–Hamilton identity, adjugate formula `A.adjugate = A.trace • 1 - A`, and explicit inverse (`charpoly_fin_two`, `cayley_hamilton_fin_two`, `adjugate_fin_two_entries`, `adjugate_fin_two_eq`, `mul_adjugate_fin_two`, `inv_fin_two`). Defines `principalMinorSum₃` for `3 × 3` matrices and proves the `3 × 3` Newton–Girard identity `2 * principalMinorSum₃ A = A.trace ^ 2 - (A ^ 2).trace` (`newton_girard_fin_three`, `principalMinorSum₃_eq_div_two` when `(2 : K) ≠ 0`), yielding `3 × 3` characteristic-polynomial and Cayley–Hamilton formulas in both principal-minor and Newton–Girard trace forms (`charpoly_fin_three`, `cayley_hamilton_fin_three`, `charpoly_fin_three_newton_girard`, `cayley_hamilton_fin_three_newton_girard`).
- **Concrete Matrix Witnesses:** Verifies `jordan3` (`jordan3_sq_ne_zero`, `jordan3_cube_eq_zero`, `charpoly_jordan3`, `minpoly_jordan3`), `rot2` (`charpoly_rot2`, `minpoly_eq_charpoly_rot2`, `minpoly_rot2`), `shear2` (`charpoly_shear2`, `minpoly_eq_charpoly_shear2`, `minpoly_shear2`), and `3 × 3` scalar matrices exhibiting degree `1` minimal polynomial versus degree `3` characteristic polynomial (`minpoly_scalar_fin_three`, `charpoly_scalar_fin_three`, `scalar_fin_three_degrees`).

## Honest Scope Notice

Explicit characteristic-polynomial formulas are formalized for `2 × 2` and `3 × 3` matrices, and the Newton–Girard trace identity is formalized specifically for the `3 × 3` case (with `(2 : K) ≠ 0` for the divided form over fields). General `n × n` Newton–Girard / Faddeev–LeVerrier recursions and Jordan normal form decomposition are out of scope for this self-contained core.

## Reproduction

```bash
lake env lean -DwarningAsError=true CayleyHamiltonMinimalPolyCore.lean
```
