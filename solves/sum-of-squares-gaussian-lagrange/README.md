# Sums of Squares: Brahmagupta–Fibonacci, Gaussian Integers, Fermat Two-Square, Legendre Three-Square Obstruction, and Lagrange Four-Square

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11E25` (Sums of squares and representations by other particular quadratic forms), `11A07` (Congruences; primitive roots; residue systems), `11R52` (Quaternion and other division algebras: arithmetic, zeta functions), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`299` LOC, `46` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SumOfSquaresGaussianLagrangeCore.lean`](./SumOfSquaresGaussianLagrangeCore.lean)

## Summary of Verified Results

Formalizes multiplicative identities, algebraic norm characterizations, modular obstructions, and classical representation theorems for sums of two, three, and four squares:

- **Brahmagupta–Fibonacci & Gaussian Integer Norms:** Proves both forms of the Brahmagupta–Fibonacci identity (`brahmagupta_fibonacci_int`, `brahmagupta_fibonacci_int_alt`), multiplicativity of `IsSumTwoSq` (`isSumTwoSq_mul`, `isSumTwoSq_sq_mul`, `isSumTwoSq_prod`), and exact equivalence with `GaussianInt` norms (`gaussianInt_norm_eq_sum_two_sq`, `gaussianInt_norm_isSumTwoSq`, `isSumTwoSq_iff_gaussianInt_norm`, `gaussianInt_norm_mul`).
- **Two-Square Obstructions & Fermat's Prime Theorem:** Proves the `n ≡ 3 (mod 4)` obstruction (`not_isSumTwoSq_of_mod_four_eq_three`, `not_isSumTwoSq_mod_four`), prime divisibility descent for `q ≡ 3 (mod 4)` (`prime_mod_four_eq_three_dvd_sum_two_sq`, `prime_sq_dvd_sum_two_sq_of_mod_four_eq_three`), the odd `p`-adic valuation obstruction (`not_isSumTwoSq_of_odd_padicValNat`), and Fermat's prime characterization (`fermat_two_square_odd_prime`, `two_isSumTwoSq`, `fermat_two_square_prime`).
- **Legendre Three-Square Obstruction:** Proves that no sum of three squares is congruent to `7 (mod 8)` (`sq_add_sq_add_sq_mod_eight_ne_seven`, `not_isSumThreeSq_of_mod_eight_eq_seven`), establishes `4`-divisibility descent (`dvd_two_of_four_dvd_sum_three_sq`), and proves Legendre's necessary obstruction for all `4^k (8m + 7)` (`legendre_three_square_obstruction`, `not_isSumThreeSq_four_pow_mul_eight_add_seven`).
- **Euler Four-Square, Quaternion Norms & Lagrange's Theorem:** Proves Euler's four-square identity (`euler_four_square_identity_int`), `Quaternion ℤ` norm multiplicativity (`quaternion_normSq_eq_sum_four_sq`, `quaternion_normSq_mul`, `isSumFourSq_mul`), Lagrange's four-square theorem over `ℕ`, `ℤ`, and `Quaternion ℤ` (`lagrange_four_square`, `lagrange_four_square_int`, `lagrange_four_square_quaternion`), and concrete tightness and prime witnesses (`not_isSumThreeSq_7` through `31`, `four_square_tight_7` through `31`, `two_square_witness_2` through `41`).

## Honest Scope Notice

The module delegates two core existence results directly to Mathlib: `lagrange_four_square` wraps `Nat.sum_four_squares`, and the `p % 4 = 1 → IsSumTwoSq p` direction of `fermat_two_square_odd_prime` wraps `Nat.Prime.sq_add_sq`. Both `not_isSumTwoSq_of_odd_padicValNat` and `legendre_three_square_obstruction` prove the necessary obstruction directions only; the composite sufficiency characterization for sums of two squares and Legendre's three-square sufficiency theorem are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true SumOfSquaresGaussianLagrangeCore.lean
```
