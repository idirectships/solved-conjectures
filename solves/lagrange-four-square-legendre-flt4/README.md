# Lagrange's Four-Square Theorem, Legendre's Three-Square Obstruction, and Fermat's Last Theorem for `n = 4`

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11E25` (Sums of squares and representations by other particular quadratic forms), `11D41` (Higher degree equations; Fermat's equation), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`433` LOC, `23` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SumsOfSquaresObstructionCore.lean`](./SumsOfSquaresObstructionCore.lean)

## Summary of Verified Results

Formalizes three classical Diophantine results via quaternion norm multiplicativity, modular obstructions, and infinite descent:

- **Euler's Four-Square Identity & Lagrange's Theorem:** Proves Euler's four-square identity over any commutative ring (`euler_four_square_identity`), pigeonhole existence of `x² + y² + 1 ≡ 0 (mod p)` (`exists_sq_add_sq_add_one_dvd_prime`), multiplier descent (`descend_multiplier`), and Lagrange's four-square theorem for all natural numbers (`lagrange_four_squares`).
- **Legendre's Three-Square Obstruction:** Proves mod-8 and mod-4 divisibility reductions (`sum_three_squares_mod_eight_ne_seven`, `four_dvd_sum_three_squares`), establishing that no integer of the form `4^k (8b + 7)` is a sum of three squares (`legendre_three_square_obstruction`), with explicit sharpness witnesses `7`, `15`, `23`, and `28` (`lagrange_four_squares_sharp`).
- **Fermat's Descent & FLT for `n = 4`:** Uses two successive applications of Mathlib's primitive Pythagorean-triple parametrization to prove Fermat's infinite descent on `x⁴ + y⁴ = z²` (`primitive_descent`, `fermat_no_pos_sol_x4_y4_eq_z2`) and Fermat's Last Theorem for exponent `4` (`flt_four`).

## Honest Scope Notice

For Legendre's three-square theorem, this module proves the necessity obstruction (`n = 4^k (8b + 7)` cannot be written as a sum of three squares); the converse sufficiency direction (Gauss/Dirichlet ternary quadratic forms) is outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true SumsOfSquaresObstructionCore.lean
```
