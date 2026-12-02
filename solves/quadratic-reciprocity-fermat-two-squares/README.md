# Quadratic Reciprocity via Eisenstein's Lattice Count and Fermat's Two-Square Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11A15` (Power residues, reciprocity), `11E25` (Sums of squares and representations by other particular quadratic forms), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`257` LOC, `24` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`QuadraticReciprocityFermatCore.lean`](./QuadraticReciprocityFermatCore.lean)

## Summary of Verified Results

Formalizes Eisenstein's lattice-point proof of the law of quadratic reciprocity alongside Euler's criterion, both supplements, and Fermat's two-square characterization of odd primes:

- **Euler's Criterion & Supplements:** Exposes Euler's criterion (`euler_criterion_legendre`, `euler_criterion_isSquare`), the first supplement (`first_supplement_pow`, `first_supplement_isSquare`), and the second supplement including its mod-16 exponent form (`second_supplement_pow`, `second_supplement_isSquare`).
- **Eisenstein's Lattice-Point Proof of Quadratic Reciprocity:** Proves diagonal exclusion (`no_lattice_point_on_diagonal`), lower and upper triangle counts (`card_lower_triangle`, `card_upper_triangle`), the Eisenstein rectangle identity (`eisenstein_lattice_rectangle`), Gauss's and Eisenstein's lemmas on `Icc 1 ((p - 1) / 2)` (`gauss_lemma_form`, `eisenstein_lemma_Icc`), and assembles quadratic reciprocity (`quadratic_reciprocity_from_eisenstein`, `quadratic_reciprocity_mathlib_bridge`).
- **Fermat's Two-Square Theorem:** Proves the Brahmagupta–Fibonacci identity (`brahmagupta_fibonacci_ring`, `brahmagupta_fibonacci_nat`), the `p ≡ 3 (mod 4)` divisibility obstruction (`prime_mod_four_eq_three_dvd_of_dvd_sq_add_sq`, `prime_mod_four_eq_three_dvd_of_dvd_sq_add_sq_nat`), and the complete characterization `p = a² + b² ↔ p ≡ 1 (mod 4)` for odd primes (`fermat_two_squares_of_mod_four_eq_one`, `mod_four_eq_one_of_odd_prime_eq_sq_add_sq`, `fermat_two_squares_iff`).

## Honest Scope Notice

As documented in the module header, Euler's criterion, the square forms of the first and second supplements, Gauss's and Eisenstein's lemmas, the natural Brahmagupta–Fibonacci closure, and the existence direction of Fermat's two-square theorem are restated from Mathlib in `((p - 1) / 2)` half-interval normalization. Proved directly from scratch in this file are the Eisenstein lattice-point rectangle identity and diagonal exclusion, the assembly of quadratic reciprocity from Eisenstein's count, the mod-16 exponent form of the second supplement, the `3 mod 4` divisibility obstruction, and the converse direction of Fermat's two-square characterization. Jacobi symbols and composite sum-of-two-squares characterizations are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true QuadraticReciprocityFermatCore.lean
```
