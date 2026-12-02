# Finite Fields, Frobenius Fixed Subfields, and Cyclotomic Polynomials

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `12E20` (Finite fields), `11R18` (Cyclotomic extensions), `11T06` (Polynomials over finite fields), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`196` LOC, `32` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FiniteFieldsCyclotomicCore.lean`](./FiniteFieldsCyclotomicCore.lean)

## Summary of Verified Results

Formalizes core structural theorems on finite fields, Frobenius endomorphisms, subfield lattices, and cyclotomic polynomials:

- **Frobenius Endomorphism & Freshman's Dream:** Exposes `frobeniusEnd` over characteristic-`p` commutative semirings, proves `(x + y) ^ p = x ^ p + y ^ p` and `(x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k)` (`add_pow_prime`, `add_pow_prime_pow`), injectivity on reduced rings (`frobeniusEnd_injective`), and bijectivity on finite fields (`frobeniusEnd_bijective`).
- **Finite Field Classification & Factorization:** Establishes `pow_card`, `pow_card_sub_one`, cyclicity of the unit group and explicit generator order (`units_cyclic`, `exists_generator`), prime-power cardinality (`card_prime_power`), uniqueness up to ring isomorphism (`nonempty_ringEquiv_of_card_eq`), and the complete linear factorization `X^q - X = ∏_{a ∈ F} (X - a)` (`X_pow_card_sub_X_eq_prod`).
- **Exponent Divisibility & Frobenius Fixed Subfields:** Proves `d ∣ n ↔ p ^ d - 1 ∣ p ^ n - 1` for `2 ≤ p` (`dvd_iff_pow_sub_one_dvd`), defines `fixedSubfield F p d` as the equalizer of `iterateFrobenius F p d` and the identity, proves monotonicity along divisibility (`fixedSubfield_le_of_dvd`, `fixedSubfield_eq_top_of_card`), and computes exact cardinalities `Nat.card (fixedSubfield F p d) = p ^ n.gcd d` (`card_fixedSubfield`) and `p ^ d` when `d ∣ n` (`card_fixedSubfield_of_dvd`) via an explicit unit-kernel equivalence.
- **Cyclotomic Polynomials:** Verifies the divisor product identity `∏ d ∈ n.divisors, Φ_d = X^n - 1` (`cyclotomic_product`), degree `φ(n)` (`cyclotomic_degree`), monicity and base-change from `ℤ` (`cyclotomic_int_monic`, `cyclotomic_from_int`), irreducibility over `ℚ` (`cyclotomic_rat_irreducible`), prime-index formulas (`cyclotomic_prime_sum`, `cyclotomic_prime_at_one`), and explicit low-index evaluations `Φ_1, Φ_2, Φ_3, Φ_4, Φ_6, Φ_12`.

## Honest Scope Notice

Several foundational finite-field and cyclotomic theorems (unit-group cyclicity, prime-power cardinality, isomorphism uniqueness, and irreducibility of `Φ_n` over `ℚ`) are wrapped cleanly over Mathlib's `FiniteField` and `Polynomial.cyclotomic` APIs, while the polynomial factorization `X_pow_card_sub_X_eq_prod`, exponent divisibility `dvd_iff_pow_sub_one_dvd`, fixed-subfield cardinality `card_fixedSubfield`, and `Φ_4`/`Φ_12` evaluations are proved directly.

## Reproduction

```bash
lake env lean -DwarningAsError=true FiniteFieldsCyclotomicCore.lean
```
