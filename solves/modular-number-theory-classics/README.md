# Modular Number Theory Classics: Wilson, Euler–Fermat–RSA, Constructive CRT, and Lucas

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11A07` (Congruences; primitive roots; residue systems), `11A41` (Primes), `11B65` (Binomial coefficients; factorials; q-identities), `11T71` (Algebraic coding theory; cryptography), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`699` LOC, `33` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ModularNumberTheoryClassicsCore.lean`](./ModularNumberTheoryClassicsCore.lean)

## Summary of Verified Results

Formalizes four foundational pillars of elementary and algebraic modular number theory in a single self-contained Lean 4.35.0 module:

- **Wilson's Theorem (Full Biconditional):** Proves `zmod_sq_eq_one_iff`, both necessity and sufficiency in `ZMod`, `ℤ`, and `ℕ` divisibility forms (`wilson_zmod_of_prime`, `wilson_intModEq_of_prime`, `prime_of_wilson_intModEq`, `wilson_intModEq_iff`, `wilson_dvd_iff`, `wilson_zmod_iff`).
- **Euler's Totient Theorem, Fermat's Little Theorem, Primitive Roots, and RSA Correctness:** Establishes `euler_totient_theorem`, `euler_totient_zmod`, `fermat_little_coprime`, `fermat_little_all`, `orderOf_zmod_unit_dvd_totient`, existence of a primitive root modulo every prime (`exists_primitive_root_mod_prime`), Carmichael's semiprime exponent `Nat.lcm (p - 1) (q - 1)` (`carmichael_semiprime_modEq`), and unconditional RSA correctness `(m ^ e) ^ d ≡ m [MOD p * q]` for all `m : ℕ` including messages not coprime to `p * q` (`rsa_correctness_carmichael`, `rsa_correctness`).
- **Constructive Chinese Remainder Theorem:** Constructs explicit Bézout modular inverses (`crtInv`), partial products (`crtPartialProd`), and the Lagrange/CRT reconstruction sum `crtReconstruct m a = ∑ i, a i * M_i * y_i`, proving congruence satisfaction (`crtReconstruct_modEq`), uniqueness modulo `∏ i, m i` (`crt_unique`), and the reduced solution in `[0, ∏ i, m i)` (`crtReconstruct_mod_prod`).
- **Lucas's Theorem (1878) and Corollaries:** Proves Freshman's Dream `(1 + X) ^ p = 1 + X ^ p` in `(ZMod p)[X]` (`one_add_X_pow_prime`), derives Lucas's theorem in both `ZMod p` and `Nat.ModEq` forms (`lucas_theorem_zmod`, `lucas_theorem_modEq`), and proves Units-Digit Borrow Divisibility (special case of Kummer's theorem, `kummer_dvd_of_mod_lt`), the full base-`p` digit domination criterion (`not_dvd_choose_iff_digits_le`), and Sierpiński's parity corollary in both binary-digit and bitwise-AND forms (`odd_choose_iff_binary_digits_le`, `odd_choose_iff_and_eq`).

## Honest Scope Notice

The module covers classical finite-modulus congruences over `ℕ`, `ℤ`, and `ZMod n` for prime and pairwise-coprime finite systems. `kummer_dvd_of_mod_lt` establishes the units-digit borrow divisibility special case `p ∣ Nat.choose m n` when `m % p < n % p` (rather than the full `p`-adic valuation carry-count formula of Kummer's theorem), and `exists_primitive_root_mod_prime` covers prime moduli `p` (not prime powers `p^k` or `2p^k`). RSA correctness is verified for distinct prime factors `p ≠ q` under the algebraic congruence `e * d ≡ 1 [MOD (p - 1) * (q - 1)]` (and its Carmichael `lcm` refinement) without cryptographic padding or side-channel modeling.

## Reproduction

```bash
lake env lean -DwarningAsError=true ModularNumberTheoryClassicsCore.lean
```
