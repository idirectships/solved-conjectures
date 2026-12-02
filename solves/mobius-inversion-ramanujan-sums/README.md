# Möbius Inversion, Squarefree Counting, and Ramanujan Sums

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11A25` (Arithmetic functions; related numbers; inversion formulas), `11L03` (Trigonometric and exponential sums, general), `11N37` (Asymptotic results on arithmetic functions), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`322` LOC, `26` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MobiusDirichletCore.lean`](./MobiusDirichletCore.lean)

## Summary of Verified Results

Formalizes divisor-sum Möbius inversion (additive, ring-valued, and multiplicative) together with classical arithmetic-function identities and Ramanujan sums:

- **Möbius Inversion:** Establishes `sum_moebius_divisors`, multiplicativity of `μ` (`moebius_isMultiplicative`, `moebius_mul_of_coprime`), and additive, commutative-ring, and multiplicative Möbius inversion (`moebius_inversion_add`, `moebius_inversion_ring`, `moebius_inversion_mul`, `moebius_inversion_mul_of_nonzero`).
- **Totient, von Mangoldt, Liouville & Squarefree Counting:** Proves the Euler totient and von Mangoldt inversion identities (`totient_eq_sum_moebius_div_mul`, `totient_eq_sum_moebius_mul_div`, `vonMangoldt_eq_neg_sum_moebius_mul_log`, `vonMangoldt_eq_sum_moebius_mul_log_div`), the Liouville divisor-sum square detector (`sum_liouville_divisors`), the squarefree indicator (`sum_moebius_sq_dvd`), and the exact squarefree counting formula `Q(N) = ∑_{1 ≤ d ≤ √N} μ(d) ⌊N / d²⌋` (`card_squarefree_Icc`).
- **Ramanujan Sums & Kluyver's Formula:** Proves the divisor-sum identity for exponential sums (`sum_ramanujanSum_divisors`), Kluyver's formula `c_q(n) = ∑_{d | gcd(q, n)} d μ(q / d)` (`ramanujanSum_eq_sum_gcd_divisors`), exact integrality of Ramanujan sums (`ramanujanSum_eq_intCast`, `ramanujanSum_isInt`), and special evaluations at `n = 0`, `n = 1`, and prime moduli (`ramanujanSum_zero`, `ramanujanSum_one`, `ramanujanSum_prime`).

## Honest Scope Notice

This module covers finite divisor-sum and exponential-sum identities over `ℕ`, `ℤ`, and `ℂ`. Analytic asymptotics such as `Q(N) = (6 / π²) N + O(√N)`, Dirichlet series convergence, and Ramanujan's infinite-series expansions of arithmetic functions are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true MobiusDirichletCore.lean
```
