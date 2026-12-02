# Chebyshev Prime-Counting Bounds, Legendre's Sifting Identity, Bonferroni Sieve Truncation, and Mertens' First Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11N05` (Distribution of primes), `11N35` (Sieves), `11A41` (Primes), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`794` LOC total, `78` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PrimeSieveCore.lean`](./PrimeSieveCore.lean) (`428` LOC, `51` theorems/lemmas)
  - [`MertensFirstCore.lean`](./MertensFirstCore.lean) (`366` LOC, `27` theorems/lemmas)

## Summary of Verified Results

Formalizes explicit elementary prime-counting bounds, finite sieve identities/inequalities, and Mertens' first theorem with explicit constants:

- **Chebyshev's Upper Bound for `θ(n)` (`PrimeSieveCore.lean`):** Uses primorial divisibility of middle binomial coefficients to prove `∏_{p ≤ n} p ≤ 4^n` (`prime_prod_le_four_pow`, `prime_prod_lt_four_pow`) and `θ(n) ≤ n log 4` (`theta_lt`, `theta_le`).
- **Chebyshev's Lower Bound for `π(2n)` (`PrimeSieveCore.lean`):** Uses Legendre's `p`-adic valuation formula for central binomial coefficients (`padicValNat_central_choose_eq_sum`) to prove `(2n).choose n ≤ (2n)^{π(2n)}` and derive explicit lower bounds `chebyshev_lower` and `chebyshev_lower_sharp` at even arguments.
- **Legendre Sifting Identity & Bonferroni Sieve Bounds (`PrimeSieveCore.lean`):** Proves the alternating binomial identity, Legendre's exact inclusion–exclusion sifting identity on translated intervals (`legendre_siftCount`, `legendre_siftCount_Icc`), and two-sided truncated inclusion–exclusion (Bonferroni / Brun pure-sieve) upper and lower bounds with explicit remainder control (`brun_siftCount_upper`, `brun_siftCount_lower`, `sieve_remainder_le`, and real-valued forms).
- **Mertens' First Theorem & Divergence of `∑ 1/p` (`MertensFirstCore.lean`):** Combines Legendre's factorial prime-power expansion with primorial rounding control and a finite geometric/telescoping tail bound to prove explicit two-sided Mertens' first theorem bounds (`mertens_first_lower`, `mertens_first_upper_log4`, `mertens_first_upper`, `mertens_first_abs`), Abel partial summation (`primeRecipSum_abel`), an explicit lower bound for `∑_{p ≤ n} 1/p` (`primeRecipSum_lower`), and divergence to `+∞` (`tendsto_primeRecipSum_atTop`).

## Honest Scope Notice

These modules formalize Chebyshev's elementary `θ(n)` upper bound, `π(2n)` lower bounds, Legendre's exact sifting identity, finite Bonferroni truncation bounds, Mertens' first theorem with explicit constants, and the divergence of the sum of prime reciprocals. They do not formalize the Prime Number Theorem, Mertens' second/third asymptotic constants, asymptotic Brun/Selberg sieve weights, or twin-prime sum convergence.

## Reproduction

```bash
lake env lean -DwarningAsError=true PrimeSieveCore.lean
lake env lean -DwarningAsError=true MertensFirstCore.lean
```
