# Chebyshev Prime-Counting Bounds, Legendre's Sifting Identity, Bonferroni Sieve Truncation, and Mertens' Three Theorems

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11N05` (Distribution of primes), `11N35` (Sieves), `11A41` (Primes), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`1,340` LOC across `3` modules, `122` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PrimeSieveCore.lean`](./PrimeSieveCore.lean) (`428` LOC, `51` theorems/lemmas)
  - [`MertensFirstCore.lean`](./MertensFirstCore.lean) (`366` LOC, `27` theorems/lemmas)
  - [`MertensSecondUpperCore.lean`](./MertensSecondUpperCore.lean) (`546` LOC, `44` theorems/lemmas)

## Summary of Verified Results

Formalizes explicit elementary prime-counting bounds, finite sieve identities/inequalities, and all three explicit-constant Mertens estimates:

- **Chebyshev's Upper Bound for `θ(n)` (`PrimeSieveCore.lean`):** Uses primorial divisibility of middle binomial coefficients to prove `∏_{p ≤ n} p ≤ 4^n` (`prime_prod_le_four_pow`, `prime_prod_lt_four_pow`) and `θ(n) ≤ n log 4` (`theta_lt`, `theta_le`).
- **Chebyshev's Lower Bound for `π(2n)` (`PrimeSieveCore.lean`):** Uses Legendre's `p`-adic valuation formula for central binomial coefficients (`padicValNat_central_choose_eq_sum`) to prove `(2n).choose n ≤ (2n)^{π(2n)}` and derive explicit lower bounds `chebyshev_lower` and `chebyshev_lower_sharp` at even arguments.
- **Legendre Sifting Identity & Bonferroni Sieve Bounds (`PrimeSieveCore.lean`):** Proves the alternating binomial identity, Legendre's exact inclusion–exclusion sifting identity on translated intervals (`legendre_siftCount`, `legendre_siftCount_Icc`), and two-sided truncated inclusion–exclusion (Bonferroni / Brun pure-sieve) upper and lower bounds with explicit remainder control (`brun_siftCount_upper`, `brun_siftCount_lower`, `sieve_remainder_le`, and real-valued forms).
- **Mertens' First Theorem & Divergence of `∑ 1/p` (`MertensFirstCore.lean`):** Combines Legendre's factorial prime-power expansion with primorial rounding control and a finite geometric/telescoping tail bound to prove explicit two-sided Mertens' first theorem bounds (`mertens_first_lower`, `mertens_first_upper_log4`, `mertens_first_upper`, `mertens_first_abs`), Abel partial summation (`primeRecipSum_abel`), an explicit lower bound for `∑_{p ≤ n} 1/p` (`primeRecipSum_lower`), and divergence to `+∞` (`tendsto_primeRecipSum_atTop`).
- **Explicit Two-Sided Mertens' First, Second & Third Estimates (`MertensSecondUpperCore.lean`):** Extends the Legendre-factorial + Abel-summation pipeline to prove self-contained explicit-constant two-sided bounds for all three Mertens estimates:
  - First estimate: `|∑_{p ≤ n} log p / p - log n| ≤ 2` for `n ≥ 1` (`mertens_first_abs`).
  - Second estimate: `|∑_{p ≤ n} 1 / p - log (log n)| ≤ 5` for `n ≥ 2` (`primeRecipSum_lower`, `primeRecipSum_upper`, `primeRecipSum_abs`).
  - Third estimate: `e⁻⁶ / log n ≤ ∏_{p ≤ n} (1 - 1 / p) ≤ e⁵ / log n` for `n ≥ 2` (`eulerProd_lower`, `eulerProd_upper`) and `∏_{p ≤ n} (1 - 1 / p) → 0` (`tendsto_eulerProd_zero`).

## Honest Scope Notice

These modules formalize Chebyshev's elementary `θ(n)` upper bound, `π(2n)` lower bounds, Legendre's exact sifting identity, finite Bonferroni truncation bounds, and explicit-constant two-sided Mertens first, second, and third estimates (within additive constants `2` and `5` and multiplicative constants `e⁻⁶` and `e⁵`). They do not formalize the Prime Number Theorem, the exact Meissel–Mertens constant `M` or Euler–Mascheroni constant `e^{-γ}` asymptotics, asymptotic Brun/Selberg sieve weights, or twin-prime sum convergence.

## Reproduction

```bash
lake env lean -DwarningAsError=true PrimeSieveCore.lean
lake env lean -DwarningAsError=true MertensFirstCore.lean
lake env lean -DwarningAsError=true MertensSecondUpperCore.lean
```
