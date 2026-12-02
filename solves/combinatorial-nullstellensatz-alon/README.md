# Alon's Combinatorial Nullstellensatz and Four Finite-Field Applications

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11B30` (Arithmetic combinatorics), `11T06` (Polynomials over finite fields), `05D99` (Extremal combinatorics), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`419` LOC, `23` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CombinatorialNullstellensatzCore.lean`](./CombinatorialNullstellensatzCore.lean)

## Summary of Verified Results

Packages Alon's Combinatorial Nullstellensatz (1999, Theorem 1.2) and derives four classical additive-combinatorial and finite-field theorems:

- **Combinatorial Nullstellensatz Wrapper (`combinatorialNullstellensatz`):** Wraps Mathlib's `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero` with a `≤` total-degree hypothesis, recovering equality internally from the nonvanishing top-monomial coefficient.
- **Cauchy–Davenport Theorem (`cauchyDavenport`):** Proves `min p (|A| + |B| - 1) ≤ |A + B|` for nonempty subsets of `ZMod p` (prime `p`).
- **Alon–Nathanson–Ruzsa & Erdős–Heilbronn (`alonNathansonRuzsa`, `erdosHeilbronn`, `erdosHeilbronn_self`):** Proves restricted sumset lower bounds for `{a + b | a ∈ A, b ∈ B, a ≠ b}` over `ZMod p`.
- **Chevalley's Non-Uniqueness Theorem (`chevalleyNonUniqueness`):** Proves that a polynomial system over a finite field whose sum of degrees is strictly smaller than the number of variables cannot have a unique common zero.

## Honest Scope Notice

This module wraps Mathlib's existing Combinatorial Nullstellensatz kernel theorem and derives the four listed finite-field applications (Cauchy–Davenport, Alon–Nathanson–Ruzsa, Erdős–Heilbronn, and Chevalley non-uniqueness). It does not formalize Chevalley–Warning's `p`-divisibility congruence for the total number of zeros, Alon–Tarsi list coloring, or non-prime-field Cauchy–Davenport generalizations.

## Reproduction

```bash
lake env lean -DwarningAsError=true CombinatorialNullstellensatzCore.lean
```
