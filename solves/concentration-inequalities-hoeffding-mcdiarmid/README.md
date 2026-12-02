# Concentration Inequalities on Finite Probability Spaces (Markov, Chernoff, Hoeffding, and McDiarmid)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `60E15` (Inequalities; stochastic orderings), `60C05` (Combinatorial probability), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`776` LOC, `65` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ConcentrationInequalitiesCore.lean`](./ConcentrationInequalitiesCore.lean)

## Summary of Verified Results

Formalizes finite-space concentration inequalities using `ℝ≥0`-valued probability weights on `Fintype` spaces:

- **Markov, Chernoff–Cramér & Subgaussian Tails:** Proves Markov's inequality (`markov`), exponential Chernoff–Cramér upper and lower tail bounds (`chernoff_cramer_upper`, `chernoff_cramer_lower`), and subgaussian one- and two-sided tail bounds (`subgaussian_upper`, `subgaussian_two_sided`).
- **Hoeffding's Lemma & Hoeffding's Inequality:** Proves the centered and general Hoeffding MGF bound (`hoeffding_lemma_centered`, `hoeffding_lemma`) and upper, lower, and two-sided Hoeffding inequalities (`hoeffding_ineq_upper`, `hoeffding_ineq_lower`, `hoeffding_ineq_two_sided`) for sums of bounded random variables under MGF factorization (`MGFIndependent`), verifying MGF factorization for product-space coordinates (`mgfIndependent_coordinates`).
- **Multiplicative Chernoff Bounds:** Establishes exact and simplified multiplicative upper and lower tail bounds for sums of Bernoulli variables (`chernoff_bernoulli_upper_exact`, `chernoff_bernoulli_upper`, `chernoff_bernoulli_upper_of_le_one`, `chernoff_bernoulli_lower`).
- **McDiarmid's Bounded-Differences Inequality:** Proves upper, lower, and two-sided McDiarmid inequalities (`mcdiarmid_ineq_upper`, `mcdiarmid_ineq_lower`, `mcdiarmid_ineq_two_sided`) on finite product spaces with product weights via successive partial conditional expectations (`condExpect`) and Doob-style telescoping.

## Honest Scope Notice

All results are formalized on finite probability spaces (`Fintype Ω` with normalized `ℝ≥0`-valued weights) rather than general measure spaces. Hoeffding's inequality uses MGF factorization (`MGFIndependent`, proved for product-space coordinates), and McDiarmid's proof uses finite partial conditional expectations rather than general filtrations or martingale objects. Bernstein's, Bennett's, and Talagrand's inequalities are outside the scope of this module.

## Reproduction

```bash
lake env lean -DwarningAsError=true ConcentrationInequalitiesCore.lean
```
