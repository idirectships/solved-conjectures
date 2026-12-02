# Sauer–Shelah–Perles Lemma, Pajor's Inequality, and VC Dimension

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05D05` (Extremal set theory), `68Q32` (Computational learning theory), `05A20` (Combinatorial inequalities), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`446` LOC, `32` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SauerShelahVCTheoryCore.lean`](./SauerShelahVCTheoryCore.lean)

## Summary of Verified Results

Formalizes shattering, Vapnik–Chervonenkis (VC) dimension, Pajor's inequality, the Sauer–Shelah–Perles lemma, polynomial and exponential growth bounds, structural operations, and exact canonical VC-dimension computations:

- **Shattering & VC Dimension:** Defines coordinate-set `trace`, `Shatters`, `shatteredSets`, `shatterCount`, and `vcDim` (via `Finset.sup Finset.card`), proves cardinality characterizations (`shatters_iff_card_trace`, `shatters_iff_card_trace_eq`), subset monotonicity (`shatters_mono_subset`), VC-dimension characterization (`card_le_vcDim_of_shatters`, `vcDim_le_iff`), attainment for nonempty families (`exists_shatters_card_eq_vcDim`), and family monotonicity (`vcDim_mono`).
- **Pajor's Inequality & Sauer–Shelah–Perles:** Proves Pajor's lemma `|ℱ| ≤ |shatteredSets ℱ|` (`pajor_lemma`) by strong induction on `|ℱ|` via coordinate splitting, defines the extremal low-cardinality family `lowCardFamily U d` achieving `binomSum |U| d` with `vcDim = d` (`card_lowCardFamily`, `vcDim_lowCardFamily`), and derives the Sauer–Shelah–Perles lemma (`sauer_shelah_perles`, `sauer_shelah_of_vcDim_le`, `sauer_shelah_univ`).
- **Polynomial & Exponential Growth Bounds:** Proves `binomSum n d ≤ (n + 1)^d` (`binomSum_le_pow_succ`) and the real exponential bound `binomSum n d ≤ (e * n / d)^d` for `1 ≤ d ≤ n` (`binomSum_le_exp_bound`), yielding the corresponding growth bounds `sauer_shelah_poly_bound` and `sauer_shelah_exp_bound`.
- **Structural Operations:** Proves complement invariance of shattering and VC dimension (`shatters_compl_iff`, `vcDim_compl`) and restriction monotonicity (`vcDim_trace_le`, `vcDim_trace_le_card`).
- **Canonical Concept Classes:** Computes exact cardinalities and VC dimensions for singletons (`card_singletonFamily`, `vcDim_singletonFamily` = `1`), 1D thresholds (`card_thresholdFamily`, `vcDim_thresholdFamily` = `1`), and 1D closed intervals (`intervalFamily_shatters_pair`, `intervalFamily_not_shatters_triple`, `vcDim_intervalFamily` = `2`).

## Honest Scope Notice

`vcDim` is defined via `Finset.sup Finset.card` over `ℕ`, so the empty family satisfies `vcDim ∅ = 0` (rather than the `-∞` convention used in some learning-theory texts). Structural results cover family monotonicity, coordinate restriction, and complement invariance; union/intersection closure bounds and PAC sample-complexity generalization bounds are out of scope for this combinatorial core.

## Reproduction

```bash
lake env lean -DwarningAsError=true SauerShelahVCTheoryCore.lean
```
