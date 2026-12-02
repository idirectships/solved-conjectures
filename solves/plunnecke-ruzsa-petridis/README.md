# Ruzsa Triangle Inequality, Petridis's Lemma, and Plünnecke–Ruzsa Inequalities

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11B30` (Arithmetic combinatorics; higher degree uniformity), `11P70` (Inverse problems of additive number theory, including sumsets), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`300` LOC, `18` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PlunneckeRuzsaCore.lean`](./PlunneckeRuzsaCore.lean)

## Summary of Verified Results

Provides a self-contained Lean 4 formalization of the Ruzsa triangle inequality, Petridis's (2012) elementary minimizer proof of the Plünnecke–Ruzsa inequality, and quadratic sumset/difference-set comparisons in an arbitrary abelian group `G`:

- **Ruzsa Triangle & Sum/Difference Bounds:** Proves `|U| · |V - W| ≤ |U - V| · |U - W|` (`ruzsa_triangle_inequality`, `ruzsa_triangle_sum`, `ruzsa_triangle_inequality_real`) and the quadratic comparison bounds `|A| · |A - A| ≤ |A + A|²` and `|A| · |A + A| ≤ |A - A|²` (`ruzsa_sum_diff_sq`, `ruzsa_diff_sum_sq`).
- **Petridis's Lemma (2012):** Constructs a ratio minimizer `X ⊆ A` (`exists_petridis_minimizer`) and proves `|X + B + C| · |X| ≤ |X + B| · |X + C|` (`petridis_lemma`) and its iterated sumset extension (`petridis_iterSum_nat`).
- **Plünnecke–Ruzsa Inequalities:** Derives the subset form (`plunnecke_ruzsa_exists_subset`), `k`-fold sumset bound (`plunnecke_ruzsa_sumset`), difference-set bound (`plunnecke_ruzsa_diff`), and doubling bound (`plunnecke_ruzsa_doubling`).

## Honest Scope Notice

This module covers finite subsets of an abelian group (`AddCommGroup G` with `DecidableEq G`). Mathlib's `Mathlib.Combinatorics.Additive.PluenneckeRuzsa` formalizes the same classical inequalities; this file is an independent, self-contained formalization tailored to downstream additive-combinatorics modules. Non-abelian sumset bounds and Freiman's theorem are not included.

## Reproduction

```bash
lake env lean -DwarningAsError=true PlunneckeRuzsaCore.lean
```
