# Schwartz–Zippel Lemma and Polynomial Identity Testing on Finite Grids

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `68W20` (Randomized algorithms), `13B25` (Polynomials over commutative rings), `05A20` (Combinatorial inequalities), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`227` LOC, `18` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SchwartzZippelCore.lean`](./SchwartzZippelCore.lean)

## Summary of Verified Results

Formalizes multivariate polynomial zero-counting, grid interpolation uniqueness, and Polynomial Identity Testing (PIT) soundness over any commutative integral domain `R` with decidable equality:

- **Grid Zero-Count & Probability Bounds:** Bridges subtype grid tuples `Fin n → S` with Mathlib's `MvPolynomial.schwartz_zippel_totalDegree` (`zeroCount_eq_piFinset_card`), proving the uniform-grid Schwartz–Zippel probability bounds over `ℚ` and `ℝ` (`schwartzZippel_prob_rat`, `schwartzZippel_prob_real`) and the natural-number cardinality bound (`schwartzZippel_card`).
- **Grid Interpolation & PIT Soundness:** Proves vanishing uniqueness on sufficiently large grids (`grid_vanishing_eq_zero`, `grid_interpolation_unique`) and Polynomial Identity Testing disagreement and soundness lower bounds (`pit_disagreement_card`, `pit_soundness_rat`, `pit_soundness_real`).
- **Exact Sharpness:** Constructs explicit products of linear factors in coordinate zero witnessing exact equality in both the zero-count and probability bounds (`sharpnessPoly_zeroCount`, `schwartzZippel_sharp`).

## Honest Scope Notice

Bounds are stated over arbitrary commutative integral domains with decidable equality and finite product grids `S^n` (using totalized division when `S = ∅`). Non-product grids, Zippel's sparse interpolation algorithm, and derandomized PIT are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true SchwartzZippelCore.lean
```
