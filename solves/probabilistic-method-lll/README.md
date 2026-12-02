# Probabilistic Method, Caro–Wei / Turán Independence Bound, and the Lovász Local Lemma

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05D40` (Probabilistic methods in extremal combinatorics), `05C69` (Vertex subsets with special properties), `60C05` (Combinatorial probability), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`568` LOC, `23` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ProbabilisticMethodLLLCore.lean`](./ProbabilisticMethodLLLCore.lean)

## Summary of Verified Results

Formalizes finite-space probabilistic method primitives, first-moment graph bounds, the asymmetric and symmetric Lovász Local Lemma, and finite-cube `k`-CNF satisfiability:

- **Finite Probability & First-Moment Primitives:** Defines finite expectation `expect`, event probability `prob`, and uniform distributions `uniform`, proving `uniform_nonneg`, `uniform_sum`, `prob_nonneg`, `prob_mono`, `prob_univ`, `prob_empty`, the finite union bound (`union_bound`), the union-bound avoidance criterion (`exists_avoiding_of_sum_lt_one`), and first-moment extremal existence (`exists_expect_le`, `exists_le_expect`).
- **Graph Applications (Max-Cut & Caro–Wei / Turán):** Proves the random bipartition Max-Cut bound (`max_cut`: every finite simple graph has a cut containing at least `|E|/2` edges), the random-permutation Caro–Wei independence-number bound (`caro_wei`: `α(G) ≥ ∑_v 1 / (deg(v) + 1)`), and its Cauchy–Schwarz consequence (`turan`), which states the Caro–Wei / Turán independence-number bound `α(G) ≥ n / (d̄ + 1)`.
- **Asymmetric & Symmetric Lovász Local Lemma:** Defines dependency graphs (`Dependency`) over finite probability spaces, establishes the inductive conditional avoidance inequality (`local_bounds`), and proves the asymmetric Lovász Local Lemma (`asymmetric_lll`), the symmetric exponential form `e · p · (d + 1) ≤ 1` (`symmetric_lll_exp`), and the classical `4 p d ≤ 1` form (`symmetric_lll_four`).
- **`k`-CNF Satisfiability:** Models `Clause m` with `Clause.bad`, `Clause.Satisfied`, and `Clause.literals` (`Clause.card_literals`, `Clause.satisfied_iff_literal`), computes uniform assignment and bad-clause probabilities (`bool_assignment_weight`, `clause_bad_probability`), verifies variable-disjointness dependency (`clause_dependency`), and derives the symmetric LLL `k`-CNF satisfiability theorem (`kcnf_satisfiable`).

## Honest Scope Notice

All probability spaces are finite (`[Fintype Ω]`) with real-valued weights summing to `1`. The theorem `turan` states the Caro–Wei / Turán independence-number bound `α(G) ≥ n / (d̄ + 1)` rather than the edge-extremal `K_{r+1}`-free Turán graph theorem. Algorithmic Moser–Tardos resampling is out of scope for this existential probabilistic-method core.

## Reproduction

```bash
lake env lean -DwarningAsError=true ProbabilisticMethodLLLCore.lean
```
