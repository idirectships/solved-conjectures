# Gale–Shapley Deferred Acceptance, Stability, and Proposer-Optimality

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `91B68` (Matching models), `05C70` (Edge subsets with special properties, factorization, matching), `68W05` (Nonnumerical algorithms), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`354` LOC, `25` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`GaleShapleyStableMatchingCore.lean`](./GaleShapleyStableMatchingCore.lean)

## Summary of Verified Results

Formalizes the Gale–Shapley (1962) deferred-acceptance algorithm for one-to-one matching on equal-sized finite sides (`Fin n`) with complete, strict preference rankings (`Equiv.Perm (Fin n)`), executed in simultaneous proposal rounds:

- **Round Invariants & Termination:** Proves preservation of tentative-hold injectivity, proposal-index bounds, and strict monotone progress of cumulative proposals (`step_invariant`, `count_increases`), establishing termination within `n²` simultaneous rounds (`terminates`).
- **Existence & Stability:** Constructs the resulting bijection `galeShapleyMatching` and proves that it admits no blocking pairs (`gale_shapley_stable`, `gale_shapley_exists_stable_matching`).
- **Lattice Extremality:** Proves via induction over proposal rounds that no proposer is ever rejected by a valid stable partner (`never_rejected_by_valid_partner`), yielding proposer-optimality (`gale_shapley_proposer_optimal`) and receiver-pessimality (`gale_shapley_receiver_pessimal`).

## Honest Scope Notice

This module covers equal-sized one-to-one matching markets with complete, strict preference lists. Preference ties (indifference), incomplete preference lists, unequal market sizes, many-to-one (hospital–resident) markets, and the full distributive-lattice structure of all stable matchings are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true GaleShapleyStableMatchingCore.lean
```
