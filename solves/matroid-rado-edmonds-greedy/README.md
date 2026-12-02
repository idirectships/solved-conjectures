# Finite Matroids, Rank Submodularity, and the Rado–Edmonds Greedy Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05B35` (Combinatorial aspects of matroids and geometric lattices), `90C27` (Combinatorial optimization), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`429` LOC, `31` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MatroidGreedyCore.lean`](./MatroidGreedyCore.lean)

## Summary of Verified Results

Develops finite matroids directly from the independent-set axioms and proves basis exchange, rank submodularity, and both directions of the Rado–Edmonds greedy characterization:

- **Bases & Exchange:** Proves that every independent set extends to a basis (`exists_basisIn_superset`, `exists_basis_superset`), all bases have equal cardinality (`basisIn_card_eq`, `basis_card_eq`), and bases satisfy the symmetric basis exchange property (`basis_exchange`).
- **Rank Function & Submodularity:** Defines the finite matroid rank function `rk`, proves monotonicity, unit-increment, and cardinality bounds (`rk_le_card`, `rk_empty`, `rk_nonneg`, `rk_mono`, `rk_insert_le`), and establishes submodularity `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)` (`rk_submodular`).
- **Rado–Edmonds Greedy Characterization:** Proves that for any nonnegative weight function `w` and any non-increasing element ordering `L` (with arbitrary tie-breaking), `greedyOn` outputs a basis maximizing total weight over all independent sets (`greedyOn_isBasis`, `rado_edmonds_greedy_optimal`), and proves the full converse (`rado_edmonds_converse`, `rado_edmonds_iff`): a finite hereditary family satisfies the matroid augmentation axiom if and only if the greedy algorithm is optimal for every nonnegative weight function and every tie ordering.

## Honest Scope Notice

This module treats finite matroids on `[Fintype α]` ground sets from the independent-set axioms. Infinite matroids, circuit/flat/closure cryptomorphisms, matroid duality, matroid intersection, and polymatroids are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true MatroidGreedyCore.lean
```
