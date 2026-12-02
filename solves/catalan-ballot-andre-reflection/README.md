# Catalan Numbers, Bertrand's Ballot Theorem, and André's Reflection Principle

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05A15` (Exact enumeration problems), `05A19` (Combinatorial identities, bijective combinatorics), `05C05` (Trees), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`573` LOC, `38` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CatalanBallotReflectionCore.lean`](./CatalanBallotReflectionCore.lean)

## Summary of Verified Results

Formalizes bijective lattice-path enumeration via André's reflection principle and its Catalan consequences:

- **André's Reflection Principle:** Constructs the explicit involution reflecting a lattice path after its first dip below zero (`andreReflectionEquiv`, `badLatticePathEquivPositions`, `card_badLatticePath`).
- **Weak & Strict Ballot Theorems:** Proves weak ballot enumeration for `q ≤ p` (`card_weakBallotPaths_sub`, `weak_ballot_theorem`) and Bertrand's strict ballot theorem for `q < p` over `ℕ`, `ℚ`, and `ℝ` (`bertrand_ballot_nat`, `bertrand_ballot_rat`, `bertrand_ballot_real`).
- **Catalan Numbers, Segner Recurrence & Full Binary Trees:** Identifies Dyck paths with Mathlib's `DyckWord` and `catalan` (`card_dyckPaths_mul_succ`, `succ_dvd_centralBinom`, `card_dyckPaths_eq_catalan`, `dyckWordEquiv`), proves the first-return decomposition and Segner's recurrence (`dyckFirstReturnEquiv`, `card_dyckPaths_segner`), and constructs the explicit bijection between ordered full binary trees with `n` internal nodes and Dyck paths of semilength `n` (`fullBinaryTreeEquivDyck`, `card_fullBinaryTree_eq_catalan`).

## Honest Scope Notice

Lattice paths are modeled as words in Mathlib's two-letter `DyckStep` alphabet. Higher-slope Fuss–Catalan ballot generalizations (`q ≤ k p`) and non-crossing partition / triangulation bijections are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true CatalanBallotReflectionCore.lean
```
