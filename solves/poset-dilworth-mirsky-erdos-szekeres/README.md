# Finite Poset Chain–Antichain Duality: Mirsky's Theorem, Dilworth's Theorem, and Sharp Erdős–Szekeres Bounds

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `06A07` (Combinatorics of partially ordered sets), `05D10` (Ramsey theory), `05A17` (Combinatorial aspects of partitions), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`578` LOC, `45` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`PosetDilworthMirskyCore.lean`](./PosetDilworthMirskyCore.lean)

## Summary of Verified Results

Formalizes finite partially ordered set chain–antichain duality and derives two independent proofs of the sharp Erdős–Szekeres monotone subsequence theorem:

- **Weak Duality:** Proves existence of maximum chains and antichains in finite posets (`exists_max_chain`, `exists_max_antichain`) and weak covering inequalities (`card_inter_le_one_of_chain_antichain`, `card_antichain_le_card_chainCover`, `card_chain_le_card_antichainCover`, `maxAntichainCard_le_card_chainCover`, `maxChainCard_le_card_antichainCover`).
- **Mirsky's Theorem:** Partitions a finite poset into antichain height levels (`height_lt_of_lt`, `height_level_antichain`) to prove that the minimum number of antichains covering a finite poset equals the maximum chain size (`mirsky`, `mirsky_iff`, `mirsky_sInf`).
- **Dilworth's Theorem (Galvin's Proof):** Uses Galvin's induction (selecting in each chain its greatest element belonging to a maximum antichain) to prove that the minimum number of chains covering a finite poset equals the maximum antichain size (`dilworth`, `dilworth_iff`, `dilworth_sInf`).
- **Erdős–Szekeres Monotone Subsequence Theorem & Sharpness:** Applies both Mirsky's theorem and Dilworth's theorem to the index–value product poset of a sequence (handling ties cleanly) to give two proofs of the `rs + 1` Erdős–Szekeres bound (`erdos_szekeres_via_mirsky`, `erdos_szekeres_via_dilworth`, `erdos_szekeres_real`), together with explicit sharpness witnesses at length `rs` (`erdos_szekeres_sharp_nat`, `erdos_szekeres_sharp_real`).

## Honest Scope Notice

This module proves Mirsky's theorem, Dilworth's theorem, and the Erdős–Szekeres theorem for finite posets and finite sequences only. Infinite posets (where Dilworth's theorem requires compactness/Axiom of Choice for finite width), Greene–Kleitman `k`-family generalizations, and the Happy Ending (convex polygon) Erdős–Szekeres problem are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true PosetDilworthMirskyCore.lean
```
