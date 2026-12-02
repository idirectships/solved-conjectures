# Szemerédi Regularity Toolkit: Partition Energy Increment, Slicing, and Triangle Counting

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C35` (Extremal problems in graph theory), `05D99` (Extremal combinatorics), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`576` LOC, `35` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SzemerediRegularityCore.lean`](./SzemerediRegularityCore.lean)

## Summary of Verified Results

Formalizes the core quantitative machinery underlying Szemerédi's regularity method and the triangle counting lemma:

- **Edge Density & Partition Energy:** Defines ordered-pair `edgeCount`, `mass`, `edgeDensity` (`0 ≤ edgeDensity G A B ≤ 1`), and `partitionEnergy` (`0 ≤ q(P) ≤ 1`), proving the parallel-axis identity (`moment_shift`), pair-level and partition-level variance decompositions (`pair_variance_identity`, `partition_variance_identity`), and energy monotonicity under refinement (`partitionEnergy_mono`).
- **Energy Increment & Iteration Bound:** Defines `IsRegularPair` and proves the pair-level `ε⁴` witness defect increment (`witness_defect_increment`), the global `ε⁵` energy increment (`global_energy_increment`), and the `1 / ε⁵` refinement step ceiling (`refinement_step_bound`).
- **Regularity Consequences & Triangle Counting:** Proves monotonicity of regularity (`regular_mono`), the slicing lemma (`slicing`), typical degree bounds (`typical_degree`), and the triangle counting lower bound (`triangle_counting`).

## Honest Scope Notice

This module formalizes the quantitative regularity toolkit (energy increment, slicing, typical degree, and triangle counting), **not** the full Szemerédi Regularity Lemma. In particular, it does not prove existence of an `ε`-regular partition, construct an equitable partition or exceptional class, build a common refinement `Q` from irregular-pair witnesses (taken as hypotheses in `global_energy_increment`), or derive tower-type bounds on the number of parts.

## Reproduction

```bash
lake env lean -DwarningAsError=true SzemerediRegularityCore.lean
```
