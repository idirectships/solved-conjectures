# Szemerédi Regularity Toolkit, Triangle Counting, and Ruzsa–Szemerédi Reductions to Roth & Corners

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C35` (Extremal problems in graph theory), `11B25` (Arithmetic progressions), `05D99` (Extremal combinatorics), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`1,120` LOC across `2` modules, `69` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SzemerediRegularityCore.lean`](./SzemerediRegularityCore.lean) (`576` LOC, `35` theorems/lemmas)
  - [`RothTriangleRemovalCore.lean`](./RothTriangleRemovalCore.lean) (`544` LOC, `34` theorems/lemmas)

## Summary of Verified Results

### 1. Quantitative Regularity Toolkit & Triangle Counting (`SzemerediRegularityCore.lean`)

Formalizes the core quantitative machinery underlying Szemerédi's regularity method and the triangle counting lemma:

- **Edge Density & Partition Energy:** Defines ordered-pair `edgeCount`, `mass`, `edgeDensity` (`0 ≤ edgeDensity G A B ≤ 1`), and `partitionEnergy` (`0 ≤ q(P) ≤ 1`), proving the parallel-axis identity (`moment_shift`), pair-level and partition-level variance decompositions (`pair_variance_identity`, `partition_variance_identity`), and energy monotonicity under refinement (`partitionEnergy_mono`).
- **Energy Increment & Iteration Bound:** Defines `IsRegularPair` and proves the pair-level `ε⁴` witness defect increment (`witness_defect_increment`), the global `ε⁵` energy increment (`global_energy_increment`), and the `1 / ε⁵` refinement step ceiling (`refinement_step_bound`).
- **Regularity Consequences & Triangle Counting:** Proves monotonicity of regularity (`regular_mono`), the slicing lemma (`slicing`), typical degree bounds (`typical_degree`), and the triangle counting lower bound (`triangle_counting`).

### 2. Ruzsa–Szemerédi Construction & Conditional Roth / Corners Reductions (`RothTriangleRemovalCore.lean`)

- **Ruzsa–Szemerédi Tripartite Graph & 3-AP Bijection:** Constructs `rsGraph N A` on `6 N` vertices (`rsVertex_card`, `rsGraph_tripartite`) and proves the exact bijection between translated nonconstant 3-term arithmetic progressions in `A` and nontrivial triangles of `rsGraph N A` (`rsGraph_triangle_iff`, `rsGraph_triangle_progression`, `rsGraph_triangle_trivial`).
- **Edge-Disjoint Triangle Deletion Bounds:** Proves the general edge-disjoint triangle deletion lower bound (`edgeDisjoint_triangles_deleteEdges_lower_bound`) and instantiates it for both 3-AP-free sets (`rsGraph_deleteEdges_lower_bound`) and two-sided corner-free sets (`cornerGraph_deleteEdges_lower_bound`).
- **Conditional Roth & Ajtai–Szemerédi Corners Theorems:** Proves `triangleRemoval_implies_roth` and `triangleRemoval_implies_corners` assuming `TriangleRemovalProperty` as an explicit hypothesis.

## Honest Scope Notice

These modules formalize the quantitative regularity toolkit (energy increment, slicing, typical degree, and triangle counting) and the combinatorial reductions from `TriangleRemovalProperty` to Roth's theorem and the Ajtai–Szemerédi corners theorem, **not** an unconditional proof of the Szemerédi Regularity Lemma or the Triangle Removal Lemma. In particular, existence of an `ε`-regular equitable partition, common-refinement construction from irregular-pair witnesses, and the unconditional proof of `TriangleRemovalProperty` are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true SzemerediRegularityCore.lean
lake env lean -DwarningAsError=true RothTriangleRemovalCore.lean
```
