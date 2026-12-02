# Crossing Number Lemma and Székely's Incidence Bounds

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C10` (Planar graphs; geometric and topological aspects of graph theory), `05C62` (Graph representations), `52C10` (Erdős problems and related topics of discrete geometry), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`418` LOC, `29` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CrossingNumberSzemerediTrotterCore.lean`](./CrossingNumberSzemerediTrotterCore.lean)

## Summary of Verified Results

Formalizes the combinatorial core of the Crossing Number Lemma via probabilistic vertex subsampling and Székely's (1997) crossing-number derivations of discrete-geometry incidence bounds:

- **Linear Euler Bound & Subsampling Inequality:** Proves the linear crossing lower bound `e - 3n ≤ cr` from the planar Euler inequality (`linear_euler_bound`, `linear_euler_bound_real`), computes exact vertex, edge, and crossing expectations under independent vertex sampling (`expected_vertices`, `expected_edges`, `expected_crossings`), and derives the probabilistic inequality `p³ cr ≥ p² e - 3 p n` (`probabilistic_crossing_inequality`).
- **Crossing Number Lemma:** Optimizes the sampling parameter to prove `e³ ≤ 64 n² cr` whenever `e ≥ 4n` in both natural-number and real forms (`crossing_number_lemma_nat`, `crossing_number_lemma_real`).
- **Székely's Incidence & Unit-Distance Bounds:** Conditional on an abstract incidence drawing satisfying `SzekelyIncidenceDrawing`, proves the Szemerédi–Trotter incidence bound `I ≤ O((PL)^{2/3} + P + L)` (`szemeredi_trotter_dichotomy`, `szemeredi_trotter_rpow`, `szemeredi_trotter`), the `k`-rich lines bound (`k_rich_lines_dichotomy`, `k_rich_lines_bound`), and Erdős's `O(P^{4/3})` unit-distance upper bound (`erdos_unit_distance_dichotomy`, `erdos_unit_distance_bound`).

## Honest Scope Notice

Geometric realizations in `ℝ²` (topological planar drawings, Euler's formula via Jordan curves, and constructing the Székely incidence graph from Euclidean points, lines, or unit circles) are abstracted through the `DrawingCrossing` and `SzekelyIncidenceDrawing` hypothesis bundles rather than proved from Euclidean plane topology. All crossing-number, Szemerédi–Trotter, `k`-rich line, and unit-distance theorems in this module are conditional on an abstract drawing satisfying those combinatorial axioms.

## Reproduction

```bash
lake env lean -DwarningAsError=true CrossingNumberSzemerediTrotterCore.lean
```
