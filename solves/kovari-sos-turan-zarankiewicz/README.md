# Zarankiewicz, General Kővári–Sós–Turán, and Point–Line Incidence Bounds

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C35` (Extremal problems in graph theory), `05B25` (Combinatorial aspects of finite geometries), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`357` LOC, `24` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`KovariSosTuranCore.lean`](./KovariSosTuranCore.lean)

## Summary of Verified Results

Formalizes the general `K_{s,t}`-free Zarankiewicz and Kővári–Sós–Turán upper bounds via falling-factorial convexity and applies them to `C₄`-free point–line incidence geometry:

- **Double Counting & Falling-Factorial Convexity:** Proves bipartite double counting (`bipartite_double_counting`, `bipartiteEdges_transpose`), convexity of the truncated falling-factorial polynomial (`convexOn_fallingPoly`, `convexOn_truncFallingPoly`), Jensen's inequality for falling factorials (`fallingPoly_jensen`), and the power lower bound `pow_sub_le_fallingPoly`.
- **General Zarankiewicz & Kővári–Sós–Turán Bounds (`1 ≤ s`, `1 ≤ t`):** Proves the Zarankiewicz polynomial and real-power upper bounds for `K_{t,s}`-free bipartite relations (`zarankiewicz_poly_bound_real`, `zarankiewicz_poly_bound`, `zarankiewicz_rpow_bound`) and transfers them to `K_{s,t}`-free finite simple graphs (`SimpleGraph.KstFree.bipartiteFree`, `kovari_sos_turan_poly_bound`, `kovari_sos_turan_rpow_bound`).
- **`C₄`-Free Point–Line Incidence Bounds:** Specializes to point–line incidence systems where any two points determine at most one line (`PointLineFree.bipartiteFree`, `PointLineFree.bipartiteFree_transpose`), proving the symmetric and square incidence bounds `point_line_incidence_bound_left`, `point_line_incidence_bound_right`, and `point_line_incidence_square_bound`.

## Honest Scope Notice

This module proves the classical double-counting upper bounds for the Zarankiewicz problem, general `K_{s,t}`-free graphs, and `C₄`-free point–line incidences. Matching algebraic lower-bound constructions (e.g., projective planes for `K_{2,2}`, Brown's `K_{3,3}`-free graphs, or Kollár–Rónyai–Szabó norm-graphs) and the Szemerédi–Trotter `n^(2/3) m^(2/3)` bound in `ℝ²` are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true KovariSosTuranCore.lean
```
