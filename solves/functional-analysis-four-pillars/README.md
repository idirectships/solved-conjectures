# The Four Pillars of Linear Functional Analysis

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `46A22` (Theorems of Hahn–Banach type), `46A30` (Open mapping and closed graph theorems), `46B20` (Geometry and structure of normed linear spaces), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`319` LOC, `39` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FunctionalAnalysisFourPillarsCore.lean`](./FunctionalAnalysisFourPillarsCore.lean)

## Summary of Verified Results

Formalizes the four pillars of linear functional analysis over complete metric and normed spaces, together with quantitative corollaries and explicit real-plane witnesses:

- **Baire Category Theorem:** Dense and nonempty countable intersections of open dense sets (`baire_dense_iInter_of_isOpen`, `baire_nonempty_iInter_of_isOpen`), nonempty interior in countable closed covers (`baire_exists_nonempty_interior_of_iUnion_eq_univ`), and non-covering by countable unions of closed empty-interior or nowhere-dense sets (`baire_not_iUnion_closed_empty_interior`, `baire_not_iUnion_nowhere_dense`).
- **Banach–Steinhaus Uniform Boundedness & Dense Resonance:** Uniform operator-norm boundedness (`banach_steinhaus_uniform_boundedness`), a self-contained Baire-category proof of *dense resonance* showing that the unbounded-orbit set `{x | ¬ ∃ C, ∀ i, ‖T i x‖ ≤ C}` is dense and nonempty whenever `‖T i‖` is unbounded (`banach_steinhaus_resonance_dense`, `banach_steinhaus_resonance_nonempty`), operator-norm lower semicontinuity under pointwise limits (`clm_norm_le_of_tendsto_pointwise`), and the pointwise-limit continuous linear map theorem (`exists_clm_of_tendsto_pointwise`).
- **Open Mapping, Bounded Inverse, & Closed Graph:** Open mapping and explicit ball inclusions (`open_mapping_isOpenMap`, `open_mapping_ball_of_pos`, `open_mapping_unit_ball_nhds_zero`), continuous linear equivalence with quantitative lower and inverse-norm bounds (`bounded_inverse_continuousLinearEquiv`, `bounded_inverse_equiv_with_lower_bound`, `bounded_inverse_lower_bound`), and the full closed-graph continuity equivalence (`isClosed_linearGraph_of_continuous`, `continuous_of_isClosed_linearGraph`, `exists_clm_of_isClosed_linearGraph`, `continuous_iff_isClosed_linearGraph`).
- **Hahn–Banach Extension & Real-Scalar Separation:** Norm-preserving extension (`hahn_banach_extension_norm_preserving`), norm-attaining dual functionals (`exists_dual_norm_one_eq_norm`, `exists_dual_norm_le_one_eq_norm`), *real-scalar point separation* (`hahn_banach_separates_points`, `eq_zero_of_forall_dual_eq_zero`), and *real-scalar closed-subspace separation* via the normed quotient (`hahn_banach_separate_closed_submodule`).
- **Explicit Real-Plane Witnesses:** Concrete sup-norm witness `shearMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` — an SPD linear map `[[2, 1], [1, 3]]` with determinant `5` and explicit inverse `shearMapInv` (`[[3/5, -1/5], [-1/5, 2/5]]`), satisfying `‖shearMapInv q‖ ≤ (4 / 5) * ‖q‖` and sharp lower bound `(5 / 4) * ‖p‖ ≤ ‖shearMap p‖` (`shearMap_bijective`, `shearMapInv_norm_le`, `shearMap_sharp_lower_bound`, `shearMap_bounded_inverse_witness`, `shearMap_closed_graph_witness`) — plus the Euclidean dual-attainment witness `v34 = (3, 4)` with `‖v34‖ = 5` and explicit unit-norm functional `dualV34 w = (3 / 5) * w 0 + (4 / 5) * w 1` (`v34_norm`, `v34_dual_attainment`, `dualV34_apply`, `dualV34_norm`, `dualV34_apply_v34`).

## Honest Scope Notice

The underlying Baire category, Banach–Steinhaus, Open Mapping, Closed Graph, and Hahn–Banach extension primitives are sourced from Mathlib; this module derives dense resonance (via Baire category and shell scaling), pointwise-limit boundedness, quantitative bounded-inverse lower bounds, real-scalar point and closed-subspace separation, and explicit finite-dimensional witnesses in-file. Hahn–Banach separation is formulated for real-scalar normed spaces (`[NormedSpace ℝ E]`) and covers point separation and closed-subspace separation rather than general disjoint convex-set geometric separation; Banach–Steinhaus resonance establishes density of the unbounded-orbit set rather than explicit comeagerness predicates.

## Reproduction

```bash
lake env lean -DwarningAsError=true FunctionalAnalysisFourPillarsCore.lean
```
