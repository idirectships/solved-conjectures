# General Topology Classics: Compactness, Tychonoff, Urysohn, Tietze, and 1D Brouwer

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `54D30` (Compactness), `54D15` (Higher separation axioms), `54C20` (Extension of maps), `54D05` (Connected and locally connected spaces), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`259` LOC, `39` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`GeneralTopologyClassicsCore.lean`](./GeneralTopologyClassicsCore.lean)

## Summary of Verified Results

Formalizes a unified suite of 39 classical general-topology theorems and concrete witnesses in Lean 4.35.0:

- **Compactness & Continuous Bijections (5 theorems):** Continuous images of compact sets (`compact_image`), closedness of compact subsets in Hausdorff spaces (`compact_isClosed`), compactness of closed subsets of compact spaces (`compact_of_closed_subset`), and homeomorphism / continuous-inverse theorems for continuous bijections from compact spaces to Hausdorff spaces (`exists_homeomorph_of_bijective`, `continuous_inverse`).
- **Extreme Value, Heine–Borel, Bolzano–Weierstrass, & Lebesgue Number (9 theorems):** Attainment of global minimum and maximum on nonempty compact sets (`extreme_value_min`, `extreme_value_max`, `extreme_value_min_max`), Heine–Borel compactness characterization in `ℝ` and `EuclideanSpace ℝ (Fin n)` (`heine_borel_real`, `heine_borel_euclidean`), Bolzano–Weierstrass subsequence extraction in `ℝ` and `EuclideanSpace ℝ (Fin n)` (`bolzano_weierstrass_real`, `bolzano_weierstrass_euclidean`), and the Lebesgue number lemma for open covers of compact sets and compact metric spaces (`lebesgue_number_compact_set`, `lebesgue_number_compact_space`).
- **Tychonoff, One-Point Compactification, & Cantor Space (10 theorems):** Tychonoff's product compactness theorem for spaces and subsets (`tychonoff_space`, `tychonoff_set`), compactness, open embedding, density (for noncompact spaces), and Hausdorffness (for locally compact Hausdorff spaces) of the Alexandroff one-point compactification (`onePoint_compact`, `onePoint_openEmbedding`, `onePoint_dense`, `onePoint_hausdorff`), and compactness, Hausdorffness, and total disconnectedness of Cantor space `ℕ → Bool` (`cantor_compact`, `cantor_hausdorff`, `cantor_totallyDisconnected`, `cantor_properties`).
- **Urysohn's Lemma & Tietze Extension (3 theorems):** Separation of disjoint closed sets in normal spaces by continuous `[0, 1]`-valued functions (`urysohn`) and extension of continuous (and bounded continuous) real-valued functions from closed subsets of normal spaces (`tietze_extension`, `tietze_extension_bounded`).
- **Connectedness, Intermediate Value, & 1D Brouwer Fixed-Point (5 theorems):** Continuous images of connected sets (`connected_image`), Intermediate Value Theorem and zero-crossing corollary (`intermediate_value`, `zero_crossing`), and the 1D Brouwer fixed-point theorem on `[a, b]` in both real and subtype form (`brouwer_interval`, `brouwer_interval_subtype`).
- **Concrete Non-Vacuity Witnesses (7 theorems):** Fixed points of `Real.cos` on `[0, 1]` (`cos_fixed_point`) and `x ↦ (x² + 1) / 4` on `[0, 1]` (`quadratic_fixed_point`), Urysohn separation of `[0, 1]` and `[2, 3]` both existentially and via an explicit piecewise-linear witness (`urysohn_intervals`, `urysohn_intervals_explicit`), and closedness, boundedness, and compactness of the unit sphere in `EuclideanSpace ℝ (Fin n)` (`unit_sphere_closed`, `unit_sphere_bounded`, `unit_sphere_compact`).

## Honest Scope Notice

The abstract topological theorems in this module provide a unified, zero-sorry Lean `v4.35.0` interface over Mathlib's general-topology library, paired with concrete non-vacuity witnesses (`cos_fixed_point`, `quadratic_fixed_point`, `urysohn_intervals_explicit`, `unit_sphere_compact`). Higher-dimensional Brouwer fixed-point theorems (`n ≥ 2`), Urysohn metrization, and Stone–Čech compactification are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true GeneralTopologyClassicsCore.lean
```
