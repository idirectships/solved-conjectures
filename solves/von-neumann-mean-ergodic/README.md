# Von Neumann's Mean Ergodic Theorem on Hilbert Spaces

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `37A30` (Ergodic theorems, spectral theory, Markov operators), `47A35` (Ergodic theory of linear operators), `46C05` (Hilbert and pre-Hilbert spaces), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`244` LOC, `28` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MeanErgodicHilbertCore.lean`](./MeanErgodicHilbertCore.lean)

## Summary of Verified Results

Provides a self-contained proof of von Neumann's mean ergodic theorem for contractions on real or complex Hilbert spaces (importing only `Mathlib.Analysis.InnerProductSpace.Adjoint`):

- **Fixed-Point & Adjoint Symmetry:** Proves that for any contraction `‖T‖ ≤ 1`, the fixed-point subspaces of `T` and its adjoint `T†` coincide (`adjoint_fixed_of_fixed`, `fixed_iff_adjoint_fixed`, `fixedSubspace_eq_fixedSubspace_adjoint`).
- **Orthogonal Ergodic Splitting:** Establishes the orthogonal complement identities and unique Hilbert-space decomposition `H = Fix(T) ⊕ closure(range(1 - T))` (`orthogonal_coboundaryRange_eq_fixedSubspace`, `orthogonal_fixedSubspace_eq_closure_coboundaryRange`, `isCompl_fixedSubspace_closure_coboundaryRange`, `ergodic_splitting_eq`, `unique_ergodic_splitting`).
- **Cesàro Convergence & Corollaries:** Proves uniform contractivity of the Cesàro averages (`norm_ergodicAvg_le`), the explicit `2 ‖z‖ / N` telescoping decay on coboundaries `z - T z` (`norm_ergodicAvg_coboundary_le`, `tendsto_ergodicAvg_coboundary`), norm convergence to the orthogonal projection onto `Fix(T)` (`mean_ergodic_theorem`), and corollaries for linear isometries and unitary/isometric equivalences (`mean_ergodic_theorem_isometry`, `mean_ergodic_theorem_linearIsometryEquiv`).

## Honest Scope Notice

Mathlib already contains a proof of the convergence statement (`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` in `Mathlib.Analysis.InnerProductSpace.MeanErgodic`). This module provides an independent, self-contained Hilbert-space development via adjoints and explicit coboundary telescoping; Banach-space generalizations (Yosida's theorem) and pointwise ergodic theorems (Birkhoff's theorem) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true MeanErgodicHilbertCore.lean
```
