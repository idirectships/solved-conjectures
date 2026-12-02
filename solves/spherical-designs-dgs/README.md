# Spherical Designs of Strengths 1, 2, and 3 (Delsarte–Goethals–Seidel Bounds)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `52C17` (Packing and covering in `n` dimensions), `05B30` (Other designs, configurations), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`412` LOC, `36` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SphericalDesignsCore.lean`](./SphericalDesignsCore.lean)

## Summary of Verified Results

Formalizes spherical `t`-designs on `S^{d-1} ⊂ ℝ^d` for strengths `t ∈ {1, 2, 3}` via coordinate moments and establishes the Delsarte–Goethals–Seidel (1977) cardinality lower bounds and tight examples:

- **Coordinate and Directional Moments:** Proves equivalence between coordinate-moment and directional-moment formulations for strengths `1` and `2` (`isSpherical1Design_iff_directional`, `isSpherical2Design_iff_directional`), the forward directional implication for strength `3` (`IsSpherical3Design.directional`), and antipodal odd-moment vanishing (`IsAntipodal.isSpherical1Design`, `IsAntipodal.isSpherical3Design`).
- **Delsarte–Goethals–Seidel Cardinality Bounds & Tightness:** Proves `2 ≤ C.card` for 1-designs, `d + 1 ≤ C.card` for 2-designs (via the rank of the diagonal Gram matrix), and `2d ≤ C.card` for 3-designs (via the nonnegative cubic weight `(1 + t) t²`), together with the tight inner-product characterization `dot x y ∈ {-1, 0}` at `|C| = 2d`.
- **Sharpness Witnesses:** Constructs the `d`-dimensional cross-polytope as a tight spherical 3-design for all `d ≥ 1` (`crossPolytope_isSpherical3Design`, `crossPolytope_tight`) and the regular tetrahedron in `ℝ³` as a tight 2-design that is not a 3-design (`regularTetrahedron_tight`, `regularTetrahedron_not_isSpherical3Design`).

## Honest Scope Notice

This module formalizes spherical `t`-designs for `t ∈ {1, 2, 3}` on finite point sets without multiplicities (`Finset`), together with the DGS lower bounds and sharpness constructions for those strengths. General strength `t ≥ 4` spherical designs, harmonic polynomial decompositions of arbitrary degree, and the Bannai–Damerell classification of tight spherical designs are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true SphericalDesignsCore.lean
```
