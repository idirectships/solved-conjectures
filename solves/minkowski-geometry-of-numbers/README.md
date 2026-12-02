# Geometry of Numbers: Blichfeldt's Theorem, Minkowski's Convex Body and Linear Forms Theorems, Lattice Hermite Ratios, and Dirichlet Approximation

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11H06` (Lattices and convex bodies), `11H31` (Lattice packing and covering), `11J13` (Simultaneous homogeneous approximation), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`426` LOC, `38` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`GeometryOfNumbersCore.lean`](./GeometryOfNumbersCore.lean)

## Summary of Verified Results

Formalizes foundational theorems in the geometry of numbers in ambient Euclidean coordinates, explicit root-lattice Hermite ratios, and simultaneous Dirichlet approximation:

- **Blichfeldt & Minkowski Convex Body Theorems:** Proves Blichfeldt's theorem for general lattices (`blichfeldt_lattice`), Minkowski's convex body theorem in strict and compact forms (`minkowski_convex_body_strict`, `minkowski_convex_body_compact`), integer-lattice and Euclidean specializations (`minkowski_convex_body_int_strict`, `minkowski_convex_body_int_compact`, `minkowski_convex_body_euclidean_compact`), and cube/Euclidean-ball shortest-vector bounds (`minkowski_cube_bound`, `minkowski_euclidean_sq_bound`, `minkowski_ball_bound`).
- **Explicit Lattice Shortest Vectors & Hermite Ratios:** Computes determinants, shortest nonzero vector norms, and exact Hermite ratios for `ℤⁿ` (`zn_det`, `zn_shortest_lower`, `zn_shortest_witness`), the hexagonal lattice `A₂` (`a2_det`, `a2_shortest_lower`, `a2_shortest_witness`, `a2_hermite_ratio`), and the checkerboard lattice `D₄` (`d4_det`, `d4_shortest_lower`, `d4_shortest_witness`, `d4_hermite_ratio`).
- **Minkowski's Linear Forms Theorem & Simultaneous Dirichlet Approximation:** Proves Minkowski's theorem on linear forms in strict and closed forms (`minkowski_linear_forms_strict`, `minkowski_linear_forms_le`) and derives simultaneous and 1D Dirichlet Diophantine approximation (`simultaneous_dirichlet_approximation`, `dirichlet_1d_approximation`).

## Honest Scope Notice

This module proves Blichfeldt's theorem, Minkowski's convex body and linear forms theorems, simultaneous Dirichlet approximation, and exact Hermite ratios of the specific lattices `ℤⁿ`, `A₂`, and `D₄`. Minkowski's second theorem (successive minima), the LLL basis-reduction algorithm, exact optimality of `A₂` and `D₄` among all lattices in dimensions `2` and `4`, and higher-dimensional root/Leech lattices (`E₈`, `Λ₂₄`) are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true GeometryOfNumbersCore.lean
```
