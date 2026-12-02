# Combinatorial Convex Geometry in `ℝ^d`: Radon, Carathéodory, Helly, Centerpoint, and Simplex Sharpness

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `52A35` (Helly-type theorems and geometric transversal theory), `52A37` (Other problems of combinatorial convexity), `52A20` (Convex sets in `n` dimensions), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`326` LOC, `17` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ConvexGeometryTrioCore.lean`](./ConvexGeometryTrioCore.lean)

## Summary of Verified Results

Provides self-contained Lean 4 proofs of the classical combinatorial convexity theorems for finite configurations in `Fin d → ℝ`:

- **Radon's Theorem (1921):** Proves that any `d + 2` points in `ℝ^d` admit a partition into two nonempty disjoint subsets whose convex hulls intersect (`radon_theorem`).
- **Carathéodory's Theorem:** Proves that every point in the convex hull of a finite set (or arbitrary set) in `ℝ^d` is a convex combination of at most `d + 1` points (`caratheodory_theorem`, `caratheodory_convexHull`).
- **Helly's Theorem (1923):** Proves that a finite family of at least `d + 1` convex sets in `ℝ^d` with every `(d + 1)`-subfamily intersecting has nonempty common intersection (`helly_theorem_finset`, `helly_theorem`).
- **Rado's Discrete Centerpoint Theorem (1946):** Proves that any nonempty finite set `P ⊂ ℝ^d` admits a centerpoint `p` such that every closed half-space (or convex set) containing strictly more than `d / (d + 1) · |P|` points of `P` contains `p` (`centerpoint_theorem`).
- **Simplex Sharpness:** Certifies optimality of the `d + 1` threshold via the standard `d`-simplex (`simplex_no_radon_partition`, `simplexFacet_convex`, `simplex_facets_helly_sharp`).

## Honest Scope Notice

All results are formalized for finite configurations and finite families of convex sets in Euclidean space `Fin d → ℝ`. Infinite compact-family Helly extensions, continuous-measure centerpoint theorems, Tverberg's theorem, and fractional/colorful Helly theorems are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true ConvexGeometryTrioCore.lean
```
