# Spherical Codes, Gegenbauer Polynomials, Degree-3 Delsarte LP Bounds, and Gerzon's Bound

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `52C17` (Packing and covering in `n` dimensions), `33C45` (Orthogonal polynomials and functions of hypergeometric type), `05B30` (Other designs, configurations), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`1,145` LOC, `42` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`DelsarteSphericalLP.lean`](./DelsarteSphericalLP.lean)

## Summary of Verified Results

Formalizes normalized Gegenbauer (zonal spherical) polynomials on `S^{d-1}` (`d ≥ 2`, recovering Chebyshev `T_k` at `d = 2`), explicit tensor sum-of-squares positive-semidefiniteness for degrees `0, 1, 2, 3`, the degree-`≤ 3` spherical Delsarte linear programming upper bound, its classical specializations, and Gerzon's absolute bound for equiangular lines:

- **Explicit PSD via Traceless Symmetric Tensors:** Proves `gegenbauer_zero_psd` through `gegenbauer_three_psd` by constructing explicit traceless symmetric tensor inner products for degrees `0, 1, 2, 3`, establishing positive-semidefiniteness of the kernel matrices `[P_k(⟨x_i, x_j⟩)]`.
- **Spherical Delsarte LP Bound (Degree `≤ 3`):** Proves `spherical_delsarte_lp_bound` (and degree-1 bound for all `d`) for any nonnegative Gegenbauer expansion `f(t) = ∑_{k=0}^3 c_k P_k(t)` that is nonpositive on pairwise inner products of distinct code points.
- **Classical Specializations & Gerzon's Absolute Bound:** Derives the negative inner-product bound, simplex bound (`|C| ≤ d + 1`), Rankin orthoplex bound (`|C| ≤ 2d`), Delsarte–Goethals–Seidel / Welch relative bound and Welch coherence lower bound, orthonormal bound, degree-3 antipodal Welch bound, and — independently via upper-triangular rank-one projections — Gerzon's absolute bound `|C| ≤ d(d+1)/2` for equiangular lines (`gerzon_equiangular_bound`, `gerzon_equiangular_bound_abs`).

### Scope Note

This module formalizes the spherical Delsarte LP upper bound up to degree `3` via explicit traceless tensor sum-of-squares certificates (and Gerzon's absolute bound independently). Higher-degree spherical harmonic addition theorems (`k ≥ 4`), kissing-number LP certificates in `d = 8, 24`, and primal LP solvers are outside the scope of this module.

## Reproduction

```bash
lake env lean -DwarningAsError=true DelsarteSphericalLP.lean
```
