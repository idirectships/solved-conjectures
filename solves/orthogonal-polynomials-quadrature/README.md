# Orthogonal Polynomials, Christoffel–Darboux, and Gaussian Quadrature

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `33C45` (Orthogonal polynomials and functions of hypergeometric type), `42C05` (Orthogonal functions and polynomials, general theory), `65D32` (Numerical quadrature and cubature formulas), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`1,078` LOC, `65` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`OrthogonalPolynomialsQuadratureCore.lean`](./OrthogonalPolynomialsQuadratureCore.lean)

## Summary of Verified Results

Formalizes the classical theory of monic orthogonal polynomials and Gaussian quadrature over an arbitrary positive-definite linear functional `L : ℝ[X] →ₗ[ℝ] ℝ` satisfying `p ≠ 0 → 0 < L (p * p)`:

- **Positive-Definite Linear Functionals & Inner Product:** Induces the bilinear inner product `⟪p, q⟫ = L (p * q)`, self-adjointness of multiplication by `X`, and the Cauchy–Schwarz inequality.
- **Gram–Schmidt Orthogonal Polynomials & Minimality:** Constructs the monic orthogonal polynomial sequence `P_n`, proves orthogonality to all polynomials of degree `< n`, Fourier-orthogonal basis expansion, uniqueness of monic orthogonal polynomials, and unique `L^2`-norm minimality among monic degree-`n` polynomials.
- **Three-Term Recurrence & Christoffel–Darboux Formulas:** Establishes `X * P_{n+1} = P_{n+2} + α_{n+1} P_{n+1} + β_n P_n` with `β_n = ‖P_{n+1}‖² / ‖P_n‖² > 0`, off-diagonal and confluent Christoffel–Darboux identities, strict positivity of the diagonal reproducing kernel, absence of common real roots of consecutive orthogonal polynomials, and simplicity of all real roots.
- **Gaussian Quadrature & Sharpness:** Proves Lagrange interpolatory quadrature, Gaussian quadrature exactness for all polynomials of degree `< 2n` (`gaussian_quadrature_exact`), strict positivity and sum identity for Gaussian weights, and universal sharpness showing no `n`-point quadrature rule is exact on degree `2n`.
- **Concrete Legendre Instantiation:** Instantiates the framework on `∫_{-1}^1 f(x) dx`, computing `P_0 = 1`, `P_1 = X`, `P_2 = X^2 - 1/3`, proving exact 2-point Gauss–Legendre quadrature at `±1 / √3` with weights `1, 1` for all polynomials of degree `< 4` (`gauss_legendre_two_point_exact`), and demonstrating explicit failure at degree `4` (`0 ≠ 8/45`, `gauss_legendre_two_point_fails_deg4`).

## Honest Scope Notice

The abstract functional layer assumes a positive-definite linear functional `L : ℝ[X] →ₗ[ℝ] ℝ` without assuming an underlying Borel measure. General existence of `n` distinct real roots of `P_n`, root interlacing between `P_n` and `P_{n+1}`, and root location inside the support of a representing measure are out of scope for the abstract layer; for the Legendre instantiation at `n = 2`, distinct real roots in `(-1, 1)` are discharged explicitly.

## Reproduction

```bash
lake env lean -DwarningAsError=true OrthogonalPolynomialsQuadratureCore.lean
```
