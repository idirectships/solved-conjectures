# Chebyshev Minimax Extremality, Optimal Nodal Polynomials, and Derivative Inequalities

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `41A10` (Approximation by polynomials), `33C45` (Orthogonal polynomials), `26D05` (Inequalities for trigonometric functions and polynomials), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`337` LOC, `28` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ChebyshevExtremalCore.lean`](./ChebyshevExtremalCore.lean)

## Summary of Verified Results

Packages and extends Mathlib's Chebyshev extremality infrastructure to establish minimax approximation, nodal optimality, and polynomial derivative/growth inequalities on `[-1, 1]`:

- **Minimax Monic Extremality & Uniqueness:** Proves that the normalized first-kind Chebyshev polynomial `2^{1-n} T_n` uniquely minimizes the uniform norm on `[-1, 1]` among all real monic polynomials of degree `n ≥ 1`, attaining norm `2^{1-n}` (`monicChebyshev_sup_norm_eq`, `eq_monicChebyshev_of_sup_norm_le`, `chebyshev_minimax_monic`).
- **Optimal Nodal Polynomial & Degree-`n` Lagrange Error:** Factors `2^{1-n} T_n` over the `n` cosine nodes, proves its uniform-norm minimality among all `n`-node monic nodal polynomials (`nodalPoly_minimax_lower_bound`), and establishes the exact uniform error of Lagrange interpolation at Chebyshev nodes for polynomials of degree at most `n` (`chebyshev_interpolation_error`, `chebyshev_interpolation_error_sup_norm`).
- **Bernstein, Markov, & Exterior Growth Inequalities:** Proves the Bernstein and Markov inequalities for `T_n` itself (`chebyshev_bernstein`, `chebyshev_markov`), the exterior growth bound `|p(x)| ≤ |T_n(x)|` for `|x| ≥ 1` (`chebyshev_exterior_growth`), the endpoint Markov inequality `|p'(±1)| ≤ n²` for arbitrary bounded degree-`n` polynomials (`markov_endpoints`), and the full-interval Markov inequality for degree `≤ 2` (`markov_quadratic`).

### Scope Note

This module packages and extends Mathlib's `Chebyshev.Extremal` and `RootsExtrema` lemmas. The general `C^n` interpolation remainder formula for non-polynomial smooth functions and the general interior Markov brothers' inequality for arbitrary degree `n ≥ 3` across all `x ∈ [-1, 1]` are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true ChebyshevExtremalCore.lean
```
