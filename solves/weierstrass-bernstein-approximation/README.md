# Weierstrass Approximation Theorem via Bernstein Polynomials

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `41A10` (Approximation by polynomials), `41A25` (Rate of convergence, degree of approximation), `41A36` (Approximation by positive operators), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`324` LOC, `24` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`WeierstrassBernsteinApproximationCore.lean`](./WeierstrassBernsteinApproximationCore.lean)

## Summary of Verified Results

Formalizes the Bernstein operator on `[0, 1]`, its exact polynomial moments, shape-preserving properties, quantitative Chebyshev error bounds, uniform polynomial approximation, and quantitative Lipschitz convergence rates:

- **Bernstein Basis, Polynomial Evaluation & Exact Moments:** Defines `bernsteinBasis`, `bernsteinPoly`, `bernsteinBasisPoly`, and `bernsteinPolynomial` over `ℝ[X]`, proves evaluation bridges (`eval_bernsteinBasisPoly`, `eval_bernsteinPolynomial`), nonnegativity (`bernsteinBasis_nonneg`), partition of unity (`sum_bernsteinBasis`), exact reproduction of linear functions (`bernsteinPoly_id`), exact binomial variance `x(1 - x)/n` (`bernstein_variance`), second-moment formula (`bernsteinPoly_sq`), uniform variance ceiling `1/(4n)` (`bernstein_variance_le`), and endpoint interpolation (`bernsteinPoly_zero`, `bernsteinPoly_one`).
- **Positivity, Contractivity & Shape Preservation:** Proves positivity (`bernsteinPoly_nonneg`), order monotonicity (`bernsteinPoly_le`), sup-norm contractivity (`bernsteinPoly_contractive`), the forward-difference derivative identity (`hasDerivAt_bernsteinPoly`, `deriv_bernsteinPoly`), and preservation of monotonicity on `[0, 1]` (`bernsteinPoly_monotoneOn`).
- **Quantitative Chebyshev Bounds & Weierstrass Theorem:** Proves the quantitative modulus/Chebyshev approximation bounds (`bernsteinPoly_chebyshev`, `bernsteinPoly_chebyshev_simplified`), uniform convergence for continuous functions on `[0, 1]` (`bernsteinPoly_uniform`), and the Weierstrass polynomial approximation theorem (`polynomial_weierstrass`) via an explicit Bernstein witness.
- **Quantitative Lipschitz Convergence Rates:** Proves the pointwise variance-scaled Lipschitz bound `L √(x(1 - x)/n)` (`bernsteinPoly_lipschitz_variance`), the uniform `L / (2 √n)` rate (`bernsteinPoly_lipschitz_rate`), and the concrete instantiation for `f(t) = |t - 1/2|` (`absHalf_lipschitz`, `absHalf_rate`).

## Honest Scope Notice

The operator is formalized on the canonical unit interval `[0, 1]`. In `polynomial_weierstrass`, the approximating polynomial is given by an explicit Bernstein witness `bernsteinPolynomial f N`, while the degree threshold `N` is extracted non-constructively from `ContinuousOn` via Heine–Cantor uniform continuity and `Classical.choice` (`bernsteinPoly_uniform`). Fully quantitative bounds without compactness choice are provided directly in `bernsteinPoly_chebyshev_simplified` and `bernsteinPoly_lipschitz_rate`.

## Reproduction

```bash
lake env lean -DwarningAsError=true WeierstrassBernsteinApproximationCore.lean
```
