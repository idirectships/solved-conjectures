# Spectral Mixing for Finite Reversible Markov Chains

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `60J10` (Markov chains, discrete-time Markov processes on discrete state spaces), `15B51` (Stochastic matrices), `15A42` (Inequalities involving eigenvalues and eigenvectors), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`592` LOC, `47` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MarkovMixingCore.lean`](./MarkovMixingCore.lean)

## Summary of Verified Results

Formalizes the `L²(π)` spectral theory and quantitative total-variation mixing bounds for finite reversible Markov chains with strictly positive stationary distribution `π`:

- **Reversibility & Symmetrization:** Proves stationarity, mean preservation, and `L²(π)` self-adjointness of reversible transition matrices `P` and their powers `P^t` (`stationary`, `mean_preserved`, `self_adjoint`, `stochastic_pow`, `stationary_pow`, `reversible_pow`). Conjugation by `diag(√π)` yields the real symmetric matrix `symmMatrix P π` (`symmMatrix_isHermitian`, `symmMatrix_pow`, `sqrt_eigenvector`) with all eigenvalues in `[-1, 1]` and top eigenvalue `1` (`ordered_eigenvalue_mem_Icc`, `largest_eigenvalue`).
- **Second-Largest Eigenvalue Modulus (SLEM) & `L²` Contraction:** Defines the SLEM `λ_* ∈ [0, 1]` (`slem_nonneg`, `slem_le_one`) and proves `L²(π)` and variance contraction `‖P^t f - E_π[f]‖_{L²(π)} ≤ λ_*^t ‖f - E_π[f]‖_{L²(π)}` (`spectral_contraction`, `spectral_contraction_pow`, `variance_contraction_pow`).
- **Total-Variation Mixing & Lazy Chains:** Proves the Cauchy–Schwarz bridge `‖μ - π‖_TV ≤ (1/2) ‖μ/π - 1‖_{L²(π)}` (`tv_le_weighted_L2`), the exponential total-variation mixing bound `‖δ_x P^t - π‖_TV ≤ (1/2) √((1 - π(x))/π(x)) λ_*^t` (`spectral_mixing_bound`), and preservation of stochasticity, reversibility, and nonnegative spectrum `[0, 1]` for the lazy chain `(I + P) / 2` (`lazy_stochastic`, `lazy_reversible`, `lazy_ordered_eigenvalue_mem_Icc`).

## Honest Scope Notice

This module treats discrete-time Markov chains on finite state spaces with a given strictly positive reversible stationary distribution `π`. Existence and uniqueness of stationary distributions for general irreducible chains, continuous-time semigroups, conductance/Cheeger bounds for non-regular chains, and log-Sobolev inequalities are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true MarkovMixingCore.lean
```
