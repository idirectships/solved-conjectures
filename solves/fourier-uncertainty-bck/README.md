# Fourier Uncertainty, Radial Laguerre–Gaussian Eigenfunctions, and BCK Sign-Uncertainty Bounds

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `42B10` (Fourier and Fourier–Stieltjes transforms), `42A38` (Fourier transforms in one variable), `33C45` (Orthogonal polynomials and functions of hypergeometric type), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`1,799` LOC, `46` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FourierUncertaintyCore.lean`](./FourierUncertaintyCore.lean)
- **Exact-`ℚ` Companion Certifier (`269` LOC, zero-float SymPy Descartes/Sturm isolation):**
  - [`bck_frontier_check.py`](./bck_frontier_check.py)

## Separation of Kernel-Verified Lean Proofs vs. Exact-`ℚ` Companion Certificates

1. **Kernel-Verified in Lean `v4.35.0` ([`FourierUncertaintyCore.lean`](./FourierUncertaintyCore.lean)):**
   - **Discrete Fourier Uncertainty on `ZMod N`:** Polarized Plancherel identity, Parseval's theorem for `ZMod.dft`, the Donoho–Stark / Matolcsi–Szűcs multiplicative bound `N ≤ |supp(f)| · |supp(𝓕 f)|`, and the AM–GM additive corollary `2√N ≤ |supp(f)| + |supp(𝓕 f)|`.
   - **Continuous Radial Laguerre–Gaussian Eigenfunctions on `ℝᵈ`:** Rigorous differentiation under the integral sign of Mathlib's `fourier_gaussian_innerProductSpace`, yielding exact Fourier eigenfunction identities for `L_k^(d/2 - 1)(2π‖x‖²) exp(-π‖x‖²)` at `k ∈ {0, 1, 2, 3, 4, 6}` in every dimension `d : ℕ`.
   - **Bourgain–Clozel–Kahane (2010) Sign-Uncertainty Witnesses (`IsBCKWitness d r f`):** General-dimension degree-2 bound `r = √((d + 2)/(2π))` for all `d ≥ 1` (instantiated for `d ∈ {1, 2, 4, 8, 12}`), degree-4 exact rational witness for `d = 1` (`u₀ = 23/10`), and degree-6 exact rational/integer witnesses for `d = 8` (`u₀ = 19/2`) and `d = 12` (`u₀ = 13`).
2. **Certified in Exact `ℚ` Arithmetic Outside Lean ([`bck_frontier_check.py`](./bck_frontier_check.py)):**
   - Higher-degree radial `+1` Laguerre linear-programming search followed by exact `ℚ` Descartes/Sturm real-root isolation.
   - Certifies the degree-40 `d = 2` upper bound `A₊(2) < 0.755551066` (improving the `0.756207` benchmark) and degree-38 `d = 12` upper bound `A₊(12) < 1.414218648`. These high-degree polynomial certificates are checked in exact rational arithmetic by `bck_frontier_check.py`, not inside Lean.

## Reproduction

### Lean `v4.35.0` Kernel Verification

```bash
lake env lean -DwarningAsError=true FourierUncertaintyCore.lean
```

### Exact-`ℚ` Companion Script

Requires Python 3.10+ with `numpy`, `scipy`, and `sympy`:

```bash
python3 bck_frontier_check.py
```
