# Fourier Uncertainty, Radial Laguerre–Gaussian Eigenfunctions, Cohn–Elkies Packing Bounds, and BCK Sign-Uncertainty

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `42B10` (Fourier and Fourier–Stieltjes transforms), `42A38` (Fourier transforms in one variable), `33C45` (Orthogonal polynomials and functions of hypergeometric type), `52C17` (Packing and covering in $n$ dimensions), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`5,454` LOC across `4` modules, `246` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FourierUncertaintyCore.lean`](./FourierUncertaintyCore.lean) (`1,799` LOC, `46` theorems/lemmas)
  - [`FourierPackingPhase2.lean`](./FourierPackingPhase2.lean) (`1,549` LOC, `98` theorems/lemmas)
  - [`BckD2Deg70Certificate.lean`](./BckD2Deg70Certificate.lean) (`1,011` LOC, `51` theorems/lemmas)
  - [`BckD2Deg108Certificate.lean`](./BckD2Deg108Certificate.lean) (`1,095` LOC, `51` theorems/lemmas)
- **Exact-`ℚ` Companion Certifier (`269` LOC, zero-float SymPy Descartes/Sturm isolation):**
  - [`bck_frontier_check.py`](./bck_frontier_check.py)

## Summary of Verified Results

### 1. Discrete Donoho–Stark, Low-Degree Radial Eigenfunctions & BCK Witnesses (`FourierUncertaintyCore.lean`)

- **Discrete Fourier Uncertainty on `ZMod N`:** Polarized Plancherel identity, Parseval's theorem for `ZMod.dft`, the Donoho–Stark / Matolcsi–Szűcs multiplicative bound `N ≤ |supp(f)| · |supp(𝓕 f)|`, and the AM–GM additive corollary `2√N ≤ |supp(f)| + |supp(𝓕 f)|`.
- **Continuous Radial Laguerre–Gaussian Eigenfunctions on `ℝᵈ`:** Rigorous differentiation under the integral sign of Mathlib's `fourier_gaussian_innerProductSpace`, yielding exact Fourier eigenfunction identities for `L_k^(d/2 - 1)(2π‖x‖²) exp(-π‖x‖²)` at `k ∈ {0, 1, 2, 3, 4, 6}` in every dimension `d : ℕ`.
- **Bourgain–Clozel–Kahane (2010) Sign-Uncertainty Witnesses (`IsBCKWitness d r f`):** General-dimension degree-2 bound `r = √((d + 2)/(2π))` for all `d ≥ 1` (instantiated for `d ∈ {1, 2, 4, 8, 12}`), degree-4 exact rational witness for `d = 1` (`u₀ = 23/10`), and degree-6 exact rational/integer witnesses for `d = 8` (`u₀ = 19/2`) and `d = 12` (`u₀ = 13`).

### 2. Cohn–Elkies Linear-Programming Bounds, All-Degree Laguerre Eigenfunctions & Pure-Kernel Degree-40 `A₊(2)` Certificate (`FourierPackingPhase2.lean`)

- **Cohn–Elkies Sphere-Packing LP Framework:** Proves the unconditional 1D Cohn–Elkies linear-programming bound (`cohn_elkies_1d_poisson_lp_bound`) with Poisson summation derived for Schwartz functions, together with the `d`-dimensional lattice LP bounds (`cohn_elkies_lattice_lp_bound`, `cohn_elkies_zlattice_bound`, `cohn_elkies_packing_density_bound`, `cohn_elkies_linear_image_bound`) for explicit linear-image lattices and their duals, plus a Gaussian example (`cohn_elkies_gaussian_example`).
- **All-Degree Radial Laguerre–Gaussian Eigenfunctions:** Proves `fourier_laguerre_eigenfunction` unconditionally for every degree and every dimension `d`.
- **Pure-Kernel Degree-40 BCK Sign-Uncertainty Bound for `d = 2`:** Certifies a shifted sum-of-squares degree-40 radial Laguerre witness directly inside the Lean 4 kernel (`bck_d2_degree40_witness`, `aplus_two_lt`, `aplus_two_lt_cohn_goncalves`), proving `A₊(2) < 0.755551066 < 0.756207` (strictly improving the Cohn–Gonçalves `0.756207` benchmark) with zero external oracle and zero `native_decide`, alongside degree-4/6/8 witnesses for `d ∈ {2, 3, 4}`.

### 3. Pure-Kernel Degree-70 `A₊(2)` Certificate (`BckD2Deg70Certificate.lean`)

- **Degree-70 Shifted-SOS BCK Witness for `d = 2`:** Certifies a degree-70 even radial Laguerre witness directly inside the Lean 4 kernel via `decide +kernel` (`bck_d2_degree70_witness`, `d2_degree70_radius_lt`, `aplus_two_lt_deg70`), proving `A₊(2) < 0.755302080` with `r = √((8914712 / 2487059) / (2π))`.
- **Margin over Benchmarks:** Proves `aplus_two_margin_over_cohn_goncalves` (`A₊(2) + 0.0009049 < 0.756207`, beating the Cohn–Gonçalves 2019 upper bound by more than `0.0009049`) and `d2_degree70_beats_degree40` (strictly improving the degree-40 certificate `< 0.755551066` in `FourierPackingPhase2.lean`), with zero external oracle and zero `native_decide`.

### 4. Pure-Kernel Degree-108 `A₊(2)` Certificate (`BckD2Deg108Certificate.lean`)

- **Degree-108 Shifted-SOS BCK Witness for `d = 2`:** Certifies a degree-108 even radial Laguerre witness directly inside the Lean 4 kernel via `decide +kernel` (`bck_d2_degree108_witness`, `aplus_two_lt_deg108`), proving `A₊(2) < 0.755242110` with `r = √((3565854 / 994973) / (2π))`.
- **Margin over Benchmarks:** Proves `aplus_two_margin_over_cohn_goncalves` (`A₊(2) + 0.00096489 < 0.756207`, beating the Cohn–Gonçalves 2019 upper bound by more than `0.00096489`) and `d2_degree108_beats_degree70` (strictly improving the degree-70 certificate `< 0.755302080` in `BckD2Deg70Certificate.lean`), with zero external oracle and zero `native_decide`.

### 5. Companion Exact-`ℚ` Search & Isolation Script (`bck_frontier_check.py`)

- Higher-degree radial `+1` Laguerre linear-programming search followed by exact `ℚ` Descartes/Sturm real-root isolation.
- Reproduces the degree-40 `d = 2` upper bound `A₊(2) < 0.755551066` (now superseded by the pure-kernel degree-70 certificate `< 0.755302080` and degree-108 certificate `< 0.755242110`) and checks the degree-38 `d = 12` upper bound `A₊(12) < 1.414218648` outside Lean.

## Honest Scope Notice

In `FourierPackingPhase2.lean`, the 1D Cohn–Elkies bound (`cohn_elkies_1d_poisson_lp_bound`) proves Poisson summation unconditionally for Schwartz functions, whereas the general `d`-dimensional lattice LP bounds (`cohn_elkies_linear_image_bound`, `cohn_elkies_lattice_lp_bound`, `cohn_elkies_zlattice_bound`) take Poisson summation `hs` as an explicit hypothesis; Viazovska's modular-form magic functions for `E₈` and `Λ₂₄` are not formalized here. The degree-40 (`FourierPackingPhase2.lean`), degree-70 (`BckD2Deg70Certificate.lean`), and degree-108 (`BckD2Deg108Certificate.lean`) `d = 2` upper bounds are verified purely in the Lean kernel, while the degree-38 `d = 12` bound in `bck_frontier_check.py` remains checked in exact `ℚ` Python/SymPy arithmetic outside Lean.

## Reproduction

### Lean `v4.35.0` Kernel Verification

```bash
lake env lean -DwarningAsError=true FourierUncertaintyCore.lean
lake env lean -DwarningAsError=true FourierPackingPhase2.lean
lake env lean -DwarningAsError=true BckD2Deg70Certificate.lean
lake env lean -DwarningAsError=true BckD2Deg108Certificate.lean
```

### Exact-`ℚ` Companion Script

Requires Python 3.10+ with `numpy`, `scipy`, and `sympy`:

```bash
python3 bck_frontier_check.py
```
