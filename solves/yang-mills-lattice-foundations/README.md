# Lattice Gauge Theory Foundations in Lean 4 (`YangMillsLatticeCore`, `YangMillsSU2Phase2`, `YangMillsSU3AndCluster`, `YangMillsSUNGeneral`)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `81T25` (Quantum field theory on lattices), `22E46` (Semisimple Lie groups and their representations), `05C30` (Enumeration in graph theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`3,632` LOC total, `297` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`YangMillsLatticeCore.lean`](./YangMillsLatticeCore.lean) (`1,081` LOC, `59` theorems/lemmas) — Finite-lattice local gauge invariance on arbitrary directed graphs (`SU(2)`, `U(1)`, `ℤ₂`), abstract finite-state reflection positivity / Schur-product PSD and Cauchy–Schwarz, independent-plaquette `ℤ₂` area law, and exact 2×2 transfer-matrix spectral gap and periodic-ring correlation decay.
  - [`YangMillsSU2Phase2.lean`](./YangMillsSU2Phase2.lean) (`545` LOC, `49` theorems/lemmas) — `SU(2)` Weyl characters, Chebyshev recurrence, Clebsch–Gordan product rule, orthogonality against the normalized Weyl measure `(2/π) sin² θ`, folded Wilson character ratio bounds (`0 < c₁/c₀ ≤ tanh(2β)` and `c₁/c₀ < 1/8` for `0 < β < 1/16`), independent-plaquette expectation, and nearest-neighbor lattice walk-counting majorant.
  - [`YangMillsSU3AndCluster.lean`](./YangMillsSU3AndCluster.lean) (`689` LOC, `72` theorems/lemmas) — `SU(3)` highest-weight Weyl dimension integrality/rigidity, quadratic Casimir gaps in the full and zero-triality sectors (`C₂(1,0) = C₂(0,1) = 4/3`, `C₂(1,1) = 3`), planar heat-kernel Casimir-scaling ratios, and rooted connected 4D hypercubic plaquette-animal counting via spanning-tree traversal with explicit geometric majorant convergence radius and exponential decay rate.
  - [`YangMillsSUNGeneral.lean`](./YangMillsSUNGeneral.lean) (`1,317` LOC, `117` theorems/lemmas) — General `SU(N)` (`N ≥ 2`) Weyl dimension and quadratic Casimir sum rules (`C₂^adj(N) / C₂^fund(N) = 2N² / (N² - 1)` decreasing strictly to `2⁺`), `'t Hooft` large-`N` coupling scaling (`λ = g² N` fixed implies `σ_fund(N) → λ/4`, `σ_adj(N) = λ/2`), and general `d`-dimensional (`d ≥ 2`) hypercubic plaquette edge-adjacency degree `4(2d - 3)`, Euler-tour plaquette-animal bound `(4(2d - 3))^(2(A - 1))`, explicit convergence radius `β₀(d) = 1 / (4(2d - 3))²`, and positive exponential majorant decay rate.

## Honest Scope Notice

> **Scope Limitation:** These four modules are kernel-verified finite-lattice, representation-theoretic, and combinatorial building blocks. They are **not** a proof of the four-dimensional continuum Yang–Mills existence and mass gap Millennium Problem, which remains open.

Specifically:
- **No continuum limit or interacting 4D mass gap:** No continuum scaling limit, Osterwalder–Schrader reconstruction on `ℝ⁴`, or interacting 4D transfer-matrix spectral gap is formalized.
- **No Migdal–Witten axial-gauge reduction or Peter–Weyl completeness:** Independent-plaquette expectations are defined directly on finite plaquette sets; Peter–Weyl completeness `exp(β χ₁) = ∑ d_n c_n χ_n` is not formalized.
- **Majorant vs. full polymer cluster expansion:** The 4D walk and plaquette-animal majorants establish combinatorial entropy bounds and exponential decay of the majorant series; application to interacting gauge-field correlations requires separate control of cluster expansion coefficients.

## Reproduction

From any Lean `v4.35.0` Lake workspace with Mathlib:

```bash
lake env lean -DwarningAsError=true YangMillsLatticeCore.lean
lake env lean -DwarningAsError=true YangMillsSU2Phase2.lean
lake env lean -DwarningAsError=true YangMillsSU3AndCluster.lean
lake env lean -DwarningAsError=true YangMillsSUNGeneral.lean
```
