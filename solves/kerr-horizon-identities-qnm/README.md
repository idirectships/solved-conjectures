# Kerr and de Sitter Horizon Identities and Teukolsky–Starobinsky Algebraic Bounds

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `83C57` (Black holes), `83C20` (Classes of solutions; algebraically special solutions, metrics with symmetries), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`560` LOC, `88` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`KerrQnmPhase2.lean`](./KerrQnmPhase2.lean)

## Summary of Verified Results

Formalizes real algebraic identities, reflection symmetries, and conditional sign bounds for spin-1 and spin-2 Teukolsky–Starobinsky constants, Kerr black-hole horizon thermodynamics, superradiant flux thresholds, and RN-dS / SdS surface gravities:

- **Spin-1 & Spin-2 Teukolsky–Starobinsky Constants:** Proves factored and completed-square identities, spin/frequency reflection symmetries, Schwarzschild limits (`[ℓ(ℓ+1)]²` and `L²(L+2)²`), axisymmetric bounds, and conditional positivity envelopes for both `tsConst1` and `tsConst2` (with `B2_square_identity` and `tsConst2_lower_envelope`).
- **Kerr Horizon Geometry, Thermodynamics & Flux:** Verifies horizon sum/gap/product identities (`r_+ + r_- = 2M`, `r_+ r_- = a²`), horizon areas and area-product law, surface gravities `κ_+ < κ_-` and Schwarzschild upper bound `κ_+ ≤ 1/(4M)`, Hawking temperature, horizon angular velocity `Ω_H`, Smarr's formula, and the superradiant horizon-flux sign threshold `ω(ω - m Ω_H) < 0`.
- **RN-dS & SdS Surface Gravities:** Establishes positivity of `rndsKappaPlus` and `rndsKappaCosmo` and proves `sds_cosmo_lt_plus` (`κ_c < κ_+`) on the physical horizon-root constraint surface.

### Scope Note

This module proves algebraic identities and conditional sign bounds treating the Teukolsky separation eigenvalues (`lam`, `L`) as real parameters. Deriving these formulas from the linearized Einstein–Maxwell field equations or establishing a quasinormal-mode spectrum is outside the scope of this module.

## Reproduction

```bash
lake env lean -DwarningAsError=true KerrQnmPhase2.lean
```
