# Schwarzschild Effective Potentials, Chandrasekhar–Detweiler Identities, Photon Sphere, and ISCO

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `83C57` (Black holes), `83C10` (Equations of motion in general relativity), `34L40` (Particular ordinary differential operators), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`445` LOC, `50` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BlackHolePotentialsCore.lean`](./BlackHolePotentialsCore.lean)

## Summary of Verified Results

Formalizes exterior positivity, Darboux–superpotential factorizations, and geodesic extremality theorems in Schwarzschild spacetime (`r > 2M`, `M > 0`):

- **Regge–Wheeler & Zerilli Exterior Positivity:** Proves strict positivity for all exterior radii `r > 2M` of the scalar (`s = 0`), electromagnetic (`s = 1`), and axial gravitational (`s = 2`, `ℓ ≥ 2`) Regge–Wheeler potentials (`reggeWheeler_pos`) as well as the polar gravitational Zerilli potential (`zerilli_pos`, `zerilli_mode_pos`), together with vanishing at the event horizon `r = 2M`.
- **Chandrasekhar–Detweiler Identities:** Proves the radial superpotential derivative identity and expresses both the Regge–Wheeler and Zerilli gravitational potentials via the same superpotential (`reggeWheeler_darboux`, `zerilli_darboux`, `darboux_difference`), establishing their algebraic isospectral partner structure.
- **Photon Sphere & Timelike ISCO:** Characterizes the photon sphere at `r = 3M` as the unique global maximum of the null effective potential on `r > 0` (with critical impact parameter `b_c² = 27 M²` and strict monotonicity on each side) and classifies timelike circular orbits via the second radial derivative at fixed angular momentum, proving stability for `r > 6M`, marginal stability at the ISCO `r = 6M` (with `L² = 12 M²`, `E² = 8/9`), and instability for `3M < r < 6M`.

### Scope Note

This module covers Schwarzschild geometry only. The tortoise coordinate `r_*` is represented algebraically through multiplication by the Schwarzschild lapse factor `f(r) = 1 - 2M/r` rather than defined as a separate coordinate map; Kerr perturbations and full spectral/scattering theory are outside the scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true BlackHolePotentialsCore.lean
```
