# Black-Hole Effective Potentials, Photon Orbits, and ISCO (Schwarzschild and Kerr)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `83C57` (Black holes), `83C10` (Equations of motion in general relativity), `34L40` (Particular ordinary differential operators), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`1,024` LOC across `2` modules, `110` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BlackHolePotentialsCore.lean`](./BlackHolePotentialsCore.lean) (`445` LOC, `50` theorems/lemmas)
  - [`KerrGeodesicISCOCore.lean`](./KerrGeodesicISCOCore.lean) (`579` LOC, `60` theorems/lemmas)

## Summary of Verified Results

### 1. Schwarzschild Effective Potentials & ISCO (`BlackHolePotentialsCore.lean`)

Formalizes exterior positivity, Darboux–superpotential factorizations, and geodesic extremality theorems in Schwarzschild spacetime (`r > 2M`, `M > 0`):

- **Regge–Wheeler & Zerilli Exterior Positivity:** Proves strict positivity for all exterior radii `r > 2M` of the scalar (`s = 0`), electromagnetic (`s = 1`), and axial gravitational (`s = 2`, `ℓ ≥ 2`) Regge–Wheeler potentials (`reggeWheeler_pos`) as well as the polar gravitational Zerilli potential (`zerilli_pos`, `zerilli_mode_pos`), together with vanishing at the event horizon `r = 2M`.
- **Chandrasekhar–Detweiler Identities:** Proves the radial superpotential derivative identity and expresses both the Regge–Wheeler and Zerilli gravitational potentials via the same superpotential (`reggeWheeler_darboux`, `zerilli_darboux`, `darboux_difference`), establishing their algebraic isospectral partner structure.
- **Photon Sphere & Timelike ISCO:** Characterizes the photon sphere at `r = 3M` as the unique global maximum of the null effective potential on `r > 0` (with critical impact parameter `b_c² = 27 M²` and strict monotonicity on each side) and classifies timelike circular orbits via the second radial derivative at fixed angular momentum, proving stability for `r > 6M`, marginal stability at the ISCO `r = 6M` (with `L² = 12 M²`, `E² = 8/9`), and instability for `3M < r < 6M`.

### 2. Kerr Equatorial Circular Orbits, Photon Cubic & ISCO (`KerrGeodesicISCOCore.lean`)

Formalizes the algebraic horizon, circular-orbit specific energy and angular momentum, photon-orbit cubic, ISCO polynomial, and radiative-efficiency identities of Bardeen, Press, and Teukolsky (1972) in geometric units (`G = c = 1`, `a ≥ 0`, prograde `σ = +1`, retrograde `σ = -1`):

- **Kerr Horizons:** Proves `r_+ + r_- = 2M`, `r_+ r_- = a²`, `kerrDelta` factorization and exterior positivity, subextremal ordering `r_- < M < r_+ < 2M`, and extremal coincidence `r_+ = r_- = M` (`horizon_sum`, `horizon_product`, `subextremal_horizons`, `extremal_horizons_coincide`).
- **Circular-Orbit Energy, Angular Momentum & Extremal Limit:** Verifies `circularEnergy_sq`, `circularAngMom_sq`, Schwarzschild reductions (`circularEnergy_schwarzschild`, `circularAngMom_schwarzschild`), and the right-hand extremal prograde limit `r → M⁺` yielding `E = 1 / √3` and radiative efficiency `1 - 1 / √3` (`extremal_prograde_energy_tendsto`, `extremal_prograde_efficiency_tendsto`).
- **Photon-Orbit Cubic & ISCO Polynomial:** Establishes Schwarzschild and extremal prograde/retrograde characterizations (`photon_extremal_prograde_iff`, `photon_extremal_retrograde_iff`, `isco_schwarzschild_iff`, `isco_extremal_prograde_iff`, `isco_extremal_retrograde_iff`), exact Schwarzschild and extremal ISCO energies and radiative efficiencies (`schwarzschild_isco_efficiency`, `extremal_prograde_isco_efficiency`, `extremal_retrograde_isco_efficiency`), and existence/ordering bounds for prograde and retrograde photon and ISCO radii (`photon_prograde_exists`, `photon_retrograde_exists`, `photon_ordering`, `isco_prograde_exists`, `isco_retrograde_exists`, `isco_ordering`).

## Honest Scope Notice

In `BlackHolePotentialsCore.lean`, the tortoise coordinate `r_*` is represented algebraically through multiplication by the Schwarzschild lapse factor `f(r) = 1 - 2M/r` rather than as a separate coordinate map, and full spectral/scattering theory is outside scope. In `KerrGeodesicISCOCore.lean`, the Bardeen–Press–Teukolsky (1972) algebraic formulas are defined directly rather than derived from the Kerr metric or geodesic equations; radial stability (`∂²V_eff/∂r² = 0`), root uniqueness, and the full exterior ordering `r_+ < r_ph < r_ISCO` are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true BlackHolePotentialsCore.lean
lake env lean -DwarningAsError=true KerrGeodesicISCOCore.lean
```
