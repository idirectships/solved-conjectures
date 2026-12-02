# Black-Hole Effective Potentials, Photon Orbits, ISCO, Ergosphere, Shadow Limits, Kerr Thermodynamics, and Kerr–Newman Charged Horizons

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `83C57` (Black holes), `83C10` (Equations of motion in general relativity), `34L40` (Particular ordinary differential operators), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`2,256` LOC across `5` modules, `249` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BlackHolePotentialsCore.lean`](./BlackHolePotentialsCore.lean) (`445` LOC, `50` theorems/lemmas)
  - [`KerrGeodesicISCOCore.lean`](./KerrGeodesicISCOCore.lean) (`579` LOC, `60` theorems/lemmas)
  - [`KerrShadowPenroseCore.lean`](./KerrShadowPenroseCore.lean) (`427` LOC, `52` theorems/lemmas)
  - [`BlackHoleThermodynamicsCore.lean`](./BlackHoleThermodynamicsCore.lean) (`396` LOC, `42` theorems/lemmas)
  - [`KerrNewmanChargedBHCore.lean`](./KerrNewmanChargedBHCore.lean) (`409` LOC, `45` theorems/lemmas)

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

### 3. Kerr Ergosphere, Christodoulou–Ruffini Mass Formula & Extremal Shadow Limits (`KerrShadowPenroseCore.lean`)

Formalizes the outer ergosphere, reversible Penrose energy extraction ceiling, and Bardeen spherical-photon-orbit shadow impact parameters in geometrized units (`G = c = 1`, signature `(-,+,+,+)`):

- **Outer Ergosphere & Static Limit:** Proves `r_- ≤ r_+ ≤ r_ergo ≤ 2M`, polar contact `r_ergo(0) = r_ergo(π) = r_+`, equatorial static limit `r_ergo(π/2) = 2M`, strict interior separation `r_+ < r_ergo` away from the poles, and the Boyer–Lindquist `g_tt` sign flip across the static limit (`g_tt_at_static_limit`, `g_tt_pos_inside`, `g_tt_neg_outside`).
- **Christodoulou–Ruffini Mass Formula & Extraction Ceiling:** Proves `horizonArea_eq` (`A = 16π M_irr²`), `christodoulou_ruffini` (`M² = M_irr² + J²/(4 M_irr²)`), the extremal irreducible mass `M / √2`, and the reversible rotational energy extraction ceiling `extractableEnergyFraction ≤ 1 - 1 / √2 ∈ (29.28%, 29.29%)` (`extractableEnergyFraction_ceiling_tight`, `extractableEnergyFraction_ceiling`).
- **Bardeen Shadow Parameters & NHEK Limits:** Verifies the double-root Carter radial potential conditions (`spherical_orbit_conditions`), the Schwarzschild shadow radius `√27 M` (`schwarzschild_shadow_limit`, `schwarzschild_shadow_radius_sq`), the extremal (`a = M`) near-horizon (NHEK) limits `ξ → 2M`, `η → 3M²` as `r → M⁺` (`xi_nhek_limit`, `eta_nhek_limit`), the extremal equatorial shadow width `9M` (`extremal_shadow_width`), and the vertical NHEK edge height `2√3 M` (`nhek_edge_height`, `nhek_ordinate_le`).

### 4. Kerr Black-Hole Thermodynamics, First Law, Smarr Relation & Hawking Merger Bounds (`BlackHoleThermodynamicsCore.lean`)

Formalizes Kerr black-hole thermodynamics in geometrized Planck units (`G = c = ℏ = k_B = 1`, `J = M a`):

- **Horizon Area, Entropy, Surface Gravity & Extremal Limit:** Proves positivity and sharp bounds `8π M² ≤ A ≤ 16π M²` (`horizonArea_lower_bound`, `horizonArea_upper_bound`), Schwarzschild and extremal area/entropy evaluations (`horizonArea_schwarzschild`, `horizonArea_extremal`), positivity of surface gravity and Hawking temperature on `|a| < M`, and the zero-temperature extremal limit `κ → 0`, `T_H → 0` as `a → M⁻` with nonzero extremal entropy `S = 2π M²` (`tendsto_surfaceGravity_extremal`, `tendsto_hawkingTemperature_extremal`, `extremal_endpoints`).
- **First Law & Smarr Relation:** Proves the differential first law `dM = (κ / 8π) dA + Ω_H dJ` (`dM = T_H dS + Ω_H dJ`) both partially and along smooth trajectories on the subextremal family (`firstLaw_partial_M`, `firstLaw_partial_J`, `firstLaw_trajectory`, `firstLaw_trajectory_thermo`), together with the Smarr identity `M = 2 T_H S + 2 Ω_H J` (`smarr_relation`, `smarr_relation_thermo`).
- **Hawking Binary Merger Efficiency Bounds:** Conditional on Hawking's (1971) area theorem, proves the Schwarzschild equal-mass radiative efficiency ceiling `η ≤ 1 - 1 / √2 ∈ (29.28%, 29.29%)` (`schwarzschild_equal_mass_efficiency_bound`, `hawking_2929_bound`, `hawking_2928_lower_bound`, `schwarzschild_merger_efficiency_lt_2929`) and the extremal Kerr merger ceiling `η ≤ 1/2` with attainment (`extremal_merger_efficiency_le_half`, `extremal_merger_efficiency_attained`).

### 5. Kerr–Newman Charged Black-Hole Horizons, Thermodynamics, Extraction Bounds & Reissner–Nordström Photon Sphere (`KerrNewmanChargedBHCore.lean`)

Formalizes the charged rotating Kerr–Newman horizon algebra, charged Smarr and differential first-law identities, Christodoulou–Ruffini reversible extraction ceilings, and the outer Reissner–Nordström photon-sphere critical point in geometric/Gaussian units (`G = c = 1`, `4πε₀ = 1`, `J = M a`, `Δ(r) = r² - 2Mr + a² + Q²`):

- **Kerr–Newman Horizon Algebra & Area Bounds:** Proves `r_+ + r_- = 2M`, `r_+ r_- = a² + Q²`, factorization and sign of `Δ(r)` (`delta_eq_factorized`, `delta_pos_of_gt_rPlus`, `delta_neg_between_horizons`), subextremal separation `r_- < r_+`, and sharp horizon-area and irreducible-mass bounds (`horizonArea_bounds`, `irreducibleMass_bounds`).
- **Christodoulou–Ruffini Mass Formula, Charged Smarr & First Law:** Proves the full charged Christodoulou–Ruffini mass formula (`christodoulou_ruffini_mass_formula`), the charged Smarr relation `M = (κ / 4π) A + 2 Ω_H J + Φ_H Q` (`smarr_formula`), and the differential first law along smooth subextremal trajectories (`first_law_hasDerivAt`).
- **Reversible Extraction & Reissner–Nordström Photon Sphere:** Proves the universal `1/2` reversible extraction ceiling (`extractableFraction_le_half`), exact extremal Reissner–Nordström attainment `1/2` (`extremal_RN_extractableFraction`) strictly exceeding extremal Kerr `1 - 1/√2` (`extremal_RN_beats_extremal_Kerr`), and characterizes the outer Reissner–Nordström photon sphere (`rPhotonRN_bounds`, `rPhotonRN_schwarzschild`, `rPhotonRN_extremal`, `rPlus_lt_rPhotonRN`, `nullPotentialRN_hasDerivAt_zero_at_rPhotonRN`).

## Honest Scope Notice

In `BlackHolePotentialsCore.lean`, the tortoise coordinate `r_*` is represented algebraically through multiplication by the Schwarzschild lapse factor `f(r) = 1 - 2M/r` rather than as a separate coordinate map, and full spectral/scattering theory is outside scope. In `KerrGeodesicISCOCore.lean`, the Bardeen–Press–Teukolsky (1972) algebraic formulas are defined directly rather than derived from the Kerr metric or geodesic equations; radial stability (`∂²V_eff/∂r² = 0`), root uniqueness, and the full exterior ordering `r_+ < r_ph < r_ISCO` are not formalized here. In `KerrShadowPenroseCore.lean`, physical subextremal hypotheses (`M > 0`, `a² ≤ M²`) govern the outer horizon and outer ergosphere, and shadow results are formulated in terms of Bardeen's impact parameters `(ξ, η)` for an equatorial observer (`θ₀ = π/2`) rather than full off-equatorial ray tracing. In `BlackHoleThermodynamicsCore.lean`, the first law is proved as a differential identity on the subextremal Kerr family, the third-law theorems establish the zero-temperature extremal limit rather than dynamical unattainability, and the binary merger efficiency ceilings are conditional on Hawking's area theorem. In `KerrNewmanChargedBHCore.lean`, all results are verified as algebraic and calculus identities on the closed-form Kerr–Newman and Reissner–Nordström formulas over the physical domain `0 < M`, `a² + Q² ≤ M²`, without deriving the Kerr–Newman metric or solving the Einstein–Maxwell field equations.

## Reproduction

```bash
lake env lean -DwarningAsError=true BlackHolePotentialsCore.lean
lake env lean -DwarningAsError=true KerrGeodesicISCOCore.lean
lake env lean -DwarningAsError=true KerrShadowPenroseCore.lean
lake env lean -DwarningAsError=true BlackHoleThermodynamicsCore.lean
lake env lean -DwarningAsError=true KerrNewmanChargedBHCore.lean
```
