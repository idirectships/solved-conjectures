# Grönwall Inequalities, ODE Uniqueness, Lyapunov Stability, and Harmonic Oscillators

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `34D20` (Stability of solutions to ordinary differential equations), `34A12` (Initial value problems, existence, uniqueness, continuous dependence), `26D10` (Inequalities involving derivatives and differential and integral operators), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`362` LOC, `29` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`GronwallLyapunovODECore.lean`](./GronwallLyapunovODECore.lean)

## Summary of Verified Results

Formalizes differential and discrete Grönwall inequalities, continuous dependence and uniqueness for Lipschitz ODEs in real inner-product spaces, trajectory-level Lyapunov stability and exponential decay, and harmonic oscillator energy conservation and dissipation:

- **Differential & Discrete Grönwall Inequalities:** Proves homogeneous and inhomogeneous differential Grönwall bounds on compact and half-infinite intervals (`diff_gronwall_Icc`, `diff_gronwall_Ici`, `diff_gronwall_inhom_Icc`, `diff_gronwall_inhom_zero_Icc`) via integrating factors, together with affine, homogeneous exponential, and summation-form discrete Grönwall bounds (`discrete_gronwall_affine`, `discrete_gronwall_affine_div`, `discrete_gronwall_hom_exp`, `discrete_gronwall_sum_prod`, `discrete_gronwall_sum_exp`).
- **ODE Continuous Dependence & Uniqueness:** Differentiates the squared norm difference in a real inner-product space (`hasDerivAt_norm_sq_sub`) and applies differential Grönwall to establish exponential continuous dependence and trajectory uniqueness for globally Lipschitz vector fields on `[t₀, t₁]` and `[t₀, ∞)` (`ode_continuous_dependence_Icc`, `ode_uniqueness_Icc`, `ode_continuous_dependence_Ici`, `ode_uniqueness_Ici`).
- **Lyapunov Stability & Exponential Decay:** Proves monotonicity of Lyapunov values along trajectories (`lyapunov_monotone_Icc`, `lyapunov_monotone_Ici`), quadratic norm bounds (`lyapunov_norm_bound_Ici`), quantitative `ε`–`δ` Lyapunov stability (`lyapunov_stability_eps_delta`), exponential decay of `V(x(t))` and `‖x(t)‖` (`lyapunov_exp_decay_V_Ici`, `lyapunov_exp_decay_norm_Ici`), and asymptotic convergence `‖x(t)‖ → 0` (`lyapunov_exp_tendsto_zero`).
- **Harmonic Oscillators & Linear Decay:** Defines harmonic oscillator energy (`harmonicEnergy`), proves exact energy conservation for the undamped oscillator (`undamped_oscillator_energy_deriv`, `undamped_oscillator_energy_conserved`) with an explicit cosine witness (`undamped_oscillator_cosine_witness`), proves monotone energy dissipation for the damped oscillator (`damped_oscillator_energy_deriv`, `damped_oscillator_energy_dissipation`), and establishes exact solution and decay identities for scalar linear decay (`linear_decay_exact_solution`, `linear_decay_lyapunov_exact`, `linear_decay_tendsto_zero`).

## Honest Scope Notice

Lyapunov stability and exponential decay are formulated directly along trajectories via the composite derivative hypothesis `HasDerivAt (fun s => V (x s)) (dV t) t`, rather than deriving `dV/dt` from a vector field `x' = f(x)` and Fréchet gradient of `V`. Integral Grönwall inequalities, Picard–Lindelöf existence of ODE solutions, LaSalle's invariance principle, and converse Lyapunov theorems are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true GronwallLyapunovODECore.lean
```
