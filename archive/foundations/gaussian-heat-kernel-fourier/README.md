# Gaussian Integrals, Fourier Self-Duality, and the 1D Heat Kernel Semigroup

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `35K08` (Heat kernel), `42A38` (Fourier and Fourier-Stieltjes transforms and other transforms of Fourier type), `35K05` (Heat equation), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`307` LOC, `27` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`GaussianHeatKernelFourierCore.lean`](./GaussianHeatKernelFourierCore.lean)

## Summary of Verified Results

Formalizes Gaussian integrals and moments, the Gaussian Fourier transform and self-duality, the 1D fundamental solution of the heat equation, the Chapman–Kolmogorov convolution semigroup identity, and dissipative / ultracontractive `L¹ → L∞` decay of heat evolution on `ℝ`:

- **Gaussian Integrals, Moments, & Normal Density:** Proves the exact Gaussian integral and second-moment formulas for `a > 0` (`gaussian_integral`, `gaussian_second_moment_integrable`, `gaussian_second_moment`) via integration by parts, together with unit mass and variance `σ²` of `normalDensity` (`normalDensity_integral`, `normalDensity_variance`).
- **Gaussian Fourier Transform & Self-Duality:** Proves the explicit complex Gaussian Fourier transform formula (`gaussian_fourier_transform`) and Fourier self-duality of `x ↦ exp(-π x²)` in both integral and Mathlib `𝓕` operator form (`gaussian_fourier_self_dual_integral`, `gaussian_fourier_self_dual`).
- **1D Heat Kernel & PDE Verification:** Defines `heatKernel t x = (4πt)^{-1/2} exp(-x² / (4t))`, establishes positivity, evenness, integrability, exact unit mass conservation, and second moment `2t` (`heatKernel_eq_inv_sqrt`, `heatKernel_pos`, `heatKernel_neg`, `heatKernel_integrable`, `heatKernel_mass_conservation`, `heatKernel_second_moment`), computes exact time and first/second spatial derivatives (`heatKernel_hasDerivAt_time`, `heatKernel_hasDerivAt_space`, `heatKernel_hasDerivAt_space_second`), and proves that `heatKernel` satisfies the 1D heat equation `∂_t Φ = ∂_{xx} Φ` for all `t > 0`, `x ∈ ℝ` (`heatKernel_satisfies_heat_equation`).
- **Convolution Semigroup & Dissipative / Ultracontractive `L¹ → L∞` Decay:** Proves integrability and the exact convolution semigroup law `Φ_s * Φ_t = Φ_{s+t}` via completing the square (`heatKernel_conv_integrable`, `heatKernel_semigroup`), peak bounds (`heatKernel_le_peak`, `heatKernel_at_zero`), integrability of `heatEvolution u₀ t x`, the quantitative dissipative / ultracontractive `L¹ → L∞` decay estimate `|u(t, x)| ≤ (4πt)^{-1/2} ‖u₀‖_{L¹}` (`heatEvolution_integrable`, `heatEvolution_L1_Linf_decay`), uniform and pointwise decay to `0` as `t → ∞` (`heatEvolution_uniform_decay`, `heatEvolution_tendsto_zero`), and the exact Gaussian initial-data control `heatEvolution (heatKernel t₀) t x = heatKernel (t + t₀) x` (`heatEvolution_gaussian_control`).

## Honest Scope Notice

The `L¹ → L∞` decay bound `heatEvolution_L1_Linf_decay` is the dissipative / ultracontractive smoothing decay of the parabolic heat semigroup (not a dispersive wave/Schrödinger estimate). Initial-value evolution is verified explicitly on the Gaussian family `Φ_{t₀}` via `heatEvolution_gaussian_control`; general `t → 0⁺` Cauchy-problem convergence (`u(t, ·) → u₀`) and uniqueness for arbitrary initial data `u₀` are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true GaussianHeatKernelFourierCore.lean
```
