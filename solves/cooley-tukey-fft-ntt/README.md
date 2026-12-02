# Cooley–Tukey Radix-2 FFT, Abstract DFT, and Number-Theoretic Transforms

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `65T50` (Numerical methods for discrete and fast Fourier transforms), `42A38` (Fourier and Fourier–Stieltjes transforms and other transforms of Fourier type), `11T23` (Exponential sums), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`411` LOC, `31` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CooleyTukeyFftNttCore.lean`](./CooleyTukeyFftNttCore.lean)

## Summary of Verified Results

Formalizes the discrete Fourier transform over arbitrary commutative rings, the radix-2 Cooley–Tukey butterfly decomposition, complex Plancherel/Parseval identities, and a concrete Number-Theoretic Transform (NTT) instantiation:

- **Abstract DFT & Inversion over Commutative Rings:** Defines `DftSetup R N` (and constructor `DftSetup.ofUnitSub` handling rings with zero divisors via unit differences `IsUnit (ω ^ m - 1)`), proves character additivity/orthogonality (`character_add`, `character_sub`, `character_orthogonality`), full two-sided inversion (`idft_dft`, `dft_idft`), linearity (`dft_zero`, `dft_add`, `dft_smul`, `idft_add`, `idft_smul`), circular shift modulation (`dft_circShift`), and the circular convolution theorem (`dft_circConv`, `circConv_eq_idft`, `circConv_comm`, `circConv_assoc`).
- **Radix-2 Cooley–Tukey Butterfly Decomposition:** Proves the top and bottom even/odd butterfly identities (`cooley_tukey_butterfly_top`, `cooley_tukey_butterfly_bot`), defines the recursive radix-2 transform `fft`, and formally verifies its exact agreement with the direct DFT (`fft_eq_dftFin`, `fft_eq_dft`) under the half-period condition `ω ^ (2 ^ (d - 1)) = -1`.
- **Complex Specialization & Plancherel/Parseval:** Instantiates `complexDftSetup` with `omegaComplex N = exp (-2 * π * i / N)`, proves primitivity and conjugation (`omegaComplex_primitive`, `omegaComplex_conj`), establishes Plancherel's and Parseval's identities (`plancherel_complex`, `parseval_complex`), and proves `complex_fft_eq_dftFin` for every power-of-two length `2 ^ d`.
- **Concrete Number-Theoretic Transform over `ZMod 17`:** Instantiates `nttSetup17` (`N = 4`, `ω = 4`, `invN = 13` in `ZMod 17`), proving inversion (`ntt17_inv`), radix-2 FFT agreement (`ntt17_fft_eq_dftFin`), circular convolution recovery (`ntt17_circConv_recovery`), and a concrete length-4 convolution example (`ntt17_concrete_convolution_example`).

## Honest Scope Notice

This module formally verifies the algebraic identities and functional correctness of the radix-2 Cooley–Tukey butterfly decomposition over commutative rings, `ℂ`, and `ZMod 17`. It does not claim or verify an `O(N log N)` asymptotic runtime or executable in-place bit-reversal array implementation.

## Reproduction

```bash
lake env lean -DwarningAsError=true CooleyTukeyFftNttCore.lean
```
