# Discrete Fourier Analysis on `ZMod N`, Wiener–Khinchin, Discrete Poisson Summation, and Quadratic Gauss Sums

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11L05` (Gauss and Kloosterman sums), `42A38` (Fourier transforms in one variable), `43A25` (Fourier and Fourier–Stieltjes transforms on locally compact and other abelian groups), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`377` LOC, `29` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`DiscreteFourierGaussCore.lean`](./DiscreteFourierGaussCore.lean)

## Summary of Verified Results

Formalizes finite-group discrete Fourier analysis on `ZMod N` (`[NeZero N]`) and the magnitude of quadratic Gauss sums over odd prime fields `ZMod p` (`p ≠ 2`):

- **Discrete Fourier Transform & Unitary DFT:** Proves character norm and orthogonality (`norm_stdAddChar`, `star_stdAddChar`, `sum_stdAddChar_mul`), Plancherel, Parseval, and Fourier inversion for `ZMod.dft` (`plancherel_zmod`, `parseval_zmod`, `fourier_inversion_zmod`, `plancherel_zmod_inv`, `parseval_zmod_inv`), and their unitary normalizations (`unitaryDft_plancherel`, `unitaryDft_parseval`, `unitaryDft_inversion`).
- **Convolution, Wiener–Khinchin & Discrete Poisson Summation:** Proves circular convolution commutativity and the convolution/multiplication theorems (`circConv_comm`, `dft_circConv`, `dft_mul`), the discrete Wiener–Khinchin identity (`wiener_khinchin`), and discrete Poisson summation over subgroups (`discrete_poisson_summation`).
- **Quadratic Gauss Sums & Legendre Character DFT:** Proves `|g(p)|² = p` and `|g(p)| = √p` for odd primes `p` (`quadGaussSum_norm_sq`, `quadGaussSum_norm`), zero mean of the Legendre character (`legendreChar_sum_zero`), exact evaluation of the DFT of the Legendre character in terms of the quadratic Gauss sum (`dft_legendreChar_zero`, `dft_legendreChar_eq_quadGaussSum`, `dft_legendreChar_norm`), and elementary subset-sum bounds (`legendreChar_subset_sum_bound_sharp`, `legendreChar_subset_sum_bound`).

## Honest Scope Notice

This module determines the magnitude `|g(p)| = √p` of the quadratic Gauss sum over odd primes `p` and proves the discrete Fourier/Poisson identities on `ZMod N`. It does **not** formalize the exact sign of the quadratic Gauss sum (`g(p) = √p` for `p ≡ 1 (mod 4)` and `i√p` for `p ≡ 3 (mod 4)`), and the final Legendre subset-sum bounds (`legendreChar_subset_sum_bound_sharp`, `legendreChar_subset_sum_bound`) are elementary consequences of zero mean and `min(|S|, p - |S|)`, not Pólya–Vinogradov or Weil cancellation estimates.

## Reproduction

```bash
lake env lean -DwarningAsError=true DiscreteFourierGaussCore.lean
```
