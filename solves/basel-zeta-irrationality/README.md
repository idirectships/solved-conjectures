# Basel Zeta Identities, Leibniz Tail Bounds, and Fourier's Irrationality of `e`

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11J72` (Irrationality; irrationality measure), `11M06` (Zeta and L-functions), `40A05` (Convergence and divergence of series and sequences), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`395` LOC, `32` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BaselZetaIrrationalityCore.lean`](./BaselZetaIrrationalityCore.lean)

## Summary of Verified Results

Formalizes shifted Basel and fourth-power zeta identities, even/odd parity decompositions, Dirichlet eta evaluations, explicit telescoping and alternating tail bounds with rational enclosures, and Fourier's self-contained proof of the irrationality of `Real.exp 1`:

- **Basel & Fourth-Power Zeta Parity Splits:** Re-indexes Mathlib's `hasSum_zeta_two` and `hasSum_zeta_four` to `1 / (n + 1)^2` and `1 / (n + 1)^4` (`hasSum_basel`, `tsum_basel`, `hasSum_zeta_four_shifted`, `tsum_zeta_four_shifted`), then proves in-file even/odd parity splits (`hasSum_even_sq`, `hasSum_odd_sq`, `tsum_odd_sq`, `hasSum_odd_fourth`) and the alternating Dirichlet eta evaluations `η(2) = π² / 12` (`hasSum_dirichlet_eta_two`, `tsum_dirichlet_eta_two`) and `η(4) = 7 π⁴ / 720` (`hasSum_dirichlet_eta_four`, `tsum_dirichlet_eta_four`).
- **Telescoping Basel Tail Bounds & Enclosure:** Proves the exact tail identity (`basel_tail_eq`), telescoping two-sided bounds `1 / (N + 1) ≤ tail(N) ≤ 1 / N` for `N ≥ 1` (`basel_tail_bounds`), the corresponding partial-sum enclosure for `π² / 6` (`basel_partial_sum_enclosure`), and the explicit rational enclosure `1169 / 720 ≤ π² / 6 ≤ 241 / 144` (`basel_rational_enclosure`).
- **Leibniz Series Bracketing & Tail Bound:** Builds on Mathlib's `Real.tendsto_sum_pi_div_four` (`tendsto_leibniz_pi_div_four`) to prove strict monotonicity of even partial sums (`leibniz_even_strictMono`), strict antitonicity of odd partial sums (`leibniz_odd_strictAnti`), paired positive-term summation to `π / 4` (`hasSum_leibniz_paired`), two-sided bracketing (`leibniz_even_le_pi_div_four`, `pi_div_four_le_leibniz_odd`), the alternating tail bound `|leibnizPartialSum N - π / 4| ≤ 1 / (2 N + 1)` (`leibniz_tail_bound`), and the explicit rational enclosure `76 / 105 ≤ π / 4 ≤ 263 / 315` (`leibniz_rational_enclosure`).
- **Exponential Tail Squeeze & Fourier's Irrationality Proof:** Derives the `exp 1` factorial series (`hasSum_exp_one`, `tsum_exp_one`) from Mathlib's `NormedSpace.expSeries_div_hasSum_exp`, proves positivity and strict geometric majorization of the remainder `0 < e - S_N < 1 / (N * Nat.factorial N)` (`exp_one_tail_eq`, `exp_one_tail_pos`, `exp_one_tail_lt`, `exp_one_tail_squeeze`), proves Fourier's self-contained irrationality theorem `Irrational (Real.exp 1)` (`irrational_exp_one`), and establishes the explicit rational enclosure `2 + 17 / 24 < Real.exp 1 < 2 + 13 / 18` (`exp_one_rational_enclosure`).

## Honest Scope Notice

Four foundational series limits are delegated directly to Mathlib: `hasSum_zeta_two`, `hasSum_zeta_four`, `Real.tendsto_sum_pi_div_four`, and `NormedSpace.expSeries_div_hasSum_exp`. All parity splits, Dirichlet eta evaluations (`η(2)` and `η(4)`), telescoping Basel tail bounds, monotone Leibniz bracketing and tail bounds, geometric `exp 1` remainder bounds, rational enclosures, and Fourier's proof of `irrational_exp_one` are proved in-file. Irrationality of `π`, `ζ(3)` (Apéry's theorem), and transcendence of `e` or `π` are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true BaselZetaIrrationalityCore.lean
```
