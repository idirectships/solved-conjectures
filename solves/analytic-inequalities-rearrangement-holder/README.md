# Finite Rearrangement, Mean, Cauchy–Schwarz, Hölder, and Minkowski Inequalities

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `26D15` (Inequalities for sums, series and integrals), `26D20` (Other analytical inequalities), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`365` LOC, `35` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`AnalyticInequalitiesCore.lean`](./AnalyticInequalitiesCore.lean)

## Summary of Verified Results

Formalizes a unified finite-sum suite of classical analytic inequalities over `Fin n → ℝ` with exact equality characterizations:

- **Rearrangement & Chebyshev Sum Inequalities:** Proves the finite rearrangement inequality from scratch via inversion-count descent (`inversions_swap_lt`, `rearrangement_swap_step`, `rearrangement_le`, `rearrangement_ge`, `rearrangement_inequality`) and derives Chebyshev's sum inequality for monotone and antitone sequences (`chebyshev_sum_monotone`, `chebyshev_sum_antitone`).
- **Classical Mean Chain (HM ≤ GM ≤ AM ≤ QM):** Proves the HM–GM inequality with equality (`hm_le_gm`, `hm_eq_gm_iff`), `variance_identity`, the AM–QM inequality with equality (`am_le_qm`, `am_eq_qm_iff`), and the full four-mean chain (`hm_le_gm_le_am_le_qm`), alongside uniform `Fin n → ℝ` wrappers for `log x ≤ x - 1` and GM–AM (`gm_le_am`, `gm_eq_am_iff`).
- **Lagrange Identity, Cauchy–Schwarz, Young, Hölder & Minkowski:** Proves Lagrange's identity and finite Cauchy–Schwarz with the linear-dependence equality criterion (`lagrange_identity`, `cauchy_schwarz_sq`, `cauchy_schwarz_sq_eq_iff`), plus uniform `Fin n → ℝ` interfaces for Young's inequality with equality (`young_inequality`, `young_inequality_eq_iff`), discrete Hölder's inequality (`discrete_holder`), and discrete Minkowski's inequality (`discrete_minkowski`).

## Honest Scope Notice

All inequalities in this module are formulated for finite real tuples `Fin n → ℝ` (not infinite series or `L^p` measure spaces). As noted in the module header, the rearrangement, Chebyshev, HM–GM, AM–QM, and Lagrange/Cauchy–Schwarz proofs are self-contained, whereas `log_le_sub_one`, `gm_le_am`, `young_inequality`, `discrete_holder`, and `discrete_minkowski` are thin uniform-signature wrappers around `Mathlib.Analysis.MeanInequalities`.

## Reproduction

```bash
lake env lean -DwarningAsError=true AnalyticInequalitiesCore.lean
```
