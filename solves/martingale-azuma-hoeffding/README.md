# Discrete-Time Martingales, Doob's Inequalities, and Azuma–Hoeffding Concentration

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `60G42` (Martingales with discrete parameter), `60E15` (Inequalities; stochastic orderings), `60C05` (Combinatorial probability), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`556` LOC, `21` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MartingaleAzumaHoeffdingCore.lean`](./MartingaleAzumaHoeffdingCore.lean)

## Summary of Verified Results

Formalizes finite-space conditional expectations, finite filtrations, bounded stopping times, Doob's optional stopping and maximal inequalities, the Azuma–Hoeffding martingale concentration inequality, and a concrete Rademacher random-walk instantiation:

- **Finite Probability Spaces & Conditional Expectation:** Defines `FiniteProbSpace`, `expectation`, `prob`, `FinitePartition`, `atom` (`mem_atom`), `IsMeasurable`, `Refines`, and atom-averaged conditional expectation `condExp`, proving measurability (`condExp_measurable`), the law of total expectation (`expectation_condExp`), the tower property (`condExp_condExp_of_refines`), linearity (`condExp_add`, `condExp_sub`, `condExp_smul`), pull-out of measurable factors (`condExp_mul_of_measurable`), constant preservation (`condExp_const`), monotonicity (`condExp_mono`), conditional exponential Jensen (`condExp_exp_jensen`), and the conditional Hoeffding MGF lemma (`conditional_hoeffding`).
- **Filtrations, Bounded Stopping & Doob's Theorems:** Defines `FiniteFiltration` over a fixed discrete horizon `N`, `IsAdapted`, `IsMartingale`, `IsSubmartingale`, and `IsStoppingTime`, proving Doob's optional stopping theorem for submartingales (`doob_optional_stopping_submartingale`) and martingales (`doob_optional_stopping`), and Doob's maximal inequality for nonnegative submartingales (`doob_maximal_inequality`).
- **Azuma–Hoeffding Concentration:** Establishes the inductive quadratic MGF bound for martingales with bounded increments (`azuma_hoeffding_mgf`) and derives both the one-sided (`azuma_hoeffding_one_sided`) and two-sided (`azuma_hoeffding_two_sided`) Azuma–Hoeffding tail bounds.
- **Rademacher Walk Instantiation:** Constructs the uniform Boolean cube `uniformBoolProbSpace`, prefix filtration `prefixFiltration`, and signed walk `rademacherWalk`, proving bounded increments (`rademacherWalk_bounded_diff`), the martingale property (`rademacherWalk_isMartingale`), and the explicit two-sided concentration bound `P(|S_n| ≥ t) ≤ 2 exp(-t^2 / (2n))` (`rademacherWalk_azuma_two_sided`).

## Honest Scope Notice

All results are formalized in a finite-space (`[Fintype Ω]`), discrete-horizon (`0 ≤ k ≤ N`), bounded-stopping setting (`τ x ≤ N`) with filtrations represented as refining finite partitions. Infinite-horizon martingale convergence, unbounded stopping times (uniform integrability), and general measure-theoretic σ-algebras are out of scope for this self-contained finite core.

## Reproduction

```bash
lake env lean -DwarningAsError=true MartingaleAzumaHoeffdingCore.lean
```
