# Mutually Unbiased Bases and Absolutely Maximally Entangled State Obstructions

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `81P40` (Quantum coherence, entanglement, quantum correlations), `81P45` (Quantum information, communication, networks), `05B20` (Combinatorial aspects of matrices), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`1,836` LOC, `78` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`QuantumMubAmePhase2.lean`](./QuantumMubAmePhase2.lean)

## Summary of Verified Results

Formalizes six obstruction and structural tracks on mutually unbiased bases (MUBs) and absolutely maximally entangled (AME) states over `ℂ`, together with predicate bridges and in-file non-vacuity witnesses:

- **Welch Defect & MUB Frame Potential:** Formalizes `IsMUB`, the unnormalized ordered-pair frame potential `frame_potential`, the Welch defect identity (`welch_identity`), the universal upper bound `m ≤ d + 1` (`mub_bound`), the complex projective 2-design characterization (`design_iff`), and explicit Welch-gap arithmetic corollaries (`gap_six_three`, `gap_ten_three`, `gap_ten_four`).
- **Real Hadamard & Odd Quaternary Butson Obstructions:** Proves `4 ∣ d` for real Sign-Hadamard matrices of order `d ≥ 3` (`four_dvd_order`), nonexistence of odd-order quaternary Butson matrices (`no_odd_butson`, `no_five_by_five`), and nonexistence of real MUB pairs in dimensions `d = 6` and `d = 10` (`real_pair_order`, `no_real_pair_six_or_ten`).
- **Four-Qubit AME Nonexistence (`AME(4, 2)`):** Proves the `Y^{⊗4}` spin-flip shadow identity (`spin_is_pauli_contraction`, `spin_flip_identity`, `spin_flip_shadow`) and derives `no_four_qubit_ame`.
- **Rains Shadow Inequalities & AME Shadow Tables:** Proves positivity of Rains shadow outcomes (`outcome_nonneg`, `subset_shadow_nonneg`), derives the shadow exclusions (`shadow_exclusions`), and evaluates standalone rational AME shadow tables (`qubit_shadow_witnesses`, `seven_qubit_table`, `eight_ququart_table`, `eight_ququart_shadow_nonneg`).
- **Scott Even-Qubit Packing Bound & General `IsAME` Support Bound:** Proves Scott's even-qubit packing bound (`packing`, `even_qubit_bound`) and the general `IsAME` computational-basis probability and support bounds (`word_probability_bound`, `support_bound`, `eight_ququart_support`).
- **Unified Predicate Bridges & Non-Vacuity Witnesses:** Bridges the general `IsAME` predicate into `Shadow.FlatPurities`, `FourQubits.IsAbsolutelyMaximal`, and `Scott.UniformThrough` to yield unified `¬ IsAME ψ` exclusions for `(4, 2)`, `(8, 2)`, `(10, 2)`, and all even qubit counts `n ≥ 4` with `n ≠ 6` (`no_ame_qubits_4_8_10`, `no_even_qubit_ame_ge_eight`, `no_even_qubit_ame_except_six`), accompanied by positive witnesses (`mub_two_three_exists`, `signHadamard_four_exists`, `bell_isAME`, `bell_flatPurities`, `uniformThrough_nonempty`).

## Honest Scope Notice

This module does **not** settle the open complex MUB existence problems `MUB(6)` or `MUB(10)`, nor does it settle the open existence question for `AME(8, 4)`. In particular:
- The real Hadamard and odd quaternary Butson obstructions (`no_real_pair_six_or_ten`, `no_odd_butson`) apply only to real orthonormal bases and quaternary Butson matrices; they do not restrict general complex `IsMUB` in dimensions `6` or `10`.
- For `AME(8, 4)`, the module proves the support lower bound (`eight_ququart_support`) and evaluates the standalone rational Rains shadow table (`eight_ququart_table`, which is nonnegative and therefore does not rule out `AME(8, 4)`).
- The `AME(7, 2)` Huber–Gühne–Siewert exclusion is not proved here (only its standalone rational shadow table `seven_qubit_table` is evaluated).

## Reproduction

```bash
lake env lean -DwarningAsError=true QuantumMubAmePhase2.lean
```
