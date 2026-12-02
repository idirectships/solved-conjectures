# Finite-Alphabet Information Inequalities (Gibbs, Log-Sum, Pinsker, and Fano)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `94A17` (Measures of information, entropy), `94A15` (Information theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`484` LOC, `34` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`InformationInequalitiesCore.lean`](./InformationInequalitiesCore.lean)

## Summary of Verified Results

Formalizes foundational finite-alphabet information-theoretic inequalities in nats (following Cover and Thomas, *Elements of Information Theory*, Ch. 2):

- **Gibbs & Log-Sum Inequalities:** Proves KL-divergence nonnegativity and equality characterization (`klDiv_nonneg`, `klDiv_eq_zero_iff`) and the finite log-sum inequality (`log_sum_ineq`).
- **Entropy, Chain Rule & Mutual Information:** Proves Shannon entropy bounds and uniform equality characterization (`entropy_nonneg`, `entropy_le_log_card`, `entropy_eq_log_card_iff`), the chain rule (`entropy_chain_rule`), mutual information identity and independence characterization (`mutualInfo_eq_klDiv`, `mutualInfo_nonneg`, `mutualInfo_eq_zero_iff`), subadditivity (`entropy_subadditivity`), and conditioning reduces entropy (`condEntropy_le_entropy`).
- **Pinsker's & Fano's Inequalities:** Proves binary Pinsker (`binary_pinsker`), binary KL data-processing reduction (`klDiv_ge_binKlDiv`), general finite Pinsker's inequality (`pinsker_ineq`), and Fano's inequality (`fano_ineq`).

## Honest Scope Notice

This module formalizes finite-alphabet distributions (`FinDist`) with natural-logarithm (nat) entropy and elementary fiber conditioning. Continuous distributions, general Radon–Nikodym KL divergence, channel coding theorems, and strong data-processing constants are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true InformationInequalitiesCore.lean
```
