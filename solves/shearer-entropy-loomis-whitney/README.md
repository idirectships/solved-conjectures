# Shearer's Entropy Inequality, Han's Inequality, and Discrete Loomis–Whitney

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `94A17` (Measures of information, entropy), `05D05` (Extremal set theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`476` LOC, `37` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ShearerEntropyCore.lean`](./ShearerEntropyCore.lean)

## Summary of Verified Results

Formalizes Shannon entropy in nats on finite alphabets (`FinDist`) and proves the combinatorial entropy-covering hierarchy:

- **Finite Shannon Entropy & Conditioning:** Proves nonnegativity, Gibbs' KL-divergence inequality (`klDiv_nonneg`, `klDiv_eq_zero_iff`), uniform support bounds (`entropy_le_log_card_of_support`, `entropy_le_log_card`), chain rule (`chain_rule`), and monotonicity under conditioning (`condEntropy_le_entropy`, `conditioning_on_more`).
- **Shearer's Covering Inequality & Han's Inequality:** Proves Shearer's entropy inequality for general `k`-fold covers (`shearer`, `shearer_finset`) and specializes to the leave-one-out cover to obtain Han's inequality (`han`, `han_of_one_le`).
- **Discrete Loomis–Whitney Projection Inequality:** Applies Han's inequality to the uniform distribution on a finite product subset to prove the discrete Loomis–Whitney inequality (`loomis_whitney_of_nonempty`, `loomis_whitney_iff`).

## Honest Scope Notice

This module treats finite-alphabet probability mass functions (`FinDist`) with Shannon entropy in nats and elementary fiber conditioning (without general measure-theoretic machinery). Continuous differential entropy, Brascamp–Lieb inequalities, and infinite-alphabet generalizations are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true ShearerEntropyCore.lean
```
