# Bollobás Two-Families Theorem, Frankl's Skew Generalization, and Set-System Applications

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05D05` (Extremal set theory), `15A03` (Vector spaces, linear dependence, rank, lineability), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`542` LOC, `25` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BollobasSetPairsCore.lean`](./BollobasSetPairsCore.lean)

## Summary of Verified Results

Formalizes Bollobás's two-families (set-pairs) inequality via random-permutation counting, Frankl's skew generalization via exterior algebra, and classical extremal set-system corollaries:

- **Bollobás's Two-Families Theorem:** Proves pairwise disjointness of separating permutations (`sepPerms_pairwise_disjoint`, `card_sepPerms_mul_choose`), derives Bollobás's inequality `∑ 1 / C(a_i + b_i, a_i) ≤ 1` (`bollobas_two_families`, `bollobas_two_families_real`), proves the uniform bounded-size specialization `|F| ≤ C(a + b, a)` (`bollobas_bounded`), and verifies sharpness (`bollobas_attainment`).
- **Frankl's Skew Bollobás Theorem:** Proves the skew version (`A_i ∩ B_i = ∅` and `A_i ∩ B_j ≠ ∅` for `i < j`) yielding `m ≤ C(a + b, a)` (`frankl_skew_bollobas`).
- **Extremal Set-System Applications:** Derives the LYM inequality (`lym`), Sperner's theorem (`sperner`), the `τ`-critical hypergraph bound (`transversal_critical_bound`), and the Bollobás shadow lower bound (`shadow_bound`, `shadow_bound_real`, `shadow_bound_real_or_endpoint`, `shadow_empty_endpoint`).

## Honest Scope Notice

This module proves Bollobás's two-families theorem, Frankl's skew set-pairs bound, and the resulting LYM, Sperner, transversal-critical, and shadow bounds for finite set systems. Weighted/colored versions (Tuza, Lovász matroidal generalization), the exact Kruskal–Katona cascade shadow theorem, and stability characterizations of near-extremal families are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true BollobasSetPairsCore.lean
```
