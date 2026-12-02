# Sylow Classification of Semiprime Groups and Simplicity of A₅

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `20D20` (Sylow subgroups, Sylow properties, π-groups, π-structure), `20D06` (Simple groups: alternating groups and groups of Lie type), `20D10` (Solvable groups), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`210` LOC, `31` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SylowSimplicityA5Core.lean`](./SylowSimplicityA5Core.lean)

## Summary of Verified Results

Formalizes finite-group structure consequences of Sylow theory for `p`-groups and semiprime orders `p * q`, together with simplicity, perfectness, and nonsolvability of the alternating group `A_5`:

- **Cauchy, `p`-Groups, and Prime-Square Abelianness:** Establishes Cauchy's theorem (`cauchy`), nilpotency of `p`-groups (`nilpotent_of_prime_power`), nontriviality of the center (`prime_dvd_card_center`, `one_lt_card_center`, `center_ne_bot`), commutativity from cyclic central quotient (`abelian_of_cyclic_central_quotient`), and abelianness of groups of order `p^2` (`prime_square_abelian`).
- **Sylow Counting for Semiprime Orders `p * q`:** Proves uniqueness and normality of the Sylow `q`-subgroup when `p < q` and `|G| = p * q`, normality of the Sylow `p`-subgroup when `¬ (p ∣ q - 1)`, cyclicity of every group of order `p * q` with `p < q` and `¬ (p ∣ q - 1)` (`cyclic_of_order_pq`), and concrete specializations to orders `25` and `15` (`order_fifteen_cyclic`, `order_fifteen_abelian`).
- **Simplicity, Perfectness, and Nonsolvability of `A_5`:** Computes `|A_5| = 60` (`fintype_card_A5`, `nat_card_A5`), proves the standalone conjugacy-class arithmetic obstruction (`class_size_sum`, `class_size_obstruction`), establishes simplicity (`simple_A5`), the normal-subgroup order dichotomy `|N| ∈ {1, 60}` (`normal_subgroup_dichotomy`, `normal_subgroup_order`), non-abelianness (`nonabelian_A5`), perfectness `commutator A5 = ⊤` (`perfect_A5`), and nonsolvability `¬ Group.IsSolvable A5` (`nonsolvable_A5`).

## Honest Scope Notice

Core Sylow existence, congruence, and `p`-group nilpotency facts are composed over Mathlib's `Sylow` and `IsPGroup` APIs. For `A_5`, `class_size_obstruction` proves the standalone conjugacy-class-sum divisibility obstruction `(1 + 15a + 20b + 12c + 12d) ∣ 60`, while `simple_A5` invokes Mathlib's `alternatingGroup.isSimpleGroup` rather than deriving simplicity directly from conjugacy-class enumeration.

## Reproduction

```bash
lake env lean -DwarningAsError=true SylowSimplicityA5Core.lean
```
