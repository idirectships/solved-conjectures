# Integer Partitions: Conjugation, Durfee Square, Sylvester Self-Conjugate Bijection, Glaisher's Theorem, and Euler's Odd–Distinct Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05A17` (Combinatorial aspects of partitions of integers), `11P81` (Elementary theory of partitions), `05A19` (Combinatorial identities, bijective combinatorics), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`871` LOC, `23` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`IntegerPartitionsEulerCore.lean`](./IntegerPartitionsEulerCore.lean)

## Summary of Verified Results

Formalizes foundational bijective theorems in the combinatorial theory of integer partitions on `Nat.Partition n` and `YoungDiagram`:

- **Ferrers Conjugation & Bounded-Part Duality:** Defines partition conjugation via Young diagram transposition (`conjugate`), proves involution (`conjugate_conjugate`), relates conjugate part count to maximum part (`maxPart`, `card_conjugate_parts_eq_maxPart`), and constructs the explicit bijection `conjugateAtMostPartsEquiv` proving `card_atMostParts_eq_card_partsLe` (partitions of `n` into at most `k` parts equinumerous with partitions of `n` into parts `≤ k`).
- **Durfee Square & Partition Bounds:** Defines the Durfee square side length (`durfee`), proves conjugation invariance (`durfee_conjugate`) and the quadratic bound `durfee p ^ 2 ≤ n` (`durfee_sq_le`), and establishes basic monotonicity and exponential bounds (`one_le_card_partition`, `card_partition_mono`, `card_partition_le_two_pow`).
- **Sylvester's Self-Conjugate Bijection:** Defines `selfConjugates n` and constructs the explicit hook-decomposition bijection `selfConjugateEquivOddDistincts` between self-conjugate partitions of `n` and partitions of `n` into distinct odd parts, proving `card_selfConjugates_eq_card_oddDistincts`.
- **Glaisher's Theorem & Euler's Odd–Distinct Partition Theorem:** Constructs the explicit base-`d` multiplicity-splitting bijection `glaisherEquiv` for every `d ≥ 2`, proving `glaisher_theorem` (partitions of `n` with no part divisible by `d` equinumerous with partitions of `n` in which each part occurs fewer than `d` times). Specializing to `d = 2` yields `eulerEquiv`, `euler_odd_eq_distinct`, and `fintype_card_odds_eq_distincts`.
- **Concrete Controls:** Verifies exact partition counts `p(0) = 1`, `p(1) = 1`, `p(2) = 2`, `p(3) = 3`, `p(4) = 5`, `p(5) = 7`, `p(6) = 11`, together with `n = 6` checks for odd (`4`), distinct (`4`), odd-distinct (`1`), and self-conjugate (`1`) partitions (`card_odds_six`, `card_distincts_six`, `card_oddDistincts_six`, `card_selfConjugates_six`).

## Honest Scope Notice

All results are bijective and combinatorial identities on finite partition sets (`Nat.Partition n`). Generating-function power-series proofs, Euler's pentagonal number theorem, Ramanujan congruences, and Hardy–Ramanujan–Rademacher asymptotics are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false IntegerPartitionsEulerCore.lean
```
