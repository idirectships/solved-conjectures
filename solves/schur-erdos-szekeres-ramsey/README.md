# Multicolor Triangle Ramsey, Schur's Theorem, Erdős–Szekeres Monotone Subsequences, and Exact Small Ramsey Numbers

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05D10` (Ramsey theory), `05C55` (Generalized Ramsey theory), `05A05` (Permutations, words, matrices), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`408` LOC, `33` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SchurErdosSzekeresRamseyCore.lean`](./SchurErdosSzekeresRamseyCore.lean)

## Summary of Verified Results

Formalizes four classical pillars of finite Ramsey theory and extremal sequence combinatorics with explicit sharpness witnesses:

- **Multicolor Triangle (`K₃`) Ramsey Bound:** Defines the recursive vertex bound `ramsey3Bound` (`ramsey3Bound_one = 3`, `ramsey3Bound_two = 6`, `ramsey3Bound_three = 17`), proves the factorial ceiling `ramsey3Bound r ≤ 3 * r!` (`ramsey3Bound_le_three_mul_factorial`), and proves by pigeonhole induction that every `r`-coloring of edges on `ramsey3Bound r` vertices contains a monochromatic triangle (`multicolorRamsey3`).
- **Schur's Theorem & Exact Small Thresholds:** Derives Schur's theorem (`schur_theorem`) from `multicolorRamsey3` via the difference coloring `χ(j - i)`. Using the least forcing threshold convention (`SchurTriple χ N x y z` in `{1, ..., N}`), proves exact thresholds `S(1) = 2` (`schur_one_upper`, `schur_one_lower`) and `S(2) = 5` (`schur_two_upper`, `schur_two_lower`).
- **Erdős–Szekeres Monotone Subsequence Theorem & Sharpness:** Constructs maximum chain-length ranks (`ErdosSzekeres.EndsAt`, `ErdosSzekeres.chainRanks`) to prove the sharp Erdős–Szekeres theorem on `Fin (a * b + 1)` (`erdos_szekeres_monotone`, `erdos_szekeres_weak`, `erdos_szekeres_strict_of_injective`). Constructs the explicit reversed-block witness `esSharpWitness a b : Fin (a * b) → ℕ` and proves injectivity (`esSharpWitness_injective`) and absence of both length-`a+1` monotone and length-`b+1` antitone subsequences (`esSharpWitness_no_inc`, `esSharpWitness_no_dec`).
- **Two-Color Graph Ramsey Recursion & Exact Values:** Defines `RamseyBound s t n`, proves symmetry, base cases (`ramseyBound_two_left`, `ramseyBound_two_right`), the general step `R(s,t) ≤ R(s-1,t) + R(s,t-1)` (`ramseyBound_step`), and the even-even handshake refinement `R(s,t) ≤ m + n - 1` (`ramseyBound_step_even`). Establishes exact `R(3,3) = 6` (`ramsey_3_3_upper`, `ramsey_3_3_lower` via `C₅`), exact `R(3,4) = 9` (`ramsey_3_4_upper`, `ramsey_3_4_lower` via the 8-vertex circulant graph `circulantEight`), and the upper bound `R(4,4) ≤ 18` (`ramsey_4_4_upper`).

## Honest Scope Notice

Multicolor Ramsey is formalized specifically for monochromatic triangles (`K₃`), not general monochromatic cliques `K_k`. Schur numbers follow the least forcing threshold convention (`S(1) = 2`, `S(2) = 5`, where `S(r) - 1` is the largest sum-free `r`-colorable initial segment). For `R(4,4)`, only the upper bound `R(4,4) ≤ 18` is formalized in this module; the Paley(17) lower bound `R(4,4) > 17` and general multicolor clique bounds `R(k₁, ..., kᵣ)` are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true SchurErdosSzekeresRamseyCore.lean
```
