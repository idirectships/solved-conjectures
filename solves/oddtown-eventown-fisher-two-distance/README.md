# Linear Algebra Method in Combinatorics: Oddtown, Eventown, Non-Uniform Fisher, and Two-Distance Sets

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05D05` (Extremal set theory), `15A03` (Vector spaces, linear dependence, rank), `52C10` (Erdős problems and related topics of discrete geometry), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`373` LOC, `13` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`LinearAlgebraCombinatoricsCore.lean`](./LinearAlgebraCombinatoricsCore.lean)

## Summary of Verified Results

Formalizes four classical applications of the linear algebra and polynomial methods in extremal combinatorics and discrete geometry:

- **Oddtown Theorem (Berlekamp 1969):** Proves that any family of subsets of `Fin n` with odd cardinalities and even pairwise intersections has size at most `n` (`oddtown_card_le`), with exact sharpness witnessed by singletons (`oddtownSingletons_isOddtown`, `oddtownSingletons_card`).
- **Eventown Theorem:** Proves that any family of subsets of `Fin n` with even cardinalities and even pairwise intersections has size at most `2^(n / 2)` (`eventown_card_le`), with exact sharpness witnessed by paired-element blocks (`eventownPairsFamily_isEventown`, `eventownPairsFamily_card`).
- **Non-Uniform Fisher's Inequality (Majumdar 1953 / Babai–Frankl):** Proves that any family of subsets of `Fin n` with constant pairwise intersection size `λ > 0` has cardinality at most `n` (`nonuniform_fisher_card_le`).
- **Larman–Rogers–Seidel Two-Distance Set Bound:** Uses multilinear distance polynomials in `ℝ^d` to prove that any two-distance set in `ℝ^d` has size at most `C(d + 2, 2)` (`distancePoly_independent`, `two_distance_set_card_le`).

## Honest Scope Notice

The two-distance set theorem proves the classical Larman–Rogers–Seidel upper bound `C(d + 2, 2)` via polynomial linear independence; Blokhuis's sharper `C(d + 1, 2)` bound and Musin's spherical improvements are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true LinearAlgebraCombinatoricsCore.lean
```
