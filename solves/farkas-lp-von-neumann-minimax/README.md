# Farkas' Lemma, Linear Programming Strong Duality, and von Neumann's Minimax Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `90C05` (Linear programming), `91A05` (2-person games, zero-sum games), `52A20` (Convex sets in `n` dimensions), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`587` LOC, `28` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FarkasMinimaxCore.lean`](./FarkasMinimaxCore.lean)

## Summary of Verified Results

Formalizes the classical finite-dimensional convex-duality chain over real matrices `A : Matrix (Fin m) (Fin n) ℝ`, from conic Carathéodory to von Neumann's 1928 minimax theorem:

- **Conic Carathéodory & Closedness of Finitely Generated Cones:** Proves convexity (`convex_finitelyGeneratedCone`), linearly independent support representation (`conic_caratheodory`), and topological closedness of finitely generated cones in `ℝ^m` (`isClosed_finitelyGeneratedCone`).
- **Farkas' Lemma & Theorems of the Alternative:** Applies geometric Hahn–Banach separation to prove Farkas' lemma in both equality (`A x = b, x ≥ 0`) and inequality (`A x ≤ b, x ≥ 0`) forms (`farkas_lemma`, `farkas_lemma_le`), together with Gordan's and Ville's theorems of the alternative (`gordan_alternative`, `gordan_alternative_nonzero`, `ville_alternative`, `ville_transpose_alternative`).
- **Linear Programming Strong Duality:** Proves weak duality (`lp_weak_duality`) and strong duality (`lp_strong_duality`) for primal `max c · x` subject to `A x ≤ b, x ≥ 0` and dual `min b · y` subject to `Aᵀ y ≥ c, y ≥ 0` whenever both primal and dual are feasible.
- **Von Neumann's Minimax Theorem (1928):** Proves weak minimax (`weak_minimax`), existence of mixed-strategy saddle points and equality of `max_x min_y xᵀ A y = min_y max_x xᵀ A y` (`von_neumann_minimax`), uniqueness of the game value (`game_value_unique`), and zero-sum Nash equilibrium (`zero_sum_nash_equilibrium`).

## Honest Scope Notice

This module treats finite-dimensional real matrices (`Fin m × Fin n` over `ℝ`). Infinite-dimensional conic duality, non-zero-sum Nash equilibria (Brouwer/Kakutani), complementary slackness / simplex pivoting algorithms, and ordered-field Farkas proofs over `ℚ` without real topology are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true FarkasMinimaxCore.lean
```
