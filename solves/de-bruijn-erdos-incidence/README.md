# The de Bruijn–Erdős Point–Line Incidence Theorem and Equality Classification

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05B25` (Combinatorial aspects of finite geometries), `51E20` (Combinatorial structures in finite projective spaces), `05C50` (Graphs and linear algebra), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`550` LOC, `38` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`DeBruijnErdosIncidenceCore.lean`](./DeBruijnErdosIncidenceCore.lean)

## Summary of Verified Results

Formalizes the de Bruijn–Erdős theorem (1948) for non-trivial finite linear spaces via two independent proof methods, together with the complete equality classification and explicit sharpness witnesses:

- **Method A (Gram-Matrix Rank Proof):** Constructs the incidence Gram matrix `N * Nᵀ`, proves strict positive definiteness of its quadratic form (`gram_quadratic_form_pos`) and injectivity of `Nᵀ` (`transpose_mulVecLin_injective`), yielding `P.card ≤ L.card` (`de_bruijn_erdos`).
- **Method B (Conway's Reciprocal-Weight Proof):** Establishes the nonincidence inequality `a.card ≤ pointDegree L p` (`card_le_pointDegree_of_not_mem`), gives a second independent proof of `P.card ≤ L.card` (`de_bruijn_erdos_conway`), and forces `pointDegree L p = a.card` on every nonincident pair whenever `L.card = P.card` (`conway_equality_degree_eq_card`).
- **Equality Classification & Sharpness Witnesses:** Proves `L.card = P.card ↔ IsNearPencil P L ∨ IsProjectivePlane P L` (`de_bruijn_erdos_equality_iff`), constructs near-pencils on `Fin n` for every `n ≥ 3` (`nearPencil_isLinearSpace`, `nearPencil_isNearPencil`, `nearPencil_card_eq_n`), and verifies the Fano plane `PG(2, 2)` with parameters `(7, 7, 3)` (`fano_isLinearSpace`, `fano_parameters`, `fano_isProjectivePlane`, `fano_card_eq`).

## Honest Scope Notice

This module treats finite non-trivial linear spaces (`Finset` point and line sets with every pair of distinct points on a unique line of size at least `2` and no line containing all points). Under the module's definition, `IsProjectivePlane` includes the degenerate `k = 2` triangle (which also satisfies `IsNearPencil`). Infinite linear spaces, higher-dimensional block-design generalizations (Fisher's inequality for general `λ`), and Euclidean Sylvester–Gallai realizations are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true DeBruijnErdosIncidenceCore.lean
```
