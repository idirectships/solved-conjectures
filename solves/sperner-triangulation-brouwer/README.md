# Sperner's Lemma on Intervals and Triangular Grids and Discrete 1D Brouwer Fixed-Point Theorems

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05A05` (Permutations, words, matrices), `55M20` (Fixed points and coincidences in algebraic topology), `52B05` (Combinatorial properties of polytopes and polyhedra), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`491` LOC, `41` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`SpernerTriangulationCore.lean`](./SpernerTriangulationCore.lean)

## Summary of Verified Results

Formalizes the 1D and 2D parity forms of Sperner's lemma on discrete intervals and standard triangular lattice subdivisions, together with discrete 1D zero-crossing and Brouwer fixed-point corollaries:

- **1D Sperner's Lemma:** Proves odd parity of rainbow edges on finite intervals (`sperner1D_range`, `sperner1D`), existence of at least one rainbow edge (`exists_rainbowEdge`), existence of a directed forward edge (`exists_forward_edge`), and an explicit counterexample showing that directed forward edges need not have odd parity (`forward_parity_counterexample`).
- **2D Triangular-Lattice Sperner's Lemma:** Partitions the `n`-subdivided triangle into upward and downward elementary triangles (`up_card`, `down_card`, `triangle_card`), establishes the mod-2 door-counting parity relation (`rainbow_one_door`, `nonrainbow_even`, `doorCount_mod_two`, `door_double_count`), proves boundary zero-door conditions on the left and hypotenuse edges (`vertical_left_zero`, `diagonal_hypotenuse_zero`) and odd door count on the bottom edge (`bottomDoors_odd`), and deduces 2D Sperner's parity theorem and rainbow-triangle existence (`sperner2D`, `exists_rainbowTriangle`).
- **Discrete 1D Brouwer & Zero-Crossing Corollaries:** Derives the discrete intermediate-value zero-crossing theorem (`zero_crossing`), the no-retraction/fixed-point contradiction (`brouwer_no_fixed_point`), and discrete 1D Brouwer fixed-point theorems (`discrete_brouwer`, `discrete_brouwer_weak`).

## Honest Scope Notice

This module proves 1D and 2D Sperner's lemma on regular triangular grids and discrete 1D Brouwer fixed-point corollaries. Continuous 2D or higher-dimensional Brouwer fixed-point theorems via compactness/subsequence limits, arbitrary simplicial triangulations of the `d`-simplex, and Tucker's lemma are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true SpernerTriangulationCore.lean
```
