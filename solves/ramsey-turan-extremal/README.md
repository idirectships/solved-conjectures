# Extremal Graph Theory & Ramsey Bounds: Turán, Mantel, Goodman, Exact Finite Ramsey Numbers, Erdős–Szekeres, Erdős 1947, and Schur's Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C35` (Extremal problems in graph theory), `05C55` (Generalized Ramsey theory), `05D10` (Ramsey theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`1,010` LOC across `3` modules, `72` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`RamseyTuranCore.lean`](./RamseyTuranCore.lean) (`359` LOC, `30` theorems/lemmas)
  - [`TuranExtremalCore.lean`](./TuranExtremalCore.lean) (`253` LOC, `19` theorems/lemmas)
  - [`RamseyBoundsCore.lean`](./RamseyBoundsCore.lean) (`398` LOC, `23` theorems/lemmas)

## Summary of Verified Results

Formalizes foundational extremal graph-theoretic bounds, exact small Ramsey evaluations, and general Ramsey upper/lower bounds and Schur's theorem on finite `SimpleGraph`s:

- **Turán's Theorem & Mantel's Theorem (`TuranExtremalCore.lean`):** Proves Turán's bound for `K_{r+1}`-free graphs by induction on the forbidden clique size inside a maximum-degree neighborhood (`turan_bound`, `turan_bound_div`, `mantel_bound`), verifies tightness on balanced complete multipartite graphs (`turanGraph_cliqueFree`, `turanGraph_exact_div`, `mantelGraph_even_exact`), and proves Goodman's triangle supersaturation inequality (`goodman_nat`, `goodman_rat`, `mantel_supersaturation`).
- **Kővári–Sós–Turán `C_4`-Free Bound & Exact Small Ramsey Numbers (`RamseyTuranCore.lean`):** Establishes the cherry-counting bound for `C_4`-free graphs (`kst_nat`, `kst_int`, `kst_real`), proves the Ramsey step recurrence (including `hasRamseyProperty_step_even`), and pairs upper bounds with explicit cyclic/Paley witnesses (`C_5`, `C_8` circulant, `Paley(17)`) to determine `R(3,3) = 6`, `R(3,4) = 9`, and `R(4,4) = 18` (`ramsey_3_3_exact`, `ramsey_3_4_exact`, `ramsey_4_4_exact`).
- **General Ramsey Bounds & Schur's Theorem (`RamseyBoundsCore.lean`):** Proves the Erdős–Szekeres binomial upper bound `R(s, t) ≤ C(s + t - 2, s - 1)` and diagonal bound `R(k, k) ≤ 4^(k - 1)` (`erdos_szekeres_upper`, `ramsey_diagonal_four_pow`), Erdős's 1947 counting lower bound and `R(k, k) > 2^(k / 2)` for `k ≥ 3` (`erdos_lower_bound`, `erdos_exponential_lower_bound`), the multicolor triangle Ramsey bound `R_r(3) ≤ ⌊e · r!⌋ + 1` (`multicolor_ramsey_triangle`, `multicolorTriangleBound_le_floor_exp`), and Schur's theorem (`schur_theorem`).

## Honest Scope Notice

These modules formalize classical extremal bounds (Turán, Mantel, Goodman, `C_4`-free Kővári–Sós–Turán), exact small Ramsey numbers `R(3,3)`, `R(3,4)`, and `R(4,4)`, Erdős–Szekeres and Erdős 1947 general Ramsey bounds, multicolor triangle Ramsey bounds, and Schur's theorem. General `K_{s,t}` Zarankiewicz bounds are formalized separately in `solves/kovari-sos-turan-zarankiewicz/`; recent exponential improvements (Campos–Griffiths–Morris–Sahasrabudhe) and hypergraph Ramsey theory are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true RamseyTuranCore.lean
lake env lean -DwarningAsError=true TuranExtremalCore.lean
lake env lean -DwarningAsError=true RamseyBoundsCore.lean
```
