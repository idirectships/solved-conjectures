# Extremal Graph Theory: Turán, Mantel, Goodman, Kővári–Sós–Turán, and Exact Finite Ramsey Numbers

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C35` (Extremal problems in graph theory), `05C55` (Generalized Ramsey theory), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`612` LOC across `2` modules, `49` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`RamseyTuranCore.lean`](./RamseyTuranCore.lean) (`359` LOC, `30` theorems/lemmas)
  - [`TuranExtremalCore.lean`](./TuranExtremalCore.lean) (`253` LOC, `19` theorems/lemmas)

## Summary of Verified Results

Formalizes foundational extremal graph-theoretic bounds and exact small Ramsey evaluations on finite `SimpleGraph`s:

- **Turán's Theorem & Mantel's Theorem (`TuranExtremalCore.lean`):** Proves Turán's bound for `K_{r+1}`-free graphs by induction on the forbidden clique size inside a maximum-degree neighborhood (`turan_bound`, `turan_bound_div`, `mantel_bound`), verifies tightness on balanced complete multipartite graphs (`turanGraph_cliqueFree`, `turanGraph_exact_div`, `mantelGraph_even_exact`), and proves Goodman's triangle supersaturation inequality (`goodman_nat`, `goodman_rat`, `mantel_supersaturation`).
- **Kővári–Sós–Turán `C_4`-Free Bound (`RamseyTuranCore.lean`):** Establishes the cherry-counting bound for `C_4`-free graphs and derives `kst_nat`, `kst_int`, and `kst_real` via Cauchy–Schwarz.
- **Exact Finite Ramsey Numbers (`RamseyTuranCore.lean`):** Proves the Ramsey step recurrence (including the even-degree parity sharpening `hasRamseyProperty_step_even`) and pairs upper bounds with explicit cyclic/Paley lower-bound witnesses (`C_5`, `C_8` circulant, and `Paley(17)`) to determine `R(3,3) = 6`, `R(3,4) = 9`, and `R(4,4) = 18` (`ramsey_3_3_exact`, `ramsey_3_4_exact`, `ramsey_4_4_exact`).

### Scope Note

These modules formalize classical extremal bounds (Turán, Mantel, Goodman, `C_4`-free Kővári–Sós–Turán) and exact small Ramsey numbers `R(3,3)`, `R(3,4)`, and `R(4,4)`. General off-diagonal Ramsey numbers, Zarankiewicz bounds for general `K_{s,t}`, and asymptotic Ramsey bounds are outside the scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true RamseyTuranCore.lean
lake env lean -DwarningAsError=true TuranExtremalCore.lean
```
