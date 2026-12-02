# Behrend's Finite Sphere Construction for 3-AP-Free Integer Sets

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `11B25` (Arithmetic progressions), `11B30` (Arithmetic combinatorics), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`388` LOC, `24` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BehrendAdditiveCore.lean`](./BehrendAdditiveCore.lean)

## Summary of Verified Results

Formalizes the finite discrete-box and spherical-shell pigeonhole core of F. A. Behrend's 1946 construction (*Proc. Natl. Acad. Sci. USA* 32 (1946), 331–332) of large 3-term arithmetic-progression-free subsets of `{0, ..., (2m - 1)^d - 1}`:

- **Spherical Shell 3-AP-Freeness:** Proves via the parallelogram identity `‖x - z‖² = 2‖x‖² + 2‖z‖² - 4‖y‖²` that for every dimension `d` and squared radius `r`, the integer lattice shell `S_d(r) = {x ∈ ℤ^d | ∑ i, (x i)² = r}` contains no nontrivial 3-term arithmetic progression.
- **No-Carry Base-`(2m - 1)` Injection:** Proves that base-`(2m - 1)` encoding of `{0, ..., m - 1}^d` into `{0, ..., (2m - 1)^d - 1}` is injective and reflects 3-APs without carries.
- **Behrend Pigeonhole Lower Bound:** Extracts an explicit 3-AP-free subset `A ⊆ {0, ..., (2m - 1)^d - 1}` satisfying `(d(m - 1)² + 1) · |A| ≥ m^d`, in both natural-number floor and real-valued forms.

### Scope Note

This module proves the finite discrete-box and spherical-shell pigeonhole core for arbitrary parameters `(d, m)`. It does not perform the asymptotic parameter optimization of `(d, m)` as a function of `N` to derive `N · exp(-c √(log N))`.

## Reproduction

```bash
lake env lean -DwarningAsError=true BehrendAdditiveCore.lean
```
