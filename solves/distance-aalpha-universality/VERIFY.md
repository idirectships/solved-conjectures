# Verification Guide

## 1. Exact Zero-Float Python Verifier

Requires Python 3.10+ (standard library only; tested on Python 3.15.2 under isolated mode `-I -S`):

```sh
python3 -I -S verify_distance_aalpha.py
```

Expected exit status: `0`, ending with `ALL CHECKS PASSED`.

### Negative Control (`--mutate`)

```sh
python3 -I -S verify_distance_aalpha.py --mutate
```

Expected exit status: `1`, rejecting all 6 mutations (`disc`, `swap_theta`, `drop_rank`, `reverse_nesting`, `flip_branch`, `no_theta_growth`) with `mutations rejected: 6, escaped: 0`. An AST self-gate executes before all imports and exits `2` on any float/complex literal, true division `/`, banned numeric call, or third-party math import.

## 2. Lean 4.33.1 Formalization

`Challenge/Basic.lean` pins Lean `v4.33.1` with Mathlib `v4.33.1` (`0 sorry`, `0 native_decide`). With Mathlib `v4.33.1` available on `LEAN_PATH` (or after `lake build`):

```sh
lean -DwarningAsError=true Challenge/Basic.lean
```

All 20 theorems depend solely on `[propext, Classical.choice, Quot.sound]`, matching `LEAN_AXIOMS.txt`.
