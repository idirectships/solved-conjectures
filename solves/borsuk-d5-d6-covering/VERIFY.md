# Verification Guide

## 1. Exact Zero-Float Python Verifier

Requires Python 3.10+ (standard library only; tested on Python 3.15.2 under isolated mode `-I -S`):

```sh
python3 -I -S verify_borsuk_d5.py
```

Expected exit status: `0`, ending with `ALL CERTIFICATES HOLD`.

### Negative Control (`--mutate`)

```sh
python3 -I -S verify_borsuk_d5.py --mutate
```

Expected exit status: `1`, rejecting all 18 corrupted claims (6 AST probes and 12 mathematical falsifications) and printing `all corrupted claims rejected`. An AST self-gate runs before any mathematical calculation and exits `3` on any float/complex literal, true division `/`, forbidden numeric function, or external import.

## 2. Lean 4.33.1 Formalization

`Challenge/Basic.lean` pins Lean `v4.33.1` with Mathlib `v4.33.1` (`0 sorry`, `0 native_decide`). With Mathlib `v4.33.1` on `LEAN_PATH` (or after `lake build`):

```sh
lake env lean Challenge/Basic.lean
```

All 29 theorems depend solely on `[propext, Classical.choice, Quot.sound]`, matching `LEAN_AXIOMS.txt`.
