# Verification Guide

## 1. AST-Gated Zero-Float Python Verifier

Requires Python 3.10+ (standard library only; tested under isolated mode `-I -S`):

```sh
python3 -I -S verify_gr14_kds_spin.py
python3 -I -S verify_gr14_kds_spin.py --alt
```

Expected exit status: `0` (`PASS rotating KdS spin-weight QNM theorem on the stated box`).

### Negative Control (`--mutate`)

```sh
python3 -I -S verify_gr14_kds_spin.py --mutate
```

Expected exit status: `1`, rejecting all 16 negative controls (8 AST syntax/import probes and 8 physics/mathematical falsifications). The self-gate executes on source AST prior to runtime imports and exits `3` if violated.

## 2. Lean 4.33.1 Skeleton

`Challenge/Basic.lean` uses only Lean `Std` (`v4.33.1`) with `0 sorry` and `0 native_decide`:

```sh
lean -DwarningAsError=true Challenge/Basic.lean
```

All 11 checked `#print axioms` theorems depend solely on `[propext, Quot.sound]`, matching `LEAN_AXIOMS.txt`.
