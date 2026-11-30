# Verification Guide

## 1. Zero-Float Dyadic Interval ODE Verifier

Standard library only (isolated Python mode `-I -S`):

```sh
python3 -I -S verify_gr12_spin_qnm.py
python3 -I -S verify_gr12_spin_qnm.py --alt
```

Both commands exit `0` after checking the AST zero-float gate, isolating the Kodama--Ishibashi $q$ roots without square roots, certifying all exterior Wronskian brackets, dual-number derivative signs, interior Cauchy-horizon Wronskians $\mathcal{J} \ne 0$, matching-point consistency ($\xi = 1/2$ vs. $\xi = 3/4$), and all $\beta$-hierarchy gaps.

### Negative Control (`--mutate`)

```sh
python3 -I -S verify_gr12_spin_qnm.py --mutate
```

Expected exit status: `1` (`FAIL (expected): all 12 corrupted claims rejected`).

## 2. Lean 4.33.1 Formalization

`Challenge/Basic.lean` (`Std` only, no Mathlib dependency) compiles cleanly under Lean 4.33.1:

```sh
lean -DwarningAsError=true Challenge/Basic.lean
```

All 11 theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 native_decide`), matching `LEAN_AXIOMS.txt`.
