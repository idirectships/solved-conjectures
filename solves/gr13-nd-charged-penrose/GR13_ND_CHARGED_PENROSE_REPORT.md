# n-Dimensional Multi-Horizon Charged Penrose Bound (Generalizing 3D Case)

## Result
Let `n >= 3` be the spatial dimension, `Rcal = rho^(n-2) = (A/omega_{n-1})^((n-2)/(n-1))` (so `Rcal` is the Schwarzschild–Tangherlini scale, `2m = Rcal`), `Q` the electric charge normalized so extremal RN has `Q = m`, and `N` the number of outermost horizon components. Define

    s = N^(1/(n-1)),      b_{N,n} = (2s - 1)/s^2 = (2 N^(1/(n-1)) - 1) / N^(2/(n-1)).

* `b_{N,3} = (2 sqrt(N) - 1)/N` (`10.5281/zenodo.24678340`). Checked exactly and in Lean (`bND_three`).
* The naive inequality `2m >= Rcal + Q^2/Rcal` has coefficient `1 > b_{N,n}` for `N >= 2`. The sharp universal coefficient is `b_{N,n}`, **conditional on the hypotheses below**.
* `b_{1,n} = 1`; `b_{N,n}` strictly decreases in `N`, strictly increases in `n`, tends to 1 as `n -> infinity`.
* Exact rational `N = 2` witnesses violating the naive inequality (normalized `Rcal = 1`):

| n | (h, e) | Q | m | (1+Q^2)/2 - m |
|---|---|---|---|---|
| 3 | (9/10, 1/19) | 5/4 | 181/144 | 7/288 |
| 4 | (19/20, 1/39) | 23/20 | 17503/15200 | 37/3800 |
| 5 | (19/20, 1/39) | 11/10 | 8371/7600 | 27/7600 |

The `n = 3` row reproduces the 3D charged Penrose witness (`10.5281/zenodo.24678340`).

## How it is derived
Full derivation in `paper.tex`. In short, with `g = (UV)^(2/(n-2)) delta`, `U = 1+H`, `V = 1+e^2 H`, `H` harmonic in `R^n`: the Maxwell constraint becomes `d(psi^2 dPhi) = 0` and the Hamiltonian constraint reduces to `psi'' = -k psi^-3`. Neither depends on `n`, so `n` enters only through the harmonic kernel `r^-(n-2)` and area scaling `A ~ rho^(n-1)`. One horizon has `Rcal = w(1+e)^2`, `m = (1+e^2)w`, `Q = (1-e^2)w`. Areas add as `Rcal^((n-1)/(n-2))`, so Hölder with the per-component bound `Q_i <= Rcal_i` gives `Q <= N^(1/(n-1)) Rcal`. The rest follows the 3D algebra (`10.5281/zenodo.24678340`) with `sqrt(N)` replaced by `s`.

## What is verified
| Artifact | Command | Result |
|---|---|---|
| `verify_nd_charged_penrose.py` | `python3 -I -S verify_nd_charged_penrose.py` | exit 0; 11 check groups; AST gate passes first |
| same, mutation | `python3 -I -S verify_nd_charged_penrose.py --mutate` | exit 1; 9 of 9 corrupted claims rejected (6 claim mutants + 3 injected float/division/math sources) |
| `Challenge/Basic.lean` | `lean -DwarningAsError=true Challenge/Basic.lean` (Lean 4.33.1) | exit 0; 0 `sorry`/`admit`/`native_decide`; axioms in `LEAN_AXIOMS.txt` are `[propext, Classical.choice, Quot.sound]` for all 13 theorems |

Lean covers: classification of affine minorants `a + b x^2` of the profile on `[0,s]` for any `s >= 1`; `s^(n-1) = N`; optimal coefficient `b_{N,n}`; `n = 3` recovery; `b_{N,n} < 1` and the failure of the naive inequality for `N >= 2`; strict monotonicity in `N` and `n`; the violation identity `1 + x^2 - x(h+1/h) = (x-h)(xh-1)/h`; the saturation gap `(s-1)(1-h^2)`; the three rational witnesses.

The Python verifier covers exact identities and rational test points: harmonicity exponent, the `psi` ODE identity, isolated RN algebra, Hölder test points, certified brackets of `s` and `b_{N,n}` (2^-64), sharpness, monotonicity, witnesses, saturation.

## Scope and honesty
**Proved/verified here:** the algebra above, and the explicit `n`-dimensional data computations (potentials, mass, charge, area radius at the throat, separated-limit ratios).

**Not proved here (hypotheses the headline claim depends on for n >= 4):**
1. Per-component area–charge bound `Q_i <= Rcal_i` for stable outermost horizons in dimension `n` (the `n = 3` case is Dain–Jaramillo–Reiris, cited in the 3D proof, `10.5281/zenodo.24678340`).
2. Single-horizon charged Penrose inequality `2m >= Rcal + Q^2/Rcal` and the charged positive mass bound `m >= Q` in dimension `n` (`n = 3`: Khuri–Weinstein–Yamada). I did not check the literature for higher-dimensional versions; treat as unverified.
3. Geometric attainment of the profile at finite separation: the 3D proof (`10.5281/zenodo.24678340`) uses localization of outermost horizons and an area-continuity/implicit-function lemma. The `n`-dimensional analogue is **not** proved. The witnesses are therefore exact in the separated limit (`L -> infinity`) and the choice of `tau` in the bracket interval is justified by continuity, which presupposes (3). The numbers `m`, `Q`, `Rcal` are exact algebraic outputs of the data family; their realization by actual finite-separation initial data is the conditional step.
4. The monotonicity of `S(tau)` is checked on a grid for `n = 3..6`, not proved (for `n = 3`, see `10.5281/zenodo.24678340`).
5. Hölder's inequality is classical; Lean does not formalize it, and Python only checks test points.
6. Electric charge only. Magnetic charge in `n >= 4` needs `(n-2)`-form fluxes and is not treated.
7. The charge normalization constant relating `Q` to the Maxwell flux is dimension-dependent and was fixed by the convention `Q = m` at extremality, not recomputed from a stated Einstein–Maxwell action.

**Reproducibility notes.** Lean was compiled with the 4.33.1 compiler against prebuilt mathlib oleans at revision `0df444a3...` (the same revision pinned in `lakefile.toml`) taken from a sibling local project; the working tree of that mathlib checkout had local changes only to two benchmark scripts (file-mode/`bench` files), not library sources. `lake build` from this directory (which would fetch mathlib over the network) was not run. The Python verifier needs only the standard library; the reference run used CPython 3.15.2.

## Reproduce
```sh
python3 -I -S verify_nd_charged_penrose.py ; echo $?          # 0
python3 -I -S verify_nd_charged_penrose.py --mutate ; echo $?  # 1
lake env lean -DwarningAsError=true Challenge/Basic.lean       # with mathlib 0df444a3... available; compare to LEAN_AXIOMS.txt
```
