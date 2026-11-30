# Six- and Seven-Ball Covers of Large-Circumradius Unit-Diameter Sets in Dimensions 5 and 6

**Author:** Drew Garman (BeaconLight Research)

This bundle extends the dual-simplex covering certificate from $d = 4$ ([10.5281/zenodo.24679029](https://doi.org/10.5281/zenodo.24679029)) to dimensions $d = 5$ and $d = 6$, proving exact rational circumradius regimes in which every unit-diameter subset $K \subset \mathbb{R}^d$ admits a covering by $d+1$ closed balls of diameter strictly less than $1$.

## Key Results

| Dimension | Parts | Regime ($R^2 \ge r_0$) | Jung $J_d$ | Window Below Jung | Squared Ball Radius $c$ | Max Part Squared Diameter $4c$ |
|---|---|---|---|---|---|---|
| $d = 4$ *(regression)* | 5 balls | $123/320 = 0.384375$ | $2/5$ | $1/64$ ($62.5\%$) | $2499/10000$ | $2499/2500 < 1$ |
| **$d = 5$** | **6 balls** | **$51/125 = 0.408$** | $5/12$ | **$13/1500$ ($52.0\%$)** | **$249/1000$** | **$249/250 < 1$** |
| **$d = 6$** | **7 balls** | **$17/40 = 0.425$** | $3/7$ | **$1/280$ ($30.0\%$)** | **$499/2000$** | **$499/500 < 1$** |

Regular $d$-simplices establish sharpness of the part count $d+1$ in each regime.

**Honest scope:** This resolves Borsuk's partition bound only for $R^2 \ge r_0$; sets with $R^2 < r_0$ are not covered, and Borsuk's conjecture in $d = 5, 6$ remains open in general.

## Verification

```sh
python3 -I -S verify_borsuk_d5.py           # exit 0 (exact Fraction arithmetic + AST self-gate)
python3 -I -S verify_borsuk_d5.py --mutate  # exit 1 (18/18 corrupted claims rejected)
```

- **Lean 4.33.1 (`Challenge/Basic.lean`):** 29 algebraic, spectral-chord, affine-interpolation, completed-square, and regular-simplex theorems compiled with Mathlib v4.33.1, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` (`LEAN_AXIOMS.txt`).
