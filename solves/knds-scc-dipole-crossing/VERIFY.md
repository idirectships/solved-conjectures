# Verification Record — KNdS Scalar Dipole β = 1/2 Crossing

Drew Garman · BeaconLight Research · November 30, 2026

## File integrity

SHA-256 digests cover the exact bytes of the manuscript, technical report, release overview, Python verifier, and standalone Lean 4 algebraic bridge. From this directory, compare the output of `shasum -a 256 paper.tex README.md KNDS_SCC_REPORT.md verify_knds_scc.py Challenge/Basic.lean paper.pdf` with this manifest.

```text
228a95de22be81d615e0d10631867c78e60a98e52d7f1b5d65d3677f84d475f2  paper.tex
cc9ffd838a8a6e7e740ebcc260cea434c1c66656da8a69f737d54fb9bd754f09  README.md
a2de57e33f544ec5d149871eb6446d90f30699ab8fcaa9add4a8276b881174a2  KNDS_SCC_REPORT.md
3ce4f8f054f479d6d67961fb5e1cde8d80dabda81d4b2f1d241748fd24172269  verify_knds_scc.py
0e90f3c5b827af4760463b26b60afa6352f5008b7b6c29c0fea6e3f9fe7c8f2b  Challenge/Basic.lean
96e98d16e87866f7f377776ddca111c30e50559c92007ed3b44d9f7cee5b5f9e  paper.pdf
```

## Scope of verification

- `Challenge/Basic.lean` (Lean 4.33.1) formalizes the standalone algebraic horizon-factorization and inequality bridge (`horizon_factorization`, `at_inner`, `inner_slope_pos`, `below_half`, `above_half`, `gap_below_of_mode`, `slab_margins`) with `0 sorry`, `0 native_decide`, and standard axioms only.
- `verify_knds_scc.py` (Python 3 standard library only, directed outward rounding on the `2^-120` dyadic grid) certifies the coupled angular Temple/Hellmann–Feynman bounds, Heun Frobenius recurrences, infinite-tail induction inequalities, interior transmission Wronskians, and all coarse and fine enclosures.

## Default certificate run (match 8, order 18)

Recorded with Python 3.9.6 (`-I -S`, isolated mode, no site packages). Standard error was empty. Exit status was **0**.

```sh
python3 -I -S verify_knds_scc.py
```

```text
exterior match 8, series order 18
large box D(s_lo), D(s_hi), D_s [41, 55]/1 [-48, -35]/1 [-657415, -268330]/1
large box interior determinant [-69106, -44521]/1048576
dipole beta on [24,27]/128 [513926, 522948]/1048576
dipole beta on [30,32]/128 [526216, 534208]/1048576
threshold derivative on [27,28]/128 [3943, 9510]/1
threshold derivative on [28,29]/128 [4737, 11049]/1
threshold derivative on [29,30]/128 [5740, 12987]/1
threshold determinant at 453/2048 [-5628, -2888]/1024
threshold determinant at 455/2048 [1983, 4737]/1024
kappa_- [4436798725, 4436847819]/68719476736
Q^2 [14074655, 14074813]/16777216
D(s_lo), D(s_hi) [120060, 120290]/65536 [-132277, -132049]/65536
partial D / partial s [-456301, -440914]/1
d D(kappa_-/2) / da [7611, 7645]/1
D at claimed spin faces [-683, -294]/16777216 [1224, 1613]/16777216
interior matching determinant [-900052, -896939]/16777216
dipole beta on [232500,232505]/2^20 [2147471634, 2147477399]/4294967296
dipole beta on [232517,232522]/2^20 [2147490079, 2147495851]/4294967296
PASS unique transmitted dipole crossing in (14880698,14880699)/2^26
```

## Alternative replay (match 10, order 24)

Independent replay shifting the exterior matching point from `8` to `10` and raising the Frobenius series truncation order from `18` to `24`. Standard error was empty. Exit status was **0**.

```sh
python3 -I -S verify_knds_scc.py --alt
```

```text
exterior match 10, series order 24
large box D(s_lo), D(s_hi), D_s [33, 44]/1 [-38, -28]/1 [-525929, -214656]/1
large box interior determinant [-69106, -44521]/1048576
dipole beta on [24,27]/128 [513926, 522948]/1048576
dipole beta on [30,32]/128 [526216, 534208]/1048576
threshold derivative on [27,28]/128 [3154, 7608]/1
threshold derivative on [28,29]/128 [3790, 8840]/1
threshold derivative on [29,30]/128 [4592, 10390]/1
threshold determinant at 453/2048 [-4505, -2308]/1024
threshold determinant at 455/2048 [1584, 3793]/1024
kappa_- [4436798725, 4436847819]/68719476736
Q^2 [14074655, 14074813]/16777216
D(s_lo), D(s_hi) [96038, 96242]/65536 [-105831, -105629]/65536
partial D / partial s [-365041, -352731]/1
d D(kappa_-/2) / da [6088, 6116]/1
D at claimed spin faces [-547, -234]/16777216 [978, 1291]/16777216
interior matching determinant [-900052, -896939]/16777216
dipole beta on [232500,232505]/2^20 [2147471634, 2147477399]/4294967296
dipole beta on [232517,232522]/2^20 [2147490079, 2147495851]/4294967296
PASS unique transmitted dipole crossing in (14880698,14880699)/2^26
```

## Negative controls (`--mutate`)

Corrupts the large-box frequency sign bracket, reverses coarse and fine slab comparisons, reverses coarse crossing face signs, shifts the fine spin bracket one cell left, and shifts the secant window above its certified upper bound. Every corrupted claim is rejected. Exit status was **1**, as expected.

```sh
python3 -I -S verify_knds_scc.py --mutate
```

```text
exterior match 8, series order 18
large box D(s_lo), D(s_hi), D_s [41, 55]/1 [-48, -35]/1 [-657415, -268330]/1
large box interior determinant [-69106, -44521]/1048576
REJECTED large box frequency signs
dipole beta on [24,27]/128 [513926, 522948]/1048576
REJECTED large box slab [24,27]/128
dipole beta on [30,32]/128 [526216, 534208]/1048576
REJECTED large box slab [30,32]/128
threshold derivative on [27,28]/128 [3943, 9510]/1
threshold derivative on [28,29]/128 [4737, 11049]/1
threshold derivative on [29,30]/128 [5740, 12987]/1
threshold determinant at 453/2048 [-5628, -2888]/1024
REJECTED large box crossing sign at 453/2048
threshold determinant at 455/2048 [1983, 4737]/1024
REJECTED large box crossing sign at 455/2048
kappa_- [4436798725, 4436847819]/68719476736
Q^2 [14074655, 14074813]/16777216
D(s_lo), D(s_hi) [120060, 120290]/65536 [-132277, -132049]/65536
partial D / partial s [-456301, -440914]/1
d D(kappa_-/2) / da [7611, 7645]/1
D at claimed spin faces [-683, -294]/16777216 [1224, 1613]/16777216
REJECTED threshold determinant face signs (one cell left)
interior matching determinant [-900052, -896939]/16777216
REJECTED crossing secant window
dipole beta on [232500,232505]/2^20 [2147471634, 2147477399]/4294967296
REJECTED fine slab [232500,232505]/2^20
dipole beta on [232517,232522]/2^20 [2147490079, 2147495851]/4294967296
REJECTED fine slab [232517,232522]/2^20
FAIL all corrupted claims rejected
```

## Lean 4 algebraic bridge

Verified with Lean `v4.33.1`:

```sh
lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true Challenge/Basic.lean
```

Compiles cleanly with exit status `0`, `0 sorry`, `0 native_decide`, and standard axioms only.
