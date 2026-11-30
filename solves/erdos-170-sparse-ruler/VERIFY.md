# Verification Record — Erdős #170 (2.917307 Asymptotic Bound)

Drew Garman · BeaconLight Research · November 30, 2026

## File integrity

SHA-256 digests cover the exact bytes of the manuscript, technical report, release overview, Python verifier, stored integer certificate, optional discovery LP source, standalone Lean 4 threshold file, and compiled PDF. From this directory, compare the output of `shasum -a 256 paper.tex README.md ERDOS_170_REPORT.md verify_erdos_170.py weights.txt search_weights.cpp Challenge/Basic.lean paper.pdf` with this manifest.

```text
3678880e454d29e2eed4269c093f2336894feb942c78927a8596dac23bf2527d  paper.tex
1986931c9675170b82bdab97b4f386fb72f6cda5bcf1c53f5a3046139558efb1  README.md
36aa7ca8a6dd0229e383390b46e47f4eb40f25a93a374cfea8bfe12165a20e5e  ERDOS_170_REPORT.md
f1d65d26601956ec4c75e360bb0d302ea7f2a75cbfa06a470f0b680c40bce585  verify_erdos_170.py
2a914bfcbf32648652b197b5c18ea3227b424096f910141205201d6786ebad2d  weights.txt
4c0f871993d2939cb1a1c02526dec5d0fda685551534b14b366f963fc2dd640b  search_weights.cpp
c850e8b55bc4605a35481a471466612fd3064880bedc55566fae1cbda50ea68e  Challenge/Basic.lean
ca30b71a2214160ae29c84947e45b928421afe3d44a16595d9fdbe4c233a8c66  paper.pdf
```

## Scope of verification

- `verify_erdos_170.py` (Python 3.10+ standard library only, AST-verified to contain zero floating-point literals and zero inexact division operators) checks:
  - the degree-2 Bernstein change-of-basis identity;
  - all `2,700` exact integer Bernstein coefficients for the `M = 256, J = 322, H = 900` piecewise-affine certificate in `weights.txt` (minimum `4096000020936 > 4096000000000`) and the exact squared cost `C = 149366098869817523990409 / 51200000000000000000000`;
  - an independent half-cell trapezoid and exact quadratic minimization per cell, confirming agreement with all `2,700` Bernstein coefficients and minimum witness surplus `78055007/13686272000000000`;
  - the universal carry, fold-telescoping, patch, and band-exhaustiveness identities;
  - CRT cyclic difference basis coverage for `p ∈ {2, 3, 5, 7, 11, 17, 31}`;
  - brute-force direct difference coverage of `A_N` across `54` concrete spans (`1..26`, `94`, `997..1022`, `65535`).
- `Challenge/Basic.lean` (Lean 4.36.0) compiles cleanly with `0 sorry` and `0 native_decide`. Its two theorems (`cost_below_eventual_bound` and `eventual_bound_below_target`) use `decide` to verify `100000 * numerator < 291731 * denominator` and `25 * 291731 < 73 * 100000`. `FamilyStatement` is a standalone target proposition whose completeness, limit, and asymptotic upper bound are proved in `paper.tex` and `ERDOS_170_REPORT.md`.

## Default certificate run

Recorded with Python 3.15.2 (`-I -S`, isolated mode, no site packages). Standard error was empty. Exit status was **0**.

```sh
python3 -I -S verify_erdos_170.py
```

```text
2700 Bernstein coefficients; minimum 4096000020936 > 4096000000000
squared cost 149366098869817523990409/51200000000000000000000
independent exact minimum witness surplus 78055007/13686272000000000
Universal carry and patch certificates passed. Direct differences passed for 54 spans.
```

## Negative control (`--mutate`)

Deletes the interior mark `1` at span `997`. The independent pair enumeration detects the first uncovered distance (`678`) and rejects the corrupted ruler. Exit status was **1**, as expected.

```sh
python3 -I -S verify_erdos_170.py --mutate
```

```text
2700 Bernstein coefficients; minimum 4096000020936 > 4096000000000
squared cost 149366098869817523990409/51200000000000000000000
independent exact minimum witness surplus 78055007/13686272000000000
FAIL: span 997, uncovered distance 678
```

## Lean 4 rational threshold checks

Verified with Lean `v4.36.0`:

```sh
lean Challenge/Basic.lean
```

Compiles cleanly with exit status `0`, `0 sorry`, and `0 native_decide`.
