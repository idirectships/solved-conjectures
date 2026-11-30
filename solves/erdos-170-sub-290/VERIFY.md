# Verification Record — Erdős #170 (Sub-2.90 Asymptotic Bound)

Drew Garman · BeaconLight Research · November 30, 2026

## File integrity

SHA-256 digests cover the exact bytes of the manuscript, release overview, technical report, Python verifiers, exact rational certificates, optional discovery/polishing scripts, and compiled PDF. From this directory, compare the output of:

```sh
shasum -a 256 paper.tex README.md ERDOS_170_ALTITUDE2_REPORT.md verify_erdos_170_v2.py continuum_arc_v2.py verify_erdos_170.py weights_v2.txt geometry_v2.txt autocorrelation_v2.txt weights.txt search_weights_v2.cpp polish_weights_v2.py paper.pdf
```

against this manifest:

```text
3f748eff3541a1f8341089619094f10efe3940433afcac9f1c17881de914ed71  paper.tex
3967f1302dc2a3b896efa7343dedaaa31690c4b6ebca20212e16a934fd9b110f  README.md
ce7c925f05c28f05258fb05fb7c4915e2e8ac82db60c4be7980acabb018b0cc9  ERDOS_170_ALTITUDE2_REPORT.md
d50e32eebbfcd7202027b293c708d86aba58649f226a3db8d1ca657aefa8d21c  verify_erdos_170_v2.py
a652579c75d8f1638bd4f829bc0fb011e0bfc6079e21cdfdd9cc9d8de3df07cb  continuum_arc_v2.py
57541d92c357bed980fed837c488600cb48acd0b478cb5caea8277e3d1e139ad  verify_erdos_170.py
ab0fad569352ae113c552d432713889e0fa2b732f2b07f60a73fa53d38fa4383  weights_v2.txt
e52d871f7c28afa6e925bf5554895b7799129561d3ace79c5fb988ad27e4fbd2  geometry_v2.txt
d95c97e7ac5a1cc7b3bae1f8a590d15f4b751b020f64ddc6f650092714a7b613  autocorrelation_v2.txt
2a914bfcbf32648652b197b5c18ea3227b424096f910141205201d6786ebad2d  weights.txt
3ec7e9a4c07027b51be9ab045f6afe3245bf67e692bc64cca7b2d11218e61af2  search_weights_v2.cpp
47ebaeb03197bb1538dab63b6acf138e3a53e0b93ad3dcbb4d959d7c807a2c43  polish_weights_v2.py
4d40109ecf2382f3865d5925b1af3978f8910bee1490e363a2b465df0e8b3974  paper.pdf
```

## Scope of verification

- `verify_erdos_170_v2.py` (Python 3.10+ standard library only, run in isolated mode `-I -S`) AST-checks all three Python sources (`verify_erdos_170_v2.py`, `continuum_arc_v2.py`, `verify_erdos_170.py`) before executing any helper, forbidding floating-point literals and inexact division operators, and then verifies:
  - the archived Round 1 minimum witness surplus `78055007/13686272000000000` at `x = 24031007/6843136`;
  - the quadratic short-arc primal/dual pair (`2,900` primal Bernstein controls, `3,825` adjoint checks, squared cost `83942107050041185524852078252835334366977489 / 28964330568000000000000000000000000000000000`) and archived-geometry quadratic primal/dual pair (`4,570` primal, `4,580` adjoint checks);
  - the degree-70 short-arc primal (`15` rational pieces, `1,080` Bernstein witness controls `>= 1`, transfer cost `C_70 < C = 90566251421397 / 31250000000000 = 2.898120045484704`);
  - the global single-arc LP-model lower bound `28981200454847 / 10000000000000 = 2.89812004548470` across `761` outer parameter-box leaves and `7` short-arc degree-60 parameter intervals (an LP-model infimum, not a lower bound on `F(N)`);
  - the self-autocorrelation relaxation witness (`8,000` cubic Bernstein controls `>= 1`, squared mass `1559537252199946255651135943121 / 640000000000000000000000000000`, explicitly not a ruler bound);
  - mixed-radix carry synchronization on radices `20, 42, 110` (`92,355` of `92,400` words);
  - brute-force direct integer difference coverage of the deterministic lift across `54` concrete spans (`1..26`, `94`, `997..1022`, `65535`).

## Default certificate run

Recorded with Python 3.15.2 (`-I -S`, isolated mode, no site packages; requires Python 3.10+). Standard error was empty. Exit status was **0**.

```sh
python3 -I -S verify_erdos_170_v2.py
```

```text
Archived minimum surplus 78055007/13686272000000000 at x = 24031007/6843136
short fixed geometry: 1811325027/625000000 <= infimum <= 5796240093/2000000000 ; 2900 primal Bernstein coefficients
Quadratic partner squared cost 83942107050041185524852078252835334366977489/28964330568000000000000000000000000000000000
archived fixed geometry: 14586529829/5000000000 <= infimum <= 7293264983/2500000000 ; 4570 primal Bernstein coefficients
Degree-70 profile: 15 pieces; padded family limit 90566251421397/31250000000000
Global single-arc lower bound 28981200454847/10000000000000 from 761 outer leaves and 7 short-arc parameter intervals
Autocorrelation relaxation squared mass (not a ruler bound) 1559537252199946255651135943121/640000000000000000000000000000
Mixed-radix fold synchronizes 92355 of 92400 words
Direct integer difference enumeration passed for 54 spans
```

## Negative control (`--mutate`)

Tests two independent mutations: (1) zeroing a terminal Bernstein control in the short-arc primal, and (2) deleting the interior mark `1` at span `997`. Both corruptions are detected and rejected. Exit status was **1**, as expected.

```sh
python3 -I -S verify_erdos_170_v2.py --mutate
```

```text
Mutation rejected: primal Bernstein minimum
Mutation rejected: span 997, uncovered distance 678
```
