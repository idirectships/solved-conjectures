# Verification Record — n-Dimensional Multi-Horizon Charged Penrose Bound

Drew Garman · BeaconLight Research · November 30, 2026

## File integrity

SHA-256 digests cover the exact bytes of the manuscript, technical report, release overview, Python verifier, Lean 4 formalization, and axiom transcript. From this directory, compare the output of `shasum -a 256 paper.tex README.md GR13_ND_CHARGED_PENROSE_REPORT.md verify_nd_charged_penrose.py Challenge/Basic.lean LEAN_AXIOMS.txt paper.pdf` with this manifest.

```text
3a035039c4dd10c6dbc1605e1c6a5d81943b80a8a634a6e109319a7f6ad1da72  paper.tex
87c54e3f4dc297ee1159e539664a34da9395f8226543c85bed90500a9caf75a6  README.md
a3bc1131aac6e18236da25d084fadeed23f080b1bededbd949b67e4e7df8684c  GR13_ND_CHARGED_PENROSE_REPORT.md
5b8247a57693eccca5a9402226b974e9dc34ec54d6b9e68edc1a04900c3a5b75  verify_nd_charged_penrose.py
b63d7d781690eae71955faaaf67006a3e21a1c9087fa92d2e1df214351644753  Challenge/Basic.lean
603a884dccd3eed30ece3823070bc1c98ee133c7bdb1b1ad231df0ddf7d47710  LEAN_AXIOMS.txt
2de54b1ec68a885ef18e8c8d536ad7d12f7f0064f5ff743c102c1f9bfe3a8da9  paper.pdf
```

## Scope of verification

- `Challenge/Basic.lean` (Lean 4.33.1 + Mathlib) formalizes 13 theorems (`classification`, `sND_pow`, `coefficient_iff_nd`, `optimal_coefficient_nd`, `bND_three`, `naive_fails`, `bND_strictAnti_N`, `bND_strictMono_dim`, `violates_naive`, `saturation_gap`, `witness_n3`, `witness_n4`, `witness_n5`) with `0 sorry`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- `verify_nd_charged_penrose.py` (Python 3 standard library only: `ast`, `hashlib`, `sys`, `fractions`) enforces a self-inspecting AST gate forbidding float/complex literals, division and power operators, and numeric library imports, then verifies 11 exact rational check groups (harmonic exponent, $\psi$ ODE, isolated RN throat, H\"older test points, $2^{-64}$-certified brackets for $s$ and $b_{N,n}$, $n=3$ recovery, sharpness/classification, strict monotonicity, separated-limit profile grid, $N=2$ rational witnesses for $n=3, 4, 5$, and exact saturation gap).

## Default certificate run

Recorded with Python 3 (`-I -S`, isolated mode, no site-packages). Standard error was empty. Exit status was **0**.

```sh
python3 -I -S verify_nd_charged_penrose.py
```

```text
AST gate: PASS (no float/complex literal, no / or **, no float/complex/sqrt/pow, no math imports)
source sha256 5b8247a57693eccca5a9402226b974e9dc34ec54d6b9e68edc1a04900c3a5b75
PASS gate negative controls: gate rejects 10 forbidden constructs, accepts clean exact code
PASS harmonic r^-(n-2): r^-(n-2) harmonic in R^n for n=3..12 (j(j+2-n)=0), r^-(n-3) is not
PASS psi ODE / n-independence: psi=sqrt(UV): 2PP''-P'^2 = -(1-e^2)^2, so psi''=-k/psi^3 with k=(1-e^2)^2/4 (n-independent)
PASS isolated RN throat, mass, charge: isolated n-dim RN: R=rho^(n-2)=w(1+e)^2, 2m=R+Q^2/R, Q/R=(1-e)/(1+e), throat minimizes area radius
PASS Holder charge ceiling s=N^(1/(n-1)): (sum rho_i^(n-2))^(n-1) <= N (sum rho_i^(n-1))^(n-2), equality iff equal, n=3..8, N=2..4
PASS formula b_{N,n} and n=3 recovery: b_{N,n}=(2s-1)/s^2, s^(n-1)=N bracketed to 2^-64; n=3 gives (b N+1)^2=4N for N<=60
PASS sharpness / classification: F(x)>=1+b x^2 on [0,s] with equality only at endpoints; any larger b fails at x=s; (a,b) classification
PASS strict monotonicity: b_{N,n} strictly decreasing in N, strictly increasing in n, <1 for N>=2 (certified brackets)
PASS separated-limit profile S: S(tau)^(n-1) strictly increases from 1 to 2 on a 1/16 grid, n=3..6 (grid check, not a proof)
PASS N=2 witnesses n=3,4,5: N=2 witnesses ok: n=3 x=5/4 m=181/144 gap=7/288; n=4 x=23/20 m=17503/15200 gap=37/3800; n=5 x=11/10 m=8371/7600 gap=27/7600
PASS approach to sharp bound: equal weights x=hs: gap to sharp bound is exactly (s-1)(1-h^2) -> 0 as e->0
ALL CHECKS PASSED (exact rational arithmetic only)
```

## Negative controls (`--mutate`)

Corrupts 6 mathematical claims and injects 3 forbidden AST constructs (float literal, division operator, `import math`). All 9 corrupted claims are rejected. Exit status was **1**, as expected.

```sh
python3 -I -S verify_nd_charged_penrose.py --mutate
```

```text
AST gate: PASS (no float/complex literal, no / or **, no float/complex/sqrt/pow, no math imports)
source sha256 5b8247a57693eccca5a9402226b974e9dc34ec54d6b9e68edc1a04900c3a5b75
REJECTED  M1 exponent 1/n instead of 1/(n-1)  <- s^(n-1)=N bracket failed n=3 N=2
REJECTED  M2 b=(2s-1)/s instead of (2s-1)/s^2  <- b interval inverted
REJECTED  M3 Holder constant N-1  <- Holder equality case: claimed constant wrong
REJECTED  M4 RN throat at y=w  <- F(throat) != w(1+e)^2
REJECTED  M5 n=4 witness mass off by 1/1000  <- witness n=4: mass claim wrong (computed 17503/15200)
REJECTED  M6 n=5 witness charge 6/5 outside window  <- witness n=5: bracket S(tau0)^(n-1) < (x/h)^(n-1) < 2 failed
REJECTED  M7 injected float literal  <- float/complex literal 0.5
REJECTED  M8 injected division  <- division operator
REJECTED  M9 injected sqrt via math  <- banned import math
mutation summary: 9 rejected, 0 survived
```

## Lean 4 formalization

Verified with Lean `v4.33.1` (`-DwarningAsError=true`):

```sh
lake env lean -DwarningAsError=true Challenge/Basic.lean
```

Compiles cleanly with exit status `0`, `0 sorry`, `0 native_decide`, and standard axioms only (full `#print axioms` output recorded in `LEAN_AXIOMS.txt`):

```text
'ChargedPenroseND.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.sND_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.coefficient_iff_nd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.optimal_coefficient_nd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.bND_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.naive_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.bND_strictAnti_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.bND_strictMono_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.violates_naive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.saturation_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.witness_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.witness_n4' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChargedPenroseND.witness_n5' depends on axioms: [propext, Classical.choice, Quot.sound]
```
