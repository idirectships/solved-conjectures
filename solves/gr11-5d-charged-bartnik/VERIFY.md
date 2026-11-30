# Verification Record — 5D Charged Bartnik Dipole–Quadrupole Sandwich

Drew Garman · BeaconLight Research · November 30, 2026

## File integrity

SHA-256 digests cover the exact bytes of the manuscript, technical report, release overview, Python verifier, standalone Lean 4 algebraic bridge, and axiom transcript. From this directory, compare the output of `shasum -a 256 paper.tex README.md GR11_5D_CHARGED_BARTNIK_REPORT.md verify_5d_charged_bartnik.py Challenge/Basic.lean LEAN_AXIOMS.txt paper.pdf` with this manifest.

```text
0d2730d7fce6613d0eb4e3726e676c8380932450e0552589f07f19325914e8a2  paper.tex
f220211840024607c18f23c35a4794c910bdefc6a96ccac593366b6645327f13  README.md
9ff8a839e3d397654dca8b5e820122bb761e2c65210df81de42db26b77817bcb  GR11_5D_CHARGED_BARTNIK_REPORT.md
83e05acb0e1b852e8e559d0aa8abc88c86f2eba25d7d4e2a25810505255070e5  verify_5d_charged_bartnik.py
e1e4092349c5c8bdc207016f6e650247ded7f2a650a3accd71cd42432d8e16df  Challenge/Basic.lean
08ea48a620d0dc44976aabafadc35c0c0b0ab3163d46650d087eabb0d2bf4efa  LEAN_AXIOMS.txt
d5e7d6ef8138112d889f3999b514997c565c9a72fbe9ac3b4d355b2cd8f1ac17  paper.pdf
```

## Scope of verification

- `Challenge/Basic.lean` (core Lean 4.33.1, no Mathlib) formalizes the exact rational mode algebra (`dipole_amplification`, `mode_gap`, `mode_gap_nonneg`, `mode_gap_pos`, `dipole_gap`, `quadrupole_gap`, `dipole_improves`, `quadrupole_improves`, `spherical_no_gap`) with `0 sorry`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- `verify_5d_charged_bartnik.py` (Python 3 standard library only: `fractions`, `ast`, `sys`) enforces a self-inspecting AST gate forbidding floats, complex literals, division operators, non-natural exponents, and banned calls, then checks the Einstein–Maxwell constraints, $S^3$ spectrum and positivity of $3 + \ell(\ell+2) - 3q$, dipole amplification $2/(2-q)$ at 40 rational values of $q$, the spherical balance law and comparison ODE, and sandwich ordering, exact width, and strict improvement across 720 rational tuples.

## Default certificate run

Recorded with Python 3.15.2 (`-I -S`, isolated mode, no site-packages). Standard error was empty. Exit status was **0**.

```sh
python3 -I -S verify_5d_charged_bartnik.py
```

```text
PASS ast gate: no float/complex/division/sqrt
PASS Einstein-Maxwell constraints: R_g=2|E|^2>=0, flux conserved, u-independent
PASS S^3 modes l(l+2), positivity of 3+l(l+2)-3q, dipole amplification 2/(2-q)
PASS spherical charged balance law, comparison ODE, ADM limit identity
PASS sandwich ordering, exact gap, strict improvement on 720 rational points
PASS spherical data: both endpoints equal the RN mass
ALL EXACT CHECKS PASS
```

## Negative controls (`--mutate`)

Corrupts the dipole amplification claim ($2/(2+q)$) and the charge term in the lower endpoint ($3q$). Both corrupted claims are rejected. Exit status was **1**, as expected.

```sh
python3 -I -S verify_5d_charged_bartnik.py --mutate
```

```text
PASS ast gate: no float/complex/division/sqrt
PASS Einstein-Maxwell constraints: R_g=2|E|^2>=0, flux conserved, u-independent
REJECT amplification: dipole amplification
PASS spherical charged balance law, comparison ODE, ADM limit identity
REJECT sandwich: lower endpoint exceeds upper endpoint
PASS spherical data: both endpoints equal the RN mass
MUTATION rejected claims: amplification, sandwich
```

## Lean 4 algebraic bridge

Verified with Lean `v4.33.1` (`-DwarningAsError=true`):

```sh
lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true Challenge/Basic.lean
```

Compiles cleanly with exit status `0`, `0 sorry`, `0 native_decide`, and standard axioms only (full `#print axioms` output recorded in `LEAN_AXIOMS.txt`):

```text
'GR11.dipole_amplification' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.mode_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.mode_gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.mode_gap_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.dipole_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.quadrupole_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.dipole_improves' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.spherical_no_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'GR11.quadrupole_improves' depends on axioms: [propext, Classical.choice, Quot.sound]
```
