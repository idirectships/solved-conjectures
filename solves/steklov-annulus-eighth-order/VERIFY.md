# Verification record for Paper #17

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

Run the commands in the source directory. The checker uses only the Python standard library. The Lean module imports `Std` from the pinned toolchain.

## Recorded runs

```console
$ python3 --version
Python 3.14.4
$ echo $?
0

$ lean +leanprover/lean4:v4.33.1 --version
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
$ echo $?
0
```

### Dyadic certificate

```console
$ python3 -IB verify_pde.py
exceptional radius in (79154951, 79154952)/2^28
physical curvature in (1585576, 1585577)/2^28
transverse gap coefficient in (18350, 18351)/2^8
octic coefficient in (671354, 671355)/2^28
radius at displacement 1/64 in (79155335, 79155336)/2^28
double eigenvalue at displacement 1/64 in (522334489, 522334491)/2^28
fixed-radius gap divided by e^8 at 1/64 in (658029, 658030)/2^28
PASS negative control: omitted mode three rejected at physical curvature
$ echo $?
0
```

The last enclosure is for the gap divided by $e^8$. Since $(1/64)^8=2^{-48}$, the unscaled gap lies strictly between $658029/2^{76}$ and $658030/2^{76}$. The collision line concerns a different hole radius. The checker brackets the odd root and verifies opposite coupling signs at the two radius endpoints. Continuity gives exact equality at an interior radius.

### Mutation control

```console
$ python3 -OB verify_pde.py --mutate
FAIL: physical curvature
$ echo $?
1
```

Exit 1 is the expected result. The mutation drops the mode-three inverse from the derivative of the Schur complement. The physical-curvature bound detects the omission with Python optimization enabled.

### Scalar algebra

```console
$ lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true AnnulusGap.lean
$ echo $?
0
```

Lean checked the scalar ring identities of §3, including factorization of the exceptional polynomial and its implication for the cleared scalar residual. The command produced no diagnostics.

## Proof scope

Python evaluates the pivots, endpoint signs, base-point derivatives and enclosures using integer endpoints on a $2^{-128}$ grid with outward rounding. The manuscript proves the Fourier-tail form bound that justifies the inverse-tail enclosure, the Schur reductions and inertia count, analytic dependence and factorization, and the monotonicity identity $F_z=-\langle p,Bp\rangle<0$. The interval derivative check for $F_z$ applies at the exceptional base point only. [Manuscript](paper.tex) · [Verifier](verify_pde.py) · [Scalar identities](AnnulusGap.lean)

The independent audit reports a separate Fourier-pencil calculation using 110-digit mpmath arithmetic. The transcripts above record the publication reruns. [Audit](CLAUDE_AUDIT_59.md)

## SHA-256 receipts

Run `sha256sum paper.tex README.md OPEN_PDE_REPORT.md verify_pde.py AnnulusGap.lean CLAUDE_AUDIT_59.md` and compare the output below.

```text
d130bd9dcc0ae67a55e982759c6e8b9da77afd13efb766636ae75c83bcf37190  paper.tex
ee1fa05edd45eda2f4ae021d3217fc8a9b517c7f44044b65e24530def30850cc  README.md
532a6ccc548dfa5221f5a457a9a43c48903157b5ce4f76f305a48ab2e6c426af  OPEN_PDE_REPORT.md
b317f7fb55e61eaf2a64463ef0b47b052dd41604bfc67ec09c1aed9a5caaa042  verify_pde.py
288e0d037699319065862938c00fee79a8b33d95e65d9dfde371184edc18da8b  AnnulusGap.lean
7c9b5a52b04c5a96110b76bb5e6fbb3ed36ac75f38a1ce01184e77406252d9ff  CLAUDE_AUDIT_59.md
```
