# Verification Record — Rotating KdS Scalar Dipole QNM

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

## File integrity

SHA-256 digests cover the exact bytes of the manuscript, release overview and verifier. From their directory, compare the output of `shasum -a 256 paper.tex README.md verify_kerr_ds.py` with this manifest.

```text
2a8d0c9acc9a05325b23be52ac763b44f048fe9e09347b0f912517d177cf1b24  paper.tex
7c3970e607e1c7ce0da25b5c27655cb08b9d9e59a3b83bd1c1d086d822354cf6  README.md
0dbdc43ae2dbab5fa4516d39f5022ed71218ebf02d5b8c4f024a0e800b50c0c4  verify_kerr_ds.py
```

## Certificate run

Both transcripts were recorded with Python 3.15.2. The verifier checks the finite arithmetic hypotheses for the two contour counts and rounds every observable outward. The manuscript gives the argument connecting those inequalities to simple quasinormal frequencies.

```sh
python3 -I -S verify_kerr_ds.py
```

Standard output follows. Standard error was empty. Exit status was **0**.

```text
PASS angular: q < 257/1024, boundary error/modulus < 11/1024
PASS radial: q < 257/1024, boundary error/modulus < 311/1024
Re omega(+1): [24291258, 24295120] / 2^48
Re omega(-1): [20095930, 20099792] / 2^48
-Im omega (each): [8388543, 8389697] / 2^48
Re(omega(+1)-omega(-1)): [4194175, 4196481] / 2^48
Im(omega(+1)-omega(-1)): [-129, 129] / 2^48
PASS one simple separated root per dipole branch on the entire spin box
```

## Negative control

The mutation replaces the radial discriminant 7 with 7 + 2⁻¹⁶. The disk center then has dispersion residual 2⁻¹⁸, so the checker rejects it before the contour tests.

```sh
python3 -I -S verify_kerr_ds.py --mutate
```

Standard error follows. Standard output was empty. Exit status was **1**, as expected.

```text
FAIL Nariai radial dispersion residual = 1/262144
```
