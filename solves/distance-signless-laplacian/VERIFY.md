# Verification record for Paper 18

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

## SHA-256

The following digests cover the manuscript, release notes and executable certificate. From the extracted release directory, run this block to check the file contents.

```sh
shasum -a 256 -c <<'SHA256'
89c43b6c8553ef68c5fd00c7268158e29f138373e58618d7fc3cb959c8691f44  paper.tex
96fc24f01430f2a34549ecd215090a825d92fa33be83f3bfce59321756257ece  README.md
d7a1c5b5a113369a7a7768268429e4609f6a2b9f0343b02e06ab963113fe33c3  verify_fusion_spectral.py
SHA256
```

## Certificate

```text
$ python3 -I -S verify_fusion_spectral.py
PASS  both cubic profiles, Wiener integral, and exact transition radicals
PASS  weighted cuts and all diagonal ranks on 92 collapsed line models
PASS  book n=124, rank 50: projection excess = 2924/131
PASS  all 124 spectral sums: strict violations exactly at ranks 50 through 52
$ echo $?
0
```

## Mutation

```text
$ python3 -I -S verify_fusion_spectral.py --mutate
FAIL  lower transition at b=1/2: exact polynomial residual = 1/16
$ echo $?
1
```

The mutation substitutes −2b² for −3b² in the discriminant. At b = 1/2 the altered root leaves a residual of 1/16 in the original transition quadratic. Exit status 1 records detection of that substitution.

The successful run uses a 64-dimensional quotient and 60 page-difference eigenvectors to account for all 124 eigenvalues. Rational enclosures of width at most 1/128 decide the sign at every rank.
