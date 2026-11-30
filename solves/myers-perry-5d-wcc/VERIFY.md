# Verification record for Paper 19

## SHA-256

The following digests cover the manuscript, verifier and reader guide. Run this command from the package directory to reproduce them.

```text
$ shasum -a 256 paper.tex verify_wcc_higher.py README.md
6c5c48b288f3fbc0d6199421508b5fa8217fc92b3fd12dfb9ece069b70236bba  paper.tex
2e120704b276770d15e655822438408e574e91a346089b4aace99761eb739e49  verify_wcc_higher.py
194e807a30d6faf14a6e0867888e41fdc137130e393e263a23060f5ccef07abd  README.md
```

## Coverage

The exact rational checks compare the Hessian with derivatives of the mass law and the area radicals, verify the determinant and boundary identities, and evaluate the mixed witness. The deterministic numerical regression samples the smaller eigenvalue on a 257 by 256 grid in the regular wedge and at an additional point near the limiting ratio. The manuscript proves the bound throughout the continuous domain.

## Recorded runs

```text
$ python3 -I -S verify_wcc_higher.py
PASS area-normalized lower deficit = (4-sqrt(15))/6; upper bound = 2/3
PASS regular mixed quotient = -29/2050 < -1/72 < 0
PASS ADM-normalized lower deficit = 2/9; supremum = +infinity
PASS deterministic spectral grid and near-extremal limit
$ echo $?
0
```

```text
$ python3 -I -S verify_wcc_higher.py --mutate
DETECTED sqrt(15) -> sqrt(14): sharp constant eliminant: residual = -1
DETECTED 3-t -> 2-t: cube-root Hessian: residual = -2
DETECTED (9,-1) -> (9,1): regular mixed witness: residual = 24/1025
DETECTED 2/3 -> 3/5: first-order optimal area variation: residual = -3/10
4/4 mutations detected
$ echo $?
1
```

The mutation run checks the clean baseline first. Each mutation must then fail at its designated identity. A failed baseline, surviving mutation or unexpected identity failure yields exit 2 in mutation mode.
