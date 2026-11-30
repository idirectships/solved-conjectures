# Verification record

## SHA-256

The digests cover the manuscript source, verifier and reader guide as distributed.

```text
bb520b7cd082ad5b68a85d006ac4334e7739b027b4140262645dc5b64750f7ca  paper.tex
97d5077a2b253ea16465b26bcdcebc7a1d1bbf8e2d718fe9b5c4dc135b7e0b09  verify_charged_bartnik.py
91da78613e3caadd263ded55817f7b87dcefa89fb3dd411aac70b67829925937  README.md
```

## Exact certificate runs

The commands below ran with Python 3.15.2. Standard output and standard error were captured together. The verifier uses rational arithmetic and the Python standard library.

### Original coefficient

```console
$ python3 -I -S verify_charged_bartnik.py
PASS  metric curvature, boundary geometry and calibrated area inequality
PASS  Cartesian ADM flux and quadratic asymptotic remainder
PASS  fixed and moving ADM defect identities, signs and spectral weights
PASS  dipole endpoints, optimal gap coefficients and rational witness
PASS  RN barriers, variance dissipation and both sharpness limits
PASS  multi-horizon comparison and radius normalization
All exact certificates passed.
```

Exit status `0`.

### Mutated coefficient

```console
$ python3 -I -S verify_charged_bartnik.py --mutate
FAIL  main sharp upper Hawking-gap coefficient: residual {(('R', 1), ('b', 2)): Fraction(1, 12)}
PASS  metric curvature, boundary geometry and calibrated area inequality
PASS  Cartesian ADM flux and quadratic asymptotic remainder
PASS  fixed and moving ADM defect identities, signs and spectral weights
```

Exit status `1`.

The mutation changes the numerator factor of the upper gap coefficient from 1/3 to 1/4. Its nonzero residual is exactly R b²/12. The certificate checks algebraic identities, signs and the rational example. The manuscript supplies the analytic arguments for existence, comparison, kernel positivity and weak inverse mean curvature flow.
