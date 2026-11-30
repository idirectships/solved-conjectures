# Verification record

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

## Positive run

The release verifier ran under CPython 3.14.10 with SymPy 1.14.0. It imports SymPy in the invoking interpreter. To reproduce in a fresh Python 3 environment, install the tested dependency and run the script.

```sh
python3 -m pip install sympy==1.14.0
python3 verify_wcc.py
```

Observed exit status was 0.

```text
PASS geometry_and_comparison
PASS printed_sw_comparison
PASS constrained_minimum
PASS optimize_background
PASS boundary_cases
PASS 82 exact certificates
```

The printed-form check evaluates the six terms of Eq. (113), the subextremality parameter in Eq. (114) and the surface gravity in Eq. (116). It imposes the optimal first law and checks the identity $-\kappa\delta^2 A/(8\pi)=RH/2$ coefficient by coefficient through exact simplification in two symbolic variations. The rational states below exercise all mixed terms and multiple mass scales. [Sorce and Wald, pp. 30–31](https://arxiv.org/pdf/1707.05862#page=30)

| $M$ | $J/M^2$ | $Q/M$ | $\epsilon$ |
| ---: | ---: | ---: | ---: |
| 2 | 2/3 | 2/3 | 1/3 |
| 3 | −4/9 | 4/9 | 7/9 |
| 5 | 2/7 | −3/7 | 6/7 |

The independent horizon-equation derivation is symbolic in the background parameters. The verifier also checks the Hessian, constrained minimum, quintic coefficients and endpoint signs, boundary values, closed constant and sharpness limit. The manuscript uses Descartes’ rule for the fixed-ratio root count, derivative signs for the unique extremal maximum, and compactness for convergence of maximizing sequences.

## Denominator mutation

Changing only the denominator of $C_*$ from 320 to 321 produced exit status 1 with the final diagnostic shown below. The exact identity $(8C_* B(1,z_*))^2=1$ runs before either decimal enclosure.

```text
ArithmeticError: Failed certificate: closed universal constant
```

To repeat the control without editing the source, run the following from the extracted release directory. The driver checks both the exit code and the specific diagnostic.

```sh
python3 - <<'PY'
from pathlib import Path
import subprocess
import sys

source = Path("verify_wcc.py").read_text()
original = "sp.sqrt(81 + 21*sp.sqrt(21))/320"
assert source.count(original) == 1
mutant = source.replace(original, original.replace("/320", "/321"))
run = subprocess.run([sys.executable, "-"], input=mutant,
                     capture_output=True, text=True)
assert run.returncode == 1, run.stdout + run.stderr
assert run.stderr.splitlines()[-1] == (
    "ArithmeticError: Failed certificate: closed universal constant"
)
print("PASS denominator mutation killed by exact identity")
PY
```

## SHA-256 receipts

From the extracted release directory, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. The manifest also covers this verification record.

```text
32e06ce45b6c774455028d61d8021026bb26f09aeeb8b01d40d145ae60b56ed2  paper.tex
2f2c1c667570d0a44cfbd05a4f76af47a5c848b7717bcf93c841520b568e78c9  WCC_ASTRA_REPORT.md
5c4a9264bf58628fefc0aa01216ed359f87def8705407dc4af6ebb59fc3bfa46  verify_wcc.py
a33f008351a13b69994915bd271e360254311441f3ddabc3953f450019cf1d00  README.md
```
