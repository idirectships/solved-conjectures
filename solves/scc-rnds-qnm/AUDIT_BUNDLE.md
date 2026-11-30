# Audit bundle · Scalar quasinormal mode enclosure

Run each command block from the directory containing this file. The public bundle consists of this guide and the seven payload files in the checksum block.

## Interval certificate

The verifier uses only the Python standard library. Reproduce the complete captured receipt with CPython 3.9.6 and `shasum`. This compares the interpreter header, every enclosure, the PASS line, the source digest and the successful exit marker.

```sh
set -eu
replay=$(mktemp)
{
  python3 --version
  python3 -B verify.py
  shasum -a 256 verify.py
  echo 'exit 0'
} > "$replay"
diff -u verification.txt "$replay"
```

The reference replay exited 0 with an empty diff. For another Python version, compare the numerical transcript alone.

```sh
set -eu
replay=$(mktemp)
python3 -B verify.py > "$replay"
sed '1d;$d' verification.txt | sed '$d' | diff -u - "$replay"
```

The rectangle determinant is positive at 159/5000 and negative at 67/2000. At the central metric the endpoint determinant enclosures in units of \(10^{-12}\) are [1246, 1247] and [−25067, −25065]. Each matching calculation uses 119 event-side and 59 cosmological-side charts. The independent partition check uses the same exact rational partition generator.

```sh
python3 -B - <<'PY'
from fractions import Fraction
from verify import Geometry, ORDER, UNIT
g = Geometry(Fraction(1, 500))
counts = tuple(len(list(g.charts(h))) for h in (1, 30))
assert (counts, ORDER, UNIT) == ((119, 59), 18, 2**120)
print(counts, sum(counts), ORDER, UNIT)
PY
```

## Lean proof scope

`NeumannTail.chart_budget` extends the order-19 test to every subsequent index. For the scalar majorant of the matrix recurrence, take \(D_n=n-|e|-\|B_0\|\) and \(A_{nj}=\|B_j\|+(n+|e|)|H_j|\). The Neumann inverse estimate in the paper gives the norm recurrence with these coefficients. `coefficient_decay` derives the dyadic coefficient estimate by strong induction using only the last \(k\) seeds and the weighted row sum. `omitted_tail` proves summability and the norm bound for the infinite tail starting at \(N+1\). The interval arithmetic and the 178-chart calculation run in Python. The manuscript connects the determinant zero to the horizon boundary conditions.

Both the compiler and mathlib are pinned. The source scan found zero `sorry` or `admit` tokens. Lean 4.33.1 compiled the module with warnings treated as errors and exited 0. [LEAN_AXIOMS.txt](LEAN_AXIOMS.txt) contains the exact output for every public theorem. With Elan, Git, and the mathlib cache available, run the following.

```sh
set -eu
export OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
lake update
lake exe cache get
lake env lean --version | grep -F 'version 4.33.1,'
audit_log=$(mktemp)
lake env lean -j2 -DwarningAsError=true NeumannTail.lean > "$audit_log"
diff -u LEAN_AXIOMS.txt "$audit_log"
```

The module prints the axiom dependencies of its public conclusions. The target mathlib revision is the [4.33.1 release](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).

## Manuscript

Build with a LaTeX installation providing the standard AMS, geometry and hyperref packages. The bibliography is embedded. Two passes resolve references.

```sh
set -eu
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## SHA-256 receipts

```sh
shasum -a 256 -c <<'SHA256'
bba8162f3163b10038c033cf51493b96e8e2f2fd31565986cceef7d41ba8f37e  paper.tex
6ea3e2a84b5363e0262e2a3eb3c6107563e828d8f1e1564ef4f4ef700c446ee1  NeumannTail.lean
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain
ea48d519fa584804f7b97887d3990cce1c1f40baf6ebfa1c80a9ddbcc1b74532  lakefile.toml
8529429a235125c789a8b9d7f6d454bba3db38396b5356ddad9e36d0cbc56e60  verify.py
a357eaa4ebc75b99cf48a396c7bfde9f728a908eb69150920f7b533bc2429ee0  verification.txt
0d65b8e110b6ac2bbe10c767c7e98165b81562a4846931b6147cf6b9f46fb4a7  LEAN_AXIOMS.txt
SHA256
```
