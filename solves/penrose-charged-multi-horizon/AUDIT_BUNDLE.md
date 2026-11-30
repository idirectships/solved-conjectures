# Audit bundle · Charged Penrose inequality

Run each command block from the directory containing this file. The public bundle consists of this guide and the six payload files in the checksum block.

## Exact algebra

The reference run used CPython 3.9.6 and SymPy 1.14.0. A fresh environment can be prepared with the following commands.

```sh
audit_env=$(mktemp -d)
python3 -m venv "$audit_env/venv"
. "$audit_env/venv/bin/activate"
python3 -m pip install 'mpmath==1.3.0' 'sympy==1.14.0'
```

```sh
python3 -B verify_penrose.py
```

Observed output, exit status 0.

```text
Python 3.9.6 | SymPy 1.14.0
PASS branch signs and full two-coefficient classification
PASS source-free electric and scalar constraints, ADM mass and charge
PASS isolated RN throat radius and positive Jacobi eigenvalue
PASS weight interpolation, mass limits and RN violation criterion
PASS N=2, R=1, Q=5/4, m=181/144, RN mass excess over m=7/288
```

These are symbolic identities, sign tests and rational comparisons. The geometric theorem assumes a compact outermost stable minimal boundary. Its proof uses the cited localization and uniqueness results of Sormani–Stavrov Allen and Benko–Stavrov Allen, elliptic Fredholm theory and the implicit function theorem. The manuscript applies the charged positive mass theorem and the stability area–charge bound as cited there. The exact witness has an implicitly determined weight.

## Lean proof scope

`ChargedPenrose.lean` formalizes the algebraic profile classification and coefficient optimality. `ChargedPenrose.classification` characterizes all affine minorants in the variable \(x^2\) of the mass profile on its closed interval. The manuscript justifies the use of its upper endpoint by a sequence of compact-horizon data. `optimal_coefficient` states the greatest admissible coefficient at each positive natural horizon count. `witness_bracket` and `witness_mass` check the rational witness.

Both the compiler and mathlib are pinned. The source scan found zero `sorry` or `admit` tokens. Lean 4.33.1 compiled the module with warnings treated as errors and exited 0. [LEAN_AXIOMS.txt](LEAN_AXIOMS.txt) contains the exact output for every public theorem. With Elan, Git, and the mathlib cache available, run the following.

```sh
set -eu
export OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
lake update
lake exe cache get
lake env lean --version | grep -F 'version 4.33.1,'
audit_log=$(mktemp)
lake env lean -j2 -DwarningAsError=true ChargedPenrose.lean > "$audit_log"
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
2d026b36465e18ccdd05c233df389aabee5c39baffede595fc99b5dbc1d8cbfb  paper.tex
4e55da676b7b54ce10ae51d1b094594d57d60ab0c37310add6e71dbba791dcca  ChargedPenrose.lean
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain
4eca2865e2896241e3329f060eade3f07518dc307dc67eec737cfcc57a79fa02  lakefile.toml
9e689f75cb037276519ae6bdd728a1244bbd908e21f5a85ebc70dcc516304cac  verify_penrose.py
7994eff2c68514a1d54494faf0098c692dd4f1f02fcdb30f152f11de7acd9087  LEAN_AXIOMS.txt
SHA256
```
