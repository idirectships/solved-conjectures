# Reproducing the quadrupole resonance certificate

## File integrity

The SHA-256 digests below cover the manuscript source, the verifier, and the release overview. This file serves as their manifest. Run the following command in the release directory to compare all three files against the recorded digests.

```sh
shasum -a 256 -c <<'SHA256'
df62b209fab6fb66f05d6f5365ae3137c618b9e478fb038e7fc213cca095dbdb  paper.tex
8c3d483ac496e7c857c11ec585f967892b0c107317394c1c3a4320c0322995a8  verify_nohair.py
cc8e0b347ce719492f97fe67a198ba12e6b3563125d9fa75f3610d19b1dfc93c  README.md
SHA256
```

## Exact-arithmetic verification

The release check used Python 3.15.2 in isolated mode on November 30, 2026. The command exited with status 0 and produced the following four lines.

```sh
python3 -I verify_nohair.py
```

```text
PASS  metric, outgoing equation, and published polynomial identities
PASS  all radial Taylor degrees, Neumann inverse and scalar Rouche count
PASS  one simple radial root; |w-p(e)| < 65536 e^12 for 0 < e <= 1/16
PASS  damping bracket and endpoint dyadic enclosures
```

The verifier reconstructs the degree-ten frequency center through order eleven, checks the radial equation and both horizon indices, and bounds all radial Taylor degrees. It checks columns 1 through 15 individually and treats degrees 16 and higher with a uniform bound. Rational arithmetic and outward-rounded square roots with denominator $2^{80}$ suffice for every numerical inequality. The analytic continuation and scalar zero-count arguments appear in the paper.

## Manuscript build

Use pdfLaTeX with the standard article class and the amsmath, amssymb, amsthm, booktabs, and hyperref packages. The bibliography is included in the source. Run both passes from the release directory.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The source passed checks for balanced braces, math delimiters, and nested environments. All six polynomial coefficient triples agree exactly with the verifier. The two-pass PDF build remains unverified because pdfLaTeX was unavailable in the release environment.
