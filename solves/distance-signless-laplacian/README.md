# Two sharp rank transitions for the distance signless Laplacian

**Paper 18 · Drew Garman · November 30, 2026**  
BeaconLight Research / iDirectShips Consulting

A rank violates the proposed bound when the sum of the largest eigenvalues through that rank exceeds the Wiener index plus the binomial coefficient C(r+2, 3). For graphs of order n and diameter n − o(n), the violating fraction tends to 3 − √6 (55.05%). When half the vertices lie on a geodesic and the rest form a book on its middle edge, the last violating rank approaches half the order and the fraction tends to (9 − √69)/4 (17.33%). On the paper’s 124-vertex example, exactly ranks 50, 51 and 52 violate the bound.

| File | Contents |
|---|---|
| [paper.tex](paper.tex) | Theorem, proof of the uniform error bound, sharpness examples and finite certificate |
| [verify_fusion_spectral.py](verify_fusion_spectral.py) | Exact arithmetic verifier using the Python standard library |
| [VERIFY.md](VERIFY.md) | SHA-256 digests, verification commands, output and exit statuses |

## Read and reproduce

With a standard LaTeX distribution, compile twice to resolve citations.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

Run the certificate with Python 3.8 or later.

```sh
python3 -I -S verify_fusion_spectral.py
```

The verifier checks the two cubic formulas, the transition radicals, 92 discrete line models and every rank of the finite book graph. The manuscript proves the estimate for arbitrary graph order.
