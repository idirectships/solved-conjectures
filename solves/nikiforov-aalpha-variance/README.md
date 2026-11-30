# Paper 16 · A sharp degree-variance bound for complementary graph spectra

Drew Garman  
BeaconLight Research / iDirectShips Consulting  
November 30, 2026

For a simple graph of order $n$, let $V$ be the variance of its vertex degrees and let $S$ be the excess of the two complementary $A_\alpha$ spectral radii above $n-1$. For every $\alpha\in[0,1]$,

$$
S\bigl(S+(1-\alpha)n\bigr)\ge 4V.
$$

The four-vertex path attains equality with positive variance for every parameter, so the coefficient 4 is optimal at each fixed parameter. For a given graph, the equality set is empty, a rational singleton, or the whole interval. The paper constructs a connected graph with connected complement for each possibility, including every rational singleton.

The comparison factor $2/\sqrt{3}$ is conditional on the Huang–Lin–Xue inequality in the form stated in the manuscript. [Huang, Lin and Xue, Appl. Math. Comput. 365 (2020), 124716](https://doi.org/10.1016/j.amc.2019.124716)

## Manuscript and certificate

- [LaTeX manuscript](paper.tex) and [readable proof](OPEN_NET_REPORT.md)
- [Exact Python verifier](verify_net.py) and [verification transcripts and SHA-256 receipts](VERIFY.md)

Build the manuscript with two passes to resolve its equation and citation references.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

Run the certificate from the package directory with Python 3 and its standard library.

```sh
python3 -I -S verify_net.py
python3 -I -S verify_net.py --mutate
```

The expected exit statuses are 0 and 1, respectively. The second command increases the proposed coefficient by $1/1024$ and reports the exact contradiction on the path.
