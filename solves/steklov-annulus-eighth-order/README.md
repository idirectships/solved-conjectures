# An Eighth-Order Steklov Spectral Gap on Eccentric Annuli

**Paper #17 · Drew Garman · November 30, 2026**  
BeaconLight Research / iDirectShips Consulting

A circular hole of radius $\rho$ is displaced by $e$ inside the unit disk. At the exceptional radius $r_* = (1-x_*)/(1+x_*)$, where $x_* = \sqrt{(\sqrt{33}-1)/16}$, the third and fourth positive Steklov eigenvalues split at eighth order,

$$
\sigma_4-\sigma_3 = C e^8 + O(e^{10}),
\qquad \frac{671354}{2^{28}} < C < \frac{671355}{2^{28}}.
$$

The two finite-displacement results distinguish the role of the hole radius.

| Hole radius at $e=1/64$ | Spectral conclusion |
|---|---|
| Fixed at $r_*$ | The gap lies in $(658029,658030)/2^{76}$, about $8.709\times10^{-18}$. |
| A radius in $(79155335,79155336)/2^{28}$ | The eigenvalues coincide exactly in $(522334489,522334491)/2^{28}$, with one even and one odd eigenfunction. |

The paper derives the local factorization $\sigma_4-\sigma_3=e^4[\rho-r(e^2)]^2H(\rho,e^2)$ with $H>0$. At the prescribed displacement, the radial coupling changes sign along the odd eigenvalue branch. Its zero gives the exact collision. [Manuscript](paper.tex) · [Readable proof](OPEN_PDE_REPORT.md)

## Reproduction

The paper proves the Fourier-tail estimate, Schur reduction, eigenvalue count, analyticity, factorization and spectral monotonicity of the scalar residual. Python checks the numerical inequalities by outward-rounded dyadic interval arithmetic. Lean checks the scalar ring identities of §3. [Python verifier](verify_pde.py) · [Lean module](AnnulusGap.lean) · [Commands, transcripts and SHA-256 receipts](VERIFY.md)

To typeset the paper, run these commands from the source directory with a standard LaTeX installation.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```
