# The sharp Sorce–Wald cost of changing the Kerr–Newman horizon-area ratio

**Drew Garman**  
BeaconLight Research / iDirectShips Consulting  
November 30, 2026

For first-order optimal Kerr–Newman perturbations, the greatest uniform coefficient in the Sorce–Wald comparison bound on the second-order quantity is

$$
\frac{\delta^2 M-\Omega_H\delta^2 J-\Phi_H\delta^2 Q}{R}
\ge C_* |\delta t|^2,\qquad
C_*=\frac{\sqrt{81+21\sqrt{21}}}{320}.
$$

Here $R$ is the outer area radius and $t=A_-/A_+$ is the stationary horizon-area ratio. The infimum is approached from subextremality as $Q^2/R^2$ tends to $(\sqrt{21}-3)/6$. The manuscript also gives the unique least-cost composition at each fixed $0<t<1$. Sharpness concerns the comparison form. Its application to a matter process assumes the Sorce–Wald hypotheses, and dynamical attainment remains open. [Sorce and Wald (2017)](https://arxiv.org/abs/1707.05862)

## Contents

| File | Purpose |
| --- | --- |
| [paper.tex](paper.tex) | Article source with theorem, proof and bibliography |
| [WCC_ASTRA_REPORT.md](WCC_ASTRA_REPORT.md) | Markdown research report with additional literature context |
| [verify_wcc.py](verify_wcc.py) | Standalone exact-arithmetic verifier |
| [VERIFY.md](VERIFY.md) | Reproduction instructions, negative control and SHA-256 receipts |
| [SHA256SUMS](SHA256SUMS) | Checksums for all other files in this source release |

## Reproduce

With Python 3 and SymPy installed in the same environment, run `python3 verify_wcc.py`. The final line should read `PASS 82 exact certificates`. The [verification record](VERIFY.md) gives the tested versions and describes which conclusions require the analytic proof.

To typeset the article, run `pdflatex paper.tex` twice with a standard LaTeX installation containing amsmath, amssymb, amsthm, booktabs and hyperref.
