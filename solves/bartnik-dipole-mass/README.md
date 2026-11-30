# An exact boundary formula for the mass of a round quasi-spherical extension

**Drew Garman**  
BeaconLight Research / iDirectShips Consulting  
November 30, 2026 · Einstein Pillar #6

For a compact region with nonnegative scalar curvature realizing round dipole data $RH/2=a+b\cos\theta$, with $a>|b|$ and $a^2+b^2/9<1$, the Shi–Tam exterior has exact ADM mass $R(1-a^2-b^2/9)/2$. Attaching it along the matching boundary gives a region upper bound in the corner formulation. The parameter inequality alone does not establish fillability.

For the exterior-only infimum over outer-minimizing extensions, the sandwich holds for every $a>|b|$,

$$
\frac R2(1-a^2-b^2/3)\ \le\ m_B^{\mathrm{ext,om}}\ \le\ \frac R2(1-a^2-b^2/9).
$$

At $(a,b)=(3/4,1/8)$ an explicit compact ball realizes the data, and the interval is $[249R/1152,251R/1152]$. At $(1.2,0.3)$ the upper endpoint is $-0.225R$. For $a\ge1$ the flat member $(1,0)$ is the only fillable case. The lower endpoint follows from weak inverse mean curvature flow under the outer-minimizing hypothesis.

The paper evaluates the existing Shi–Tam extension used by Miao–Piubello through the inverse of $1-\Delta_\sigma$. Its mass lies $Rb^2/18$ below the mean-only estimate. Whether it minimizes over all admissible exteriors for nonconstant mean curvature remains open here. [Miao–Piubello](https://arxiv.org/abs/2303.13633)

## Files and reproduction

- [Manuscript source](paper.tex) contains the theorem, proof, references and compact example. Build with a standard LaTeX installation by running the following command twice.
- [Research report](BARTNIK_ASTRA_REPORT.md) gives a Markdown edition of the argument.
- [Verifier](verify_bartnik.py) runs the exact local calculations and four numerical PDE evolutions.
- [Verification record](VERIFY.md) gives dependencies, numerical tolerances, measured errors and SHA-256 receipts.

~~~sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python3 verify_bartnik.py
~~~
