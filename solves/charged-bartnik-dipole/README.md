# The sharp dipole gap for a charged quasi-spherical Bartnik extension

Paper 15 · Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

For a round sphere of area radius $R$ and charge $|Q|\le R$, prescribe $RH/2=a+b\cos\theta$ with $a>|b|$. Let $m_*$ be the ADM mass of the round quasi-spherical electrovacuum extension with radial Coulomb field. For $b\ne0$ its gap above the charged Hawking mass satisfies

$$
\frac19\le\frac{m_*-m_H(\Sigma,Q)}{Rb^2}
\le\frac{1}{3(3-Q^2/R^2)}.
$$

Both constants are optimal at each fixed charge and radius. At zero charge the normalized gap equals $1/9$ for every nonzero dipole. At nonzero charge both inequalities are strict. The extension minimizes mass within the prescribed diagonal quasi-spherical class. Determining the general outer-minimizing charged Bartnik mass for nonconstant dipole data remains open.

## Manuscript and verification

[paper.tex](paper.tex) contains the theorem, proof, exact example and references. To typeset the manuscript, run `tectonic paper.tex` in the extracted directory.

[verify_charged_bartnik.py](verify_charged_bartnik.py) checks the algebraic identities using Python 3 and its standard library. Run both commands independently.

```sh
python3 -I -S verify_charged_bartnik.py
python3 -I -S verify_charged_bartnik.py --mutate
```

The first command exits 0. The second deliberately changes the upper coefficient and exits 1. [VERIFY.md](VERIFY.md) records the file digests, transcripts and scope of the checks.
