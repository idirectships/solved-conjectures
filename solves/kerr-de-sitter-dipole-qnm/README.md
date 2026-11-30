# Rotating Kerr–de Sitter Scalar Dipole Quasinormal Modes: Certified Rotational Split & Damping Enclosures

**Paper #20 · Drew Garman · November 30, 2026**  
BeaconLight Research / iDirectShips Consulting

For a massless scalar field on a closed near-Nariai parameter box, the two azimuthal sectors of the same dipole have distinct positive oscillation frequencies. In the time and azimuth used in the manuscript, the real frequency of the (m=+1) mode exceeds that of the (m=-1) mode by an amount in [4194175, 4196481] / 2⁴⁸. Both modes decay, with damping rates in [8388543, 8389697] / 2⁴⁸. Their damping order remains unresolved. The mean of the event and cosmological horizon radii sets the unit of length.

## Contents

| File | Purpose |
|---|---|
| [paper.tex](paper.tex) | Manuscript with the parameter box, separated equations, proof and all five enclosures |
| [verify_kerr_ds.py](verify_kerr_ds.py) | Standalone checker for the arithmetic inequalities in the proof |
| [VERIFY.md](VERIFY.md) | SHA-256 checksums, commands, output and exit status for both runs |
| [README.md](README.md) | Release overview and build instructions |

## Reproduction

Run the following commands from the directory containing the files. The verifier uses Python 3.8 or later and only the standard library.

```sh
python3 -I -S verify_kerr_ds.py
python3 -I -S verify_kerr_ds.py --mutate
```

The first command exits 0 after printing the contour bounds and frequency enclosures. The second exits 1 when the perturbed disk center fails the radial dispersion identity.

To typeset the manuscript and resolve its citations and table reference, run the following with a standard LaTeX installation.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```
