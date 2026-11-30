# A certified quadrupole resonance near the Schwarzschild–de Sitter Nariai limit

**Einstein Pillar #5 · Cosmic No-Hair**  
Drew Garman · BeaconLight Research / iDirectShips Consulting  
November 30, 2026

For a four-dimensional Schwarzschild–de Sitter black hole with event and cosmological horizon radii satisfying $1<r_c/r_b\le17/15$, this certificate isolates one simple radial resonance of the odd-parity gravitational quadrupole ($\ell=2$). It continues the fundamental positive-frequency Nariai mode.

With $e=(r_c-r_b)/(r_c+r_b)$, $k=\Lambda(r_c-r_b)/2$ and $w=i\omega/k$, the disk $|w-p(e)|<1/16$ contains exactly one root for each fixed angular harmonic. The degree-ten polynomial in the paper locates it to within $2^{16}e^{12}\le 2^{-32}$. Its damping gives an upper bound on the radiative gravitational spectral gap. Identifying the least damped mode requires control of the rest of the spectrum.

## Release files

| File | Contents |
| --- | --- |
| [paper.tex](paper.tex) | Theorem, outgoing boundary conditions, proof, and exact polynomial coefficients |
| [verify_nohair.py](verify_nohair.py) | Standalone exact-arithmetic certificate |
| [VERIFY.md](VERIFY.md) | Verification transcript, SHA-256 checksums, and two-pass build instructions |
| README.md | Release overview |

To reproduce the certificate, run the following command from the directory containing the release files. It uses Python 3.8 or later and the standard library.

```sh
python3 -I verify_nohair.py
```
