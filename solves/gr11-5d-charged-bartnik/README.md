# Five-Dimensional Charged Bartnik Quasi-Local Mass: Exact Dipole–Quadrupole Sandwich and Amplification Factor

**Paper #26 · Drew Garman · November 30, 2026**  
BeaconLight Research

We derive an explicit charged quasi-spherical upper mass bound and exact dipole–quadrupole sandwich for time-symmetric, purely electric five-dimensional Einstein–Maxwell initial data on a round $S^3$ leaf of radius $R > 0$ with strictly positive outward mean curvature $H > 0$ and constant boundary electric flux $E_\nu = \sqrt{3}\,Q/R^3$. Writing $h = RH/3 = a + bx + c(4x^2 - 1)$ on the unit $S^3$ (orthogonal $\ell = 0, 1, 2$ harmonics, $x = \cos\chi$) and $q = Q^2/R^4 < 1$, in units of $R^2/2$:

- **Upper endpoint:** `m* = 1 + q - a^2 - (1-q)b^2/(4(2-q)) - 3(1-q)c^2/(11-3q)`, strictly improving the mean-only static benchmark `B = 1 + q - a^2` whenever `(b, c) ≠ (0, 0)`.
- **Conditional lower endpoint (under `(L1)`):** `m_low = 1 + q - a^2 - b^2/4 - c^2`, with exact sandwich width `m* - m_low = b^2/(4(2-q)) + 8c^2/(11-3q)`.
- **Unconditional lower bound remark:** For outer-minimizing competitors with `max_{S^3} h < 1`, McCormick–Miao (*IMRN* 2019, `arXiv:1701.04805`, Theorem 1.2) yields `m_ADM ≥ 1 - max_{S^3} h^2` without requiring `(L1)`.
- **Dipole resolvent amplification:** The charged $\ell = 1$ resolvent `(3 + 3 - 3q)^{-1}` exceeds the uncharged resolvent `1/6` by the exact factor `2/(2 - q)`.

Analytic inputs for global parabolic existence and decay `(U1)`, corner positive mass / fill-in admissibility `(U2)`, and four-dimensional charged Hawking-type monotonicity `(L1)` are stated explicitly as hypotheses of the main theorem.

## Contents

| File | Purpose |
|---|---|
| [paper.pdf](paper.pdf) | Typeset manuscript |
| [paper.tex](paper.tex) | LaTeX source with full theorem statements, derivations, and scope |
| [GR11_5D_CHARGED_BARTNIK_REPORT.md](GR11_5D_CHARGED_BARTNIK_REPORT.md) | Concise technical report matching the verifiers |
| [verify_5d_charged_bartnik.py](verify_5d_charged_bartnik.py) | AST-gated zero-float Python verifier (`fractions`, `ast`, `sys` only) |
| [Challenge/Basic.lean](Challenge/Basic.lean) | Standalone core Lean 4.33.1 formalization of the exact rational mode algebra (`0 sorry`, `0 native_decide`, standard axioms only) |
| [LEAN_AXIOMS.txt](LEAN_AXIOMS.txt) | Recorded Lean 4.33.1 `#print axioms` output for all 9 theorems |
| [VERIFY.md](VERIFY.md) | SHA-256 checksums, commands, transcripts, and exit statuses |
| [README.md](README.md) | Release overview and reproduction instructions |

## Reproduction

Run the exact zero-float Python verifier using Python 3.9+ (standard library only):

```sh
python3 -I -S verify_5d_charged_bartnik.py
python3 -I -S verify_5d_charged_bartnik.py --mutate
```

- Default run prints `ALL EXACT CHECKS PASS` and exits `0`.
- `--mutate` corrupts the amplification and charge terms, rejects both corrupted claims, and exits `1`.

To check the standalone Lean 4 algebraic bridge (with Lean `v4.33.1` installed):

```sh
lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true Challenge/Basic.lean
```

To rebuild `paper.pdf`:

```sh
tectonic paper.tex
```
