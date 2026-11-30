# Breaking the 2.90 Barrier for Erdős Problem #170: An Asymptotic Upper Bound of 2.898120045484704 and Sharp Single-Arc Optimality

**Paper #25 · Drew Garman · November 30, 2026**  
BeaconLight Research

Let `F(N)` be the minimum number of marks in a restricted difference basis (sparse ruler) `A ⊂ {0, 1, ..., N}` measuring every integer distance from `0` through `N`. We prove that for all sufficiently large integer spans `N`,

```text
31250000000000 * F(N)^2  ≤  90566251421397 * N,
```

and hence

```text
limsup_{N -> ∞} F(N)^2 / N  ≤  C = 90566251421397 / 31250000000000
                                 = 2.898120045484704  <  2.90.
```

This breaks the `2.90` barrier and improves upon Wichmann's 1963 bound (`3`), the recent `73/25 = 2.920` bound (Eriksson 2026), and our earlier `2.917307` bound ([10.5281/zenodo.24684277](https://doi.org/10.5281/zenodo.24684277)).

- **Short-arc geometry & degree-70 certificate:** Shifting the parabolic baseline arc down to `a_0 = 0.304564738`, `R_0 = 1 + 2a_0 = 1.609129476` eliminates the origin atom completely and admits a degree-70 piecewise-polynomial partner profile on `15` rational cells (`1,080` Bernstein witness controls `>= 1`), yielding transfer cost `C_70 < C` (`2.92e-16 < C - C_70 < 2.94e-16`).
- **Sharp single-arc optimality (LP model):** Inside the zero-fibre plus parabolic-arc LP model with `R >= 2a + 1` (scoped as an LP-model infimum, **not** a lower bound on `F(N)`), the infimum `C_*` over all admissible single arcs and all arbitrary asymmetric partner measures satisfies `2.89812004548470 <= C_* <= 2.898120045484704` (width `4e-15`), certified via `761` outer box leaves, `7` short-arc parameter-polynomial intervals of degree `60`, and the `R >= 7` tail.
- **Self-autocorrelation relaxation (not a ruler bound):** A piecewise-affine + origin-atom witness (`8,000` cubic Bernstein controls `>= 1`) certifies squared mass `1559537252199946255651135943121 / 640000000000000000000000000000 = 2.436776956562416...` for the unrestricted self-autocorrelation relaxation (**explicitly not a ruler bound**).
- **Scope:** Asymptotic upper bound only; the finite onset `N_0` is unknown. The `54`-span enumeration verifies deterministic finite difference coverage of the lift, not the sub-`2.90` asymptotic ratio. The exact extremal constant `lim_{N -> ∞} F(N)^2 / N` remains open.

## Contents

| File | Purpose |
|---|---|
| [paper.pdf](paper.pdf) | Typeset manuscript |
| [paper.tex](paper.tex) | LaTeX source with full theorem statements, proofs, and certificate details |
| [ERDOS_170_ALTITUDE2_REPORT.md](ERDOS_170_ALTITUDE2_REPORT.md) | Detailed technical report matching the verifier |
| [verify_erdos_170_v2.py](verify_erdos_170_v2.py) | Zero-dependency Python 3.10+ verifier (exact integer/Fraction arithmetic only, AST-checked) |
| [continuum_arc_v2.py](continuum_arc_v2.py) | Exact Bernstein recurrence for the degree-70 primal and degree-60 parameter polynomials |
| [verify_erdos_170.py](verify_erdos_170.py) | Archived lift and cyclic-digit utilities loaded by `verify_erdos_170_v2.py` |
| [weights_v2.txt](weights_v2.txt) | Quadratic primal and dual profiles for both the short-arc and archived geometries |
| [geometry_v2.txt](geometry_v2.txt) | `761`-leaf outer parameter-box dual certificates |
| [autocorrelation_v2.txt](autocorrelation_v2.txt) | Self-autocorrelation relaxation witness (not a ruler bound) |
| [weights.txt](weights.txt) | Archived Round 1 integer certificate (`M = 256, J = 322, S = 10^9`) |
| [search_weights_v2.cpp](search_weights_v2.cpp) | Optional C++ collocation discovery code |
| [polish_weights_v2.py](polish_weights_v2.py) | Optional rational polishing script reproducing `weights_v2.txt` |
| [VERIFY.md](VERIFY.md) | SHA-256 checksums, commands, transcripts, and exit statuses |
| [README.md](README.md) | Release overview and reproduction instructions |

## Reproduction

Run the Python verifier using Python 3.10+ (standard library only, isolated mode):

```sh
python3 -I -S verify_erdos_170_v2.py
python3 -I -S verify_erdos_170_v2.py --mutate
```

- The default run AST-checks all three Python sources, verifies the archived minimum surplus, both quadratic primal/dual pairs, the degree-70 primal, the `761` outer box leaves and `7` short-arc parameter intervals, the self-autocorrelation witness, mixed-radix carry synchronization (`92,355` of `92,400` words), and direct difference coverage for `54` concrete spans, exiting `0`.
- `--mutate` rejects both a zeroed terminal Bernstein control in the short primal (`Mutation rejected: primal Bernstein minimum`) and a deleted interior mark `1` at span `997` (`Mutation rejected: span 997, uncovered distance 678`), exiting `1`.

To rebuild `paper.pdf`:

```sh
tectonic paper.tex
```
