# Higher-Dimensional Multi-Horizon Charged Penrose Inequality: Exact Sharp Constant $b_{N,n} = (2s - 1)/s^2$ and Rational Counterexample Witnesses in Five and Six Dimensions

**Paper #28 · Drew Garman · November 30, 2026**  
BeaconLight Research

We extend the sharp multi-horizon charged Penrose inequality from three spatial dimensions to arbitrary spatial dimension $n \ge 3$ (spacetime dimension $n+1 \ge 4$) for time-symmetric, purely electric Einstein–Maxwell initial data with $N$ outermost horizon components. With area radius $\rho = (A/\omega_{n-1})^{1/(n-1)}$ and Schwarzschild–Tangherlini mass scale $\mathcal{R} = \rho^{n-2} = (A/\omega_{n-1})^{(n-2)/(n-1)}$, horizon areas add as $\mathcal{R}^p = \sum_{i=1}^N \mathcal{R}_i^p$ ($p = (n-1)/(n-2)$), and H\"older's inequality yields the sharp charge ceiling $Q/\mathcal{R} \le s := N^{1/(n-1)}$.

- **Sharp universal coefficient:** `b_{N,n} = (2s - 1)/s^2 = (2 N^(1/(n-1)) - 1) / N^(2/(n-1))`, recovering `b_{N,3} = (2 sqrt(N) - 1)/N` in three spatial dimensions.
- **Monotonicity and failure of the naive bound:** `b_{1,n} = 1`, `b_{N,n} < 1` for all `N >= 2` and `n >= 3`, strictly decreasing in `N`, strictly increasing in `n`, and tending to `1` as `n -> infinity`.
- **Dimension-independent conformal ODE & exact saturation gap:** Conformally flat $n$-dimensional Brill–Lindquist / Majumdar–Papapetrou data reduce to the $n$-independent ODE $\psi'' = -k\psi^{-3}$; equal-weight separated data approach the sharp bound with exact gap `(s - 1)(1 - h^2) -> 0` as `e -> 0`.
- **Exact rational $N = 2$ counterexample witnesses (normalized $\mathcal{R} = 1$):**
  - `n = 3` (4D): `h = 9/10` (`e = 1/19`), `Q = 5/4`, `m = 181/144`, naive margin `7/288`
  - `n = 4` (5D): `h = 19/20` (`e = 1/39`), `Q = 23/20`, `m = 17503/15200`, naive margin `37/3800`
  - `n = 5` (6D): `h = 19/20` (`e = 1/39`), `Q = 11/10`, `m = 8371/7600`, naive margin `27/7600`

Higher-dimensional ($n \ge 4$) geometric inputs—the per-component area–charge bound `(H1)`, single-horizon charged Penrose and positive mass bounds `(H2)`, and finite-separation area continuity `(H3)`—are stated explicitly as hypotheses. The algebraic classification, monotonicity, saturation gap, exact rational witnesses, and all 13 Lean 4.33.1 theorems are proved unconditionally.

## Contents

| File | Purpose |
|---|---|
| [paper.pdf](paper.pdf) | Typeset manuscript |
| [paper.tex](paper.tex) | LaTeX source with full theorem statements, derivations, and honest scope |
| [GR13_ND_CHARGED_PENROSE_REPORT.md](GR13_ND_CHARGED_PENROSE_REPORT.md) | Concise technical report matching the verifiers |
| [verify_nd_charged_penrose.py](verify_nd_charged_penrose.py) | AST-gated zero-float Python verifier (`fractions`, `ast`, `hashlib`, `sys` only) |
| [Challenge/Basic.lean](Challenge/Basic.lean) | Lean 4.33.1 formalization of 13 theorems (`0 sorry`, `0 native_decide`, standard axioms only) |
| [LEAN_AXIOMS.txt](LEAN_AXIOMS.txt) | Recorded Lean 4.33.1 `#print axioms` output for all 13 theorems |
| [VERIFY.md](VERIFY.md) | SHA-256 checksums, commands, transcripts, and exit statuses |
| [README.md](README.md) | Release overview and reproduction instructions |

## Reproduction

Run the exact zero-float Python verifier using Python 3.9+ (standard library only):

```sh
python3 -I -S verify_nd_charged_penrose.py
python3 -I -S verify_nd_charged_penrose.py --mutate
```

- Default run prints `ALL CHECKS PASSED (exact rational arithmetic only)` and exits `0`.
- `--mutate` tests 9 corrupted claims (6 mathematical mutants + 3 injected float/division/`math` sources), rejects all 9, and exits `1`.

To check the Lean 4.33.1 formalization (with Mathlib matching Lean `v4.33.1`):

```sh
lake env lean -DwarningAsError=true Challenge/Basic.lean
```

To rebuild `paper.pdf`:

```sh
tectonic paper.tex
```
