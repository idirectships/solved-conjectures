# An Asymptotic Upper Bound of 2.917307 for Erdős Problem #170 (Sparse Rulers / Restricted Difference Bases)

**Paper #23 · Drew Garman · November 30, 2026**  
BeaconLight Research

Let `F(N)` be the minimum number of marks in a restricted difference basis (sparse ruler) `A ⊂ {0, 1, ..., N}` measuring every integer distance from `0` through `N`. We prove the asymptotic upper bound

```text
limsup_{N -> ∞} F(N)^2 / N  ≤  C = 149366098869817523990409 / 51200000000000000000000
                                 = 2.917306618551123...
```

and hence `100000 * F(N)^2 ≤ 291731 * N` for all sufficiently large integer spans `N` — improving upon both the 63-year Wichmann barrier (`3`) and the recent `73/25 = 2.920` bound (as well as its `2.91816333...` finer-grid estimate).

- **Continuous witness certificate:** Asymmetric parabolic baseline (`a = 161/128`, `R = 225/64`, `M = 256`, `J = 322`, `H = 900`) paired with a piecewise-affine partner density certified by `2,700` exact integer Bernstein inequalities (minimum scaled coefficient `4096000020936 > 4096000000000`) and independently confirmed by exact half-cell quadratic minimization (minimum witness surplus `78055007/13686272000000000`).
- **Transfer and deterministic lift:** Uniform finite-field Chernoff/union-bound sampling, simultaneous subspace hyperplane cover, synchronized-carry cyclic folding, and a deterministic cyclic-digit and patch lift verified directly on `54` concrete spans (`1..26`, `94`, `997..1022`, `65535`).
- **Scope:** Asymptotic upper bound only; no effective onset `N_0` is asserted, and the exact extremal constant remains open.

## Contents

| File | Purpose |
|---|---|
| [paper.pdf](paper.pdf) | Typeset manuscript |
| [paper.tex](paper.tex) | LaTeX source with full theorem statements, proof, and certificate details |
| [ERDOS_170_REPORT.md](ERDOS_170_REPORT.md) | Detailed technical report matching the verifier |
| [verify_erdos_170.py](verify_erdos_170.py) | Zero-dependency Python 3.10+ verifier (exact integer/Fraction arithmetic only, AST-checked) |
| [weights.txt](weights.txt) | Stored 902-knot integer certificate (`M=256, J=322, S=10^9`) |
| [search_weights.cpp](search_weights.cpp) | Optional C++ simplex LP discovery code (only primal feasibility of `weights.txt` enters the proof) |
| [Challenge/Basic.lean](Challenge/Basic.lean) | Standalone Lean 4.36.0 file checking the two exact rational threshold comparisons (`0 sorry`, `0 native_decide`); `FamilyStatement` is a standalone target proposition |
| [VERIFY.md](VERIFY.md) | SHA-256 checksums, commands, transcripts, and exit statuses |
| [README.md](README.md) | Release overview and reproduction instructions |

## Reproduction

Run the Python verifier using Python 3.10+ (standard library only):

```sh
python3 -I -S verify_erdos_170.py
python3 -I -S verify_erdos_170.py --mutate
```

- The default run verifies all `2,700` Bernstein coefficients, the independent exact quadratic minimum surplus, the universal carry/patch identities, CRT cyclic digits, and direct difference coverage for `54` spans, exiting `0`.
- `--mutate` deletes the interior mark `1` at span `997`, reports `FAIL: span 997, uncovered distance 678`, and exits `1`.

To check the standalone Lean 4 rational threshold comparisons (with Lean `v4.36.0` installed):

```sh
lean Challenge/Basic.lean
```

To rebuild `paper.pdf`:

```sh
tectonic paper.tex
```
