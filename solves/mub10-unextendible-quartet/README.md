# A Certified Unextendible Partial Third Basis (Four-Ray Quartet) for a One-Parameter Non-Fourier Hadamard Family in $\mathbb{C}^{10}$

**Paper #24 · Drew Garman · November 30, 2026**  
BeaconLight Research

We construct an explicit one-parameter family of non-Fourier complex Hadamard pairs `(E, H(t)/sqrt(10))` (`|t| = 1`) in `C^10` together with an orthonormal four-ray partial third basis `S(t)/sqrt(10)` that is uniformly mutually unbiased to both `E` and `H(t)/sqrt(10)` yet admits no fifth common unbiased ray.

- **Exact 33-matrix PD certificate (primary proof):** Verified in Gaussian integer arithmetic via fraction-free Hermitian Bareiss elimination. For every `|t| = 1` and every unit vector `x ∈ C^10` orthogonal to the four columns of `S(t)`, at least one of sixteen fixed measurement outcomes from `E` and `H(t)/sqrt(10)` has probability differing from `1/10` by strictly more than `1/3200`. This excludes a fifth common unbiased ray both at the exact quartet and when every prescribed normalized ray is perturbed independently by up to `1/10000` in phase-aligned Euclidean distance.
- **Independent algebraic cross-check:** A `576 × 441` Gaussian integer Macaulay matrix in bidegree `(2, 2)` has full column rank `441` modulo `101` (under `i ↦ 10`), independently proving exact non-extendability over `C`.
- **Scope and honesty:** The obstruction is specific to the four-ray quartet `S(t)/sqrt(10)`. At `t = 1`, the same Hadamard pair `(E, H(1)/sqrt(10))` admits a full third mutually unbiased basis through a different choice of ten rays (all ten exhibited and verified in `verify_mub10.py`). The existence of eleven unrestricted MUBs in `C^10` remains open.
- **Low-order 11-basis symmetric relaxations:** Two tested low-order truncations (a `220 × 220` mixed projector Gram whose PSD property holds automatically for every `d ≥ 2` matching the `d = 3` overlap orbit values, and a `91`-character `S_10`-symmetric mixed phase moment witness) are exact PSD feasible points; feasibility is limited to these two tested truncations.

## Contents

| File | Purpose |
|---|---|
| [paper.pdf](paper.pdf) | Typeset manuscript |
| [paper.tex](paper.tex) | LaTeX source with full theorem statements, proofs, and relaxation analysis |
| [MUB10_REPORT.md](MUB10_REPORT.md) | Detailed technical report matching the verifier |
| [verify_mub10.py](verify_mub10.py) | Zero-dependency Python 3.10+ verifier (exact integer/Fraction arithmetic only, AST-checked) |
| [Challenge/Basic.lean](Challenge/Basic.lean) | Standalone Lean 4 / Mathlib statement file with 3 open `sorry` proof obligations |
| [VERIFY.md](VERIFY.md) | SHA-256 checksums, commands, transcripts, and exit statuses |
| [README.md](README.md) | Release overview and reproduction instructions |

## Reproduction

Run the Python verifier using Python 3.10+ (standard library only):

```sh
python3 -I -S verify_mub10.py
python3 -I -S verify_mub10.py --mutate
```

- The default run verifies both 11-basis symmetric relaxation models, the seed and circle-family MUB conditions, non-Fourier and non-product separation, all 33 Hermitian PD matrices (gap `> 1/3200`, radius `1/10000`), and the `576 × 441` Macaulay matrix of rank `441` modulo `101`, printing `PASS` and exiting `0`.
- `--mutate` substitutes columns `0..3` of the independently verified full third basis at `t = 1` (for which column `4` provides a known fifth ray). Both independent checks reject the mutant (`Macaulay rank` drops to `434 < 441`; `33-matrix PD` fails at leading principal minor of order `5`), exiting `1`.

To rebuild `paper.pdf`:

```sh
tectonic paper.tex
```
