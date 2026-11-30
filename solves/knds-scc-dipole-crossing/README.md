# Certified Unique β = 1/2 Crossing for a Transmitted Kerr–Newman–de Sitter Scalar Dipole

**Paper #22 · Drew Garman · November 30, 2026**  
BeaconLight Research

We isolate a purely damped, neutral, minimally coupled massless scalar quasinormal mode (`ω = -i s`, lowest odd axisymmetric sector continuing `ℓ = 1, m = 0`) across a closed parameter box of subextremal Kerr–Newman–de Sitter black holes, prove that its singular interior component transmits with strictly nonzero amplitude to the right future Cauchy horizon, and prove a unique, transverse crossing of the local `H^1` energy threshold `β_1 = s / κ_- = 1/2`.

- **Lower-spin slab `[24/128, 27/128]`:** `2^20 β_1 ∈ [513926, 522948]`, establishing an upper bound `≤ 522948/1048576 < 1/2` for the exterior spectral gap ratio of **nonstationary, neutral, linear scalar resonances**.
- **Higher-spin slab `[30/128, 32/128]`:** `2^20 β_1 ∈ [526216, 534208]`, establishing **transmitted dipole ratio** `β_1 ≥ 526216/1048576 > 1/2`.
- **Fine crossing localization:** On `|b - 57/64|, |d| ≤ 2^-41`, the unique threshold spin satisfies `14880698 < 2^26 a_*(b,d) < 14880699`, with secant slope `(β_1 - 1/2)/(a - a_*) ∈ (1/4, 7/25)`.

## Contents

| File | Purpose |
|---|---|
| [paper.pdf](paper.pdf) | Typeset manuscript |
| [paper.tex](paper.tex) | LaTeX source with full theorem statements, proof, and enclosures |
| [KNDS_SCC_REPORT.md](KNDS_SCC_REPORT.md) | Detailed technical report matching the verifier |
| [verify_knds_scc.py](verify_knds_scc.py) | Zero-dependency Python verifier for the Heun recurrence, tail bounds, and dyadic enclosures |
| [Challenge/Basic.lean](Challenge/Basic.lean) | Standalone Lean 4.33.1 formalization of the algebraic horizon-factorization and inequality bridge (`0 sorry`, `0 native_decide`, standard axioms only) |
| [VERIFY.md](VERIFY.md) | SHA-256 checksums, commands, transcripts, and exit statuses |
| [README.md](README.md) | Release overview and reproduction instructions |

## Reproduction

Run the Python verifier using Python 3.9+ (standard library only):

```sh
python3 -I -S verify_knds_scc.py
python3 -I -S verify_knds_scc.py --alt
python3 -I -S verify_knds_scc.py --mutate
```

- Default (`match=8, order=18`) and `--alt` (`match=10, order=24`) both print `PASS` and exit `0`.
- `--mutate` corrupts each certified inequality and exits `1` after rejecting all corrupted claims.

To check the standalone Lean 4 algebraic bridge (with Lean `v4.33.1` installed):

```sh
lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true Challenge/Basic.lean
```

To rebuild `paper.pdf`:

```sh
tectonic paper.tex
```
