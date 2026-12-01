# Strict CAT(0) Tensor-Rank Bound for the Platonic Icosahedron and Classification of 5-Regular Graphs ($n \le 12$)

**Author:** Drew Garman (BeaconLight Research · iDirect Ships)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

We classify **all 10 distinct $5$-regular (quintic) graphs on $n \le 12$ vertices**—three on $n = 8$ ($K_8 - C_8$, $K_8 - (C_4 + C_4)$, $K_8 - (C_3 + C_5)$), two on $n = 10$ ($C_{10}(1,2,5)$, $K_{5,5}$), and five on $n = 12$ ($C_{12}(1,2,6)$, $C_{12}(1,3,6)$, $C_{12}(1,4,6)$, $C_{12}(2,3,6)$, and the **Platonic Icosahedron**)—by comparing the true Zhou copositive linear programming ceiling $Z(G)$ against the intrinsic $\mathrm{CAT}(0)$ Bruhat–Tits $\mathrm{CN}$ $4$-point relaxation on the full unreduced metric domain $[0, 1]^{\binom{n}{2}}$ (zero symmetry breaking):

- **8 Zhou-tight graphs** ($Z(G) = \mathrm{max\text{-}cut}(G)$): $K_8 - C_8$ (14), $K_8 - (C_4+C_4)$ (16), $C_{10}(1,2,5)$ (19), $K_{5,5}$ (25), and all four $12$-vertex circulants $C_{12}(1,2,6)$, $C_{12}(1,3,6)$, $C_{12}(1,4,6)$, $C_{12}(2,3,6)$ (each 24).
- **1 NLP-tight graph (open):** $K_8 - (C_3 + C_5)$ ($n = 8$, $|E| = 20$, $\mathrm{max\text{-}cut} = 15$, Zhou LP $361/24 \approx 15.0417$) attains a local-search NLP feasible value of $15.04167$; no strict drop is claimed.
- **1 uniquely separated strict $\mathrm{CAT}(0)$ drop — The Platonic Icosahedron ($n = 12$, $|E| = 30$, $5$-regular, $|\mathrm{Aut}| = 120$, $\mathrm{max\text{-}cut} = 20$, Zhou $= 21$):**

| Graph | $n$ | $|E|$ | Max-Cut | Cuts | Splits | Leaves | Depth | Certified CN4 Bound | Exact Strictly-Copositive Zhou Witness $\sum_E P^*$ | Supports Verified |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| **Platonic Icosahedron** | 12 | 30 | 20 | 34,719 | 6,906 | 6,907 | 22 | **$E \le 2099/100 = 20.99$** | $1049897287 / 50000000 = 20.99794574$ | `4,095 / 4,095` (`0` sing., `0` viol.) |

The exact rational witness (`Icosahedron_witness.txt`, checked in pure `fractions.Fraction` arithmetic by `verify_quintic_witness.py`) independently proves $Z(\mathrm{Ico}) \ge 1049897287/50000000 = 20.99794574 > 2099/100$ across all $2^{12} - 1 = 4{,}095$ non-empty principal submatrices (`singular=0, violated=0`) without relying on floating-point LP optima.

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Icosahedron/Basic.lean`, no Mathlib, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally proves **13 theorems** (**12** free of custom axioms: **6** zero-axiom `decide` proofs of the Platonic Icosahedron's $5$-regularity, symmetry, irreflexivity, edge counts, and cross-multiplied strict `Nat` drop, and **6** standard-axiom `[propext, Classical.choice, Quot.sound]` proofs of `euler_identity`, `euler_planar`, `reshetnyak_euler`, `cn_four_point`, `sq_triangle_step`, and the `Rat` drop `ico_drop` directly against the exact proven witness rational `1049897287/50000000`; plus **1** conditional strict-drop wrapper `icosahedron_strict` over named external axioms). The finite spatial branch-and-bound certificate (`6,907` leaves, `34,719` cuts, max depth `22`, max leaf `1100480450540233/52428800000000 <= 2099/100`) and the strictly-copositive Zhou witness (`4,095` supports) are verified independently by AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp` against `Icosahedron_verification.txt`.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp`.
3. Isolated exact-`Fraction` Python (`python3 -I -S`) verification of the strictly-copositive Zhou witness across all $2^{12} - 1 = 4{,}095$ non-empty principal submatrices + byte-identical `cmp` against `Icosahedron_witness_verification.txt`.
4. Core Lean 4.33.1 check (`lean -DwarningAsError=true Icosahedron/Basic.lean`) when `lean` is installed (full 13-theorem axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
5. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Icosahedron/Basic.lean`](./Icosahedron/Basic.lean), [`Icosahedron.lean`](./Icosahedron.lean), [`lakefile.toml`](./lakefile.toml), [`lake-manifest.json`](./lake-manifest.json), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (13 theorems, 12 free of custom axioms, `0 sorry · 0 native_decide`).
- [`verify_quintic_cert.py`](./verify_quintic_cert.py), [`verify_quintic_cert.cpp`](./verify_quintic_cert.cpp), [`verify_quintic_witness.py`](./verify_quintic_witness.py) — Dual-language exact-rational certificate verifiers and exact-`Fraction` copositive witness verifier.
- [`Icosahedron_cert.txt.gz`](./Icosahedron_cert.txt.gz), [`Icosahedron_verification.txt`](./Icosahedron_verification.txt), [`Icosahedron_witness.txt`](./Icosahedron_witness.txt), [`Icosahedron_witness_verification.txt`](./Icosahedron_witness_verification.txt) — Exact gzipped B&B certificate, exact strictly-copositive Zhou witness, and verification receipts.
- [`REPORT.md`](./REPORT.md) — Classification table and plain-language caveats.
- [`verify_all.sh`](./verify_all.sh), [`verify_quintic.sh`](./verify_quintic.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay scripts, local execution receipt, and SHA-256 manifest.
