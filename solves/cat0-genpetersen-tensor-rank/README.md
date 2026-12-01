# Strict CAT(0) Tensor-Rank Bounds for Generalized Petersen Graphs $GP(7,2)$ and $GP(8,2)$

**Author:** Drew Garman (BeaconLight Research · iDirect Ships)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

We classify **4 distinct cubic ($3$-regular) graphs on $n \in \{14, 16\}$ vertices**—$GP(7,2) \cong GP(7,3)$ ($n=14$, $|E|=21$), $GP(8,2)$ ($n=16$, $|E|=24$), Möbius–Kantor $GP(8,3)$ ($n=16$, $|E|=24$), and the Heawood graph ($n=14$, $|E|=21$)—by comparing the true Zhou copositive linear programming ceiling $Z(G)$ against the intrinsic $\mathrm{CAT}(0)$ Bruhat–Tits $\mathrm{CN}$ $4$-point relaxation on the full unreduced metric domain $[0, 1]^{\binom{n}{2}}$ (zero symmetry breaking):

- **2 bipartite Zhou-tight controls** ($Z(G) = \mathrm{max\text{-}cut}(G)$):
  - **Möbius–Kantor $GP(8,3)$** ($n = 16$, $|E| = 24$, $\mathrm{max\text{-}cut} = 24$, `0 / 65,535` violations);
  - **Heawood** ($n = 14$, $|E| = 21$, $\mathrm{max\text{-}cut} = 21$, `0 / 16,383` violations).
- **2 strict $\mathrm{CAT}(0)$ drops certified below exact strictly-copositive Zhou witnesses (all $2^n - 1$ non-empty principal submatrices verified, `singular=0, violated=0`):**

| Graph | $n$ | $|E|$ | Max-Cut | Cuts | Splits | Leaves | Depth | Certified CN4 Bound | Exact Strictly-Copositive Zhou Witness $\sum_E P^*$ | Supports Verified |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| **$GP(7,2) \cong GP(7,3)$** | 14 | 21 | 17 | 2,856 | 277 | 278 | 14 | **$E \le 349/20 = 17.45$** | $546874568375541 / 31250000000000 \approx 17.499986$ | `16,383 / 16,383` (0 viol.) |
| **$GP(8,2)$** | 16 | 24 | 20 | 2,261 | 2 | 3 | 2 | **$E \le 507/25 = 20.28$** | $4056935974064769 / 200000000000000 \approx 20.284680$ | `65,535 / 65,535` (0 viol.) |

Each exact rational witness (`*_witness.txt`, checked in pure `fractions.Fraction` arithmetic by `verify_gp_witness.py`) independently proves $Z(G) \ge \sum_{e\in E} P^*_e > \mathrm{target}$ without relying on unverified `limit_denominator` rational guesses from floating-point LP optima.

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Challenge/Basic.lean`, no Mathlib, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally proves **31 theorems** (**29** free of custom axioms: **22** zero-axiom `decide` proofs of all 4 graphs' $3$-regularity, symmetry, irreflexivity, and edge counts plus 2 cross-multiplied strict `Nat` drops, and **7** standard-axiom `[propext, Classical.choice, Quot.sound]` proofs of `euler_identity`, `euler_planar`, `reshetnyak_euler`, `cn_four_point`, `sq_triangle_step`, and the 2 `Rat` drops using the exact proven witness rationals directly; plus **2** conditional strict-drop wrappers `gp72_strict`, `gp82_strict` over named external axioms). The two finite spatial branch-and-bound certificates (`278` and `3` leaves) and two strictly-copositive Zhou witnesses (`16,383` and `65,535` supports) are verified independently by AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp` against both `*_verification.txt` receipts.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp`.
3. Isolated exact-`Fraction` Python (`python3 -I -S`) verification of both strictly-copositive Zhou witnesses across all $2^{14} - 1 = 16{,}383$ and $2^{16} - 1 = 65{,}535$ non-empty principal submatrices + byte-identical `cmp` against `*_witness_verification.txt`.
4. Core Lean 4.33.1 check (`lean -DwarningAsError=true Challenge/Basic.lean`) when `lean` is installed (full 31-theorem axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
5. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Challenge/Basic.lean`](./Challenge/Basic.lean), [`Challenge.lean`](./Challenge.lean), [`lakefile.toml`](./lakefile.toml), [`lake-manifest.json`](./lake-manifest.json), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (31 theorems, 29 free of custom axioms, `0 sorry · 0 native_decide`).
- [`verify_gp_cert.py`](./verify_gp_cert.py), [`verify_gp_cert.cpp`](./verify_gp_cert.cpp), [`verify_gp_witness.py`](./verify_gp_witness.py) — Dual-language exact-rational certificate verifiers and exact-`Fraction` copositive witness verifier.
- [`classify_gp.py`](./classify_gp.py), [`gp_graphs.py`](./gp_graphs.py), [`srg_engine.py`](./srg_engine.py), [`zhou3.py`](./zhou3.py), [`gen_gp_cert.py`](./gen_gp_cert.py), [`make_witness.py`](./make_witness.py), [`classify_results.json`](./classify_results.json) — Generalized Petersen / Heawood classification, certificate generator, witness builder, and dataset.
- `GP72_*`, `GP82_*` — Exact gzipped B&B certificates, exact strictly-copositive Zhou witnesses, and verification receipts.
- [`verify_all.sh`](./verify_all.sh), [`verify_gp.sh`](./verify_gp.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay scripts, local execution receipt, and SHA-256 manifest.
