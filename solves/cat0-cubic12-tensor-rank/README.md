# Strict CAT(0) Tensor-Rank Bounds for Famous 12-Vertex Cubic Graphs

**Author:** Drew Garman (BeaconLight Research · iDirect Ships)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

We classify **7 distinct famous connected cubic ($3$-regular) graphs on $n = 12$ vertices** ($|E| = 18$, noting that the Flower Snark $J_3$ is isomorphic to Tietze's graph—the Petersen graph with one vertex replaced by a triangle) by comparing the Zhou copositive linear programming ceiling $Z(G)$ against the intrinsic $\mathrm{CAT}(0)$ Bruhat–Tits $\mathrm{CN}$ $4$-point relaxation on the full unreduced metric domain $[0, 1]^{66}$ (no symmetry breaking):

- **4 Zhou-tight graphs** ($Z(G) = \mathrm{max\text{-}cut}(G)$):
  - **Franklin** ($\mathrm{max\text{-}cut} = 18$, bipartite) and **6-Prism $GP(6,1)$** ($\mathrm{max\text{-}cut} = 18$, bipartite);
  - **Frucht** ($\mathrm{max\text{-}cut} = 15$, LP-tolerance tight) and **Bidiakis cube** ($\mathrm{max\text{-}cut} = 16$, LP-tolerance tight).
- **3 strict $\mathrm{CAT}(0)$ drops certified below exact strictly-copositive Zhou witnesses (`4,095 / 4,095` non-empty principal submatrices verified):**

| Graph | $n$ | $|E|$ | Max-Cut | Cuts | Splits | Leaves | Depth | Certified CN4 Bound | Exact Strictly-Copositive Zhou Witness $\sum_E P^*$ | Supports Verified |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| **Tietze / Flower Snark $J_3$** | 12 | 18 | 15 | 2,773 | 11 | 12 | 5 | **$E \le 1509/100 = 15.09$** | $75466830541203 / 5000000000000 \approx 15.0934$ | `4,095 / 4,095` (0 viol.) |
| **Dürer $GP(6,2)$** | 12 | 18 | 14 | 108,771 | 9,076 | 9,077 | 19 | **$E \le 1439/100 = 14.39$** | $8997394411701 / 625000000000 \approx 14.3958$ | `4,095 / 4,095` (0 viol.) |
| **Truncated Tetrahedron** | 12 | 18 | 14 | 1,258 | 1,018 | 1,019 | 16 | **$E \le 1421/100 = 14.21$** | $142109845242237 / 10000000000000 \approx 14.2110$ | `4,095 / 4,095` (0 viol.) |

Each exact rational witness (`*_witness.txt`, checked in pure `fractions.Fraction` arithmetic by `verify_cubic12_witness.py`) independently proves $Z(G) \ge \sum_{e\in E} P^*_e > \mathrm{target}$ without relying on unverified `limit_denominator` rational guesses from floating-point LP optima.

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Challenge/Basic.lean`, no Mathlib, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally proves **49 theorems** (**46** free of custom axioms: **38** zero-axiom `decide` proofs of all 7 graphs' $3$-regularity, symmetry, irreflexivity, and edge counts plus 3 cross-multiplied strict `Nat` drops, and **8** standard-axiom `[propext, Classical.choice, Quot.sound]` proofs of `euler_identity`, `euler_planar`, `reshetnyak_euler`, `cn_four_point`, `sq_triangle_step`, and the 3 `Rat` drops; plus **3** conditional strict-drop wrappers `tietze_strict`, `durer_strict`, `trunctet_strict` over named external axioms). The three finite spatial branch-and-bound certificates (`12`, `9,077`, and `1,019` leaves) and three strictly-copositive Zhou witnesses (`4,095` supports each) are verified independently by AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp` against all three `*_verification.txt` receipts.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp`.
3. Isolated exact-`Fraction` Python (`python3 -I -S`) verification of all three strictly-copositive Zhou witnesses across all $2^{12} - 1 = 4{,}095$ non-empty principal submatrices + byte-identical `cmp` against `*_witness_verification.txt`.
4. Core Lean 4.33.1 check (`lean -DwarningAsError=true Challenge/Basic.lean`) when `lean` is installed (full 49-theorem axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
5. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Challenge/Basic.lean`](./Challenge/Basic.lean), [`Challenge.lean`](./Challenge.lean), [`lakefile.toml`](./lakefile.toml), [`lake-manifest.json`](./lake-manifest.json), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (49 theorems, 46 free of custom axioms, `0 sorry · 0 native_decide`).
- [`verify_cubic12_cert.py`](./verify_cubic12_cert.py), [`verify_cubic12_cert.cpp`](./verify_cubic12_cert.cpp), [`verify_cubic12_witness.py`](./verify_cubic12_witness.py) — Dual-language exact-rational certificate verifiers and exact-`Fraction` copositive witness verifier.
- [`classify_cubic12.py`](./classify_cubic12.py), [`cubic12_graphs.py`](./cubic12_graphs.py), [`srg_engine.py`](./srg_engine.py), [`zhou3.py`](./zhou3.py), [`gen_cubic12_cert.py`](./gen_cubic12_cert.py), [`make_witness.py`](./make_witness.py), [`classify_results.json`](./classify_results.json) — 12-vertex cubic classification, certificate generator, witness builder, and dataset.
- `Tietze_*`, `Durer_*`, `TruncTetra_*` — Exact gzipped B&B certificates, exact strictly-copositive Zhou witnesses, and verification receipts.
- [`verify_all.sh`](./verify_all.sh), [`verify_cubic12.sh`](./verify_cubic12.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay scripts, local execution receipt, and SHA-256 manifest.
