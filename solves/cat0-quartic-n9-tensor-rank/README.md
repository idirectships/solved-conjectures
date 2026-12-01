# Strict CAT(0) Tensor-Rank Bounds for Quartic (4-Regular) Graphs ($n \le 9$)

**Author:** Drew Garman (BeaconLight Research / iDirectShips Consulting)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

We enumerate all **26 connected $4$-regular (quartic) graphs** on $n \in \{5, 6, 7, 8, 9\}$ vertices (`1, 1, 2, 6, 16`) and evaluate the Zhou copositive linear programming relaxation against the intrinsic $\mathrm{CAT}(0)$ Bruhat–Tits $\mathrm{CN}$ $4$-point relaxation on the full unreduced metric domain $[0, 1]^{\binom{n}{2}}$ (no symmetry breaking):

- **6 Zhou-tight graphs** ($Z(G) = \mathrm{max\text{-}cut}(G)$ within LP tolerance $\le 5\times 10^{-7}$): `Q7.0`, `Q8.1`, `Q8.2`, `Q8.4`, `Q8.5`, `Q9.11`.
- **11 gap graphs reaching Zhou under CN4** (feasible local-search NLP data, not a proof): `Q5.0`, `Q6.0`, `Q8.3`, `Q9.2`, `Q9.3`, `Q9.4`, `Q9.5`, `Q9.6`, `Q9.10`, `Q9.12`, `Q9.13`.
- **6 open gap graphs** (honestly reported as open, not refuted): 5 branch-and-bound timeouts (`Q8.0`, `Q9.0`, `Q9.7`, `Q9.8`, `Q9.14`) and 1 incomplete (`Q9.9`).
- **3 strict $\mathrm{CAT}(0)$ drops certified below exact strictly-copositive Zhou witnesses:**

| Graph | $n$ | $|E|$ | Max-Cut | Cuts | Splits | Leaves | Depth | Certified CN4 Bound | Exact Strictly-Copositive Zhou Witness $\sum_E P^*$ | Supports Verified |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| **`Q7.1`** | 7 | 14 | 10 | 885 | 46 | 47 | 7 | **$E \le 51/5 = 10.200$** | $510415932584257 / 50000000000000 \approx 10.2083$ | `127 / 127` (0 viol.) |
| **`Q9.15`** | 9 | 18 | 14 | 2,185 | 44 | 45 | 7 | **$E \le 2833/200 = 14.165$** | $177131530868517 / 12500000000000 \approx 14.1705$ | `511 / 511` (0 viol.) |
| **`Q9.1`** | 9 | 18 | 14 | 19,161 | 23,571 | 23,572 | 38 | **$E \le 707/50 = 14.140$** | $176830381169667 / 12500000000000 \approx 14.1464$ | `511 / 511` (0 viol.) |

The exact rational witnesses (`*_witness.txt`, checked in exact `fractions.Fraction` arithmetic by `verify_quartic9_witness.py`) independently prove $Z(G) \ge \sum_{e\in E} P^*_e > \text{target}$ without relying on unverified `limit_denominator` guesses from floating-point LP optima.

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Challenge/Basic.lean`, no Mathlib, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally proves **26 theorems** (**21 zero-axiom**): the intrinsic Bruhat–Tits $\mathrm{CN}$ $4$-point theorem (`cn_four_point`), squared triangle step (`sq_triangle_step`), planar Euler and Reshetnyak identities, all six cross-multiplied strict rational improvements (vs. exact verified witnesses and vs. LP guesses), and 15 graph-invariant proofs (`edge_list_count`, `edge_count`, `four_regular`, `symm`, `irrefl` for `Q7.1`, `Q9.15`, `Q9.1`). The three finite spatial branch-and-bound certificates (`47`, `45`, and `23,572` leaves) and three strictly-copositive Zhou witnesses are verified independently by AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp` against all three `*_verification.txt` receipts.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) certificate verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp`.
3. Isolated exact-`Fraction` Python (`python3 -I -S`) verification of all three strictly-copositive Zhou witnesses across all $2^n - 1$ principal submatrices + byte-identical `cmp` against `*_witness_verification.txt`.
4. Core Lean 4.33.1 check (`lean -DwarningAsError=true Challenge/Basic.lean`) when `lean` is installed (full 26-theorem axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
5. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Challenge/Basic.lean`](./Challenge/Basic.lean), [`Challenge.lean`](./Challenge.lean), [`lakefile.toml`](./lakefile.toml), [`lake-manifest.json`](./lake-manifest.json), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (26 theorems, 21 zero-axiom, `0 sorry · 0 native_decide`).
- [`verify_quartic9_cert.py`](./verify_quartic9_cert.py), [`verify_quartic9_cert.cpp`](./verify_quartic9_cert.cpp), [`verify_quartic9_witness.py`](./verify_quartic9_witness.py) — Dual-language exact-rational certificate verifiers and exact-`Fraction` copositive witness verifier.
- [`classify_quartic9.py`](./classify_quartic9.py), [`classify_results.json`](./classify_results.json) — 26-graph quartic enumeration and Zhou LP / max-cut classification dataset.
- `Q7_1_*`, `Q9_15_*`, `Q9_1_*` — Exact gzipped B&B certificates, exact strictly-copositive Zhou witnesses, and verification receipts.
- [`verify_all.sh`](./verify_all.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay script, local execution receipt, and SHA-256 manifest.
