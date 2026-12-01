# Complete CAT(0) Classification of Connected Cubic Graph Tensors ($n \le 10$)

**Author:** Drew Garman (BeaconLight Research / iDirectShips Consulting)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

We classify the $\mathrm{CAT}(0)$ metric maximization program associated with graph tensor rank across all **27 connected cubic ($3$-regular) graphs** on $n \in \{4, 6, 8, 10\}$ vertices (`1, 2, 5, 19` isomorphism classes):

- **25 of 27 graphs are Zhou-tight:** the Zhou copositive linear program equals exact $\mathrm{max\text{-}cut}(G)$, leaving zero integrality gap.
- **2 of 2 non-tight graphs are strictly beaten** by our intrinsic $\mathrm{CAT}(0)$ Bruhat–Tits $\mathrm{CN}$ $4$-point weak-duality engine on the full unreduced domain $[0, 1]^{45}$ (no symmetry breaking):

| Graph | Girth | Exact Max-Cut | Cuts | Splits | Leaves | Max Depth | Dual Entries | Certified Bound | Zhou Ceiling / LP |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| **Petersen $P_{10}$** | 5 | 12 | 100 | 414 | 415 | 12 | 30,149 | **$E(P_{10}) \le 49/4 = 12.25$** | $25/2 = 12.50$ *(gap $1/4$)* |
| **Cubic $G_{10,13}$** | 3 | 12 | 100 | 31 | 32 | 7 | 1,750 | **$E(G_{10,13}) \le 121/10 = 12.10$** | $\approx 12.1356$ |

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Challenge/Basic.lean`, no Mathlib, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally proves 18 theorems: the intrinsic Bruhat–Tits $\mathrm{CN}$ $4$-point theorem (`cn_four_point`), squared triangle step (`sq_triangle_step`), planar Euler and Reshetnyak identities, zero-axiom Petersen 15-edge / 3-regular / triangle-free / $C_4$-free / strict `49/4 < 25/2` / exact `1/4` gap theorems, girth 5, and exhaustive $1{,}024$-coloring $\mathrm{max\text{-}cut} = 12$. The finite spatial branch-and-bound certificates (`415` and `32` leaves) are verified independently by AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp` against `petersen_verification.txt` and `cubic10_verification.txt`.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp`.
3. Core Lean 4.33.1 check (`lean -DwarningAsError=true Challenge/Basic.lean`) when `lean` is installed (full 18-theorem axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
4. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Challenge/Basic.lean`](./Challenge/Basic.lean), [`Challenge.lean`](./Challenge.lean), [`lakefile.toml`](./lakefile.toml), [`lake-manifest.json`](./lake-manifest.json), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (18 theorems, `0 sorry · 0 native_decide`).
- [`classify_cubic10.py`](./classify_cubic10.py) — Exhaustive enumeration and Zhou copositive LP classification of all 27 connected cubic graphs on $n \le 10$ vertices.
- [`verify_petersen_cert.py`](./verify_petersen_cert.py), [`verify_petersen_cert.cpp`](./verify_petersen_cert.cpp), [`petersen_cert_data.txt`](./petersen_cert_data.txt), [`petersen_verification.txt`](./petersen_verification.txt) — Petersen $P_{10}$ exact certificate, dual-language verifiers, and canonical receipt.
- [`verify_cubic10_cert.py`](./verify_cubic10_cert.py), [`verify_cubic10_cert.cpp`](./verify_cubic10_cert.cpp), [`cubic10_cert_13.txt`](./cubic10_cert_13.txt), [`cubic10_verification.txt`](./cubic10_verification.txt) — Cubic graph $G_{10,13}$ exact certificate, dual-language verifiers, and canonical receipt.
- [`verify_all.sh`](./verify_all.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay script, local execution receipt, and SHA-256 manifest.
