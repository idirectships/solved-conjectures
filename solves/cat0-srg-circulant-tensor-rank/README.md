# Strict CAT(0) Tensor-Rank Bounds for Strongly Regular and Circulant Graphs

**Author:** Drew Garman (BeaconLight Research / iDirectShips Consulting)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

Using the intrinsic $\mathrm{CAT}(0)$ Bruhat–Tits $\mathrm{CN}$ $4$-point inequality on the full unreduced metric domain $[0, 1]^{\binom{n}{2}}$ (no symmetry breaking), we establish strict, exact-rational upper bounds beating the exact Zhou copositive linear programming ceiling on four vertex-transitive graphs ($n \in \{11, 13, 16\}$):

| Graph | Class | $n$ | $|E|$ | Max-Cut | Cuts | Splits | Leaves | Depth | Certified Bound | Exact Zhou Ceiling $Z(G)$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| **$C_{13}(1, 5)$** | 4-regular, triangle-free circulant | 13 | 26 | 20 | 318 | 15 | 16 | 5 | **$E \le 83/4 = 20.75$** | $104/5 = 20.80$ *(gap $1/20$)* |
| **$\mathrm{Paley}(13)$** | $\mathrm{srg}(13, 6, 2, 3)$ | 13 | 39 | 26 | 2,873 | 26 | 27 | 9 | **$E \le 55/2 = 27.50$** | $468/17 \approx 27.5294$ *(gap $1/34$)* |
| **$C_{11}(1, 3)$** | 4-regular, triangle-free circulant | 11 | 22 | 18 | 5,596 | 334 | 335 | 14 | **$E \le 181/10 = 18.10$** | $363/20 = 18.15$ *(gap $1/20$)* |
| **$\mathrm{Shrikhande}$** | $\mathrm{srg}(16, 6, 2, 2)$ ($\not\cong K_4\square K_4$) | 16 | 48 | 32 | 2,826 | 191 | 192 | 13 | **$E \le 169/5 = 33.80$** | $576/17 \approx 33.8824$ *(gap $7/85$)* |

Each Zhou ceiling $Z(G)$ is attained by an explicit exact-rational copositive witness $P^*$ (given in `paper.pdf`) verified by Kaplan's exhaustive principal-submatrix test across all $2^n - 1$ non-empty principal submatrices (up to $65{,}535$ submatrices for Shrikhande, zero violations).

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Challenge/Basic.lean`, no Mathlib, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally proves 20 theorems (15 zero-axiom): the intrinsic Bruhat–Tits $\mathrm{CN}$ $4$-point theorem (`cn_four_point`), squared triangle step (`sq_triangle_step`), planar Euler and Reshetnyak identities, all four cross-multiplied strict rational improvements, and exact graph invariants (`paley13_srg`, `shrikhande_srg`, `c13_1_5_triangle_free`, edge counts, and regularity). The four finite spatial branch-and-bound certificates (`16`, `27`, `335`, and `192` leaves) are verified independently by AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp` against all four `*_verification.txt` receipts.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) verification + 7-mutant adversarial suite (`--mutate`, `0` survivors) + byte-identical `cmp`.
3. Core Lean 4.33.1 check (`lean -DwarningAsError=true Challenge/Basic.lean`) when `lean` is installed (full 20-theorem axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
4. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Challenge/Basic.lean`](./Challenge/Basic.lean), [`Challenge.lean`](./Challenge.lean), [`lakefile.toml`](./lakefile.toml), [`lake-manifest.json`](./lake-manifest.json), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (20 theorems, 15 zero-axiom, `0 sorry · 0 native_decide`).
- [`verify_srg_cert.py`](./verify_srg_cert.py), [`verify_srg_cert.cpp`](./verify_srg_cert.cpp), [`verify_srg.sh`](./verify_srg.sh) — Dual-language exact-rational verifiers and helper script.
- [`c13_1_5_cert_data.txt.gz`](./c13_1_5_cert_data.txt.gz), [`c13_1_5_verification.txt`](./c13_1_5_verification.txt) — $C_{13}(1,5)$ exact certificate and receipt.
- [`paley13_cert_data.txt.gz`](./paley13_cert_data.txt.gz), [`paley13_verification.txt`](./paley13_verification.txt) — $\mathrm{Paley}(13)$ exact certificate and receipt.
- [`c11_1_3_cert_data.txt.gz`](./c11_1_3_cert_data.txt.gz), [`c11_1_3_verification.txt`](./c11_1_3_verification.txt) — $C_{11}(1,3)$ exact certificate and receipt.
- [`shrikhande_cert_data.txt.gz`](./shrikhande_cert_data.txt.gz), [`shrikhande_verification.txt`](./shrikhande_verification.txt) — $\mathrm{Shrikhande}$ exact certificate and receipt.
- [`verify_all.sh`](./verify_all.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay script, local execution receipt, and SHA-256 manifest.
