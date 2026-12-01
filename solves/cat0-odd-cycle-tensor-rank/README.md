# Strict CAT(0) Upper Bounds for Odd-Cycle Tensor Rank Graphs ($C_7, C_9, C_{11}$)

**Author:** Drew Garman (BeaconLight Research / iDirectShips Consulting)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

We establish three strict, exact-rational upper bounds beating Zhou's copositivity ceiling $E(C_m) \le m - 1 + \frac{1}{m+1} = \frac{m^2}{m+1}$ for the odd-cycle $\mathrm{CAT}(0)$ metric maximization program associated with graph tensor rank, together with a three-line intrinsic Bruhat–Tits $\mathrm{CN}$ proof of the $\mathrm{CAT}(0)$ $4$-point inequality (answering Section 7 of Emile Anand, `arXiv:2611.36285`, Nov 26, 2026 without Reshetnyak majorization):

| Cycle | Cuts | Splits | Leaves | Max Depth | Max Leaf Bound | Certified Bound | Zhou Ceiling | Strict Gap |
|---|---:|---:|---:|---:|---|---|---|---|
| **$C_7$** | 22 | 526 | 527 | 17 | `320496996261109 / 52428800000000` ($\approx 6.112833$) | **$E(C_7) \le 153/25 = 6.120$** | $49/8 = 6.125$ | $1/200$ |
| **$C_9$** | 37 | 524 | 525 | 18 | `424410644768613 / 52428800000000` ($\approx 8.094991$) | **$E(C_9) \le 1619/200 = 8.095$** | $81/10 = 8.100$ | $1/200$ |
| **$C_{11}$** | 56 | 1,325 | 1,326 | 17 | `528219914188703 / 52428800000000` ($\approx 10.074995$) | **$E(C_{11}) \le 403/40 = 10.075$** | $121/12 = 10.083\overline{3}$ | $1/120$ |

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Challenge/Basic.lean`, no Mathlib, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally verifies the intrinsic Bruhat–Tits $\mathrm{CN}$ $4$-point theorem (`cn_four_point`), the squared triangle inequality (`sq_triangle_step`), the planar Euler and Reshetnyak identities, and the strict target inequalities (`c7_bound`, `c9_bound`, `c11_bound`). The finite spatial branch-and-bound weak-duality certificates (`527`, `525`, and `1,326` leaves) are verified independently by both AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) verification + 7-mutant adversarial suite (`--mutate`, 0 survivors) + byte-identical `cmp` against `c{7,9,11}_verification.txt`.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) verification + 7-mutant adversarial suite (`--mutate`, 0 survivors) + byte-identical `cmp`.
3. Core Lean 4.33.1 check (`lean -DwarningAsError=true Challenge/Basic.lean`) when `lean` is installed (full axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
4. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Challenge/Basic.lean`](./Challenge/Basic.lean), [`Challenge.lean`](./Challenge.lean), [`lakefile.toml`](./lakefile.toml), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (`0 sorry · 0 native_decide`).
- [`verify_c7_cert.py`](./verify_c7_cert.py), [`verify_c9_cert.py`](./verify_c9_cert.py), [`verify_c11_cert.py`](./verify_c11_cert.py) — AST-gated zero-float Python verifiers.
- [`verify_c7_cert.cpp`](./verify_c7_cert.cpp), [`verify_c9_cert.cpp`](./verify_c9_cert.cpp), [`verify_c11_cert.cpp`](./verify_c11_cert.cpp) — Independent C++17 128-bit exact-rational verifiers.
- [`c7_cert_data.txt`](./c7_cert_data.txt), [`c9_cert_data.txt`](./c9_cert_data.txt), [`c11_cert_data.txt`](./c11_cert_data.txt) — Exact-rational branch-and-bound certificates.
- [`c7_verification.txt`](./c7_verification.txt), [`c9_verification.txt`](./c9_verification.txt), [`c11_verification.txt`](./c11_verification.txt) — Canonical verification transcripts.
- [`verify_all.sh`](./verify_all.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay script, local execution receipt, and SHA-256 manifest.
