# Strict CAT(0) Tensor-Rank Bounds for Odd Antiprisms $A_5 = C_{10}(1,2)$ and $A_7 = C_{14}(1,2)$ vs. Even $A_6$ and Quartic Circulant Controls

**Author:** Drew Garman (BeaconLight Research · iDirect Ships)  
**Verification Coverage:** `Lean 4 + Exact Verifier + LaTeX PDF`

## Summary of Certified Results

We establish an **odd-vs-even antiprism dichotomy** among $4$-regular (quartic) circulant and polyhedral graphs on $n \in \{10, 12, 14\}$ vertices by comparing the true Zhou copositive linear programming ceiling $Z(G)$ against the intrinsic $\mathrm{CAT}(0)$ Bruhat–Tits $\mathrm{CN}$ $4$-point relaxation on the full unreduced metric domain $[0, 1]^{\binom{n}{2}}$ (zero symmetry breaking):

- **3 Zhou-tight controls ($Z(G) = \mathrm{max\text{-}cut}(G)$):** the even **Hexagonal Antiprism $A_6 = C_{12}(1,2)$** ($n = 12$, $|E| = 24$, $\mathrm{max\text{-}cut} = 18 = Z$) and the two bipartite quartic circulant controls **$C_{10}(1,3)$** ($n = 10$, $|E| = 20$, $\mathrm{max\text{-}cut} = 20 = Z$) and **$C_{14}(1,3)$** ($n = 14$, $|E| = 28$, $\mathrm{max\text{-}cut} = 28 = Z$).
- **1 unverified open case:** the **Cuboctahedron** ($n = 12$, $|E| = 24$, $\mathrm{max\text{-}cut} = 16$, Zhou $= 18$, exact strictly-copositive witness $W_{\mathrm{Cubocta}} = 2249997573000477/125000000000000 \approx 17.999981$ across all `4,095` supports) did not yield a finished $\mathrm{CN4}$ branch-and-bound certificate within time limits and is honestly marked **`Unverified`** (no separation claimed).
- **2 certified strict $\mathrm{CAT}(0)$ drops — Both Odd Antiprisms $A_5 = C_{10}(1,2)$ and $A_7 = C_{14}(1,2)$ strictly beat exact strictly-copositive Zhou witnesses:**

| Graph | $n$ | $|E|$ | Max-Cut | Cuts | Splits | Leaves | Depth | Certified CN4 Bound | Exact Strictly-Copositive Zhou Witness $\sum_E P^*$ | Supports Verified |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| **Pentagonal Antiprism $A_5 = C_{10}(1,2)$** | 10 | 20 | 14 | 18,369 | 1,803 | 1,804 | 29 | **$E \le 74/5 = 14.8$** | $14875632637352507 / 10^{15} \approx 14.875633$ | `1,023 / 1,023` (`0` sing., `0` viol.) |
| **Heptagonal Antiprism $A_7 = C_{14}(1,2)$** | 14 | 28 | 20 | 25,892 | 1,392 | 1,393 | 16 | **$E \le 209/10 = 20.9$** | $10499989911000989 / (5 \cdot 10^{14}) \approx 20.999980$ | `16,383 / 16,383` (`0` sing., `0` viol.) |

Each exact rational witness (`A5_witness.txt`, `A7_witness.txt`, checked in pure `fractions.Fraction` arithmetic by `verify_q1014_witness.py`) independently proves $W_{\mathrm{exact}} \le Z(G)$ across all $2^n - 1$ non-empty principal submatrices (`1,023` for $A_5$ and `16,383` for $A_7$; `singular=0, violated=0`) without relying on floating-point LP optima.

### Explicit Scope & Conditional Dependency Note
- **Conditional on:** Theorem 2.3 of Anand (`arXiv:2611.36285`, Nov 26, 2026: $\mathrm{CAT}(0)$ embedding of spectral wire metrics) and Zhou's Theorem 2.2 (copositivity of $J - 2P$).
- **Zero $\omega = 9/4$ dependence:** No assumption on the matrix-multiplication exponent $\omega$ is used anywhere.
- **Verification boundary:** Core Lean 4.33.1 (`Antiprisms/Basic.lean`, no Mathlib, `0` custom axioms, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`) formally proves **36 theorems** (**27** zero-axiom `decide` proofs of edge counts, ordered pairs, $4$-regularity, symmetry, and irreflexivity across all five circulants $A_5, C_{10}(1,3), A_6, A_7, C_{14}(1,3)$ plus the cross-multiplied strict `Nat` drops `a5_drop_nat` and `a7_drop_nat`; and **9** standard-axiom `[propext, Classical.choice, Quot.sound]` proofs of `euler_identity`, `euler_planar`, `reshetnyak_euler`, `cn_four_point`, `sq_triangle_step`, the exact rational drops `a5_drop` and `a7_drop` directly against the proven witness rationals, and the conditional strict-drop theorems `a5_strict` and `a7_strict`, which take their B&B and Zhou bridges as explicit theorem hypotheses rather than axioms). The finite spatial branch-and-bound certificates (`1,804` leaves for $A_5$ and `1,393` leaves for $A_7$) and the strictly-copositive Zhou witnesses (`1,023`, `4,095`, and `16,383` supports) are verified independently by AST-gated zero-float Python (`python3 -I -S`) and portable C++17 (`-Wall -Wextra -Werror -fsanitize=undefined,address`).

## One-Command Replay

```sh
./verify_all.sh
```

This runs:
1. Isolated zero-float Python (`python3 -I -S`) certificate verification for both $A_5$ and $A_7$ + 7-mutant adversarial suite each (`--mutate`, `0` survivors) + byte-identical `cmp` against `A5_verification.txt` and `A7_verification.txt`.
2. Independent C++17 UBSan+ASan (`-std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address`) certificate verification for both $A_5$ and $A_7$ + 7-mutant adversarial suite each (`--mutate`, `0` survivors) + byte-identical `cmp`.
3. Isolated exact-`Fraction` Python (`python3 -I -S`) verification of all strictly-copositive Zhou witnesses ($A_5$: `1,023` supports; $A_7$: `16,383` supports; $A_6$ and Cuboctahedron: `4,095` supports each) + byte-identical `cmp` against `*_witness_verification.txt`.
4. Core Lean 4.33.1 check (`lean -DwarningAsError=true Antiprisms/Basic.lean`) when `lean` is installed (full 36-theorem axiom receipt archived in [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt)).
5. Cryptographic checksum verification via [`SHA256SUMS`](./SHA256SUMS).

## Bundle Contents

- [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) — Standalone LaTeX manuscript compiled with `tectonic` (0 warnings).
- [`Antiprisms/Basic.lean`](./Antiprisms/Basic.lean), [`Antiprisms.lean`](./Antiprisms.lean), [`lakefile.toml`](./lakefile.toml), [`lake-manifest.json`](./lake-manifest.json), [`lean-toolchain`](./lean-toolchain), [`LEAN_AXIOMS.txt`](./LEAN_AXIOMS.txt) — Core Lean 4.33.1 formalization (36/36 theorems, `0` custom axioms, `0 sorry · 0 native_decide`).
- [`verify_q1014_cert.py`](./verify_q1014_cert.py), [`verify_q1014_cert.cpp`](./verify_q1014_cert.cpp), [`verify_q1014_witness.py`](./verify_q1014_witness.py) — Dual-language exact-rational certificate verifiers and exact-`Fraction` copositive witness verifier.
- [`A5_cert_data.txt.gz`](./A5_cert_data.txt.gz), [`A5_verification.txt`](./A5_verification.txt), [`A5_witness.txt`](./A5_witness.txt), [`A5_witness_verification.txt`](./A5_witness_verification.txt) — Exact B&B certificate, Zhou witness, and receipts for $A_5 = C_{10}(1,2)$.
- [`A7_cert_data.txt.gz`](./A7_cert_data.txt.gz), [`A7_verification.txt`](./A7_verification.txt), [`A7_witness.txt`](./A7_witness.txt), [`A7_witness_verification.txt`](./A7_witness_verification.txt) — Exact B&B certificate, Zhou witness, and receipts for $A_7 = C_{14}(1,2)$.
- [`A6_witness.txt`](./A6_witness.txt), [`A6_witness_verification.txt`](./A6_witness_verification.txt), [`Cubocta_witness.txt`](./Cubocta_witness.txt), [`Cubocta_witness_verification.txt`](./Cubocta_witness_verification.txt) — Exact Zhou witnesses for $A_6$ and the unverified Cuboctahedron.
- [`REPORT.md`](./REPORT.md) — Classification table, methodology, and plain-language caveats.
- [`verify_all.sh`](./verify_all.sh), [`verify_q1014.sh`](./verify_q1014.sh), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`SHA256SUMS`](./SHA256SUMS) — Unified replay scripts, local execution receipt, and SHA-256 manifest.
