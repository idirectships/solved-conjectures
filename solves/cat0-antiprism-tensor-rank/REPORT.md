# Famous quartic circulants and antiprisms on n = 10, 12, 14: Zhou copositive LP vs the CAT(0) CN 4-point relaxation

**Verdict.** CN4 is certified strictly below the true Zhou bound on the **pentagonal antiprism A5 = C10(1,2)** and the **heptagonal antiprism A7 = C14(1,2)**. **Hexagonal antiprism A6 = C12(1,2)** is Zhou-tight (Zhou = max-cut = 18), so there is nothing to beat. **C10(1,3)** and **C14(1,3)** are bipartite controls and are Zhou-tight. For the **cuboctahedron** (Zhou 18, max-cut 16) a CN4 certificate was **not obtained**: B&B attempts at targets 17.9, 17.95 and 17.99 did not finish within their time limits (25, 25 and 90 min, on a node at load about 38 on 16 cores). Whether CN4 is strictly below Zhou there is **Unverified**.

| Graph | n | edges | max-cut | Zhou LP (converged) | CN4 certified | Witness lower bound W_exact |
|---|---|---|---|---|---|---|
| A5 = C10(1,2) | 10 | 20 | 14 | 14.8757 (19978/1343) | **<= 74/5 = 14.8** | 14.875632637...  |
| C10(1,3) | 10 | 20 | 20 | 20 | bipartite control, tight | n/a |
| Cuboctahedron | 12 | 24 | 16 | 18 | not certified (Unverified) | 17.99998 (Zhou_true >= this) |
| A6 = C12(1,2) | 12 | 24 | 18 | 18.000003 | Zhou = max-cut, tight | 17.99998 |
| C14(1,3) | 14 | 28 | 28 | 28 | bipartite control, tight | n/a |
| A7 = C14(1,2) | 14 | 28 | 20 | 21 | **<= 209/10 = 20.9** | 20.99997982... |

Each certified result is the chain `CN4 <= target < W_exact <= Zhou_true`. `W_exact` is the exact `sum_E P` of a rational, strictly copositive, triangle-feasible Zhou point, printed in `*_witness_verification.txt`. A5 and A7 have 1,023 and 16,383 supports; all `2^n - 1` were checked exactly (0 singular, 0 violated).

## Method
Engine reused from the generalized-Petersen bundle (`srg_engine.py`, `zhou3.py`, `gen_q1014_cert.py`).
- Max-cut: exhaustive over 2^(n-1) cuts.
- Zhou LP: max sum_E P, 0<=P<=1, triangle rows, copositivity cuts a'(J-2P)a >= 0, separated by exact all-supports KKT search with the `v < -1e-12` separator; converged when delta <= 1e-6, then scaled by (1-eps) to be strictly copositive. Float check on all supports in `classify_results.json` (0 violations for all six graphs).
- Witness: rounded to 1e-9, scaled by (1-1e-6), plus a small additive shift tau (1e-9 for A5, 1e-7 for A7, 1e-7 for Cuboctahedron and A6) chosen as the smallest tested value that keeps triangle rows and strict copositivity exact. Other tau values tried failed on A7 (triangle rows) and on A5 (copositivity).
- CN4 B&B: spatial branch and bound on the 4-point CN/Euler relaxation; per-leaf integer-scaled duals re-checked in exact rationals.

## Findings and limits
- A5: 1803 splits, 1804 leaves, depth 29, 18,369 cuts. A7: 1392 splits, 1393 leaves, depth 16, 25,892 cuts.
- Targets 14.8 and 20.9 are the ones that finished; A5 at 14.5 did not finish in 500 s. The true CN4 optimum is not determined; only the stated upper bounds are certified.
- Zhou_true is bracketed to [W_exact, z_LP]; `root_zhou` in the headers is a rational approximation of the LP value, not a proven upper bound. The claim that matters is `target < W_exact`.
- Cuboctahedron: only the Zhou side is established (witness verified, Zhou_true >= 17.99998, max-cut 16). No CN4 statement is made.

## Verification (`./verify_q1014.sh`)
1. `verify_q1014_cert.py` (`python3 -I -S`, AST check: no float literals, no true division) with `--mutate`: 0 mutant survivors.
2. `verify_q1014_cert.cpp`, standard C++17 (no `bits/stdc++.h`), built with `-Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=undefined`: output byte-identical to the Python output and to `*_verification.txt`.
3. `verify_q1014_witness.py`: exact Fractions, all 2^n - 1 supports, triangle rows, prints `sum_E P` and checks it exceeds the target.
Run on this node: A5 and A7 pass all three; Cuboctahedron and A6 witnesses pass step 3.

Regenerating needs numpy and scipy; the verifiers need only python3 and a C++17 compiler.
