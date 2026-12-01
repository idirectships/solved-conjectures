# Report: 5-regular graphs on n <= 12 under CAT(0) CN4

## Classification (all 10 distinct 5-regular graphs, n <= 12)

| Graph | n | E | max-cut | Zhou LP | Outcome |
|---|---|---|---|---|---|
| K8-C8 | 8 | 20 | 14 | 14 | Zhou = max-cut, no gap |
| K8-(C4+C4) | 8 | 20 | 16 | 16 | Zhou = max-cut, no gap |
| K8-(C3+C5) | 8 | 20 | 15 | 361/24 = 15.0417 | NLP feasible value 15.04167 reaches Zhou; no drop found. This is a local-search result, not a proof. |
| C10(1,2,5) | 10 | 25 | 19 | 19 | Zhou = max-cut |
| K5,5 | 10 | 25 | 25 | 25 | Zhou = max-cut |
| C12(1,2,6) | 12 | 30 | 24 | 24 | Zhou = max-cut |
| C12(1,3,6) | 12 | 30 | 24 | 24 | Zhou = max-cut |
| C12(1,4,6) | 12 | 30 | 24 | 24 | Zhou = max-cut |
| C12(2,3,6) | 12 | 30 | 24 | 24 | Zhou = max-cut |
| **Icosahedron** | 12 | 30 | 20 | **21** | **CN4 <= 20.99 < 21, certified** |

Eight graphs have Zhou equal to max-cut, so CN4 cannot drop below Zhou there. The Icosahedron is the only one with a certified separation.

## Icosahedron result

- Zhou = 21, shown by an exact strictly copositive witness (`Icosahedron_witness.txt`).
  - All 4,095 supports were checked: 0 singular, 0 violated.
  - sum_E P = 20.99794 > 2099/100.
  - The witness is the symmetric 7/10 (edges) and 7/20 (non-edges) pattern, scaled by 9999/10000 and perturbed by small exact rationals.
  - Without the perturbation, 810-822 supports are singular, so it is not strict.
- A spatial branch-and-bound over the 66 pair variables, using HiGHS dual multipliers rounded to integers, with every leaf re-checked in exact arithmetic.
  - Target: 2099/100.
  - Run time: 1340 s, 16 workers.
  - Result: max sum_edges P <= 2099/100.
- NLP lower bound (best feasible): 20.302, so the true CN4 value lies in [20.302, 20.99].
- Verification:
  - `verify_quintic_cert.py`: VERIFIED. `--mutate`: 0 survivors.
  - `verify_quintic_cert.cpp` (C++17, UBSan, no `bits/stdc++.h`): output byte-identical to Python's.

## Caveats (stated plainly)

- The bound 20.99 is not tight. The gap to the NLP value 20.302 is open. The earlier 20.9 attempt timed out, and 20.95 was not completed.
- The C++ twin uses `__int128`, a GCC/Clang extension rather than ISO C++17. No overflow was trapped on this input, but there is no arbitrary-precision fallback.
- The witness check shows Zhou's relaxation is about 21 on the supports of that P. It is not a proof that Zhou equals exactly 21. The LP value is 21.0 (floating-point), with exact rational root 21.
- K8-(C3+C5) is not certified. Only a local-search NLP was run.
