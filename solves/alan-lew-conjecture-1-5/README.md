# Sharp Partial Eigenvalue Sum Bounds for Higher-Dimensional Up-Laplacians — Alan Lew Conjecture 1.5

- **Author:** Drew Garman (BeaconLight Research)
- **Reference:** Alan Lew (`arXiv:2508.04209v1`, Conjecture 1.5)
- **MSC2020:** `05E45` (Combinatorial aspects of simplicial complexes), `05C50` (Graphs and linear algebra), `68V20` (Formalization of mathematics)
- **Artifacts:**
  - Manuscript: [`main.pdf`](./main.pdf) ([`main.tex`](./main.tex)), [`arxiv-source.tar.gz`](./arxiv-source.tar.gz), [`MASTER_RECEIPT_LEDGER.md`](./MASTER_RECEIPT_LEDGER.md)
  - Flagship Lean `v4.33.1` suite (`7,490` LOC across `43` modules, `0 sorry`, `0 native_decide`): [`verification/lean4_lab46r/`](./verification/lean4_lab46r/)
  - Exact `(m, k) = (16, 5)` Lean `v4.35.0` certificate (`309` LOC, `20` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM16K5.lean`](./AlanLewM16K5.lean)
  - Exact `(m, k) = (17, 5)` Lean `v4.35.0` certificate (`590` LOC, `38` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM17K5.lean`](./AlanLewM17K5.lean)
  - Algebraic & finite-certificate Phase 2 Lean `v4.35.0` suite (`577` LOC, `25` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewPhase2.lean`](./AlanLewPhase2.lean)

## Summary of `AlanLewM16K5.lean`

Kernel-verifies the finite combinatorial, recursive, and real-algebraic certificates eliminating the first open case `(m, k) = (16, 5)` (`D = 21`, `e ≥ 65`, `h ∈ {4, 5, 6, 8}`) of Lew Conjecture 1.5, advancing the universal cutoff `N(5)` from `15` to `16` across all dimensions `r ≥ 1`:

- **Two-Clique-Sharpened Johnson-Graph Edge Recurrence:** Verifies `U_sharp` and `W_sharp` tables and global variance elimination of `h ∈ {1, 2, 3, 7}` (`U_sharp_16_small_closed`, `global_variance_16_5`) and Phase 2 rank-one subtraction for `h ≥ 8` (`phase2_closes_h_ge_9`, `phase2_closes_h_8`).
- **Dimension-Independent `h = 8` and `h = 6` Certificates:** Proves the 3-block AM–GM certificate for `h = 8` (`h8_two_8cliques_closed`, `h8_full_3block_closed`) and the exact perfect-square and centered-moment certificates for `h = 6` (`h6_unique_tuple`, `h6_pos_exact_square`, `h6_pos_p1_closed`, `h6_other_branches_closed`).
- **Universal `r ≥ 6`, `c ≥ 8` Cone-Free Closure of `h ∈ {4, 5}`:** Covers both private-vertex and no-private-vertex cases via `W_sharp_linear_bound_h45`, `h45_private_vertex_closed`, and `h45_no_private_vertex_closed`.

## Summary of `AlanLewM17K5.lean`

Kernel-verifies the finite combinatorial, recursive, integer/rational, and real-algebraic AM–GM / sum-of-squares certificates eliminating the next open case `(m, k) = (17, 5)` (`D = 22`, `e ≥ 69`, `h ∈ {4, 5, 6, 7, 8, 9}`) of Lew Conjecture 1.5, advancing the universal cutoff `N(5)` from `16` to `17` across all dimensions `r ≥ 1`:

- **Variance & Rank-One Subtraction:** Verifies `U_sharp_17_values`, `W_sharp_critical_values`, `global_variance_17_5`, `h123_closed_by_variance` (`h ∈ {1, 2, 3}`), and Phase 2 rank-one subtraction for `h ≥ 10` (`phase2_closes_h_ge_10`).
- **3-Block & Centered-Moment Certificates for `h ∈ {7, 8, 9}`:** Proves two-clique Ky Fan and 3-block AM–GM / quadratic certificates for `h = 9` (`h9_two_cliques_kyfan`, `h9_full_3block_closed`), `h = 8` (`h8_two_8cliques_closed`, `h8_full_3block_closed`), and `h = 7` (`h7_t1_ge1_3block_closed`, `h7_t1_eq0_pos_p1_closed`, `h7_t1_eq0_other_branches_closed`).
- **Universal `r ≥ 6`, `c ≥ 9` Closure of `h ∈ {4, 5, 6}`:** Proves linear `W_sharp` bounds, link-cap feasibility, private-vertex and no-private-vertex closures (`m17_h456_no_private_low_r`, `m17_h456_no_private_high_r`, `m17_h45_private_vertex_closed`), and the 4-block `h = 6, e = 69` private-vertex certificate (`h6_e69_private_4block_closed`).

## Summary of `AlanLewPhase2.lean`

Kernel-verifies the algebraic cores, spectral moment bounds, signed obstruction identities, equality-family sum identities, and finite clique-certificate arithmetic (`decide +kernel`) for Lew Conjecture 1.5:

- **One-Sided Spectral Moment Envelope & Thresholds:** Proves the two-block Cauchy–Schwarz core (`blockVariance`), one-sided spectrum envelope and sharpness (`oneSidedSpectrum`, `sqrtBranchAttained`, `floorBranchAttained`), and the all-dimension vertex threshold (`thresholdPolynomial`, `roundingIdentity`, `allDimVertexThreshold`, `descend_upper`).
- **Signed Obstruction & Conference PSD Identities:** Verifies distance-two signed cancellation and chordless `C_4` / diamond obstructions (`distanceTwoSigns`, `chordlessC4Positive`, `distanceTwoCancellation`, `diamondObstruction`), shifted moments and wedge polynomials (`shiftMoments`, `wedgePolynomial`), conference PSD intervals (`conferencePSD`, `conferencePSDIntervals`, `classBlowupSlack`, `conferenceOrder2kComparison`), and finite rank-5 / 16-vertex arithmetic certificates (`smallFamilyArithmetic`, `firstRankFiveCells`, `connectedSixteen`).
- **Equality-Family Identities:** Verifies star slack and facet identities (`starSlack`, `starFacetIdentity`), split-graph equality (`splitGraphEquality`), and nonconstant leading equality (`nonconstantLeadingEquality`).

## Honest Scope Notice

Alan Lew's Conjecture 1.5 remains **open in general** in the intermediate regime `r ≥ 6`, `5 ≤ k < 5,200`. Within `AlanLewM16K5.lean`, `AlanLewM17K5.lean`, and `AlanLewPhase2.lean`, the Lean kernel verifies all finite table evaluations, integer/rational bounds, signed-obstruction identities, and real-algebraic AM–GM / sum-of-squares certificates; the structural simplicial-complex and spectral reductions to these algebraic and finite statements are proved in the companion mathematical text and enter the Lean theorems as explicit hypotheses.

## Reproduction

From a Lean `v4.35.0` Lake workspace with Mathlib:

```bash
lake env lean -DwarningAsError=true AlanLewM16K5.lean
lake env lean -DwarningAsError=true AlanLewM17K5.lean
lake env lean -DwarningAsError=true AlanLewPhase2.lean
```
