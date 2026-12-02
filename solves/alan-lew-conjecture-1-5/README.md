# Sharp Partial Eigenvalue Sum Bounds for Higher-Dimensional Up-Laplacians — Alan Lew Conjecture 1.5

- **Author:** Drew Garman (BeaconLight Research)
- **Reference:** Alan Lew (`arXiv:2508.04209v1`, Conjecture 1.5)
- **MSC2020:** `05E45` (Combinatorial aspects of simplicial complexes), `05C50` (Graphs and linear algebra), `68V20` (Formalization of mathematics)
- **Artifacts:**
  - Manuscript: [`main.pdf`](./main.pdf) ([`main.tex`](./main.tex)), [`arxiv-source.tar.gz`](./arxiv-source.tar.gz), [`MASTER_RECEIPT_LEDGER.md`](./MASTER_RECEIPT_LEDGER.md)
  - Flagship Lean `v4.33.1` suite (`7,490` LOC across `43` modules, `0 sorry`, `0 native_decide`): [`verification/lean4_lab46r/`](./verification/lean4_lab46r/)
  - Exact `(m, k) = (16, 5)` Lean `v4.35.0` certificate (`309` LOC, `20` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM16K5.lean`](./AlanLewM16K5.lean)
  - Exact `(m, k) = (17, 5)` Lean `v4.35.0` certificate (`590` LOC, `38` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM17K5.lean`](./AlanLewM17K5.lean)
  - Exact `(m, k) = (18, 5)` Lean `v4.35.0` certificate (`757` LOC, `47` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM18K5.lean`](./AlanLewM18K5.lean)
  - Exact `(m, k) = (19, 5)` Lean `v4.35.0` certificate (`1,127` LOC, `53` theorems/lemmas (`41` public), `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM19K5.lean`](./AlanLewM19K5.lean)
  - Exact `(m, k) = (20, 5)` Lean `v4.35.0` certificate (`1,214` LOC, `54` theorems/lemmas (`42` public), `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM20K5.lean`](./AlanLewM20K5.lean)
  - Exact `(m, k) = (21, 5)` Lean `v4.35.0` certificate (`1,455` LOC, `61` theorems/lemmas (`38` public theorems), `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM21K5.lean`](./AlanLewM21K5.lean)
  - Exact `(m, k) = (22, 5)` Lean `v4.35.0` certificate (`1,548` LOC, `61` theorems/lemmas (`38` public theorems), `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM22K5.lean`](./AlanLewM22K5.lean)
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

## Summary of `AlanLewM18K5.lean`

Kernel-verifies the finite combinatorial, recursive, spectral-algebraic, and real-algebraic certificates eliminating the next open case `(m, k) = (18, 5)` (`D = 23`, `e ≥ 74`, `h ∈ {4, 5, 6, 7, 8, 9, 10}`) of Lew Conjecture 1.5, advancing the universal cutoff `N(5)` from `17` to `18` across all dimensions `r ≥ 1`:

- **Variance & Rank-One Subtraction:** Verifies the two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp` up to `n = 18` (`U_sharp_18_values`, `W_sharp_critical_values`), global variance elimination of `h ∈ {1, 2, 3}` (`global_variance_18_5`), and Phase 2 rank-one subtraction for `h ∈ {11, ..., 18}` (`phase2_closes_h_ge_11`).
- **Dimension-Independent Closure of `h ∈ {8, 9, 10}` & Bridge-Facet `3 × 3` Quotient Spectrum:** Proves Ky Fan and 3-block AM–GM / quadratic certificates for `h = 10` (`h10_two_cliques_kyfan`, `h10_full_3block_closed`), `h = 9` (`h9_two_9cliques_kyfan`, `h9_h2_eq8_subcaseA_kyfan`, `h9_full_3block_closed`), and `h = 8` (`h8_two_8cliques_closed`, `h8_t1_ge1_3block_closed`, `h8_t1_eq0_pos_exact_square`, `h8_t1_eq0_pos_p1_closed`, `h8_t1_eq0_other_branches_closed`). For `h = 9, h2 = 8` with a bridge facet `f1 ∈ C1` touching all 8 facets of `C2`, verifies the exact `3 × 3` quotient characteristic roots and Ky Fan closure across all four sign patterns `(σ1, σ2) ∈ {±1}^2` (`h9_h2_eq8_subcaseB_charpoly`, `h9_h2_eq8_subcaseB_kyfan`).
- **Universal `r ≥ 6, c ≥ 9` Inductive Chain & Spectral Negative-6-Clique Exclusion (`h ∈ {4, 5, 6, 7}`):** Verifies the inductive link-edge chain (Lemmas 15–17 and `m = 18` private/no-private closures `m18_h456_no_private_closed`, `m18_h45_private_vertex_closed`, `m18_h6_private_vertex_e_le_75`), proves the spectral variance budget excluding any eigenvalue `λ_j ≤ -5` and thus any negative 6-clique (`spectral_no_neg_6clique_m18`, `repeated_pair_edge_bound`), and exhaustively verifies all admissible star-clique row partitions (`z_cutoffs_h6_h7`, `partitions_counts_verified`, `row_partition_closure_h6_h7`), closing `h = 6` (`e ≤ 72 < 74`) and `h = 7` (`e ≤ 70 < 74`).

## Summary of `AlanLewM19K5.lean`

Kernel-verifies the numerical, recursive, spectral, Hermitian-matrix, and real-algebraic certificates supporting the accompanying paper's combinatorial reductions for `(m, k) = (19, 5)` (`D = 24`, `e ≥ 79`, `h ∈ {4, 5, 6, 7, 8, 9, 10, 11}`), advancing the universal cutoff `N(5)` from `18` to `19` across all dimensions `r ≥ 1`:

- **Variance & Rank-One Subtraction:** Verifies the `U_sharp` / `W_sharp` tables up to `n = 19` (`U_sharp_19_values`, `W_sharp_critical_values`), global variance elimination for `e ≤ 78` (`global_variance_19_5`, closing `h ∈ {1, 2, 3}`), and rank-one clique subtraction for `h ∈ {12, ..., 19}` (`phase2_closes_h_ge_12`).
- **Dimension-Independent `h ∈ {9, 10, 11}` Certificates & Hermitian Matrix Closures:** Proves the 3-block AM–GM / quadratic certificates (`h11_full_3block_closed`, `h10_full_3block_closed`, `h9_t1_ge1_3block_closed`, `h9_t1_eq0_pos_exact_square`, `h9_t1_eq0_pos_p1_closed`), full `19 × 19` Hermitian matrix quadratic-center theorems (`h10_h2_eq8_pos_matrix_closure`, `h9_two_cliques_matrix_closure`), and supporting arithmetic check lemmas (`h11_two_cliques_kyfan`, `h10_two_cliques_kyfan`, `h10_h2_eq8_other_signs_top5`, `h10_h2_eq8_kyfan`, `h9_t1_eq0_other_branches_closed`).
- **Two-Stage Spectral Bootstrap, Row-Partition Enumeration (`h ∈ {6, 7, 8}`), & Coordinate-Cut / Third-Moment Closure (`h ∈ {4, 5}`):** Proves negative-7-clique and negative-6-clique spectral exclusions (`spectral_no_neg_7clique_m19`, `spectral_no_neg_6clique_m19`), repeated-pair edge bounds (`repeated_pair_edge_bounds`), exhaustive row-partition checks (`stage1_combinatorial_closure_h6`, `stage1_bootstrap_h7_h8`, `stage2_closure_h6_h7_h8`) with arithmetic check lemmas (`partitions_counts_verified`, `z_cutoffs_m19`), coordinate-cut inductive bounds (`coord_cut_bounds_m19`, `coord_cut_finish_m19`), and the full `19 × 19` Hermitian third-moment theorem (`h45_third_moment_matrix_le79`).

## Summary of `AlanLewM20K5.lean`

Kernel-verifies the numerical, recursive, spectral, Hermitian-matrix, and real-algebraic certificates supporting the accompanying paper's combinatorial reductions for `(m, k) = (20, 5)` (`D = 25`, `e ≥ 84`, `h ∈ {4, 5, 6, 7, 8, 9, 10, 11, 12}`), advancing the universal cutoff `N(5)` from `19` to `20` across all dimensions `r ≥ 1`:

- **Variance & Rank-One Subtraction:** Verifies the `U_sharp` / `W_sharp` tables up to `n = 20` (`U_sharp_20_values`, `W_sharp_critical_values`), global variance elimination for `e ≤ 83` (`global_variance_20_5`, closing `h ∈ {1, 2, 3}`), and rank-one clique subtraction for `h ∈ {13, ..., 20}` (`phase2_closes_h_ge_13`).
- **Dimension-Independent `h ∈ {10, 11, 12}` Certificates & Hermitian Matrix Closures:** Proves the 3-block AM–GM / quadratic certificates (`h12_full_3block_closed`, `h11_full_3block_closed`, `h10_t1_ge1_3block_closed`, `h10_t1_eq0_pos_exact_square`, `h10_t1_eq0_pos_p1_closed`), full `20 × 20` Hermitian matrix quadratic-center theorems (`h11_h2_eq8_matrix_closure`, `two_cliques_matrix_closure_m20`), and supporting arithmetic check lemmas (`h12_two_cliques_kyfan`, `h11_two_cliques_kyfan`, `h10_t1_eq0_other_branches_closed`).
- **Four-Stage Spectral Bootstrap (`h ∈ {6, 7, 8, 9}`) & Coordinate-Cut / Third-Moment Closure (`h ∈ {4, 5}`):** Proves negative-8/7/6/5-clique spectral exclusions (`spectral_no_neg_8clique_m20` through `spectral_no_neg_5clique_m20`), repeated-pair edge bounds, exhaustive row-partition closures across `h ∈ {6, 7, 8, 9}` with arithmetic cutoff checks (`z_cutoffs_m20`, `partitions_counts_verified`), coordinate-cut inductive bounds (`coord_cut_bounds_m20`, `coord_cut_finish_m20`, giving `e(F) ≤ 86`), and the full `20 × 20` Hermitian third-moment theorem (`h45_third_moment_matrix_le86`).

## Summary of `AlanLewM21K5.lean`

Kernel-verifies the numerical, recursive, spectral, Hermitian-matrix, convex-hull coordinate-cut, and real-algebraic certificates supporting the accompanying manuscript's combinatorial reductions for `(m, k) = (21, 5)` (`D = 26`, `e ≥ 89`, `h ∈ {1, ..., 21}`), advancing the universal cutoff `N(5)` from `20` to `21` across all dimensions `r ≥ 1`:

- **Variance & Rank-One Subtraction:** Verifies the `U_sharp` / `W_sharp` tables up to `n = 21` (`U_sharp_21_values`, `W_sharp_critical_values`), global variance elimination for `e ≤ 88` (`global_variance_21_5`, closing `h ∈ {1, 2, 3}`), and rank-one clique subtraction for `h ∈ {14, ..., 21}` (`phase2_closes_h_ge_14`).
- **Unified `21 × 21` Hermitian Matrix Theorems & Dimension-Independent `h ∈ {11, 12, 13}` Closures:** Proves unified single positive-clique, single negative-clique, and asymmetric two-clique Hermitian matrix closure theorems (`single_pos_clique_matrix_closure_m21`, `single_neg_clique_matrix_closure_m21`, `two_cliques_matrix_closure_m21`, with threshold tables `single_clique_energy_thresholds_m21`, `two_cliques_energy_thresholds_m21`), together with 3-block AM–GM / quadratic certificates (`h13_full_3block_closed`, `h12_full_3block_closed`, `h11_t1_ge1_3block_closed`, `h11_t1_eq0_pos_exact_square`, `h11_t1_eq0_pos_p1_closed`) and supporting arithmetic check lemmas (`h13_two_cliques_kyfan`, `h12_two_cliques_kyfan`, `h11_two_cliques_kyfan`, `h11_t1_eq0_other_branches_closed`).
- **Multi-Stage Spectral Bootstrap (`h ∈ {7, 8, 9, 10}`), Convex-Hull Coordinate-Cut Induction (`h = 6`), & Third-Moment Closure (`h ∈ {4, 5}`):** Proves negative-clique spectral exclusions (`spectral_no_neg_clique_m21`, `spectral_stage_thresholds_m21`), column-surplus row-partition closures (`repeated_pair_surplus_bounds_m21`, `single_row_star_contact_bound`, `triangle_hit_deep_bound`, `rows_3311_deep_bound`, `bootstrap_closure_h10` through `bootstrap_closure_h7`), asymmetric convex-hull coordinate-cut closure of `h = 6` (`h6_coord_cut_closure`), coordinate-cut strong induction for `h ∈ {4, 5}` (`coord_cut_bounds_m21`, `coord_cut_finish_m21`, giving `e(F) ≤ 89`), and the full `21 × 21` Hermitian third-moment theorem (`h45_third_moment_matrix_le94`, closing all `e ≤ 94`).

## Summary of `AlanLewM22K5.lean`

Kernel-verifies the numerical, recursive, spectral, Hermitian-matrix, convex-hull coordinate-cut, and real-algebraic certificates supporting the accompanying manuscript's combinatorial reductions for `(m, k) = (22, 5)` (`D = 27`, `e ≥ 95`, `h ∈ {1, ..., 22}`), advancing the universal cutoff `N(5)` from `21` to `22` across all dimensions `r ≥ 1` (completing the 7-step contiguous cutoff progression `N(5): 15 → 22`):

- **Variance & Rank-One Subtraction:** Verifies the `U_sharp` / `W_sharp` tables up to `n = 22` (`U_sharp_22_values`, `W_sharp_critical_values`), global variance elimination for `e ≤ 94` (`global_variance_22_5` and the full `22 × 22` Hermitian matrix corollary `global_variance_matrix_closure_m22`, closing `h ∈ {1, 2}`), and rank-one clique subtraction for `h ∈ {15, ..., 22}` (`phase2_closes_h_ge_15`).
- **Unified `22 × 22` Hermitian Matrix Theorems & Dimension-Independent `h ∈ {12, 13, 14}` Closures:** Proves single positive-clique, single negative-clique, mixed-sign `(H-star, Q-coface)` with independent `±1` sign gauges, and branch-guarded asymmetric two-clique Hermitian matrix closure theorems (`single_pos_clique_matrix_closure_m22`, `single_neg_clique_matrix_closure_m22`, `mixed_sign_cliques_matrix_closure_m22`, `two_cliques_matrix_closure_m22`, with threshold tables `single_clique_energy_thresholds_m22`, `mixed_sign_energy_thresholds_m22`, `two_cliques_energy_thresholds_m22`), together with 3-block AM–GM / quadratic certificates (`h14_full_3block_closed`, `h13_full_3block_closed`, `h12_t1_ge1_3block_closed`, `h12_t1_eq0_pos_exact_square`, `h12_t1_eq0_pos_p1_closed`) and supporting arithmetic check lemmas (`h14_two_cliques_kyfan`, `h13_two_cliques_kyfan`, `h12_two_cliques_kyfan`, `h12_t1_eq0_other_branches_closed`).
- **Multi-Stage Mixed-Sign Spectral Bootstrap (`h ∈ {6, 7, 8, 9, 10, 11}`), Refined Coordinate-Cut Induction (`h ∈ {4, 5, 6}`), & Third-Moment Closure (`h ∈ {3, 4, 5}`):** Proves uniform column-surplus row-partition closures (`repeated_pair_surplus_bounds_m22`, `small_tables_match_U_W`, `bootstrap_closure_h11` through `bootstrap_closure_h7`, and `bootstrap_stage0_h6`), internal-edge-refined asymmetric coordinate-cut strong induction closing `h = 6` (`h6_coord_cut_closure`), coordinate-cut strong induction for `h ∈ {4, 5}` (`coord_cut_bounds_m22`, `coord_cut_finish_m22`, giving `e(F) ≤ 97`), the positive-triangle cap (`h345_positive_triangle_cap_m22`), and the full `22 × 22` Hermitian third-moment theorem (`h345_third_moment_matrix_le101`, closing all `e ≤ 101` across every dimension `r ≥ 1`).

## Summary of `AlanLewPhase2.lean`

Kernel-verifies the algebraic cores, spectral moment bounds, signed obstruction identities, equality-family sum identities, and finite clique-certificate arithmetic (`decide +kernel`) for Lew Conjecture 1.5:

- **One-Sided Spectral Moment Envelope & Thresholds:** Proves the two-block Cauchy–Schwarz core (`blockVariance`), one-sided spectrum envelope and sharpness (`oneSidedSpectrum`, `sqrtBranchAttained`, `floorBranchAttained`), and the all-dimension vertex threshold (`thresholdPolynomial`, `roundingIdentity`, `allDimVertexThreshold`, `descend_upper`).
- **Signed Obstruction & Conference PSD Identities:** Verifies distance-two signed cancellation and chordless `C_4` / diamond obstructions (`distanceTwoSigns`, `chordlessC4Positive`, `distanceTwoCancellation`, `diamondObstruction`), shifted moments and wedge polynomials (`shiftMoments`, `wedgePolynomial`), conference PSD intervals (`conferencePSD`, `conferencePSDIntervals`, `classBlowupSlack`, `conferenceOrder2kComparison`), and finite rank-5 / 16-vertex arithmetic certificates (`smallFamilyArithmetic`, `firstRankFiveCells`, `connectedSixteen`).
- **Equality-Family Identities:** Verifies star slack and facet identities (`starSlack`, `starFacetIdentity`), split-graph equality (`splitGraphEquality`), and nonconstant leading equality (`nonconstantLeadingEquality`).

## Honest Scope Notice

Alan Lew's Conjecture 1.5 remains **open in general** in the intermediate regime `r ≥ 6`, `5 ≤ k < 5,200`. Together with the companion manuscript, `AlanLewM16K5.lean`, `AlanLewM17K5.lean`, `AlanLewM18K5.lean`, `AlanLewM19K5.lean`, `AlanLewM20K5.lean`, `AlanLewM21K5.lean`, and `AlanLewM22K5.lean` support the 7-step contiguous universal cutoff progression `N(5): 15 → 16 → 17 → 18 → 19 → 20 → 21 → 22` across all dimensions `r ≥ 1`. Within these Lean `v4.35.0` modules and `AlanLewPhase2.lean`, the Lean kernel verifies all finite table evaluations, arithmetic check lemmas (such as `h10_h2_eq8_other_signs_top5`, `h9_t1_eq0_other_branches_closed`, `h10_t1_eq0_other_branches_closed`, `h11_t1_eq0_other_branches_closed`, `h12_t1_eq0_other_branches_closed`, `partitions_counts_verified`, `z_cutoffs_m19`, and `z_cutoffs_m20`), spectral-variance and row-partition certificates, Hermitian-matrix quadratic-center, mixed-sign clique, and third-moment eigenvalue theorems, convex-hull coordinate-cut recurrences, signed-obstruction identities, and real-algebraic AM–GM / sum-of-squares certificates. The geometric and combinatorial reductions from a simplicial facet family to those explicit hypotheses — including Ky Fan decompositions, clique-block spectral setups, the star-clique row-partition model, and the coordinate-cut strong-induction setup — are proved in the accompanying mathematical text rather than formalized end-to-end from simplicial complexes in these modules.

## Reproduction

From a Lean `v4.35.0` Lake workspace with Mathlib:

```bash
lake env lean -DwarningAsError=true AlanLewM16K5.lean
lake env lean -DwarningAsError=true AlanLewM17K5.lean
lake env lean -DwarningAsError=true AlanLewM18K5.lean
lake env lean -DwarningAsError=true AlanLewM19K5.lean
lake env lean -DwarningAsError=true AlanLewM20K5.lean
lake env lean -DwarningAsError=true AlanLewM21K5.lean
lake env lean -DwarningAsError=true AlanLewM22K5.lean
lake env lean -DwarningAsError=true AlanLewPhase2.lean
```
