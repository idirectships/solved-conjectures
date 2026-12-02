# Sharp Partial Eigenvalue Sum Bounds for Higher-Dimensional Up-Laplacians — Alan Lew Conjecture 1.5

- **Author:** Drew Garman (BeaconLight Research)
- **Reference:** Alan Lew (`arXiv:2508.04209v1`, Conjecture 1.5)
- **MSC2020:** `05E45` (Combinatorial aspects of simplicial complexes), `05C50` (Graphs and linear algebra), `68V20` (Formalization of mathematics)
- **Artifacts:**
  - Manuscript: [`main.pdf`](./main.pdf) ([`main.tex`](./main.tex)), [`arxiv-source.tar.gz`](./arxiv-source.tar.gz), [`MASTER_RECEIPT_LEDGER.md`](./MASTER_RECEIPT_LEDGER.md)
  - Flagship Lean `v4.33.1` suite (`7,490` LOC across `43` modules, `0 sorry`, `0 native_decide`): [`verification/lean4_lab46r/`](./verification/lean4_lab46r/)
  - Exact `(m, k) = (16, 5)` Lean `v4.35.0` certificate (`309` LOC, `20` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [`AlanLewM16K5.lean`](./AlanLewM16K5.lean)

## Summary of `AlanLewM16K5.lean`

Kernel-verifies the finite combinatorial, recursive, and real-algebraic certificates eliminating the first open case `(m, k) = (16, 5)` (`D = 21`, `e ≥ 65`, `h ∈ {4, 5, 6, 8}`) of Lew Conjecture 1.5, advancing the universal cutoff `N(5)` from `15` to `16` across all dimensions `r ≥ 1`:

- **Two-Clique-Sharpened Johnson-Graph Edge Recurrence:** Verifies `U_sharp` and `W_sharp` tables and global variance elimination of `h ∈ {1, 2, 3, 7}` (`U_sharp_16_small_closed`, `global_variance_16_5`) and Phase 2 rank-one subtraction for `h ≥ 8` (`phase2_closes_h_ge_9`, `phase2_closes_h_8`).
- **Dimension-Independent `h = 8` and `h = 6` Certificates:** Proves the 3-block AM–GM certificate for `h = 8` (`h8_two_8cliques_closed`, `h8_full_3block_closed`) and the exact perfect-square and centered-moment certificates for `h = 6` (`h6_unique_tuple`, `h6_pos_exact_square`, `h6_pos_p1_closed`, `h6_other_branches_closed`).
- **Universal `r ≥ 6`, `c ≥ 8` Cone-Free Closure of `h ∈ {4, 5}`:** Covers both private-vertex and no-private-vertex cases via `W_sharp_linear_bound_h45`, `h45_private_vertex_closed`, and `h45_no_private_vertex_closed`.

## Honest Scope Notice

Alan Lew's Conjecture 1.5 remains **open in general** in the intermediate regime `r ≥ 6`, `5 ≤ k < 5,200`. Within `AlanLewM16K5.lean`, the Lean kernel verifies all finite table evaluations, integer/rational bounds, and real-algebraic AM–GM / sum-of-squares certificates; the structural graph-theoretic and spectral reductions (Lemma A cross-edge bound, Lemma 5 star/top dichotomy, Lemma 6 signed two-contact cancellation, Cauchy–Schwarz block bound, `rank(P_0) ≤ 4`, and Theorem 3 link-edge identity) are proved in the companion mathematical text and enter the Lean theorems as explicit hypotheses.

## Reproduction

From a Lean `v4.35.0` Lake workspace with Mathlib:

```bash
lake env lean -DwarningAsError=true AlanLewM16K5.lean
```
