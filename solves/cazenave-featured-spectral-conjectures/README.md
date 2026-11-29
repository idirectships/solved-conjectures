# Unconditional Resolutions of Four Featured Spectral Conjectures (`#501193`, `#112951`, Mined `(i)`, `#20829`)

**Status:** **RESOLVED UNCONDITIONALLY** (3 Proved Universally + 1 Disproved Across All Orders $n \ge 11$ in Lean 4.33.1 + Mathlib)  
**Author:** Drew Garman (*Beacon Light · iDirect Ships*, [`https://idirectships.com/beacon-light`](https://idirectships.com/beacon-light))  
**Primary Source Conjectures:** Tristan Cazenave, *"Lemmas and Conjectures in Spectral Graph Theory"* (`arXiv:2611.03879v1`, Section 7: *"The most interesting unrefuted conjectures"*)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/cazenave-featured-spectral-dark.svg">
    <img alt="Cazenave Featured Section-7 Suite — Three Randic-Spectral Theorems and All-Order Refutation of #20829" src="../../assets/figures/cazenave-featured-spectral-light.svg" width="100%">
  </picture>
</p>

---

## Results Settled

For every finite simple undirected connected graph $G$ on $n \ge 2$ vertices with $m$ edges, adjacency eigenvalues $\lambda_1(G) \ge \lambda_2(G) \ge \cdots \ge \lambda_n(G)$, Laplacian eigenvalues $\mu_1(G) \ge \mu_2(G) \ge \cdots \ge \mu_n(G) = 0$, real adjacency rank $\operatorname{rk}(A(G))$, and Randić index $R(G) = \sum_{uv \in E} (d_u d_v)^{-1/2}$:

1. **Featured Conjecture `#501193` (`conjecture_501193`) — PROVED:** $2R(G) \le \operatorname{rk}(A(G))\,\lambda_1(G)$ for all connected graphs ($n \ge 2$), with manuscript equality classification solely at complete bipartite graphs $K_{a,b}$.
2. **Featured Mined Conjecture `(i)` (`conjecture_randic_squared_edges`, `conjecture_randic_squared_edges_strict`) — PROVED:** $2R(G)^2 \ge m + 1$ for all connected graphs ($n \ge 2$), strict for all $n \ge 3$ (equality solely at $K_2$), improving Bollobás–Erdős on dense graphs.
3. **Featured Conjecture `#112951` (`conjecture_112951`, `conjecture_112951_strict`) — PROVED:** $\lambda_1(G) \le R(G) + \mu_2(G)$ for all connected graphs ($n \ge 2$), strict for all $n \ge 3$ (equality solely at $K_2$).
4. **Featured Conjecture `#20829` (`conjecture_20829_disproved_all_orders`) — DISPROVED AT ALL ORDERS $n \ge 11$:** Although $\mu_1(G) \ge \lambda_2(G) + 2$ survived testing across all connected graphs of order $\le 9$, structured families up to $n = 2{,}000$, and paths/cycles up to $n = 10^{15}$, joining two diamonds $K_4 - e$ by a path of $n - 8$ internal vertices produces a simple connected graph of maximum degree $3$ at **every** order $n \ge 11$ satisfying $\lambda_2(G_n) \ge \frac{134}{51}$ and $\mu_1(G_n) \le \frac{578}{125} < \frac{37}{8}$, so $\lambda_2(G_n) + 2 - \mu_1(G_n) \ge \frac{22}{6375} > \frac{1}{408} > 0$.

---

## Artifacts in This Directory

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) | Standalone manuscript with complete proofs, equality classifications, and verification summary. |
| [`Proof.lean`](./Proof.lean) | 756-line Lean 4.33.1 + Mathlib formalization proving all 8 exported declarations (`conjecture_501193`, `conjecture_randic_squared_edges`, `conjecture_randic_squared_edges_strict`, `conjecture_112951`, `conjecture_112951_strict`, `conjecture_20829_disproved_all_orders`, and two Randić bridge equivalences) with zero `sorry` and standard axioms only. |
| [`verify.py`](./verify.py) | Standalone zero-float verifier checking the 5×5 Sylvester minors, sparse $\mathbb{Q}$-congruence inertia pivots at $n \in \{11, 12, 40, 2001\}$, and all $995$ connected atlas graphs on $2 \le n \le 7$. |
| [`verification.txt`](./verification.txt) | Four-Gate verification receipt and SHA-256 digests. |
