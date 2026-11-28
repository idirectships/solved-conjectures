# Sharp Bound on Second Laplacian Eigenvalue and Adjacency Rank (Conjecture `#239534`)

**Status:** **PROVED** (Universally Machine-Verified in Lean 4.33.1 + Mathlib)  
**Author:** Drew Garman (*Beacon Light · iDirect Ships*, [`https://idirectships.com/beacon-light`](https://idirectships.com/beacon-light))  
**Primary Source Conjecture:** Duhamel–Cazenave Spectral Graph Theory Corpus, Conjecture `#239534` (`statut = ouverte`), featured in Tristan Cazenave, *"Lemmas and Conjectures in Spectral Graph Theory"* (`arXiv:2611.03879v1`, Section 7)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/laplacian-adjacency-rank-dark.svg">
    <img alt="Conjecture #239534 — Nonsingular Tree Spectral Ceiling and Extremal Matched Comb" src="../../assets/figures/laplacian-adjacency-rank-light.svg" width="100%">
  </picture>
</p>

---

## Theorem Settled

For every finite simple connected graph $G$ on $n \ge 2$ vertices with $m$ edges,
$$\mu_2(G) + \operatorname{rk}(A(G)) \le 2m,$$
where $A(G)$ is the real $0$–$1$ adjacency matrix, $\mathcal{L}(G) = D(G) - A(G)$ is the combinatorial Laplacian, and $\mu_2(G)$ is the second largest eigenvalue of $\mathcal{L}(G)$ counted with multiplicity. Proposition 7 of the manuscript proves that equality holds if and only if $G \in \{K_2, K_3, P_4\}$.

### Proof Architecture

1. **Trace Reduction (`lapEig_one_le_m`):** Positive semidefiniteness $\mathcal{L}(G) \succeq 0$ and $\operatorname{tr}(\mathcal{L}(G)) = 2m$ immediately imply $\mu_2(G) \le m$. Whenever $m \ge n$ (cyclic graphs) or $\operatorname{rk}(A(G)) \le n - 1$ (singular trees), $\operatorname{rk}(A(G)) \le m$ closes the inequality directly.
2. **Nonsingular Tree Leaf Pruning (`acyclic_ker_zero_has_perfectMatching`):** In the sole remaining case, $G$ is a tree ($m = n - 1$) with $\ker A(G) = \{0\}$ ($\operatorname{rk}(A) = n$). Strong induction on $|V|$ via degree-$1$ leaf pruning constructs a fixed-point-free adjacency-respecting involution $p : V \to V$ (a perfect matching), forcing $n$ to be even.
3. **Matched-Tree Degree Constraints (`tree_pm_degree_le`, `tree_pm_edge_degree_sum_le`):** If the graph is acyclic with a perfect matching, then $2 d_u \le n$ for every vertex $u$ and $2(d_u + d_v) \le n + 4$ for every edge $uv \in E(G)$. The comb $C_k$ attains the edge bound for $k\ge2$.
4. **Closing Even Orders:** For all even $n \ge 8$, the Anderson–Morley bound (`anderson_morley`) gives $\mu_2(G) \le \mu_1(G) \le \max_{uv}(d_u + d_v) \le \frac{n}{2} + 2 \le n - 2$. At order two the Laplacian kernel gives $\mu_2=0$. At order four the proof uses the hyperplane $x_u=x_v$. At order six the edge-degree-sum bound handles $P_6$, and the other case uses $x_u=0$ at a degree-three hub.

---

## Artifacts in This Directory

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) | 5-page self-contained mathematical paper with complete proofs, equality classification, and formal audit table. |
| [`Proof.lean`](./Proof.lean) | 1,216-line Lean 4.33.1 + Mathlib formalization proving `Conjecture239534.conjecture_239534` with zero `sorry` and standard axioms only. |
| [`verify.py`](./verify.py) | Standalone zero-float verifier checking all $995$ connected graphs ($2 \le n \le 7$), all $200$ trees ($2 \le n \le 10$), and extremal matched combs ($n \le 16$) via exact `Fraction` elimination and Sturm sequences over $\mathbb{Z}[x]$. |
| [`verification.txt`](./verification.txt) | Complete Four-Gate verification receipt and SHA-256 digests. |

---

## Reproduction

```bash
# Gate 2 & 3: Lean 4.33.1 + Mathlib kernel & axiom verification
lake env lean -DwarningAsError=true solves/laplacian-adjacency-rank-bound/Proof.lean

# Gate 4: Independent exact-arithmetic verification
python3 solves/laplacian-adjacency-rank-bound/verify.py

# Optional: Recompile paper.pdf from LaTeX source
cd solves/laplacian-adjacency-rank-bound && tectonic paper.tex
```
