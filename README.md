<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/hero-dark.svg">
    <img alt="Solved Conjectures — Machine-Verified Mathematics by Beacon Light · iDirect Ships" src="./assets/hero-light.svg" width="100%">
  </picture>
</p>

# Solved Conjectures — Machine-Verified Mathematics

> **Beacon Light · iDirect Ships** ([`idirectships.com/beacon-light`](https://idirectships.com/beacon-light))  
> Formal proofs and exact counterexamples settling open mathematical conjectures and questions in **Lean 4.33.1 + Mathlib**, audited under a strict four-gate verification standard with zero `sorry`, zero compiler warnings, standard foundational axioms only, and standalone zero-float symbolic verifiers.

---

## Catalog of Settled Conjectures

| # | Problem / Registry ID | Source Reference | Verdict | Lean 4 + Mathlib | Exact Checker | Paper & Receipt |
|---:|---|---|---|---|---|---|
| **1** | **Lew's Conjecture 1.5** ($r \ge 2$, $k \ge k_0(n, r)$)<br>*High-index upper Hodge Laplacian partial sums on simplicial complexes* | Alan Lew (`arXiv:2508.04209v1`, Conj. 1.5); cited open in `arXiv:2607.20910v1` | **PROVED** *(All $r \ge 2$, $k \ge k_0(n,r) = O_r(n)$; moment comparison crosses at $k=n-2$ for $r = 2$)* | [`LewAllDimensions.lean`](./solves/lew-simplicial-high-indices/LewAllDimensions.lean) · [`Proof.lean`](./solves/lew-simplicial-high-indices/Proof.lean)<br>*(3,329 LOC)* | [`verify.py`](./solves/lew-simplicial-high-indices/verify.py) · [`verify_lew_general_r.py`](./solves/lew-simplicial-high-indices/verify_lew_general_r.py) | [`paper.pdf`](./solves/lew-simplicial-high-indices/paper.pdf) · [`Receipt`](./solves/lew-simplicial-high-indices/verification.txt) |
| **2** | **Lew's Conjecture 1.5** ($k = 2$ for all $r \ge 2$ &amp; all $k$ for surfaces)<br>*Universal second-index bound $S_2 \le m + 2r + 1$ and all-index resolution for pseudomanifolds ($d_e \le 2$)* | Alan Lew (`arXiv:2508.04209v1`, Conj. 1.5); open across all $r \ge 2$ | **PROVED** *(Universal $k = 2$ $\forall\,r \ge 2$; all $k \ge 1$ for 2-complexes with max edge degree $\le 2$; $k \ge 1 + e/m$ $\forall\,r \ge 2$)* | [`Proof.lean`](./solves/lew-second-index-and-surfaces/Proof.lean)<br>*(2,187 LOC)* | [`verify.py`](./solves/lew-second-index-and-surfaces/verify.py) | [`paper.pdf`](./solves/lew-second-index-and-surfaces/paper.pdf) · [`Receipt`](./solves/lew-second-index-and-surfaces/verification.txt) |
| **3** | **Lew's Conjecture 1.5** (Triple junctions $d_e \le 3$, all $3$-manifolds $r = 3$, $|V| \le 6$, &amp; equal-link suspensions)<br>*All-index resolution for branching $2$-complexes ($d_e \le 3$), all tetrahedral $3$-pseudomanifolds, and multi-apex suspensions* | Alan Lew (`arXiv:2508.04209v1`, Conj. 1.5) | **PROVED** *(All $k \ge 1$ for 2-complexes with $d_e \le 3$, all $k \ge 1$ for $|V| \le 6$, all $k \ge 1$ for tetrahedral $3$-pseudomanifolds, $2k \ge r+3$ for $r$-pseudomanifolds, and $h$-apex suspensions)* | [`Proof.lean`](./solves/lew-triple-junctions-and-suspensions/Proof.lean)<br>*(4,457 LOC)* | [`verify.py`](./solves/lew-triple-junctions-and-suspensions/verify.py) | [`paper.pdf`](./solves/lew-triple-junctions-and-suspensions/paper.pdf) · [`Receipt`](./solves/lew-triple-junctions-and-suspensions/verification.txt) |
| **4** | **Lew's Conjecture 1.5** (All $r$-pseudomanifolds for $2 \le r \le 15$)<br>*All-index resolution for finite triangulated manifolds &amp; pseudomanifolds ($d_\tau \le 2$) across dimensions $2$ through $15$* | Alan Lew (`arXiv:2508.04209v1`, Conj. 1.5) | **PROVED** *(All $k \ge 1$ across all $2 \le r \le 15$, including all $4$-, $5$-, $7$-, $9$-, $11$-, $13$-, and $15$-manifolds with or without boundary)* | [`Proof.lean`](./solves/lew-pseudomanifolds-through-fifteen/Proof.lean)<br>*(2,534 LOC)* | [`verify.py`](./solves/lew-pseudomanifolds-through-fifteen/verify.py) | [`paper.pdf`](./solves/lew-pseudomanifolds-through-fifteen/paper.pdf) · [`Receipt`](./solves/lew-pseudomanifolds-through-fifteen/verification.txt) |
| **5** | **Pineda Montoya et al. Open Question 7.5** *(Parts 1–3)*<br>*Pairwise-distinct eigenvector coordinates for normalized Laplacians, weighted adjacency matrices, and diverging-tree digraphs* | Pineda Montoya et al. (`arXiv:2611.21979v1`, Open Question 7.5, Nov 2026) | **RESOLVED NEGATIVELY** *(All 3 parts fail $\forall\,w > 0$ on explicit connected graphs; four operator-level refutations)* | [`Proof.lean`](./solves/generically-weighted-eigenvector-coordinates/Proof.lean)<br>*(1,618 LOC)* | [`verify.py`](./solves/generically-weighted-eigenvector-coordinates/verify.py) | [`paper.pdf`](./solves/generically-weighted-eigenvector-coordinates/paper.pdf) · [`Receipt`](./solves/generically-weighted-eigenvector-coordinates/verification.txt) |
| **6** | **Duhamel–Cazenave Conjecture `#239534`**<br>$\mu_2(G) + \operatorname{rk}(A(G)) \le 2m$ *for all connected graphs* | Tristan Cazenave (`arXiv:2611.03879v1`, Featured Open Problem, §7) | **PROVED** *(Universal, $\forall\,n \ge 2$; equality classification in manuscript Proposition 7)* | [`Proof.lean`](./solves/laplacian-adjacency-rank-bound/Proof.lean)<br>*(1,216 LOC)* | [`verify.py`](./solves/laplacian-adjacency-rank-bound/verify.py) | [`paper.pdf`](./solves/laplacian-adjacency-rank-bound/paper.pdf) · [`Receipt`](./solves/laplacian-adjacency-rank-bound/verification.txt) |
| **7** | **Six Spectral Graph Conjectures**<br>`#1053896`, `#2637105`, `#767395`, `#767400`, `#767422`, `#3580` | Duhamel–Cazenave Corpus (`arXiv:2611.03879v1`, `statut = ouverte`) | **DISPROVED** *(6 explicit connected counterexamples)* | [`Proof.lean`](./solves/six-spectral-graph-counterexamples/Proof.lean)<br>*(818 LOC)* | [`verify.py`](./solves/six-spectral-graph-counterexamples/verify.py) | [`paper.pdf`](./solves/six-spectral-graph-counterexamples/paper.pdf) · [`Receipt`](./solves/six-spectral-graph-counterexamples/verification.txt) |
| **8** | **Pinzon et al. Open Question on 1-Joined Path Trees**<br>*Exact structural classification of finite trees formed by chains of one-joined labeled paths* | Pinzon, Pragel, Roberts, Marshall &amp; Strain (`arXiv:2611.34794v1`, Nov 25, 2026) | **CLASSIFIED** *(Necessary &amp; sufficient spine-parity and cut criteria under both strict &amp; singleton-extended conventions; verified across all $5,447$ trees of order $\le 14$)* | [`Proof.lean`](./solves/one-joined-path-trees/Proof.lean)<br>*(611 LOC)* | [`verify.py`](./solves/one-joined-path-trees/verify.py) | [`paper.pdf`](./solves/one-joined-path-trees/paper.pdf) · [`Receipt`](./solves/one-joined-path-trees/verification.txt) |

---

## Paper Showcase

### 1. Universal Moment Bounds and High-Index Resolution of Lew's Higher-Dimensional Brouwer Conjecture
- **Directory:** [`solves/lew-simplicial-high-indices/`](./solves/lew-simplicial-high-indices/) · **Manuscript:** [`paper.pdf`](./solves/lew-simplicial-high-indices/paper.pdf) ([`paper.tex`](./solves/lew-simplicial-high-indices/paper.tex))
- **Main Result:** Establishes the universal rational moment bound $S_k(L_{r-1}^+(X)) - f_r(X) \le \frac{nk((r-1)R+k)}{rR+k}$ for every dimension $r \ge 2$ and $1 \le k \le R = \binom{n-1}{r}$, resolving Lew's Conjecture 1.5 across all high indices $k \ge k_0(n, r) = \frac{2(r-1)}{r}n + O_r(1) = O_r(n)$ (with moment-comparison threshold $k \ge n - 2$, strictness for $k > n - 2$, and unique cone extremizer $v_0 * K_{n-1}$ at $r = 2$).
- **Key Technique:** Exact unsigned-incidence recursion on the fourth-order boundary overlap kernel $K_{tu} = \langle b_t, b_u \rangle^2$ and quadratic contact majorization.

### 2. Universal Second-Index Bound and All-Index Surface Resolution for Lew's Conjecture
- **Directory:** [`solves/lew-second-index-and-surfaces/`](./solves/lew-second-index-and-surfaces/) · **Manuscript:** [`paper.pdf`](./solves/lew-second-index-and-surfaces/paper.pdf) ([`paper.tex`](./solves/lew-second-index-and-surfaces/paper.tex))
- **Main Result:** Proves the universal second-index bound $S_2(\partial_r \partial_r^{\mathsf T}) \le f_r(X) + 2r + 1$ across **all** dimensions $r \ge 2$ and **all** finite simplicial complexes $X$, establishes the general ridge-pair variance criterion $k \ge 1 + e / f_r(X)$ in all dimensions $r \ge 2$, and resolves Lew's Conjecture 1.5 across **all** indices $k \ge 1$ for every $2$-dimensional simplicial complex whose edges each lie in at most two triangles (including every triangulated surface and $2$-pseudomanifold).
- **Key Technique:** Elementary rotated $2$-plane sum-of-squares + Bessel deletion identity (`(s - cp)^2 >= 0`, requiring zero exterior algebra and zero external graph theorems), signed simplex frustration on single-ridge attachments, outside-vertex degree squeezing around a maximum-degree facet to $4e = m^2$, and centered eigenvalue variance.

### 3. Triple Junctions, Tetrahedral 3-Manifolds, and Equal-Link Suspensions for Lew's Conjecture
- **Directory:** [`solves/lew-triple-junctions-and-suspensions/`](./solves/lew-triple-junctions-and-suspensions/) · **Manuscript:** [`paper.pdf`](./solves/lew-triple-junctions-and-suspensions/paper.pdf) ([`paper.tex`](./solves/lew-triple-junctions-and-suspensions/paper.tex))
- **Main Result:** Resolves Lew's Conjecture 1.5 across **all** indices $k \ge 1$ for: (1) every $2$-complex of maximum edge degree $\le 3$ (branching triple-junction complexes of arbitrary support); (2) every $2$-complex on $|\bigcup F| \le 6$ supporting vertices; and (3) every tetrahedral $3$-pseudomanifold ($r = 3$, triangle ridge degree $\le 2$, including all triangulated $3$-manifolds with or without boundary), together with $2k \ge r + 3$ for general $r$-pseudomanifolds and all-dimension preservation under $h$-fold equal-link apex suspensions ($I_h \otimes D^{\mathsf T}D + J_h \otimes I_s$).
- **Key Technique:** Sparse-facet clipped rank-one majorization at $k = 3$, local link-defect inequality $3g + 7\ell \ge 27$ forcing a $K_4$ vertex link in the minimal $(n = 7, m \in \{9, 10, 11\})$ window, Kronecker spectral slot allocation across shifted and unshifted suspension copies, and general $(r+1)m$ ridge-degree summation.

### 4. All-Index Resolution of Lew's Conjecture for Pseudomanifolds Through Dimension Fifteen
- **Directory:** [`solves/lew-pseudomanifolds-through-fifteen/`](./solves/lew-pseudomanifolds-through-fifteen/) · **Manuscript:** [`paper.pdf`](./solves/lew-pseudomanifolds-through-fifteen/paper.pdf) ([`paper.tex`](./solves/lew-pseudomanifolds-through-fifteen/paper.tex))
- **Main Result:** Proves Lew's Conjecture 1.5 across **all** positive indices $k \ge 1$ for every finite $r$-dimensional pseudomanifold (ridge degree at most two, including every finite triangulation of a manifold with or without boundary) across **$2 \le r \le 15$**.
- **Key Technique:** Universal sphere-clique containment (`sphere_clique_triangle`, `sphere_clique_outside`), two-common-neighbors bound $|N(f) \cap N(g)| \le 2$ for nonadjacent facets in arbitrary dimension (`two_common_neighbors`), length-two walk quadratic $E^2 \le m((c-3)E + 2m(m-1))$, coboundary least-eigenvalue reserve $\lambda_{\min}(A) \le 1 - c$ (`simplex_least_mode`), and two-stage clique peeling.

### 5. Negative Resolution of Open Question 7.5 on Eigenvector Coordinates of Generically Weighted Graphs
- **Directory:** [`solves/generically-weighted-eigenvector-coordinates/`](./solves/generically-weighted-eigenvector-coordinates/) · **Manuscript:** [`paper.pdf`](./solves/generically-weighted-eigenvector-coordinates/paper.pdf) ([`paper.tex`](./solves/generically-weighted-eigenvector-coordinates/paper.tex))
- **Main Result:** Resolves all three parts of Open Question 7.5 of Pineda Montoya et al. (`arXiv:2611.21979v1`) in the negative, proving that generic edge-weight coordinate separation fails identically across **every** positive weighting $w \in (0,\infty)^E$ for: (1) symmetric and random-walk normalized Laplacians $\mathcal{L}_\Gamma^{\mathrm{sym}}(w)$ and $\mathcal{L}_\Gamma^{\mathrm{rw}}(w)$ (including everywhere-simple-spectrum tree $P_5$, $2$-connected bipartite $K_{2,3}$, $2$-connected non-bipartite $K_{2,3}+e$, and all connected bipartite graphs at $\lambda = 2$ for $\mathcal{L}^{\mathrm{rw}}$); (2) weighted adjacency matrices $A_\Gamma(w)$; and (3) directed Laplacians $L_{\mathcal{D}}^{\mathrm{in}}(w)$ and $L_{\mathcal{D}}^{\mathrm{out}}(w)$ on digraphs with a spanning diverging tree (the out-star for both operators and digraph sinks with positive indegree for the in-Laplacian).
- **Key Technique:** Unit-eigenvalue kernel bridge $\ker(\mathcal{L}^{\mathrm{sym}}(w) - I) = D_w^{1/2}\ker A_w$, diagonal cofactors at generic corank one and kernel witnesses at all positive weights, arborescence sink localization, and an exact zero-float $\mathbb{Q}$-Krylov 5-stratum classification of all $141$ connected graphs on $3 \le n \le 6$ vertices (`102 + 11 + 1 + 11 + 16 = 141`).

### 6. A Sharp Bound on the Second Laplacian Eigenvalue and Adjacency Rank of Connected Graphs
- **Directory:** [`solves/laplacian-adjacency-rank-bound/`](./solves/laplacian-adjacency-rank-bound/) · **Manuscript:** [`paper.pdf`](./solves/laplacian-adjacency-rank-bound/paper.pdf) ([`paper.tex`](./solves/laplacian-adjacency-rank-bound/paper.tex))
- **Main Result:** Proves Cazenave's featured Open Conjecture `#239534` (`arXiv:2611.03879v1`, §7): $\mu_2(G) + \operatorname{rk}(A(G)) \le 2m$ for every finite simple connected graph $G$ on $n \ge 2$ vertices with $m$ edges, with Proposition 7 of the manuscript classifying equality solely at $K_2$, $K_3$, and $P_4$.
- **Key Technique:** Reduction via $\mu_2(G) \le m$ to nonsingular trees ($m = n - 1$, $\ker A = \{0\}$), constructive strong-induction leaf pruning to extract a perfect-matching involution $p : V \to V$, matched-tree degree-sum bounds $2d_u \le n$ and $2(d_u + d_v) \le n + 4$, Anderson–Morley closure for all even $n \ge 8$, and Courant–Fischer hyperplane witnesses for $n \in \{2, 4, 6\}$.

### 7. Refutations of Six Open Spectral Graph Conjectures via Windmills and Weighted $P_4$-Blowups
- **Directory:** [`solves/six-spectral-graph-counterexamples/`](./solves/six-spectral-graph-counterexamples/) · **Manuscript:** [`paper.pdf`](./solves/six-spectral-graph-counterexamples/paper.pdf) ([`paper.tex`](./solves/six-spectral-graph-counterexamples/paper.tex))
- **Main Result:** Disproves six `ouverte` conjectures in the Duhamel–Cazenave registry (`#1053896`: $\lambda_2 \le \lambda_1 \ln(\operatorname{diam})$; `#2637105`: $\lambda_2 \le \ln(\operatorname{diam})\mu_2$; `#767395`: $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{rad}}$; `#767400`: $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{diam}}$; `#767422`: $\lambda_2 \le \operatorname{diam}^{\operatorname{rk}(A)}$; `#3580`: $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{rk}(A)}$).
- **Key Technique:** Two explicit mechanisms escaping small-order ($n \le 9$) numerical screening: (a) the $13$-vertex windmill $W(7,2)$ with $\operatorname{diam} = 2$, $\lambda_2 = 5$, $\lambda_1 = \frac{5+\sqrt{73}}{2} < 7$, $\mu_2 = 7$, and $\ln 2 < \frac{7}{10}$; and (b) the weighted $P_4$-blowup $B_t = P_4(2t, t, t, 2t)$ on $n = 6t$ vertices fixing $(\operatorname{rk}(A), \operatorname{rad}, \operatorname{diam}) = (4, 2, 3)$ while scaling $\lambda_2(B_t) = t$ across $t \in \{17, 65, 82, 257\}$.

### 8. Classification of Finite Trees Formed by Chains of One-Joined Labeled Paths
- **Directory:** [`solves/one-joined-path-trees/`](./solves/one-joined-path-trees/) · **Manuscript:** [`paper.pdf`](./solves/one-joined-path-trees/paper.pdf) ([`paper.tex`](./solves/one-joined-path-trees/paper.tex))
- **Main Result:** Answers the open classification question of Pinzon, Pragel, Roberts, Marshall, and Strain (`arXiv:2611.34794v1`, Nov 25, 2026) by proving necessary and sufficient spine-arm parity and bridge-cut characterizations for finite trees generated by one-joining labeled paths under both the strict ($n_i \ge 2$) and singleton-extended ($P_1$ permitted) conventions.
- **Key Technique:** Constructive equivalence `Generated ↔ CutDecomposition ↔ SpineCriterion` on finite graphs and Mathlib `SimpleGraph`, pairing/triple grouping around an odd-index bare spine vertex in the strict case, and independent exhaustive verification across all $5,447$ non-isomorphic trees on $1 \le n \le 14$ vertices.

---

## Visual Highlights

### Entry #1 — Universal Moment Bound & Unique Cone Extremizer (`Lew Conjecture 1.5`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/lew-simplicial-high-indices-dark.svg">
    <img alt="Lew Conjecture 1.5 — Excess Spectral Sum Bounds and Unique Cone Extremizer" src="./assets/figures/lew-simplicial-high-indices-light.svg" width="100%">
  </picture>
</p>

### Entry #2 — Universal Second-Index Bound & All-Index Surface Theorem (`Lew Conjecture 1.5`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/lew-k2-surfaces-dark.svg">
    <img alt="Lew Conjecture 1.5 — Universal k=2 Bound and All-Index Surface Resolution" src="./assets/figures/lew-k2-surfaces-light.svg" width="100%">
  </picture>
</p>

### Entry #3 — Triple Junctions ($d_e \le 3$), Tetrahedral 3-Manifolds & Equal-Link Suspensions (`Lew Conjecture 1.5`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/lew-triple-junctions-dark.svg">
    <img alt="Lew Conjecture 1.5 — Triple Junctions, Tetrahedral 3-Manifolds, and Equal-Link Suspensions" src="./assets/figures/lew-triple-junctions-light.svg" width="100%">
  </picture>
</p>

### Entry #4 — All-Index Pseudomanifolds Through Dimension Fifteen (`Lew Conjecture 1.5`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/lew-four-dimensional-manifolds-dark.svg">
    <img alt="Lew Conjecture 1.5 — Pseudomanifolds Through Dimension Fifteen" src="./assets/figures/lew-four-dimensional-manifolds-light.svg" width="100%">
  </picture>
</p>

### Entry #5 — Universal $\forall\,w > 0$ Obstructions & 141-Graph 5-Stratum Census (`arXiv:2611.21979v1` Question 7.5)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/q75-weighted-eigenvectors-dark.svg">
    <img alt="Open Question 7.5 — Universal Counterexamples and 141-Graph 5-Stratum Census" src="./assets/figures/q75-weighted-eigenvectors-light.svg" width="100%">
  </picture>
</p>

### Entry #6 — Nonsingular Tree Spectral Ceiling & Extremal Comb Structure (`#239534`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/laplacian-adjacency-rank-dark.svg">
    <img alt="Conjecture #239534 — Nonsingular Tree Spectral Ceiling and Extremal Matched Comb" src="./assets/figures/laplacian-adjacency-rank-light.svg" width="100%">
  </picture>
</p>

### Entry #7 — Windmill $W(7,2)$ & Weighted $P_4$-Blowup Counterexamples

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/six-spectral-counterexamples-dark.svg">
    <img alt="Six Spectral Graph Counterexamples — Windmill $W(7,2)$ and Weighted P4-Blowup Bt" src="./assets/figures/six-spectral-counterexamples-light.svg" width="100%">
  </picture>
</p>

### Entry #8 — Spine-Parity Classification of 1-Joined Path Trees (`arXiv:2611.34794v1`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/one-joined-path-trees-dark.svg">
    <img alt="Classification of Trees Formed by Chains of One-Joined Labeled Paths" src="./assets/figures/one-joined-path-trees-light.svg" width="100%">
  </picture>
</p>

---

The nine Lean sources contain **16,770 lines**. The [eight-point specification audit](./SPECIFICATION_AUDIT.md) maps each result to its kernel proof, manuscript argument and finite checks.

## Four-Gate Verification Standard

Every entry in this repository is required to clear four independent verification gates before inclusion:

| Gate | Requirement | Enforcement Criterion |
|---|---|---|
| **Gate 1 — Statement Audit** | Line-by-line semantic match against the primary paper or conjecture registry (`arXiv:2508.04209v1`, `arXiv:2611.21979v1`, `arXiv:2611.03879v1`, `SpectralLean/Invariants.lean`), including operator conventions, boundary indexing, eigenvalue ordering, logarithm base, and degenerate edge cases. | Zero weakened hypotheses; exact quantifier and domain parity documented in `verification.txt`. |
| **Gate 2 — Lean 4.33.1 + Mathlib Kernel Build** | End-to-end formalization compiled cleanly under `lake env lean -DwarningAsError=true`. | Exit code `0`; zero `sorry`; zero `admit`; zero compiler or linter warnings. |
| **Gate 3 — Axiom Check** | The harness checks the axiom reports in each source file. The expanded release audit also queried every named declaration. | Depends strictly on `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool` / `Lean.trustCompiler`. |
| **Gate 4 — Independent Exact-Arithmetic Checker** | Standalone Python scripts (`verify*.py`) checking finite families, boundary cases, characteristic polynomials, matrix ranks, Krylov determinants, and algebraic certificates in exact integer, `Fraction`, SymPy, or Sturm-sequence arithmetic. | Exit code `0` with **zero floating-point approximations** in any proof certificate. |

---

## Reproduction

### Quick Verification (Static Hygiene + Full Gate 4 Exact-Arithmetic Suite)

Requires Python 3.10+ with [`sympy`](https://www.sympy.org/) and [`networkx`](https://networkx.org/):

```bash
./scripts/verify_all.sh --python-only
```

### Full End-to-End Verification (Lean 4.33.1 + Mathlib Kernel + Gate 4 Suite)

Point `MATHLIB_PROJECT_DIR` to any Lean `4.33.1` Lake workspace with a built Mathlib cache:

```bash
MATHLIB_PROJECT_DIR=/path/to/mathlib4-workspace ./scripts/verify_all.sh --require-lean
```

---

## Repository Structure

```text
solved-conjectures/
├── README.md
├── LICENSE
├── assets/
│   ├── hero-light.svg
│   ├── hero-dark.svg
│   └── figures/
│       ├── lew-simplicial-high-indices-light.svg
│       ├── lew-simplicial-high-indices-dark.svg
│       ├── lew-k2-surfaces-light.svg
│       ├── lew-k2-surfaces-dark.svg
│       ├── lew-triple-junctions-light.svg
│       ├── lew-triple-junctions-dark.svg
│       ├── lew-four-dimensional-manifolds-light.svg
│       ├── lew-four-dimensional-manifolds-dark.svg
│       ├── q75-weighted-eigenvectors-light.svg
│       ├── q75-weighted-eigenvectors-dark.svg
│       ├── laplacian-adjacency-rank-light.svg
│       ├── laplacian-adjacency-rank-dark.svg
│       ├── six-spectral-counterexamples-light.svg
│       ├── six-spectral-counterexamples-dark.svg
│       ├── one-joined-path-trees-light.svg
│       └── one-joined-path-trees-dark.svg
├── scripts/
│   └── verify_all.sh
└── solves/
    ├── lew-simplicial-high-indices/
    │   ├── paper.tex
    │   ├── paper.pdf
    │   ├── LewAllDimensions.lean
    │   ├── Proof.lean
    │   ├── verify.py
    │   ├── verify_lew_general_r.py
    │   ├── verification.txt
    │   └── README.md
    ├── lew-second-index-and-surfaces/
    │   ├── paper.tex
    │   ├── paper.pdf
    │   ├── Proof.lean
    │   ├── verify.py
    │   ├── verification.txt
    │   └── README.md
    ├── lew-triple-junctions-and-suspensions/
    │   ├── paper.tex
    │   ├── paper.pdf
    │   ├── Proof.lean
    │   ├── verify.py
    │   ├── verification.txt
    │   └── README.md
    ├── lew-pseudomanifolds-through-fifteen/
    │   ├── paper.tex
    │   ├── paper.pdf
    │   ├── Proof.lean
    │   ├── verify.py
    │   ├── verification.txt
    │   └── README.md
    ├── generically-weighted-eigenvector-coordinates/
    │   ├── paper.tex
    │   ├── paper.pdf
    │   ├── Proof.lean
    │   ├── verify.py
    │   ├── census_summary.json
    │   ├── verification.txt
    │   └── README.md
    ├── laplacian-adjacency-rank-bound/
    │   ├── paper.tex
    │   ├── paper.pdf
    │   ├── Proof.lean
    │   ├── verify.py
    │   ├── verification.txt
    │   └── README.md
    ├── six-spectral-graph-counterexamples/
    │   ├── paper.tex
    │   ├── paper.pdf
    │   ├── Proof.lean
    │   ├── verify.py
    │   ├── verification.txt
    │   └── README.md
    └── one-joined-path-trees/
        ├── paper.tex
        ├── paper.pdf
        ├── Proof.lean
        ├── verify.py
        ├── verification.txt
        └── README.md
```

---

## Citation & License

Authored by **Drew Garman** (*Beacon Light · iDirect Ships*, [`https://idirectships.com/beacon-light`](https://idirectships.com/beacon-light)). Released under the [MIT License](./LICENSE).
