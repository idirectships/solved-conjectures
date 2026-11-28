# Negative Resolution of Open Question 7.5 (`arXiv:2611.21979v1`)

**Author:** Drew Garman  
**Affiliation:** Beacon Light · iDirect Ships (`https://drewgarman.dev` · `https://idirectships.com/beacon-light`)  
**Date:** November 28, 2026  
**Target Problem:** Open Question 7.5 (all three parts) in S. Pineda Montoya, E. Gallego González, J. Porras Barrera, and J. H. Rúa Muñoz, *"Laplacian eigenvectors of generically weighted graphs have pairwise distinct coordinates"*, [`arXiv:2611.21979v1`](https://arxiv.org/abs/2611.21979v1) [math.CO], November 16, 2026.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/q75-weighted-eigenvectors-dark.svg">
    <img alt="Negative Resolution of Open Question 7.5 — Universal Counterexamples and 141-Graph 5-Stratum Census" src="../../assets/figures/q75-weighted-eigenvectors-light.svg" width="100%">
  </picture>
</p>

---

## Summary of Main Results

Pineda Montoya et al. (`arXiv:2611.21979v1`, Theorem 1.2) proved that for every connected graph $\Gamma = (V, E)$ on $n \ge 2$ vertices, generic positive edge weights $w \in (0, \infty)^E$ are *separating* for the combinatorial Laplacian $L_\Gamma(w) = D_\Gamma(w) - A_\Gamma(w)$: `(S1)` all $n$ eigenvalues are simple, `(S2)` no eigenvector has a zero coordinate, and `(S3)` every nonconstant eigenvector has pairwise distinct coordinates. Question 7.5 asks whether the analogues of Theorem 1.2 hold for **(1) normalized Laplacians**, **(2) adjacency matrices with fixed support**, and **(3) directed graphs with a spanning diverging tree** (where simple spectrum is generic by Poignard–Pereira–Pade, *SIAM J. Appl. Math.* 78(1), 2018, Theorem 6.6).

We resolve **all three parts of Question 7.5 in the negative**, showing that on explicit connected graphs (including trees with everywhere-simple spectrum, $2$-connected bipartite graphs, $2$-connected non-bipartite graphs, and directed stars), the separating property fails **identically for every positive weighting $w \in (0, \infty)^E$** for the symmetric and random-walk normalized Laplacians, symmetric adjacency and the row-sum directed in-Laplacian. The directed comparison also treats the out-Laplacian.

1. **Part (1) — Normalized Laplacians ($\mathcal{L}_\Gamma^{\mathrm{sym}}(w) = I - D_w^{-1/2} A_w D_w^{-1/2}$ and $\mathcal{L}_\Gamma^{\mathrm{rw}}(w) = I - D_w^{-1} A_w$):**
   - **Unit-Eigenvalue Kernel Bridge:** $\ker(\mathcal{L}_\Gamma^{\mathrm{rw}}(w) - I) = \ker A_\Gamma(w)$ and $\ker(\mathcal{L}_\Gamma^{\mathrm{sym}}(w) - I) = D_w^{1/2}\ker A_\Gamma(w)$. The diagonal scaling preserves zero coordinates. The symmetric vector $u=D_w^{1/2}f$ is orthogonal to $D_w^{1/2}\mathbf{1}$, and $d_w^{\mathsf T} f=0$ for the random-walk vector.
   - **Universal Bipartite Obstruction for $\mathcal{L}_\Gamma^{\mathrm{rw}}(w)$:** On *every* connected bipartite graph ($n \ge 3$), $\mathcal{L}_\Gamma^{\mathrm{rw}}(w)\chi = 2\chi$ for the bipartition sign vector $\chi \in \{\pm 1\}^V$, repeating $+1$ or $-1$ on $\ge \lceil n/2 \rceil \ge 2$ vertices for all $w > 0$.
   - **Counterexamples ($\forall w > 0$):**
     - $K_{1,3}$ ($n = 4$): $\lambda = 1$ has multiplicity $2$ for all $w \in (0,\infty)^3$ (`(S1)` fails identically).
     - $P_5$ ($n = 5$, tree): Simple spectrum `(S1)` holds for **every** $w \in (0,\infty)^4$, yet the unique $\lambda = 1$ eigenline is nonconstant and satisfies $v_1 = v_3 = 0$ identically (`(S2)` and `(S3)` fail everywhere).
     - $K_{2,3}$ ($n = 5$, $2$-connected bipartite) & $K_{2,3}+e = K_2 \vee \overline{K_3}$ ($n = 5$, $2$-connected **non-bipartite**): Simple spectrum holds generically, yet for **all** positive weights $w$, either `(S1)` fails ($\operatorname{rank} B = 1$) or the $\lambda = 1$ eigenline is nonconstant with $v_0 = v_1 = 0$ ($\operatorname{rank} B = 2$).

2. **Part (2) — Weighted Adjacency Matrices ($A_\Gamma(w)$):**
   - Fails identically across all $w \in (0,\infty)^E$ on the same families ($K_{1,3}$, $P_5$, $2$-connected $K_{2,3}$, and $2$-connected non-bipartite $K_{2,3}+e$) via forced zero coordinates in $\ker A_\Gamma(w)$.

3. **Part (3) — Directed Graphs with a Spanning Diverging Tree ($L^{\mathrm{in}}_{\mathcal{D}}(w)$ and $L^{\mathrm{out}}_{\mathcal{D}}(w)$):**
   - **General Sink Obstruction:** Every sink vertex $s$ ($d^+(s) = 0, d^-(s) \ge 1$) in a digraph on $n \ge 3$ vertices—including each non-root leaf when the digraph itself is an out-tree—satisfies $L^{\mathrm{in}}_{\mathcal{D}}(w) e_s = d_w^-(s) e_s$ with $n - 1 \ge 2$ zero entries.
   - **Diverging Star $S_3^+$ ($0 \to \{1, 2, 3\}$, $n = 4$):** For all pairwise distinct $a, b, c > 0$, $L^{\mathrm{in}}_{S_3^+}(a,b,c)$ has simple spectrum $\{0, a, b, c\}$, yet *every* nonconstant right eigenvector has $3$ zero coordinates and each left mode at a nonzero eigenvalue is orthogonal to $\mathbf{1}$ and has two zero coordinates. The left zero mode is supported at the root. Under $L^{\mathrm{out}}$, $S_3^+$ has a $3$-dimensional kernel for all $a, b, c > 0$, while $L^{\mathrm{out}}_{S_3^-}(a,b,c) = L^{\mathrm{in}}_{S_3^+}(a,b,c)$.

4. **Exact 5-Stratum Classification ($3 \le n \le 6$, 141 Connected Graphs):**
   - Zero-floating-point SymPy symbolic nullspaces + exact $\mathbb{Q}$-Krylov determinants classify all $141$ connected graphs on $3 \le n \le 6$ vertices into five exact strata (`102 + 11 + 1 + 11 + 16 = 141`), showing that generic nonsingularity $\det A_\Gamma(w) \not\equiv 0$ is necessary and sufficient on $n \le 6$ for $A_\Gamma(w)$ and $\mathcal{L}_\Gamma^{\mathrm{sym}}(w)$ (`113 / 113` pass), and together with non-bipartiteness for $\mathcal{L}_\Gamma^{\mathrm{rw}}(w)$ (`102 / 102` pass).

   - On each of the eleven Stratum IV supports, consecutive prime weights give square-free characteristic polynomials for $A_w$ and $D_w^{-1}A_w$. At generic corank one the diagonal cofactors of $A_w$ identify the forced-zero coordinates. The manuscript extends these zeros to a kernel witness at every positive specialization by compactness.

---

## Bundle Contents & 4-Gate Verification

| File | Description |
|---|---|
| [`Proof.lean`](./Proof.lean) | 1,618-line Lean 4.33.1 + Mathlib formalization of all three negative resolutions and universal `∀ w > 0` obstructions (31 public theorems and five public lemmas, `exit 0` under `-DwarningAsError=true`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`). |
| [`verify.py`](./verify.py) | Standalone exact-arithmetic SymPy + `Fraction` verification script (symbolic counterexamples, exact 141-graph $\mathbb{Q}$-Krylov census, and 26 root choices on unlabeled trees; zero floating point). |
| [`census_summary.json`](./census_summary.json) | Machine-readable exact 5-stratum census output across all 141 connected graphs ($3 \le n \le 6$) and 26 root choices on unlabeled trees. |
| [`verification.txt`](./verification.txt) | Captured deterministic verification output from `python3 verify.py` (`EXIT 0`). |
| [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) | 6-page academic manuscript (AMS `amsart`, zero TeX warnings/errors). |
| [`q75-weighted-eigenvectors-light.svg`](../../assets/figures/q75-weighted-eigenvectors-light.svg) | Publication figure (light theme): universal counterexamples & 141-graph 5-stratum census. |
| [`q75-weighted-eigenvectors-dark.svg`](../../assets/figures/q75-weighted-eigenvectors-dark.svg) | Publication figure (dark theme): universal counterexamples & 141-graph 5-stratum census. |

### Reproduction Commands

```bash
# Gate 2 & Gate 3: Lean 4.33.1 + Mathlib kernel & axiom verification
lake env lean -DwarningAsError=true solves/generically-weighted-eigenvector-coordinates/Proof.lean

# Gate 4: Standalone exact symbolic + rational verification & manuscript build
python3 solves/generically-weighted-eigenvector-coordinates/verify.py
cd solves/generically-weighted-eigenvector-coordinates && tectonic paper.tex
```
