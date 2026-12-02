# Six-Polytope Borsuk & Distance-Laplacian Verification ($E_6 \to E_7 \to E_8$ and 600-Cell)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `52A37` (Other problems of combinatorial convexity), `05C50` (Graphs and linear algebra), `52B11` ($n$-dimensional polytopes), `68V20` (Formalization of mathematics)
- **Manuscript:** [`main.pdf`](./main.pdf) · [`main.tex`](./main.tex)
- **Exact Python Verifier:** [`verify_polytope_spectra.py`](./verify_polytope_spectra.py)
- **Lean 4.33.1 / 4.35.0 Modules (`1,855` LOC total, `0 sorry`, `0 native_decide`, standard axioms only):**
  - [`BorsukDistLap.lean`](./BorsukDistLap.lean) (`36` LOC, `5` theorems) — 24-cell distance-Laplacian certificate
  - [`BorsukPolytopesRound6.lean`](./BorsukPolytopesRound6.lean) (`326` LOC, `28` declarations) — 5-demicube, Schläfli $2_{21}$ ($E_6$), and 600-cell exact $\mathbb{Z}[\sqrt{5}]$ certificates
  - [`BorsukGossetE7E8.lean`](./BorsukGossetE7E8.lean) (`333` LOC, `29` theorems and `9` helper lemmas) — Gosset $3_{21}$ ($E_7$) and Gosset $4_{21}$ ($E_8$) all-rank Brouwer and antipodal Borsuk certificates
  - [`BorsukPhase2.lean`](./BorsukPhase2.lean) (`1,160` LOC, `44` theorems/lemmas, Lean `v4.35.0`) — Parametric infinite families $D_n$ ($n \ge 4$), hypercubes $Q_n$ ($n \ge 2$), halved cubes / odd demicubes $h\gamma_n$ ($n \ge 4$), Johnson graphs $J(n, 2)$ ($n \ge 4$), the 600-vertex 120-cell ($D_g = 15$, Kirchhoff index $7821350755/51359$, cubic-slack theorem), and tightened near-Jung contact-simplex thresholds for $d \in \{4, 5, 6\}$ ($r_0(4) = 3843/10000 < 123/320$, $r_0(5) = 4077/10000 < 51/125$, $r_0(6) = 2123/5000 < 17/40$)

## Summary of the Six-Polytope Verification

This bundle completes the $E_6 \to E_7 \to E_8$ Gosset exceptional sequence alongside the 24-cell, 5-demicube, and 600-cell, establishing both explicit Borsuk diameter partitions and strict all-rank Distance-Laplacian Brouwer inequalities $U_r < W + \binom{r+2}{3}$ across every rank $1 \le r \le N$:

| Polytope | Sphere | Vertices $N$ | Wiener Index $W$ | Minimum Brouwer Slack | Attaining Rank $r$ | Borsuk Partition |
|---|---|---:|---:|---:|---|---|
| **24-cell** | $S^3$ | `24` | `468` | `244` | $r = 8$ | Antipodal 2-coloring ($R^2 = 1/4$) |
| **5-demicube** | $S^4$ | `16` | `160` | `75` | $r = 5$ | 4-coloring barycenter cover ($R^2 = 5/16 \to 1/5$) |
| **Schläfli $2_{21}$ ($E_6$)** | $S^5$ | `27` | `486` | `282` | $r \in \{7, 8\}$ | 6-coloring barycenter cover ($R^2 = 1/3 \to 5/24$) |
| **Gosset $3_{21}$ ($E_7$)** | $S^6$ | `56` | `2,352` | `1,624` | $r = 12$ | Antipodal 2-coloring ($R^2 = 1/4$, ratio $2/3 < 1$) |
| **Gosset $4_{21}$ ($E_8$)** | $S^7$ | `240` | `50,760` | `42,548` | $r = 28$ | Antipodal 2-coloring ($R^2 = 1/4$, ratio $3/4 < 1$) |
| **600-cell** | $S^3$ | `120` | `20,100` | $14{,}343 - 12\sqrt{5}$ | $r = 25$ | Antipodal 2-coloring ($R^2 = 1/4$) |

### Phase 2 Parametric Families, 120-Cell, & Tightened $d \in \{4, 5, 6\}$ Thresholds (`BorsukPhase2.lean`)

`BorsukPhase2.lean` extends the six-polytope verification in Lean `v4.35.0` with:
- **Tightened Contact-Simplex Thresholds ($d = 4, 5, 6$):** Kernel-checked `Cert.Valid` inequalities at $r_0(4) = 3843/10000 < 123/320$, $r_0(5) = 4077/10000 < 51/125$, and $r_0(6) = 2123/5000 < 17/40$ with covering radius $c = 24999/100000 < 1/4$.
- **Parametric Infinite Families:** Spectral trace/Frobenius consistency and cubic-slack bounds $r \cdot M < W + \binom{r+2}{3}$ for the root polytopes $D_n$ ($n \ge 4$), hypercubes $Q_n$ ($n \ge 2$, with exact base cases $Q_2, Q_3$), halved cubes / odd demicubes $h\gamma_n$ ($n \ge 4$, including exact coordinate barycenter ratio $(n-2)/(4(n-1)) < 1/4$ for odd $n \ge 5$), and Johnson graphs $J(n, 2)$ ($n \ge 4$, with $J(4,2)$ octahedron base case), plus closed-form Kirchhoff checks.
- **600-Vertex 120-Cell ($D_g = 15$):** Shell, transmission, Wiener, distance-Laplacian trace/Frobenius consistency, adjacency spectral moments ($k = 0..4$), rational Kirchhoff index `7821350755 / 51359`, strict top-eigenvalue bound $4679 + z < 5504$, and composed cubic-slack theorem `top_eigenvalue_cubic_slack_from_root`.

### Scope (Unconditional vs. Conditional)

- **Unconditional:** All six finite-polytope Borsuk ball covers and antipodal partitions, the exact distance-Laplacian spectra (including the $E_8$ quotient $\mathrm{srg}(120, 56, 28, 24)$ and the 600-cell exact $\mathbb{Z}[x]$ characteristic polynomial), Huang's sufficient order threshold $\lceil 4(D_g + 1)^3 / 9 \rceil = 29$ for $D_g = 3$, and the strict all-rank Distance-Laplacian Brouwer bounds $U_r < W + \binom{r+2}{3}$.
- **Conditional:** The general $(d+1)$-ball cover theorem for arbitrary bounded diameter-1 sets in $\mathbb{R}^d$ ($d \in \{4, 5, 6\}$) is conditional on the near-Jung circumradius lower bounds $R^2 \ge 123/320$ ($d=4$), $R^2 \ge 51/125$ ($d=5$), and $R^2 \ge 17/40$ ($d=6$).

## Reproduction

### Exact Python Verification

```bash
python3 verify_polytope_spectra.py
```

### Lean 4.33.1 / 4.35.0 Kernel Verification

From any Lean 4.33.1 / 4.35.0 Lake workspace with Mathlib:

```bash
lake env lean -DwarningAsError=true BorsukDistLap.lean
lake env lean -DwarningAsError=true BorsukPolytopesRound6.lean
lake env lean -DwarningAsError=true BorsukGossetE7E8.lean
lake env lean -DwarningAsError=true BorsukPhase2.lean
```

- **Companion Hub:** [BeaconLight-Research/beaconlight-lean4-preprints-2027](https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027) (`2027-05-borsuk-distlap-polytopes/`)
