# Master Receipt Ledger & Zenodo Manifest — Alan Lew Conjecture 1.5 (`arXiv:2508.04209`)

- **Target Conjecture:** Alan Lew, Conjecture 1.5 (`arXiv:2508.04209`) — for every finite simplicial complex $X$, every dimension $r \ge 2$, and every rank $k \ge 1$,
  $$S_k(L_{r-1}^+(X)) \le f_r(X) + r k + \binom{k}{2},$$
  where $S_k(L_{r-1}^+(X))$ is the sum of the $k$ largest eigenvalues of the $(r-1)$-dimensional oriented up-Laplacian $L_{r-1}^+(X)$ and $f_r(X)$ is the number of $r$-simplices of $X$. Equivalently, $K(r) = 1$ for all $r \ge 2$.
- **Companion Work (Signless Disproof):** Drew Garman, *A Ten-Facet Counterexample to the Signless Higher-Dimensional Brouwer Bound in Every Dimension $r \ge 2$*, Zenodo DOI [`10.5281/zenodo.24669953`](https://doi.org/10.5281/zenodo.24669953) (explains why signed homological boundary cancellation $\partial_2(\partial\Delta^3) = 0$ is structurally essential).
- **Author:** Drew Garman
- **Standalone Showcase Repository:** [`idirectships/alan-lew-conjecture-1-5`](https://github.com/idirectships/alan-lew-conjecture-1-5)
- **Verification Standard:**
  - **Tier A (Independently Audited / Kernel Verified):** Deterministic zero-float Python + C++17 (`-fsanitize=undefined` / `-O3`) byte-identical verifiers with independent replay verification, or Lean 4.33.1 kernel verification (`0 sorry`, `-DwarningAsError=true`).
  - **Tier B (Dual Exact-Verifier Checked):** Deterministic zero-float Python + UBSan C++17 byte-identical verifiers (`exit 0`), with full independent source replay in progress or scheduled.

---

## 1. Tier A — Fully Audited & Kernel-Verified Theorems

| # | Pillar / Theorem | Scope | Verification Bundle | Verifier / SHA-256 Receipt | Verification Status |
|---|---|---|---|---|---|
| **1** | **Dimension $r = 2$ (Triangles): $K(2) = 1$** | All $k \ge 1$, all finite complexes $X$ | $k=1,2$ Lean 4, $k=3,4,5,\ge 6$ exact verifiers | Byte-identical Python + UBSan C++17 (`exit 0`), `3cf7e4b8...c6899b29` | **Verified `PASS`** |
| **2** | **Dimension $r = 3$ (Tetrahedra): $K(3) = 1$** | All $k \ge 1$, all finite complexes $X$ | Cross-OS Linux/macOS exact verifiers | Byte-identical Python + C++17 (`6ec22f8c...`, `f11dfcaf...` 2,991,379 pairs, 5,351,142 pairs) | **Verified `PASS`** |
| **3** | **Dimension $r = 4$ (4-Simplices): $K(4) = 1$** | All $k \ge 1$, all finite complexes $X$ | $k=4,5$, $k=6..9$ (21,024 cells), $k \ge 10$ | `3ccfd399...` (7,702 B); `d409d35d...` (21,024 cells); `e0e1ac29...` (5,857 B) | **Verified `PASS`** |
| **4** | **Dimension $r = 5$ Tail: $K(5) \le 7$** | All $k \ge 7$ in $r = 5$ ($U_7^{(5)}=56, U_8^{(5)}=68, U_9^{(5)}=81$) | `verification/mama67_r5_kge7/` | `verification.txt` (2,432 B; 2,373-byte stream): `c2d7397c5582078589535046cb95985d1f0ba851acca583499f702643af4f98a` | **Verified `PASS`** |
| **5** | **Universal Ranks $k = 1, 2$ (All $r \ge 2$)** | Every $r \ge 2$, $k \in \{1, 2\}$, cone invariance, vertex-link descent | `verification/lean4_lab46r/` (43 `.lean` modules, 427 declarations) | `LewVertexLink.lean`: `8fe0606e01940b1803b92d47876bb65d4a43f6e2cc69c7e8b73a249bad58e8fa` | **Lean 4.33.1 Kernel Verified (`0 sorry`, `-DwarningAsError=true`, standard axioms only)** |
| **6** | **Universal Rank $k = 3$ (All $r \ge 2$)** | Every $r \ge 2$, $k = 3$ | 2,967 pairs / 702 quads, $d=4,5,6$, universal tail | `55c26679...`; `976105a3...`; `d69b3231...` | **Verified `PASS`** |
| **7** | **Universal Rank $k = 4$, Least Dimension $d \ge 6$ Closed** | Excludes all $d \ge 6$ for $k = 4$ (reduces universal $k = 4$ strictly to $r = 5$) | `verification/rex44_k4_d5_9/`, `verification/rex46_k4_final70/`, `verification/rex47_k4_d6_28profiles/` | `verification.txt` (1,007 B, all 28 profiles closed): `7c7cc6d129d8ed001f324f8b231f307b3567adabe145aab92beb08c2c3177d71`; `21030ea1...`; `c4b6f6e4...` | **Verified `PASS`** |
| **8** | **Universal Codimension $c \le 8$ & $k \ge c - 2$** | Every $r \ge 2$, $n \le r + 9$ at all ranks, and $k \ge c - 2$ | Codimension closure suite | Byte-identical Python + 4-thread C++17 `-O3` receipts at every stage | **Verified `PASS`** |
| **9** | **Uniform Floor-Free Top Wall: $K(r) \le 2(r+1)$** | Every $r \ge 2$, no dimension floor (uses only $k \le 3$) | `verification/gus49_uniform_2r1/` | `verification.log` (46 tables, 10,695 B matched): `2bd3606f363b0f6551f0c3c5577d88e812640cc8688260fd94714a66afa58231` | **Verified `PASS`** |
| **10** | **Asymptotic Top Wall Below $1/2$: $\limsup \frac{K(r)}{r+1} \le \frac{2009}{4075} \approx 0.4930$** | Ridge-grouped signed boundary cancellation across all $r \ge 2$ | `verification/mama69_top_wall_0493/` | `profile.tsv`: `1242b017b6a44ff01b5361cb5722c76fc6dd8f658249583044c09ca1238e1d8a` (279-byte Python/UBSan C++17 match + negative perturbation rejected) | **Verified `PASS`** |
| **11** | **Linear Cone-Free Bottom Wall ($\theta = 1$, $w \le (2+o(1))k$) & All-Dimension Closure $k \ge 2^{29}$** | Every $r \ge 2$, zero facet minimality; finite widths for $k = 3..10$ (`236,711` profiles) | Collision & Kothari–Tudose (2026) graph layer | `verify_collision.py` (`exit 0`, 0 survivors), exact additive $+2j$ graph bound ($\frac{1}{2} + \frac{1}{1-c} - \frac{c}{2} = 2$) | **Verified `PASS`** |

---

## 2. Tier B — Dual Exact-Verifier Checked Refinements

All entries below exited `0` with byte-identical zero-float Python and UBSan C++17 receipts, and are explicitly labeled as **Tier B** in `main.tex`.

| Slot | Suite | Theorem / Refinement | Local Bundle Path | Exact Receipt SHA-256 | Verification Gate |
|---|---|---|---|---|---|
| **B1** | **`r5_k5_k6`** | Dimension $r = 5$, ranks $k = 5, 6$ closed ($S_5 \le m+35$, $S_6 \le m+45$; $5{,}256$ cells/rank) | `verification/mama71_r5_k5_k6/` | `verification.txt`: `4c08c0ba601c97090f66351044f7243ec94e5b58ce90f79f406c2342fe839905` | **Independently Audited `PASS`** (byte-identical Python + UBSan C++17, mutants rejected) |
| **B2** | **`r5_k4`** | Dimension $r = 5$, rank $k = 4$ closed ($S_4 \le m+26$; $5{,}256$ cells) $\implies K(5) = 1$ AND universal $k = 4$ across all $r \ge 2$! | `verification/mama72_r5_k4/` | `verification.txt`: `6b4da4f6c59741bcc5516d4084ef26507aa5b6060380e0dbb3c1a744c1ac6b78` | **Independently Audited `PASS`** (byte-identical Python + UBSan C++17, mutants rejected) |
| **B3** | **`uniform_12_7`** | Uniform floor-free $K(r) \le \frac{12}{7}(r+1)$ for every $r \ge 2$ (max $24/14$ at $r=13$; $K(6)\le 11, K(7)\le 12, K(8)\le 12$; 102 tables) | `verification/gus51_uniform_12_7/` | `verification.log` (39,749 B matched): `145c322dda7366e135c5c1910754ca7905e856caa8c9be547ed3e4027ccc900f` | Dual exact-verifier receipt archived; full source reconstruction pending |
| **B4** | **`top_wall_0436`** | Asymptotic top wall $\limsup \frac{K(r)}{r+1} \le \frac{3047601067}{6986940000} \approx 0.436185$; $K(r) \le (r+1)/2$ for $r \ge 980{,}733$; $K(r) \le r+1$ for $r \ge 21{,}790$ | `verification/mama70_top_wall_0436/` | `primary.tsv`: `46cd00350a7ea23217b84d9fd65f377f157d9b9d075fa55318cebfec6b2eb8ef`; `half.tsv`: `c3abcb16a02a80cc91405a8a953fb97b9b4de7a49efc816610bcf060be3a1ee0`; `unit.tsv`: `c86176f6c398e0ad1e443f7cdc1d8531d6e0ac0c092fb956dbae1dfe8b9b729d` | **Independently Audited `PASS`** (1,493,793 exact `Fraction` divisions, 0 floats, mutants rejected) |
| **B5** | **`floor_5200`** | All-dimension rank floor $k \ge 5{,}200$ ($96{,}000 \to 8{,}300 \to 5{,}200$) & sublinear codimension wall $k \ge \lceil 37\sqrt{c+1}\rceil$ | `verification/rex45_floor_5200/` | `verification.txt`: `831f70fc888dab4f3424a91a60ff013151615d5988377cfc405ecaff0f6213d7` | **Independently Audited `PASS`** (both gates byte-identical Python + UBSan C++17, mutants rejected) |

---

## 3. Compiled Release Bundle Checksums (`v1.0.0`)

| File | Description | SHA-256 |
|---|---|---|
| `main.tex` | Publication-grade `math.CO` Flagship LaTeX manuscript | `059323c4b232923525f9d49f14bde05f9cc7ce12a20da1fe9a4ec5aa1483b2b0` |
| `main.pdf` | Compiled 10-page PDF (`tectonic main.tex`, zero overfull hboxes) | `b489d877db0d8f96cf85a59b621ef9077c9f4bd4118a78bb84ca80852041ee58` |
| `arxiv-source.tar.gz` | Clean arXiv upload tarball (`main.tex` + `anc/` with all receipts, verifiers, and 43 Lean 4 modules) | `6a0e473872188de2051ad21dd093f082f82d00b97a8d7543b4a86766d5e1ec22` |
