# Master Receipt Ledger & Zenodo Manifest — Alan Lew Conjecture 1.5 (`arXiv:2508.04209`)

- **Target Conjecture:** Alan Lew, Conjecture 1.5 (`arXiv:2508.04209`) — for every finite simplicial complex $X$, every dimension $r \ge 2$, and every rank $k \ge 1$,
  $$S_k(L_{r-1}^+(X)) \le f_r(X) + r k + \binom{k}{2},$$
  where $S_k(L_{r-1}^+(X))$ is the sum of the $k$ largest eigenvalues of the $(r-1)$-dimensional oriented up-Laplacian $L_{r-1}^+(X)$ and $f_r(X)$ is the number of $r$-simplices of $X$. Equivalently, $K(r) = 1$ for all $r \ge 2$.
- **Companion Paper #4 (Signless Disproof):** Drew Garman, *A Ten-Facet Counterexample to the Signless Higher-Dimensional Brouwer Bound in Every Dimension $r \ge 2$*, Zenodo DOI [`10.5281/zenodo.24669953`](https://doi.org/10.5281/zenodo.24669953) (explains why signed homological boundary cancellation $\partial_2(\partial\Delta^3) = 0$ is structurally essential).
- **Author:** Drew Garman
- **Release Snapshot:** `v1.0.0` (`2026-11-30` UTC) — **HOLD FOR AUDIT #43 `PASS` BEFORE EXTERNAL UPLOAD**
- **Verification Standard:**
  - **Tier A (Independently Audited / Kernel Verified):** Deterministic zero-float Python + C++17 (`-fsanitize=undefined` / `-O3`) byte-identical verifiers with independent adversarial audit `PASS`, or Lean 4.33.1 kernel verification (`0 sorry`, `-DwarningAsError=true`).
  - **Tier B (Dual Exact-Verifier Checked):** Deterministic zero-float Python + UBSan C++17 byte-identical verifiers (`exit 0`), with independent adversarial audit either completing now (Audit #43 for `MAMA-71`/`MAMA-72`) or scalar-verified / awaiting full adversarial replay (`Audits #38/#41` for `GUS-51`, `MAMA-70`, `REX-45`).

---

## 1. Tier A — Fully Audited & Kernel-Verified Theorems

| # | Pillar / Theorem | Scope | Local Bundle / Source Path | Verifier / SHA-256 Receipt | Audit / Kernel Verdict |
|---|---|---|---|---|---|
| **1** | **Dimension $r = 2$ (Triangles): $K(2) = 1$** | All $k \ge 1$, all finite complexes $X$ | `MAMA-38` ($k=5=20$), `LAB-17` ($k=4=14$), Lean 4 ($k=1,2$), $k=3, \ge 6$ closed | `verify_mama34.py` & `verify_mama34.cpp` (UBSan, `exit 0`), byte-identical `3cf7e4b8...c6899b29` | **Audits #8b & #9 — `PASS`** |
| **2** | **Dimension $r = 3$ (Tetrahedra): $K(3) = 1$** | All $k \ge 1$, all finite complexes $X$ | `MAMA-51/52/54/55`, `GUS-11/27/36`, `LAB-25` (cross-OS Linux replay) | Cross-OS Linux/macOS byte-identical Python + C++17 (`MAMA-55` `6ec22f8c...`, `MAMA-51` `f11dfcaf...` 2,991,379 pairs, `GUS-27` 5,351,142 pairs) | **Audits #10, #18, #19 — `PASS`** |
| **3** | **Dimension $r = 4$ (4-Simplices): $K(4) = 1$** | All $k \ge 1$, all finite complexes $X$ | `MAMA-64` ($k=4,5$), `MAMA-60R` ($k=6..9$), `LAB-39`/`MAMA-58R` ($k \ge 10$) | `MAMA-64`: 7,702 B (`3ccfd399...`); `MAMA-60R`: 21,024 cells (`d409d35d...`); `MAMA-58R`: 5,857 B (`e0e1ac29...`) | **Audits #21, #29, #32 — `PASS`** |
| **4** | **Dimension $r = 5$ Tail: $K(5) \le 7$** | All $k \ge 7$ in $r = 5$ ($U_7^{(5)}=56, U_8^{(5)}=68, U_9^{(5)}=81$) | `verification/mama67_r5_kge7/` | `verification.txt` (2,432 B; 2,373-byte stream): `c2d7397c5582078589535046cb95985d1f0ba851acca583499f702643af4f98a` | **Audit #36 (`MAMA-67`) — `PASS`** |
| **5** | **Universal Ranks $k = 1, 2$ (All $r \ge 2$)** | Every $r \ge 2$, $k \in \{1, 2\}$, cone invariance, vertex-link descent | `verification/lean4_lab46r/` (`LAB-46R`, 43 `.lean` modules, 427 declarations) | `LewVertexLink.lean`: `8fe0606e01940b1803b92d47876bb65d4a43f6e2cc69c7e8b73a249bad58e8fa` | **Lean 4.33.1 Kernel Verified (`0 sorry`, `-DwarningAsError=true`, standard axioms only)** |
| **6** | **Universal Rank $k = 3$ (All $r \ge 2$)** | Every $r \ge 2$, $k = 3$ | `LAB-43R` (2,967 pairs / 702 quads), `REX-35` ($d=4,5,6$), `MAMA-59R`, `REX-30R` | `REX-35`: `55c26679...`; `MAMA-59R`: `976105a3...`; `REX-30R`: `d69b3231...` | **Audits #24 & #25 — `PASS`** |
| **7** | **Universal Rank $k = 4$, Least Dimension $d \ge 6$ Closed** | Excludes all $d \ge 6$ for $k = 4$ (reduces universal $k = 4$ strictly to $r = 5$) | `verification/rex44_k4_d5_9/`, `verification/rex46_k4_final70/`, `verification/rex47_k4_d6_28profiles/` | `REX-47` `verification.txt` (1,007 B, all 28 profiles closed): `7c7cc6d129d8ed001f324f8b231f307b3567adabe145aab92beb08c2c3177d71`; `REX-46`: `21030ea195de3991de93b16a36a1f282f1074794f2b0a2600517e77af03000e1`; `REX-44`: `c4b6f6e4bede7bdae02c6ffa8e1c8355bd0a465d9892415383b9ac1bdbf4bebc` | **Audit #44 (`REX-47`) — `PASS`** |
| **8** | **Universal Codimension $c \le 8$ & $k \ge c - 2$** | Every $r \ge 2$, $n \le r + 9$ at all ranks, and $k \ge c - 2$ | `LAB-40R2` | Byte-identical Python + 4-thread C++17 `-O3` receipts at every stage | **Audit #28 (`LAB-40R2`) — `PASS`** |
| **9** | **Uniform Floor-Free Top Wall: $K(r) \le 2(r+1)$** | Every $r \ge 2$, no dimension floor (uses only $k \le 3$) | `verification/gus49_uniform_2r1/` | `verification.log` (46 tables, 10,695 B matched): `2bd3606f363b0f6551f0c3c5577d88e812640cc8688260fd94714a66afa58231` | **Audit #36 (`GUS-49`) — `PASS`** |
| **10** | **Asymptotic Top Wall Below $1/2$: $\limsup \frac{K(r)}{r+1} \le \frac{2009}{4075} \approx 0.4930$** | Ridge-grouped signed boundary cancellation across all $r \ge 2$ | `verification/mama69_top_wall_0493/` | `profile.tsv`: `1242b017b6a44ff01b5361cb5722c76fc6dd8f658249583044c09ca1238e1d8a` (279-byte Python/UBSan C++17 match + negative perturbation rejected) | **Audit #35 (`MAMA-69`) — `PASS`** |
| **11** | **Linear Cone-Free Bottom Wall ($\theta = 1$, $w \le (2+o(1))k$) & All-Dimension Closure $k \ge 2^{29}$** | Every $r \ge 2$, zero facet minimality; finite widths for $k = 3..10$ (`236,711` profiles) | `REX-34` + `REX-41` + Kothari–Tudose (2026) graph layer | `verify_collision.py` (`exit 0`, 0 survivors), exact additive $+2j$ graph bound ($\frac{1}{2} + \frac{1}{1-c} - \frac{c}{2} = 2$) | **Audits #33 (`REX-41`) & #34 (`REX-34`) — `PASS`** |

---

## 2. Tier B — Dual Exact-Verifier Checked Refinements & Final-Audit Queue

All entries below have exited `0` with byte-identical zero-float Python and UBSan C++17 receipts, and are explicitly labeled as **Tier B** in `main.tex` pending completion of independent adversarial audit.

| Slot | Job | Theorem / Refinement | Local Bundle Path | Exact Receipt SHA-256 | Current Audit Gate |
|---|---|---|---|---|---|
| **B1** | **`MAMA-71`** | Dimension $r = 5$, ranks $k = 5, 6$ closed ($S_5 \le m+35$, $S_6 \le m+45$; $5{,}256$ cells/rank) | `verification/mama71_r5_k5_k6/` | `verification.txt`: `4c08c0ba601c97090f66351044f7243ec94e5b58ce90f79f406c2342fe839905` | **Audit #43 COMPLETING NOW** |
| **B2** | **`MAMA-72`** | Dimension $r = 5$, rank $k = 4$ closed ($S_4 \le m+26$; $5{,}256$ cells) $\implies K(5) = 1$ AND universal $k = 4$ across all $r \ge 2$! | `verification/mama72_r5_k4/` | `verification.txt`: `6b4da4f6c59741bcc5516d4084ef26507aa5b6060380e0dbb3c1a744c1ac6b78` | **Audit #43 COMPLETING NOW** |
| **B3** | **`GUS-51`** | Uniform floor-free $K(r) \le \frac{12}{7}(r+1)$ for every $r \ge 2$ (max $24/14$ at $r=13$; $K(6)\le 11, K(7)\le 12, K(8)\le 12$; 102 tables) | `verification/gus51_uniform_12_7/` | `verification.log` (39,749 B matched): `145c322dda7366e135c5c1910754ca7905e856caa8c9be547ed3e4027ccc900f` | Dual exact-verifier checked (scalar-verified; awaiting full adversarial replay) |
| **B4** | **`MAMA-70`** | Asymptotic top wall $\limsup \frac{K(r)}{r+1} \le \frac{3047601067}{6986940000} \approx 0.436185$; $K(r) \le (r+1)/2$ for $r \ge 980{,}733$; $K(r) \le r+1$ for $r \ge 21{,}790$ | `verification/mama70_top_wall_0436/` | `primary.tsv`: `46cd00350a7ea23217b84d9fd65f377f157d9b9d075fa55318cebfec6b2eb8ef`; `half.tsv`: `c3abcb16a02a80cc91405a8a953fb97b9b4de7a49efc816610bcf060be3a1ee0`; `unit.tsv`: `c86176f6c398e0ad1e443f7cdc1d8531d6e0ac0c092fb956dbae1dfe8b9b729d` | Dual exact-verifier checked (184 B Python/C++17 match; awaiting full adversarial replay) |
| **B5** | **`REX-45`** | All-dimension rank floor $k \ge 5{,}200$ (via `REX-42` $96{,}000 \to$ `REX-43` $8{,}300 \to$ `REX-45` $5{,}200$) & sublinear codimension wall $k \ge \lceil 37\sqrt{c+1}\rceil$ | `verification/rex45_floor_5200/` | `verification.txt`: `d619e94716e66f85f08926d999275d7ce0ee652b83f4a9586d02d0df532c3151` | Dual exact-verifier checked (Audits #38/#41 scalar-verified; full adversarial replay pending) |

---

## 3. Compiled Release Bundle Checksums (`v1.0.0`)

| File | Description | SHA-256 |
|---|---|---|
| `main.tex` | Publication-grade `math.CO` Flagship LaTeX manuscript | `059323c4b232923525f9d49f14bde05f9cc7ce12a20da1fe9a4ec5aa1483b2b0` |
| `main.pdf` | Compiled 10-page PDF (`tectonic main.tex`, zero overfull hboxes) | `b489d877db0d8f96cf85a59b621ef9077c9f4bd4118a78bb84ca80852041ee58` |
| `arxiv-source.tar.gz` | Clean arXiv upload tarball (`main.tex` + `anc/` with all receipts, verifiers, and 43 Lean 4 modules) | `6a0e473872188de2051ad21dd093f082f82d00b97a8d7543b4a86766d5e1ec22` |
