# Upload-Ready Bundle — Sharp Partial Eigenvalue Sum Bounds for Higher-Dimensional Up-Laplacians (`math.CO`, `v1.0.0`)

> **Status:** 100% turnkey local bundle (no external uploads performed — **HOLDING for Audit #43 `PASS` on `MAMA-71`/`MAMA-72`** before arXiv/Zenodo/GitHub release). `main.pdf` compiles cleanly (10 pages, zero overfull hboxes, `tectonic main.tex`), `arxiv-source.tar.gz` is packed with `main.tex` + `anc/` (960 KB uncompressed verification bundle containing exact Python/C++17 verifiers, receipts, reports, and all 43 Lean 4.33.1 `.lean` source modules — zero `.olean`/`.lake` build artifacts), and `main.tex` contains zero local paths or AI attribution trailers.

---

## 1. arXiv Submission (Ready to Paste)

- **Upload File:** `arxiv-source.tar.gz` (contains `main.tex` at root + `anc/` with `mama67_r5_kge7/`, `mama71_r5_k5_k6/`, `mama72_r5_k4/`, `rex44_k4_d5_9/`, `rex46_k4_final70/`, `rex47_k4_d6_28profiles/`, `mama69_top_wall_0493/`, `mama70_top_wall_0436/`, `gus49_uniform_2r1/`, `gus51_uniform_12_7/`, `rex45_floor_5200/`, and `lean4_lab46r/`)
- **Primary Category:** `math.CO` (Combinatorics)
- **MSC 2020 Classes:** `05C50` (primary), `05E45` (primary), `55U10` (secondary), `15A42` (secondary)
- **Author:** `Drew Garman`

### Title
```text
Sharp Partial Eigenvalue Sum Bounds for Higher-Dimensional Up-Laplacians: Complete Resolution for r in {2,3,4,5}, Universal Low and High Ranks, and Sub-Half Linear Cutoffs
```

### Abstract
```text
Let $X$ be a finite simplicial complex with $f_r(X)$ facets of dimension $r \ge 1$, and let $L_{r-1}^+(X) = \partial_r \partial_r^T$ be its $(r-1)$-dimensional oriented up-Laplacian. Conjecture 1.5 of Alan Lew (arXiv:2508.04209) asserts that for every dimension $r \ge 2$ and every integer $k \ge 1$, the sum $S_k(L_{r-1}^+(X))$ of the $k$ largest eigenvalues of $L_{r-1}^+(X)$ satisfies $S_k(L_{r-1}^+(X)) \le f_r(X) + rk + \binom{k}{2}$. We establish a comprehensive suite of unconditional theorems toward this conjecture, backed by deterministic zero-float Python and UBSan C++17 exact-arithmetic verifiers producing byte-identical receipts and a 0-sorry Lean 4.33.1 formalization of the foundational reductions (43 modules, 427 declarations, -DwarningAsError=true, standard axioms only): (i) Complete resolution of four dimensions: Conjecture 1.5 holds unconditionally for all finite complexes and all ranks $k \ge 1$ in dimensions $r \in \{2,3,4,5\}$, i.e., $K(2)=K(3)=K(4)=K(5)=1$; (ii) Complete resolution of four universal ranks and low codimension: for every $r \ge 2$, the conjecture holds unconditionally for $k \in \{1,2,3,4\}$, for codimension $c = n - r - 1 \le 8$, and whenever $k \ge c - 2$; (iii) Uniform floor-free and sub-half asymptotic top walls: $K(r) \le 2(r+1)$ for all $r \ge 2$ (sharpened via exact verification to $K(r) \le \frac{12}{7}(r+1)$, with $K(6)\le 11$ and $K(7), K(8) \le 12$) and $\limsup_{r\to\infty} K(r)/(r+1) \le 2009/4075 \approx 0.4930 < 1/2$ (sharpened via exact verification to $3047601067/6986940000 \approx 0.4362$, with $K(r) \le (r+1)/2$ for $r \ge 980,733$ and $K(r) \le r+1$ for $r \ge 21,790$); (iv) Linear cone-free bottom wall and all-dimension high-rank closure: every cone-free witness satisfies $w \le (2+o(1))k$ ($\theta = 1$), and Conjecture 1.5 holds unconditionally in every dimension $r \ge 2$ for every rank $k \ge 2^{29}$ without facet-minimality assumptions (sharpened via exact exterior-occupation verifiers to $k \ge 5,200$ and $k \ge \lceil 37\sqrt{c+1}\rceil$). We explicitly distinguish independently audited theorems from exact-verifier-checked refinements awaiting final independent audit, and contrast our results with our companion disproof of the signless analogue at 10 facets and rank $k=2$ in every dimension $r \ge 2$ (DOI: 10.5281/zenodo.24669953).
```

### Comments
```text
10 pages, 2 tables; includes Lean 4.33.1 formalization (43 modules, 427 declarations, 0 sorry) and independent exact-arithmetic Python + UBSan C++17 verification receipts and scripts in anc/.
```

---

## 2. Zenodo Deposit Metadata

- **Files to Upload (after Audit #43 `PASS`):** `main.pdf`, `main.tex`, `arxiv-source.tar.gz`, `MASTER_RECEIPT_LEDGER.md`, and `verification/`
- **Resource Type:** Publication / Preprint
- **Title:** `Sharp Partial Eigenvalue Sum Bounds for Higher-Dimensional Up-Laplacians: Complete Resolution for r in {2,3,4,5}, Universal Low and High Ranks, and Sub-Half Linear Cutoffs`
- **Creator:** `Garman, Drew`
- **Publication Date:** `2026-11-30`
- **Version:** `1.0.0`
- **License:** `CC-BY-4.0` (manuscript & reports) / `MIT` (Lean 4 & verification code)
- **Keywords:** `simplicial complex`, `up-Laplacian`, `eigenvalue partial sums`, `Alan Lew Conjecture 1.5`, `Brouwer conjecture`, `Lean 4`, `computer-assisted proof`, `math.CO`, `05C50`, `05E45`
- **Related Identifiers:**
  - `cites` `https://arxiv.org/abs/2508.04209` (Alan Lew, *Partial sums of eigenvalues of higher-dimensional Laplacians*, `arXiv:2508.04209`, 2025)
  - `cites` `https://doi.org/10.5281/zenodo.24669953` (Drew Garman, *A Ten-Facet Counterexample to the Signless Higher-Dimensional Brouwer Bound in Every Dimension r >= 2*, 2026)

---

## 3. GitHub Release / Repository Notes (Post-Audit #43)

- **Suggested Repo / Release Tag:** `alan-lew-conjecture-1-5` / `v1.0.0`
- **Pre-Upload Gate:** Wait for Audit #43 (`MAMA-71` + `MAMA-72`) to return `VERDICT: PASS`. Once `PASS`, promote `MAMA-71` and `MAMA-72` from Tier B to Tier A in `main.tex` and `MASTER_RECEIPT_LEDGER.md` (1-minute edit + recompile) before pushing/uploading.

---

## 4. Bundle Manifest & Checksums

| File | Description | SHA-256 |
|---|---|---|
| `main.tex` | Publication-grade `math.CO` Flagship LaTeX manuscript (zero local paths / AI trailers) | `059323c4b232923525f9d49f14bde05f9cc7ce12a20da1fe9a4ec5aa1483b2b0` |
| `main.pdf` | Compiled 10-page PDF (`tectonic main.tex`, 151,043 B, zero overfull hboxes) | `b489d877db0d8f96cf85a59b621ef9077c9f4bd4118a78bb84ca80852041ee58` |
| `arxiv-source.tar.gz` | Clean arXiv source + `anc/` tarball (250 KB, zero `.lake`/`.olean` dirs) | `6a0e473872188de2051ad21dd093f082f82d00b97a8d7543b4a86766d5e1ec22` |
| `MASTER_RECEIPT_LEDGER.md` | Full Tier A / Tier B theorem ledger & SHA-256 registry | — |
| `UPLOAD_READY.md` | This submission & metadata guide | — |
| `verification/lean4_lab46r/LewVertexLink.lean` | Lean 4.33.1 cone invariance & vertex-link spectral descent (part of 43 modules, 427 decls, `0 sorry`) | `8fe0606e01940b1803b92d47876bb65d4a43f6e2cc69c7e8b73a249bad58e8fa` |
| `verification/mama67_r5_kge7/verification.txt` | $r = 5$, $K(5) \le 7$ receipt (Audit #36 `PASS`) | `c2d7397c5582078589535046cb95985d1f0ba851acca583499f702643af4f98a` |
| `verification/mama71_r5_k5_k6/verification.txt` | $r = 5$, $k = 5, 6$ receipt (Audit #43 completing) | `4c08c0ba601c97090f66351044f7243ec94e5b58ce90f79f406c2342fe839905` |
| `verification/mama72_r5_k4/verification.txt` | $r = 5$, $k = 4$ receipt ($K(5)=1$ & universal $k=4$, Audit #43 completing) | `6b4da4f6c59741bcc5516d4084ef26507aa5b6060380e0dbb3c1a744c1ac6b78` |
| `verification/rex47_k4_d6_28profiles/verification.txt` | Universal $k = 4$, $d = 6$ final 28 profiles closed (Audit #44 `PASS`) | `7c7cc6d129d8ed001f324f8b231f307b3567adabe145aab92beb08c2c3177d71` |
| `verification/gus49_uniform_2r1/verification.log` | Uniform $K(r) \le 2(r+1)$ receipt (Audit #36 `PASS`) | `2bd3606f363b0f6551f0c3c5577d88e812640cc8688260fd94714a66afa58231` |
| `verification/gus51_uniform_12_7/verification.log` | Uniform $K(r) \le \frac{12}{7}(r+1)$ receipt (Tier B) | `145c322dda7366e135c5c1910754ca7905e856caa8c9be547ed3e4027ccc900f` |
| `verification/mama70_top_wall_0436/primary.tsv` | Asymptotic top wall $0.436185$ primary profile (Tier B) | `46cd00350a7ea23217b84d9fd65f377f157d9b9d075fa55318cebfec6b2eb8ef` |
| `verification/rex45_floor_5200/verification.txt` | All-dimension rank floor $k \ge 5{,}200$ & $\lceil 37\sqrt{c+1}\rceil$ receipt (Tier B) | `d619e94716e66f85f08926d999275d7ce0ee652b83f4a9586d02d0df532c3151` |
