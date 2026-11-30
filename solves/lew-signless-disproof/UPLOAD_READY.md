# Upload-Ready Bundle — Ten-Facet Disproof of Lew's Suggested Signless Higher-Dimensional Brouwer Bound (`math.CO`)

> **Status:** 100% turnkey local bundle (no external uploads performed). Audited to Claude-Audit-#42-`PASS` with all three precision fixes applied, `main.pdf` compiled cleanly (6 pages, `tectonic main.tex`), `arxiv-source.tar.gz` is packed with `main.tex` + `anc/` (independent Python + UBSan C++17 exact-arithmetic verifiers, reports, and receipt), and `./verify.sh` passed locally on macOS (`DRU`) with `exit 0` and exact 67-line / 2,812-byte SHA-256 `f47cd090137984a32885c9b3a8a05da4725f549fccd444207aac0dd3b6c52b2f`.

---

## 1. arXiv Submission (Ready to Paste)

- **Upload File:** `arxiv-source.tar.gz` (contains `main.tex` at root + `anc/` with `verify.py`, `census.py`, `spectral.py`, `verify.cpp`, `verify.sh`, `receipt.txt`, `SIGNLESS_R2_REPORT.md`, and `summary.md`)
- **Primary Category:** `math.CO` (Combinatorics)
- **MSC 2020 Classes:** `05C50` (primary), `05E45` (primary), `15A42` (secondary)
- **Author:** `Drew Garman`

### Title
```text
A Ten-Facet Counterexample to the Signless Higher-Dimensional Brouwer Bound in Every Dimension r >= 2
```

### Abstract
```text
Let $X$ be a finite simplicial complex with $f_r(X)$ facets of dimension $r \ge 1$, and let $Q_{r-1}^+(X) = N N^T$ be its $(r-1)$-dimensional signless up-Laplacian, where $N$ is the unsigned $(r-1)$-to-$r$ incidence matrix. Denote by $S_k(Q_{r-1}^+(X))$ the sum of the $k$ largest eigenvalues of $Q_{r-1}^+(X)$. While Conjecture 1.5 of Lew (arXiv:2508.04209v1) concerns the oriented up-Laplacian $L_{r-1}^+(X)$, Section 7.2 of that paper suggests that a signless higher-dimensional analogue $S_k(Q_{r-1}^+(X)) \le f_r(X) + rk + \binom{k}{2}$ may hold as well. In sharp contrast to the graph case $r = 1$---recently resolved affirmatively for all ranks by Yuan and Zhang (arXiv:2609.31355)---we disprove this suggested signless analogue in every dimension $r \ge 2$, already at rank $k = 2$. At $r = 2$, taking the boundary of a tetrahedron together with six additional triangles sharing one of its edges yields a complex on 10 vertices with 10 triangles satisfying $S_2(Q_1^+) \ge 646/43 = 15 + 1/43 > 10 + 2 \cdot 2 + \binom{2}{2} = 15$, with a self-contained rational proof. Repeated coning preserves the strict excess in every dimension $r \ge 2$. Furthermore, via independent exact-arithmetic Python and UBSan C++17 certificates (producing byte-identical transcripts), we prove that for $r = 2$ (triangle complexes), 10 facets is minimal over all ranks and all vertex counts, and 10 vertices is minimal at rank $k = 2$ regardless of the number of facets.
```

### Comments
```text
6 pages, 2 tables; includes independent exact-arithmetic Python 3.10+ and UBSan C++17 (Boost.Multiprecision) verification suite and byte-identical receipt in anc/.
```

---

## 2. Zenodo Deposit Metadata

- **Files to Upload:** `main.pdf`, `main.tex`, `arxiv-source.tar.gz`, and the contents of `verification/` (`SIGNLESS_R2_REPORT.md`, `summary.md`, `verify.py`, `census.py`, `spectral.py`, `verify.cpp`, `verify.sh`, `receipt.txt`).
- **Resource Type:** Publication / Preprint
- **Title:** `A Ten-Facet Counterexample to the Signless Higher-Dimensional Brouwer Bound in Every Dimension r >= 2`
- **Creator:** `Garman, Drew`
- **Publication Date:** `2026-11-29`
- **License:** `CC-BY-4.0` (manuscript & reports) / `MIT` (verification code in `verification/`)
- **Keywords:** `simplicial complex`, `signless up-Laplacian`, `eigenvalue partial sums`, `Brouwer conjecture`, `Lew Conjecture 1.5`, `counterexample`, `math.CO`, `05C50`, `05E45`
- **Related Identifiers:**
  - `cites` `https://arxiv.org/abs/2508.04209` (Alan Lew, *Partial sums of eigenvalues of higher-dimensional Laplacians*, `arXiv:2508.04209v1`, 2025)
  - `cites` `https://arxiv.org/abs/2609.31355` (W. Yuan & X. Zhang, *Proof of the signless Laplacian Brouwer conjecture*, `arXiv:2609.31355`, Sept 2026)
- **Description:** Paste the Abstract above plus the reproduction command:
  - Exact verifiers (macOS/Linux with Python 3.10+, C++17 with UBSan, and Boost.Multiprecision headers): `cd verification && ./verify.sh` (set `BOOST_INCLUDE` if Boost headers are outside the default include path; on macOS Homebrew `/opt/homebrew/include` is auto-detected, and ensure Python 3.10+ is first on `PATH`). Produces byte-identical 67-line / 2,812-byte Python and C++17 stdout (`SHA-256: f47cd090137984a32885c9b3a8a05da4725f549fccd444207aac0dd3b6c52b2f`).

---

## 3. GitHub Release / Repository Notes

- **Suggested Repo / Release Tag:** `lew-signless-disproof` / `v1.0.0`
- **Layout:** Keep `main.tex`, `main.pdf`, `arxiv-source.tar.gz`, `UPLOAD_READY.md`, and `verification/` verbatim.
- **CI / One-Line Verification:** `cd verification && ./verify.sh` (verifies exact Python 3.10+ and UBSan C++17 Boost.Multiprecision byte-for-byte agreement).

---

## 4. Bundle Manifest & Checksums

| File | Description | SHA-256 |
|---|---|---|
| `main.tex` | Publication-grade LaTeX manuscript (`math.CO`, MSC `05C50`, `05E45`) | `3ef12e7e038235396b2ca99481311ec4c0f90e15bb917fe5a5a1f3622ea0e85e` |
| `main.pdf` | Compiled 6-page PDF (`tectonic main.tex`) | `17ce2c4ff454ba519433e38b05c72cca3d5e68706f9dacea5d517a0a2b61c267` |
| `arxiv-source.tar.gz` | Clean arXiv upload tarball (`main.tex` + `anc/`) | `506db235182724c2e188faceb61896aee2dd07a791cd8f5a00f5ed5a5a4d4d9e` |
| `UPLOAD_READY.md` | This submission & metadata guide | — |
| `verification/receipt.txt` | 67-line / 2,812-byte exact Python/C++17 verification receipt | `f47cd090137984a32885c9b3a8a05da4725f549fccd444207aac0dd3b6c52b2f` |
| `verification/SIGNLESS_R2_REPORT.md` | Full audited proof report & $r = 2$ minimality certificate | `759468eef06d5749ed919df74ca0ec8d7e67958eebe6f99b69322ae52d9e973a` |
| `verification/summary.md` | Concise audited verification summary | `f6f6fc0a0de05dc499b122d87ad5913b28b056cee8a61b59441e5f90ae454a47` |
| `verification/verify.py` | Independent exact-integer Python 3.10+ verifier | `3931eb489d7a0e6d8923e8d3c0ab7a9ea87d3a27e7c8343381aae70871ed7a01` |
| `verification/census.py` | Exact overlap-graph census & shifted down-set enumerator | `3b1446bad7a223ef79eb8eabe039fdc33d35d0ed4d670efa01f8e5897fef45b7` |
| `verification/spectral.py` | Exact additive-compound & Sturm/Descartes spectral tests | `550f9c2c40371f8ec522ccddec4982e18e7ff3a572d079aa34a17a11dcce61d1` |
| `verification/verify.cpp` | Independent UBSan C++17 Boost.Multiprecision verifier | `9c59f1e63ff8b1df33337df99ab31d6014d5ebb7d8e8450b28bcdf221112502f` |
| `verification/verify.sh` | Build, run, and byte-comparison verification script | `f412a352eca11681d94f9ff5dede69658caf9099527289825aa43a2c282ece02` |
