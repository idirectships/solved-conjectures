# Upload-Ready Bundle — Cazenave's Conjecture #643 (`math.CO`)

> **Status:** 100% turnkey local bundle (no external uploads performed). All 5 presentation items from Claude Adversarial Audit #37 are resolved, `main.pdf` compiled cleanly (8 pages), `arxiv-source.tar.gz` is packed with `main.tex` + `anc/` verification files, and `./check.sh` passed locally on macOS (`DRU`) with `exit 0` and exact receipt SHA-256 match.

---

## 1. arXiv Submission (Ready to Paste)

- **Upload File:** `arxiv-source.tar.gz` (contains `main.tex` at root + `anc/check.sh`, `anc/verify.py`, `anc/verify.cpp`, `anc/receipt.txt` as arXiv ancillary files)
- **Primary Category:** `math.CO` (Combinatorics)
- **MSC 2020 Classes:** `05C50` (primary), `05C09` (secondary)
- **Author:** `Drew Garman`

### Title
```text
A Short Proof of Cazenave's Conjecture #643 and the Strengthened Square-Energy Bound
```

### Abstract
```text
Let $G = (V, E)$ be a finite, connected, simple, undirected graph of order $n \ge 2$ and size $m$, with adjacency eigenvalues $\lambda_1(G) \ge \lambda_2(G) \ge \dots \ge \lambda_n(G)$ and Randi\'c index $R(G) = \sum_{uv \in E(G)} (d_u d_v)^{-1/2}$. We prove that every such graph---including non-bipartite graphs---satisfies the strict inequalities
$$2m > \lambda_1(G)^2 + (\lambda_2(G) + 1)^2 \quad\text{and}\quad R(G) > \lambda_2(G) + 1.$$
This resolves Featured Conjecture #643 of Cazenave (arXiv:2611.03879v1, Section 7) and establishes his proposed strengthening via the Favaron--Mah\'eo--Sacl\'e bound $R(G) \ge m/\lambda_1(G)$. The proof combines a five-line sign-class order bound ($n > 2\lambda_2(G) + 2$ whenever $\lambda_2(G) \ge 0$) with the negative square-energy theorem of Liu, Tang, and Zhang (arXiv:2607.18031, Theorem 1.2). We also show that the gap $R(G) - (\lambda_2(G) + 1)$ tends to $0$ along the barbell graphs $B_k$ ($k \ge 3$). In an appendix, we include independent, self-contained, machine-certified proofs of the two companion Section 7 conjectures 6(ii) and 6(iii), crediting the prior proofs of Kramer and Coba Bruges.
```

### Comments
```text
8 pages, 2 tables; includes ancillary exact-integer dual-language verification suite (Python + UBSan C++17) in anc/. Theorem 1 resolves Cazenave's Conjecture #643 (arXiv:2611.03879v1, Section 7); Appendix A records independent proofs of companion conjectures 6(ii) (prior proof: Kramer, hexagonmath.org/pdf/2611.00232v1) and 6(iii) (prior proof: Coba Bruges, hexagonmath.org/pdf/2611.01102v1).
```

---

## 2. Zenodo Deposit Metadata

- **Files to Upload:** `main.pdf`, `main.tex`, `arxiv-source.tar.gz`, and the contents of `verification/` (`CAZENAVE_SEC7_REPORT.md`, `summary.md`, `check.sh`, `verify.py`, `verify.cpp`, `receipt.txt`).
- **Resource Type:** Publication / Preprint
- **Title:** `A Short Proof of Cazenave's Conjecture #643 and the Strengthened Square-Energy Bound`
- **Creator:** `Garman, Drew`
- **Publication Date:** `2026-11-29`
- **License:** `CC-BY-4.0` (manuscript & reports) / `MIT` (verification scripts in `verification/`)
- **Keywords:** `spectral graph theory`, `Randic index`, `second largest adjacency eigenvalue`, `negative square energy`, `Cazenave conjectures`, `combinatorics`, `05C50`, `05C09`
- **Related Identifiers:**
  - `cites` `https://arxiv.org/abs/2611.03879` (Cazenave, Section 7)
  - `cites` `https://arxiv.org/abs/2607.18031` (Liu, Tang, and Zhang, Theorem 1.2)
  - `cites` `https://hexagonmath.org/pdf/2611.00232v1` (Kramer, Conjecture 6(ii))
  - `cites` `https://hexagonmath.org/pdf/2611.01102v1` (Coba Bruges, Conjecture 6(iii))
- **Description:** Paste the Abstract above plus a one-line reproduction note: `Run ./check.sh inside verification/ to verify byte-identical exact-integer Python and UBSan C++17 certificates (receipt.txt SHA-256: c806d4ce3c16bb7d78a14ec63e6af60644c3bc03e948cad83c8de449652d59ed).`

---

## 3. GitHub & PhilPapers Notes

### GitHub Release / Repository
- **Suggested Repo / Release Tag:** `cazenave-643-proof` / `v1.0.0`
- **Layout:** Keep `main.tex`, `main.pdf`, `arxiv-source.tar.gz`, `UPLOAD_READY.md`, and `verification/` verbatim.
- **CI / One-Line Verification:** `cd verification && ./check.sh > /tmp/check.out && cmp /tmp/check.out receipt.txt` (zero external dependencies beyond `python3` and a C++17 compiler with UBSan).
- **Release Notes Summary:** Highlights Theorem 1 ($2m > \lambda_1^2 + (\lambda_2 + 1)^2$ and $R(G) > \lambda_2 + 1$ for all connected simple graphs of order $n \ge 2$, including non-bipartite graphs) with asymptotic sharpness on barbells $B_k$, plus Appendix A independent machine-certified proofs of 6(ii) and 6(iii) with full priority credit to Kramer and Coba Bruges.

### PhilPapers / Math Indexing
- **Note:** This paper is pure combinatorics / spectral graph theory (`math.CO`, MSC `05C50`/`05C09`), so **arXiv + Zenodo + zbMATH/MathSciNet (via arXiv)** are the primary academic venues. PhilPapers indexing is optional (only relevant if cross-referencing automated mathematical conjecture discovery / methodology of computer-assisted proof); if submitted there, list under *Philosophy of Mathematics → Automated Reasoning / Computer-Assisted Proofs* and link the arXiv / Zenodo DOI.

---

## 4. Bundle Manifest & Checksums

| File | Description | SHA-256 |
|---|---|---|
| `main.tex` | Publication-grade LaTeX manuscript (`math.CO`) | `8266cdce2eb3fce6c200510055e254a97104163909fd6dc3e3c5ade7e173fa4d` |
| `main.pdf` | Compiled 8-page PDF (`tectonic main.tex`) | `ea7dd87bdaaf88133610181339e022ef7246f252f661cfeb2538646d1fb65641` |
| `arxiv-source.tar.gz` | Clean arXiv upload tarball (`main.tex` + `anc/`) | `92db32d68a1453494227cc2a5a6be7afdcd4056e1f759c796b1d9d0a27aa7ce3` |
| `UPLOAD_READY.md` | This submission & metadata guide | — |
| `verification/CAZENAVE_SEC7_REPORT.md` | Updated full Markdown proof report (Audit #37 fixes applied) | — |
| `verification/summary.md` | Updated concise summary with clean relative links | — |
| `verification/check.sh` | Dual-language + negative-mutation runner | — |
| `verification/verify.py` | Exact-integer Python verifier (Faddeev–LeVerrier) | — |
| `verification/verify.cpp` | Independent UBSan C++17 twin (determinant expansion) | — |
| `verification/receipt.txt` | 35-line exact verification receipt | `c806d4ce3c16bb7d78a14ec63e6af60644c3bc03e948cad83c8de449652d59ed` |
