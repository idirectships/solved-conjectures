# Upload-Ready Bundle — Sharp Uniform Spin-2 Kerr Teukolsky–Starobinsky Constant (`gr-qc` / `math-ph`)

> **Status:** 100% turnkey local bundle (no external uploads performed). Audited to Claude-Audit-#40-`PASS`, `main.pdf` compiled cleanly (9 pages, `tectonic main.tex`), `arxiv-source.tar.gz` is packed with `main.tex` + `anc/` (13 Lean 4.33.1 modules + dual-language Python/C++17 verifiers + receipts), and `./check_verifiers.sh` passed locally on macOS (`DRU`) with `exit 0`, exact 601-byte SHA-256 `4e8a4a9b2f2e84e95b7ddfe953d05dc946b532c9b45dc2e4b747e683205bc17e`, and negative mutation rejection at `150.57250605`.

---

## 1. arXiv Submission (Ready to Paste)

- **Upload File:** `arxiv-source.tar.gz` (contains `main.tex` at root + `anc/` with all 13 `*.lean` files, `lean-toolchain`, `check_lean.sh`, `check_verifiers.sh`, `verify_kerr.cpp`, `exact.hpp`, `seed/verify_kerr.py`, `receipt.txt`, and `full-lean.log`)
- **Primary Category:** `gr-qc` (General Relativity and Quantum Cosmology)
- **Cross-list Category:** `math-ph` (Mathematical Physics)
- **MSC 2020 Classes:** `83C57` (primary), `34L15` (secondary)
- **Author:** `Drew Garman`

### Title
```text
Sharp Uniform Enclosure of the Spin-2 Kerr Teukolsky--Starobinsky Constant
```

### Abstract
```text
Let $\mathfrak{C}_2(M,a,\omega,\ell,m)$ denote the radial spin-2 Teukolsky--Starobinsky constant on regular spin-weighted spheroidal eigenmodes in the subextremal Kerr spacetime, parameterized by $M > 0$, $|a| < M$, $\omega \in \mathbb{R}$, $m \in \mathbb{Z}$, and $\ell \in \mathbb{Z}$ with $\ell \ge \max(2, |m|)$, in the normalization of Casals and Teixeira da Costa (CQG 38 (2021) 165016). We prove that the uniform infimum $b_* := \inf \mathfrak{C}_2$ over the entire subextremal parameter and mode domain satisfies the strict rational enclosure
$$150.5725059 < b_* < 150.5725061$$
(i.e., $1505725059/10^7 < b_* < 1505725061/10^7$, width $2 \times 10^{-7}$), and that every minimizing frequency with $c = a\omega \ge 0$ lies in the critical sector $(\ell,m) = (2,2)$ within the open window $c \in (7386/10000,\, 7387/10000)$. The proof combines reflection symmetry, a spectral high-frequency cutoff at $|c| = 33/32$, Rayleigh--Ritz min--max comparison with exact rational Bernstein certificates for $\ell \in \{3,4,5\}$ and a bivariate orthant certificate for all $\ell \ge 6$, positive exponential trial functions with weighted Wronskian contact (Rolle's theorem) for the five ground sectors $\ell = 2$, $|m| \le 2$, and a strictly subextremal upper witness at $c = 92331/125000$, $M\omega = c + 10^{-12}$, $(\ell,m) = (2,2)$. All algebraic, analytic-comparison, and polynomial-certificate steps are independently verified by dual-language exact-arithmetic implementations (Python/SymPy and UBSan C++17 with OpenSSL BIGNUM, producing byte-identical 601-byte receipts) and formalized in a 13-module Lean 4.33.1 development (0 sorry, -DwarningAsError=true, axioms strictly {propext, Classical.choice, Quot.sound}), parameterized transparently by four textbook regular Sturm--Liouville and Teukolsky--Starobinsky spectral interface hypotheses in AngularSpectrum.
```

### Comments
```text
9 pages, 1 table; includes 13-module Lean 4.33.1 formalization (0 sorry, standard axioms only, conditional on the 4 textbook Sturm--Liouville / Teukolsky--Starobinsky interface hypotheses in AngularSpectrum) and independent exact-arithmetic Python/SymPy + UBSan C++17 verification suite in anc/.
```

---

## 2. Zenodo Deposit Metadata

- **Files to Upload:** `main.pdf`, `main.tex`, `arxiv-source.tar.gz`, and the contents of `verification/` (`KERR_BSTAR_REPORT.md`, `summary.md`, all 13 `*.lean` modules, `lean-toolchain`, `check_lean.sh`, `check_verifiers.sh`, `verify_kerr.cpp`, `exact.hpp`, `seed/verify_kerr.py`, `receipt.txt`, `.build/full-lean.log`).
- **Resource Type:** Publication / Preprint
- **Title:** `Sharp Uniform Enclosure of the Spin-2 Kerr Teukolsky–Starobinsky Constant`
- **Creator:** `Garman, Drew`
- **Publication Date:** `2026-11-29`
- **License:** `CC-BY-4.0` (manuscript & reports) / `MIT` (Lean 4 formalization & verification code in `verification/`)
- **Keywords:** `Kerr spacetime`, `Teukolsky-Starobinsky constant`, `spin-weighted spheroidal harmonics`, `Sturm-Liouville theory`, `Bernstein polynomials`, `Lean 4`, `formal verification`, `gr-qc`, `math-ph`, `83C57`, `34L15`
- **Related Identifiers:**
  - `cites` `https://arxiv.org/abs/2102.06734` (Casals & Teixeira da Costa, CQG 38 (2021) 165016)
  - `cites` `https://arxiv.org/abs/1711.07944` (Dafermos, Holzegel & Rodnianski, Annals of PDE 5 (2019) 2)
  - `cites` `https://arxiv.org/abs/2007.07211` (Shlapentokh-Rothman & Teixeira da Costa, 2020)
- **Description:** Paste the Abstract above plus the reproduction commands:
  - Exact verifiers (macOS/Linux with Python/SymPy + C++17 + OpenSSL `libcrypto`): `cd verification && ./check_verifiers.sh` (on macOS Homebrew: prefix with `CPATH="$(brew --prefix openssl@3)/include" LIBRARY_PATH="$(brew --prefix openssl@3)/lib"`). Produces 601-byte byte-identical Python/C++ stdout (`SHA-256: 4e8a4a9b2f2e84e95b7ddfe953d05dc946b532c9b45dc2e4b747e683205bc17e`) and confirms negative mutation rejection at `150.57250605`.
  - Lean 4.33.1 formalization: `cd verification && ./check_lean.sh` (requires Lean 4.33.1 and built Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; full build log receipt in `verification/.build/full-lean.log`).

---

## 3. GitHub Release / Repository Notes

- **Suggested Repo / Release Tag:** `kerr-spin2-bstar` / `v1.0.0`
- **Layout:** Keep `main.tex`, `main.pdf`, `arxiv-source.tar.gz`, `UPLOAD_READY.md`, and `verification/` verbatim.
- **CI / One-Line Verification:** `cd verification && ./check_verifiers.sh` (verifies exact Python/SymPy + UBSan C++17 OpenSSL `BIGNUM` agreement and negative mutation rejection at `150.57250605`).
- **Lean 4.33.1 Check:** `cd verification && ./check_lean.sh` (rebuilds all 13 modules with `-j1 -DwarningAsError=true`, `0 sorry`, axioms `{propext, Classical.choice, Quot.sound}`).

---

## 4. Bundle Manifest & Checksums

| File | Description | SHA-256 |
|---|---|---|
| `main.tex` | Publication-grade LaTeX manuscript (`gr-qc` / `math-ph`) | `c1bfbeef1199cdc067c0ddaa5e94d6c62796c816b4562d0b08b82dd1908f6c2b` |
| `main.pdf` | Compiled 9-page PDF (`tectonic main.tex`) | `4872fcdd343852aaa3a5eb381a0f21a9cd7e45081f6ff338fa5f4e53602dc8f3` |
| `arxiv-source.tar.gz` | Clean arXiv upload tarball (`main.tex` + `anc/`) | `642bda0d067fab91c73d46c1dd2c8b707d7bcaf35d3c3c486132bd88beb38908` |
| `UPLOAD_READY.md` | This submission & metadata guide | — |
| `verification/receipt.txt` | 601-byte exact Python/C++17 verification receipt | `4e8a4a9b2f2e84e95b7ddfe953d05dc946b532c9b45dc2e4b747e683205bc17e` |
| `verification/.build/full-lean.log` | Lean 4.33.1 clean 13-module rebuild & axiom audit log | `8d289b331eafd66d4da4e32134fa6aa3fb6c0f0d064d28f2a38f46339d212d0b` |
| `verification/KERR_BSTAR_REPORT.md` | Full audited proof report & trust boundary | — |
| `verification/summary.md` | Concise verification summary | — |
| `verification/*.lean` (13 files) | Complete 13-module Lean 4.33.1 formalization (`0 sorry`) | — |
| `verification/lean-toolchain` | Toolchain pin (`leanprover/lean4:v4.33.1`) | — |
| `verification/check_lean.sh` | Clean sequential Lean 4.33.1 rebuild script | — |
| `verification/check_verifiers.sh` | Dual-language + negative-mutation verification runner | — |
| `verification/seed/verify_kerr.py` | Exact rational Python/SymPy verifier | — |
| `verification/verify_kerr.cpp` | Independent UBSan C++17 OpenSSL `BIGNUM` verifier | — |
| `verification/exact.hpp` | Exact rational / OpenSSL `BIGNUM` C++17 header | — |
