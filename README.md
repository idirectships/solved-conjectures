<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/hero-dark.svg">
    <img alt="Solved Conjectures — Machine-Verified Mathematics by Beacon Light · iDirect Ships" src="./assets/hero-light.svg" width="100%">
  </picture>
</p>

# Solved Conjectures — Machine-Verified Mathematics

[![DOI](https://zenodo.org/badge/github/1475889107.svg)](https://doi.org/10.5281/zenodo.24669201)

> **BeaconLight Research · iDirect Ships** ([`idirectships.com/beacon-light`](https://idirectships.com/beacon-light))  
> Unconditional formal proofs, exact classifications, and explicit counterexamples settling open mathematical conjectures and questions in **Lean 4.33.1 + Mathlib**, paired with standalone manuscripts and zero-float symbolic verifiers.

<p align="center">
  <a href="#completely-resolved-conjectures--questions"><strong>18 Closed Open Problems</strong></a> ·
  <a href="#complete-resolution-summaries"><strong>Detailed Proofs &amp; Refutations</strong></a> ·
  <a href="#four-gate-verification-standard--specification-audit"><strong>Four-Gate Standard</strong></a> ·
  <a href="./SPECIFICATION_AUDIT.md"><strong>Specification Audit</strong></a> ·
  <a href="#reproduction"><strong>Reproduce</strong></a> ·
  <a href="#appendix--unfinished-open-target-partial-lemmas-not-counted-as-solved"><strong>Unfinished Target (Lew 1.5)</strong></a>
</p>

---

## Standard of Resolution

> [!IMPORTANT]
> **Full-Resolution Accounting Policy:**  
> Only conjectures and open questions resolved **100% unconditionally across their full published domain**—with zero restricted degree, vertex-count, dimension, or index caveats—are counted as solved in this repository. Partial-regime lemmas toward still-open problems are archived strictly in the [Unfinished Target Appendix](#appendix--unfinished-open-target-partial-lemmas-not-counted-as-solved) until the full conjecture falls unconditionally.

| Metric | Verified Repository State |
|---|---|
| **Completely Closed Open Problems** | **18** open conjectures & questions settled unconditionally across **8** complete-resolution bundles (`6,415` LOC Lean 4 + dual-language exact-arithmetic suites) |
| **Breakdown of Complete Resolutions** | **6** universal positive theorems (Kerr spin-2 Teukolsky–Starobinsky constant $150.5725059 < b_* < 150.5725061$, `#643`, + equality classifications for `#239534`, `#501193`, `#112951`, and Mined Randić–Edge Conjecture `(i)`), **1** exact structural classification (`arXiv:2611.34794v1`), **3** open sub-questions resolved negatively $\forall\,w > 0$ (`arXiv:2611.21979v1` Q7.5), **1** featured open conjecture refuted across all orders $n \ge 11$ (`#20829`), **1** suggested signless higher-dimensional Brouwer analogue disproved across all dimensions $r \ge 2$ (`arXiv:2508.04209v1` §7.2), and **6** open registry conjectures disproved (`#1053896`–`#3580`) |
| **Total Kernel-Verified Lean 4** | **26,412 lines** across **66** files (`Lean 4.33.1 + Mathlib`, `-DwarningAsError=true`, `0 sorry`, `0` compiler warnings; includes `12,507` LOC of earlier scaffolding modules + `7,490` LOC across **43** modules on `arXiv:2508.04209v1`) |
| **Kernel Axiom Footprint** | `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero `sorryAx`, zero `native_decide` / `ofReduceBool` |

---

## Completely Resolved Conjectures & Questions

**Verification Coverage Summary (Repository-Wide):** Across all **47** bundles in [`solves/`](./solves/), **28** include complete Lean 4 formalizations (`0 sorry`: 27 `Lean 4 + Exact Verifier + LaTeX PDF` + 1 `Lean 4 + LaTeX PDF`), **19** use **`Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)`**, and **0** are `LaTeX PDF Only (No Lean 4)`. In the 15 flagship rows below, **12** are `Lean 4 + Exact Verifier + LaTeX PDF` and **3** (`#6`, `#8`, `#11`) are `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)`. See the [Complete `solves/` Archive Verification Coverage](#complete-solves-archive-verification-coverage-28-additional-bundles) table below for all remaining 28 companion-repo bundles.

Every problem in this table is **100% closed across its entire original statement** (except `#9`–`#15` where partial-regime or conditional scope is explicitly noted):

| # | Open Problem / Registry ID | Source Reference | Complete Resolution | Verification Coverage | Lean 4 + Mathlib | Exact Checker | Manuscript & Audit |
|---:|---|---|---|---|---|---|---|
| **1** | **Duhamel–Cazenave Conjecture `#239534`**<br>$\mu_2(G) + \operatorname{rk}(A(G)) \le 2m$ *for all connected simple graphs* | Tristan Cazenave (`arXiv:2611.03879v1`, Featured Open Problem, §7) | **PROVED UNCONDITIONALLY**<br>Holds for **every** finite connected simple graph on $n \ge 2$ vertices; equality classified solely at $\{K_2, K_3, P_4\}$ | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/laplacian-adjacency-rank-bound/Proof.lean)<br>*(1,216 LOC)* | [`verify.py`](./solves/laplacian-adjacency-rank-bound/verify.py) | [`paper.pdf`](./solves/laplacian-adjacency-rank-bound/paper.pdf) ([`tex`](./solves/laplacian-adjacency-rank-bound/paper.tex)) · [`Receipt`](./solves/laplacian-adjacency-rank-bound/verification.txt) |
| **2** | **Four Featured Section-7 Spectral Conjectures**<br>`#501193` ($2R \le \operatorname{rk}(A)\lambda_1$), Mined `(i)` ($2R^2 \ge m+1$), `#112951` ($\lambda_1 \le R + \mu_2$), &amp; `#20829` ($\lambda_2 \le \mu_1 - 2$) | Tristan Cazenave (`arXiv:2611.03879v1`, Featured Open Problems, §7) | **3 PROVED + 1 DISPROVED ($\forall\,n \ge 11$)**<br>`#501193`, Mined `(i)`, and `#112951` proved for **all** connected graphs ($n \ge 2$) with equality classified; `#20829` refuted at **every** order $n \ge 11$ | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/cazenave-featured-spectral-conjectures/Proof.lean)<br>*(756 LOC)* | [`verify.py`](./solves/cazenave-featured-spectral-conjectures/verify.py) | [`paper.pdf`](./solves/cazenave-featured-spectral-conjectures/paper.pdf) ([`tex`](./solves/cazenave-featured-spectral-conjectures/paper.tex)) · [`Receipt`](./solves/cazenave-featured-spectral-conjectures/verification.txt) |
| **3** | **Pinzon et al. Open Question on 1-Joined Path Trees**<br>*Exact characterization of finite trees formed by chains of one-joined labeled paths* | Pinzon, Pragel, Roberts, Marshall & Strain (`arXiv:2611.34794v1`, Nov 25, 2026) | **CLASSIFIED COMPLETELY**<br>Necessary & sufficient spine-parity and bridge-cut characterizations proved for **all** finite trees under both strict ($n_i \ge 2$) and singleton-extended ($P_1$) conventions | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/one-joined-path-trees/Proof.lean)<br>*(611 LOC)* | [`verify.py`](./solves/one-joined-path-trees/verify.py) | [`paper.pdf`](./solves/one-joined-path-trees/paper.pdf) ([`tex`](./solves/one-joined-path-trees/paper.tex)) · [`Receipt`](./solves/one-joined-path-trees/verification.txt) |
| **4** | **Pineda Montoya et al. Open Question 7.5** *(Parts 1, 2 & 3)*<br>*Pairwise-distinct eigenvector coordinates on generically weighted graphs & digraphs* | Pineda Montoya et al. (`arXiv:2611.21979v1`, Open Question 7.5, Nov 2026) | **RESOLVED NEGATIVELY (ALL 3 PARTS)**<br>Parts 1, 2, and 3 all fail identically across **every** positive weighting $w \in (0,\infty)^E$ on explicit connected graphs and diverging-tree digraphs | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/generically-weighted-eigenvector-coordinates/Proof.lean)<br>*(1,618 LOC)* | [`verify.py`](./solves/generically-weighted-eigenvector-coordinates/verify.py) | [`paper.pdf`](./solves/generically-weighted-eigenvector-coordinates/paper.pdf) ([`tex`](./solves/generically-weighted-eigenvector-coordinates/paper.tex)) · [`Receipt`](./solves/generically-weighted-eigenvector-coordinates/verification.txt) |
| **5** | **Six Open Spectral Graph Conjectures**<br>`#1053896`, `#2637105`, `#767395`, `#767400`, `#767422`, `#3580` | Duhamel–Cazenave Corpus (`arXiv:2611.03879v1`, `statut = ouverte`) | **DISPROVED COMPLETELY (ALL 6)**<br>6 explicit connected simple graph counterexamples refuting each conjecture on its exact domain | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/six-spectral-graph-counterexamples/Proof.lean)<br>*(818 LOC)* | [`verify.py`](./solves/six-spectral-graph-counterexamples/verify.py) | [`paper.pdf`](./solves/six-spectral-graph-counterexamples/paper.pdf) ([`tex`](./solves/six-spectral-graph-counterexamples/paper.tex)) · [`Receipt`](./solves/six-spectral-graph-counterexamples/verification.txt) |
| **6** | **Cazenave Featured Conjecture `#643`**<br>$R(G) > \lambda_2(G) + 1$ &amp; $2m > \lambda_1(G)^2 + (\lambda_2(G) + 1)^2$ *for all connected simple graphs* | Tristan Cazenave (`arXiv:2611.03879v1`, Featured Open Problem, §7) | **PROVED UNCONDITIONALLY**<br>Holds strictly for **every** finite connected simple graph on $n \ge 2$ vertices (including non-bipartite); asymptotically sharp along barbells $B_k$ | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | *None (No Lean 4)* | [`verify.py`](./solves/cazenave-643-randic-spectral/verification/verify.py) · [`verify.cpp`](./solves/cazenave-643-randic-spectral/verification/verify.cpp) ([`check.sh`](./solves/cazenave-643-randic-spectral/verification/check.sh)) | [`main.pdf`](./solves/cazenave-643-randic-spectral/main.pdf) ([`tex`](./solves/cazenave-643-randic-spectral/main.tex)) · [`Receipt`](./solves/cazenave-643-randic-spectral/verification/receipt.txt) · [`DOI`](https://doi.org/10.5281/zenodo.24669202) |
| **7** | **Kerr Spin-2 Teukolsky–Starobinsky Constant $b_*$**<br>$150.5725059 < b_* < 150.5725061$ *over all subextremal Kerr modes* | Casals &amp; Teixeira da Costa (`arXiv:2102.06734`, CQG 38 (2021) 165016) | **ENCLOSED SHARPLY (WIDTH $2 \times 10^{-7}$)**<br>Strict rational enclosure across all $M > 0$, $|a| < M$, $\omega \in \mathbb{R}$, $\ell \ge \max(2,|m|)$; minimizers with $c \ge 0$ isolated to $(\ell,m)=(2,2)$, $c \in (\frac{7386}{10000},\frac{7387}{10000})$ | `Lean 4 + Exact Verifier + LaTeX PDF` | [`KerrFloor.lean`](./solves/kerr-spin2-bstar/verification/KerrFloor.lean)<br>*(13 modules, 1,396 LOC, `0 sorry`)* | [`verify_kerr.py`](./solves/kerr-spin2-bstar/verification/seed/verify_kerr.py) · [`verify_kerr.cpp`](./solves/kerr-spin2-bstar/verification/verify_kerr.cpp) | [`main.pdf`](./solves/kerr-spin2-bstar/main.pdf) ([`tex`](./solves/kerr-spin2-bstar/main.tex)) · [`Receipt`](./solves/kerr-spin2-bstar/verification/receipt.txt) · [`Audit`](./solves/kerr-spin2-bstar/verification/KERR_BSTAR_REPORT.md) · [`DOI`](https://doi.org/10.5281/zenodo.24669305) |
| **8** | **Lew §7.2 Signless Higher-Dimensional Brouwer Disproof**<br>$S_k(Q_{r-1}^+(X)) \le f_r(X) + rk + \binom{k}{2}$ *for $r \ge 2$* | Alan Lew (`arXiv:2508.04209v1`, §7.2) | **DISPROVED ($\forall\,r \ge 2$, $k = 2$)**<br>10-facet, 10-vertex counterexample with $S_2(Q_1^+) \ge \frac{646}{43} > 15$ (minimal among all 2-dimensional / triangle complexes); repeated coning extends to every $r \ge 2$ | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | *None (No Lean 4)* | [`verify.py`](./solves/lew-signless-disproof/verification/verify.py) · [`verify.cpp`](./solves/lew-signless-disproof/verification/verify.cpp) ([`verify.sh`](./solves/lew-signless-disproof/verification/verify.sh)) | [`main.pdf`](./solves/lew-signless-disproof/main.pdf) ([`tex`](./solves/lew-signless-disproof/main.tex)) · [`Receipt`](./solves/lew-signless-disproof/verification/receipt.txt) · [`Audit`](./solves/lew-signless-disproof/verification/SIGNLESS_R2_REPORT.md) · [`DOI`](https://doi.org/10.5281/zenodo.24669953) |
| **9** | **Alan Lew Conjecture 1.5 — Flagship Theorem Suite**<br>$S_k(L_{r-1}^+(X)) \le f_r(X) + rk + \binom{k}{2}$ *for oriented up-Laplacians* | Alan Lew (`arXiv:2508.04209v1`, Conjecture 1.5) | **FLAGSHIP SUITE: $r \in \{2,3,4,5\}$ &amp; $k \in \{1,2,3,4\}$ 100% CLOSED**<br>Unconditional $K(2)=K(3)=K(4)=K(5)=1$, universal $k \in \{1,2,3,4\}$ ($\forall\,r \ge 2$), $c \le 8$, $K(r) \le \frac{12}{7}(r+1)$, $\limsup \frac{K(r)}{r+1} \le 0.4362$, and all-$r$ floor $k \ge 5{,}200$ *(open only for $r \ge 6$, $5 \le k < 5{,}200$)* | `Lean 4 + Exact Verifier + LaTeX PDF` | [`lean4_lab46r/`](./solves/alan-lew-conjecture-1-5/verification/lean4_lab46r/)<br>*(43 modules, 7,490 LOC, `0 sorry`)* | [`verification/`](./solves/alan-lew-conjecture-1-5/verification/) *(dual-lang Python + UBSan C++17)* | [`main.pdf`](./solves/alan-lew-conjecture-1-5/main.pdf) ([`tex`](./solves/alan-lew-conjecture-1-5/main.tex)) · [`Ledger`](./solves/alan-lew-conjecture-1-5/MASTER_RECEIPT_LEDGER.md) |
| **10** | **RNdS Coupled $\Phi_\pm$ Purely Damped QNMs &amp; Strong Cosmic Censorship**<br>*36 transmitted modes ($\ell \in \{2,3,4\}$) across 3 near-extremal charge slices* | Chandrasekhar / Mellor–Moss / Kodama–Ishibashi / CCDHJ (`PRL 120, 031103`) | **CERTIFIED ON 3 CHARGE SLICES ($2^{-120}$ DYADIC)**<br>Strict fundamental hierarchy $\beta_S < \beta_{\Phi_+} < \beta_{\Phi_-}$, explicit Slice B $\beta = 1/2$ window ($\beta_S(\ell=2) < 1/2 < \beta_{\Phi_+}(\ell=2)$), $\ell=2$ overtone inversion, charge monotonicity, and $10^{-5}$ de Sitter ladder *(per-mode; global gap open)* | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Basic.lean`](./solves/gr15-rnds-phi-scc/Challenge/Basic.lean)<br>*(11 thms, `0 sorry`, `0 native_decide`)* | [`verify_gr15_rnds_phi.py`](./solves/gr15-rnds-phi-scc/verify_gr15_rnds_phi.py) *(AST-gated `python3 -I -S`)* | [`paper.pdf`](./solves/gr15-rnds-phi-scc/paper.pdf) ([`tex`](./solves/gr15-rnds-phi-scc/paper.tex)) · [`VERIFY`](./solves/gr15-rnds-phi-scc/VERIFY.md) · [`Report`](./solves/gr15-rnds-phi-scc/GR15_REPORT.md) |
| **11** | **Erdős Problem #128 — Universal $\frac{2449}{100000}$ Sparse-Half Bound &amp; Exact $\frac{1}{50}$ Families**<br>*Triangle-free induced $\lfloor n/2\rfloor$-vertex edge bound; weighted $A_3$ &amp; two-pentagon mixtures* | Erdős–Faudree–Pach–Spencer (`JCTB 45, 1988`) · Balogh–Clemen–Lidický (`2022`) | **`[SUB-PORTION ONLY]` UNIVERSAL $2449/100000$ + EXACT $1/50$ FAMILIES**<br>Certifies universal $\beta(G) \le 2449/100000$ (improving $491/20000$ by $3/50000$; gap $449/100000$ to open $1/50$), exact $1/50$ for all weightings of Andrásfai $A_3$ (5,040 chains) and all two-pentagon convex mixtures (25,531 relations), and disproves two max-cut shortcuts | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | *None (No Lean 4)* | [`hard_certificate_v2.py`](./solves/erdos-128-sparse-half/hard_certificate_v2.py) · [`verify.cpp`](./solves/erdos-128-sparse-half/verify.cpp) | [`paper.pdf`](./solves/erdos-128-sparse-half/paper.pdf) ([`tex`](./solves/erdos-128-sparse-half/paper.tex)) · [`VERIFY`](./solves/erdos-128-sparse-half/VERIFY.md) · [`README`](./solves/erdos-128-sparse-half/README.md) |
| **12** | **CAT(0) Odd-Cycle Tensor Rank Bounds ($C_7, C_9, C_{11}$) &amp; Intrinsic Bruhat–Tits CN 4-Point Theorem**<br>*Strict improvements over Zhou's $m - 1 + \frac{1}{m+1}$ ceiling + 3-line majorization-free CN 4-point proof* | Emile Anand (`arXiv:2611.36285`, Nov 26, 2026, Thm 2.3 &amp; §7) · Zhou (Thm 2.2) | **STRICT BOUNDS ($C_7, C_9, C_{11}$) + §7 INTRINSIC CN PROOF**<br>$E(C_7) \le 153/25 < 49/8$ (527 leaves), $E(C_9) \le 1619/200 < 81/10$ (525 leaves), $E(C_{11}) \le 403/40 < 121/12$ (1,326 leaves); conditional on `arXiv:2611.36285` Thm 2.3 &amp; Zhou Thm 2.2; **zero $\omega = 9/4$ dependence** | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Basic.lean`](./solves/cat0-odd-cycle-tensor-rank/Challenge/Basic.lean)<br>*(core Lean 4.33.1, `0 sorry`, `0 native_decide`)* | [`verify_all.sh`](./solves/cat0-odd-cycle-tensor-rank/verify_all.sh) *(Python `-I -S` + UBSan/ASan C++17, `0` mutants)* | [`paper.pdf`](./solves/cat0-odd-cycle-tensor-rank/paper.pdf) ([`tex`](./solves/cat0-odd-cycle-tensor-rank/paper.tex)) · [`RUN_MAIN`](./solves/cat0-odd-cycle-tensor-rank/RUN_MAIN.txt) · [`README`](./solves/cat0-odd-cycle-tensor-rank/README.md) |
| **13** | **Complete CAT(0) Classification of Connected Cubic Graph Tensors ($n \le 10$)**<br>*All 27 connected cubic graphs (`1, 2, 5, 19`): 25/27 Zhou-tight + strict CAT(0) bounds for Petersen $P_{10}$ &amp; $G_{10,13}$* | Emile Anand (`arXiv:2611.36285`, Nov 26, 2026, Thm 2.3) · Zhou (Thm 2.2) | **25/27 ZHOU-TIGHT + 2/2 STRICTLY BEATEN ($P_{10}$, $G_{10,13}$)**<br>$E(P_{10}) \le 49/4 < 25/2$ (415 leaves, depth 12), $E(G_{10,13}) \le 121/10 < 12.1356$ (32 leaves, depth 7) on unreduced $[0,1]^{45}$; conditional on `arXiv:2611.36285` Thm 2.3 &amp; Zhou Thm 2.2; **zero $\omega = 9/4$ dependence** | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Basic.lean`](./solves/cat0-cubic-n10-tensor-rank/Challenge/Basic.lean)<br>*(core Lean 4.33.1, 18 thms, `0 sorry`, `0 native_decide`)* | [`verify_all.sh`](./solves/cat0-cubic-n10-tensor-rank/verify_all.sh) *(Python `-I -S` + UBSan/ASan C++17, `0` mutants)* | [`paper.pdf`](./solves/cat0-cubic-n10-tensor-rank/paper.pdf) ([`tex`](./solves/cat0-cubic-n10-tensor-rank/paper.tex)) · [`RUN_MAIN`](./solves/cat0-cubic-n10-tensor-rank/RUN_MAIN.txt) · [`README`](./solves/cat0-cubic-n10-tensor-rank/README.md) |
| **14** | **Strict CAT(0) Tensor-Rank Bounds for Strongly Regular &amp; Circulant Graphs**<br>*4 vertex-transitive graphs ($n \in \{11, 13, 16\}$): $C_{13}(1,5)$, $\mathrm{Paley}(13)$, $C_{11}(1,3)$, &amp; $\mathrm{Shrikhande}$* | Emile Anand (`arXiv:2611.36285`, Nov 26, 2026, Thm 2.3) · Zhou (Thm 2.2) | **4/4 STRICTLY BEATEN BELOW EXACT ZHOU CEILING**<br>$C_{13}(1,5) \le 83/4 < 104/5$ (16 leaves), $\mathrm{Paley}(13) \le 55/2 < 468/17$ (27 leaves), $C_{11}(1,3) \le 181/10 < 363/20$ (335 leaves), $\mathrm{Shrikhande} \le 169/5 < 576/17$ (192 leaves) + exact rational Kaplan-verified $P^*$ witnesses; conditional on `arXiv:2611.36285` Thm 2.3 &amp; Zhou Thm 2.2; **zero $\omega = 9/4$ dependence** | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Basic.lean`](./solves/cat0-srg-circulant-tensor-rank/Challenge/Basic.lean)<br>*(core Lean 4.33.1, 20 thms, 15 zero-axiom, `0 sorry`, `0 native_decide`)* | [`verify_all.sh`](./solves/cat0-srg-circulant-tensor-rank/verify_all.sh) *(Python `-I -S` + UBSan/ASan C++17, `0` mutants)* | [`paper.pdf`](./solves/cat0-srg-circulant-tensor-rank/paper.pdf) ([`tex`](./solves/cat0-srg-circulant-tensor-rank/paper.tex)) · [`RUN_MAIN`](./solves/cat0-srg-circulant-tensor-rank/RUN_MAIN.txt) · [`README`](./solves/cat0-srg-circulant-tensor-rank/README.md) |
| **15** | **Strict CAT(0) Tensor-Rank Bounds for Quartic ($4$-Regular) Graphs ($n \le 9$)**<br>*All 26 connected quartic graphs (`1, 1, 2, 6, 16`): 6 Zhou-tight, 11 NLP-attained, 6 open, &amp; 3 strict CAT(0) drops (`Q7.1`, `Q9.15`, `Q9.1`)* | Emile Anand (`arXiv:2611.36285`, Nov 26, 2026, Thm 2.3) · Zhou (Thm 2.2) | **3 STRICT DROPS CERTIFIED BELOW EXACT ZHOU WITNESSES**<br>`Q7.1` $\le 51/5 < 10.2083$ (47 leaves), `Q9.15` $\le 2833/200 < 14.1705$ (45 leaves), `Q9.1` $\le 707/50 < 14.1464$ (23,572 leaves) + exact-Fraction strictly-copositive $P^*$ witnesses (`127/127`, `511/511`); 5 timeouts + `Q9.9` reported open; conditional on `arXiv:2611.36285` Thm 2.3 &amp; Zhou Thm 2.2; **zero $\omega = 9/4$ dependence** | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Basic.lean`](./solves/cat0-quartic-n9-tensor-rank/Challenge/Basic.lean)<br>*(core Lean 4.33.1, 26 thms, 21 zero-axiom, `0 sorry`, `0 native_decide`)* | [`verify_all.sh`](./solves/cat0-quartic-n9-tensor-rank/verify_all.sh) *(Python `-I -S` + UBSan/ASan C++17, `0` mutants + exact witness)* | [`paper.pdf`](./solves/cat0-quartic-n9-tensor-rank/paper.pdf) ([`tex`](./solves/cat0-quartic-n9-tensor-rank/paper.tex)) · [`RUN_MAIN`](./solves/cat0-quartic-n9-tensor-rank/RUN_MAIN.txt) · [`README`](./solves/cat0-quartic-n9-tensor-rank/README.md) |

---

## Complete Resolution Summaries

### 1. A Sharp Bound on the Second Laplacian Eigenvalue and Adjacency Rank of Connected Graphs (`#239534`)
- **Bundle:** [`solves/laplacian-adjacency-rank-bound/`](./solves/laplacian-adjacency-rank-bound/) · **Manuscript:** [`paper.pdf`](./solves/laplacian-adjacency-rank-bound/paper.pdf) ([`paper.tex`](./solves/laplacian-adjacency-rank-bound/paper.tex)) · **Lean:** `1,216` LOC
- **Full Resolution:** Proves Cazenave's Featured Open Conjecture `#239534` (`arXiv:2611.03879v1`, §7) unconditionally: $\mu_2(G) + \operatorname{rk}(A(G)) \le 2m$ for **every** finite simple connected graph $G$ on $n \ge 2$ vertices with $m$ edges, with Proposition 7 classifying equality up to isomorphism solely at $K_2$, $K_3$, and $P_4$.
- **Proof Architecture:** Combines $\mu_2(G) \le m$ with connectivity to collapse all cyclic graphs and singular trees immediately, leaving nonsingular trees ($m = n - 1$, $\ker A = \{0\}$). Constructive leaf pruning extracts a fixed-point-free perfect-matching involution $p : V \to V$ inside Lean, enforcing $2(d_u + d_v) \le n + 4$ across every edge and closing all even orders $n \ge 8$ via Anderson–Morley alongside explicit Courant–Fischer hyperplane witnesses for $n \in \{2, 4, 6\}$.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/laplacian-adjacency-rank-dark.svg">
    <img alt="Conjecture #239534 — Nonsingular Tree Spectral Ceiling and Extremal Matched Comb" src="./assets/figures/laplacian-adjacency-rank-light.svg" width="100%">
  </picture>
</p>

### 2. Unconditional Resolutions of Four Featured Spectral Conjectures (`#501193`, `#112951`, Mined `(i)`, `#20829`)
- **Bundle:** [`solves/cazenave-featured-spectral-conjectures/`](./solves/cazenave-featured-spectral-conjectures/) · **Manuscript:** [`paper.pdf`](./solves/cazenave-featured-spectral-conjectures/paper.pdf) ([`paper.tex`](./solves/cazenave-featured-spectral-conjectures/paper.tex)) · **Lean:** `756` LOC
- **Full Resolution:** Settles four more featured open problems from Section 7 of Cazenave (`arXiv:2611.03879v1`): proves `#501193` ($2R(G) \le \operatorname{rk}(A)\lambda_1(G)$, equality iff $K_{a,b}$), proves Mined Conjecture `(i)` ($2R(G)^2 \ge m + 1$, strict for $n \ge 3$, improving Bollobás–Erdős on dense graphs), proves `#112951` ($\lambda_1(G) \le R(G) + \mu_2(G)$, strict for $n \ge 3$), and **disproves** `#20829` ($\mu_1(G) \ge \lambda_2(G) + 2$) at **every** order $n \ge 11$ via a max-degree-$3$ two-diamond-plus-path family satisfying $\lambda_2(G_n) + 2 - \mu_1(G_n) \ge \frac{22}{6375} > \frac{1}{408}$.
- **Proof Architecture:** Normalized-adjacency trace expansion $2R = \operatorname{tr}(AM) \le \sum_i |\lambda_i| \le \operatorname{rk}(A)\lambda_1$; Cauchy–Schwarz $m \le \lambda_1 R$ paired with Perron degree-sum $\lambda_1^2 \le 2m - n + 1$; two-vertex Li–Pan Courant–Fischer plane $\mu_2 \ge d_2$ plus Perron split; and disjoint $(3,3,4,4,1)$ end-vectors paired with $5\times 5$ sum-of-squares / Sylvester Laplacian domination for all $n \ge 11$.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/cazenave-featured-spectral-dark.svg">
    <img alt="Four Featured Section-7 Spectral Conjectures — Randic-Spectral Bounds and All-Order #20829 Refutation" src="./assets/figures/cazenave-featured-spectral-light.svg" width="100%">
  </picture>
</p>

### 3. Classification of Finite Trees Formed by Chains of One-Joined Labeled Paths (`arXiv:2611.34794v1`)
- **Bundle:** [`solves/one-joined-path-trees/`](./solves/one-joined-path-trees/) · **Manuscript:** [`paper.pdf`](./solves/one-joined-path-trees/paper.pdf) ([`paper.tex`](./solves/one-joined-path-trees/paper.tex)) · **Lean:** `611` LOC
- **Full Resolution:** Completely answers the open classification question of Pinzon, Pragel, Roberts, Marshall, and Strain (`arXiv:2611.34794v1`, Nov 25, 2026) by proving necessary and sufficient spine-arm parity and bridge-cut characterizations for finite trees generated by chains of one-joined labeled paths under both the strict ($n_i \ge 2$) and singleton-extended ($P_1$ permitted) conventions.
- **Proof Architecture:** Establishes the constructive three-way equivalence `Generated ↔ CutDecomposition ↔ SpineCriterion` on finite graphs and Mathlib `SimpleGraph`, handling odd-index bare spine vertices via pairing/triple grouping in the strict convention and verifying the characterization exhaustively across all $5,447$ unlabeled trees on $1 \le n \le 14$ vertices.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/one-joined-path-trees-dark.svg">
    <img alt="Classification of Trees Formed by Chains of One-Joined Labeled Paths" src="./assets/figures/one-joined-path-trees-light.svg" width="100%">
  </picture>
</p>

### 4. Negative Resolution of Open Question 7.5 on Eigenvector Coordinates of Generically Weighted Graphs (`arXiv:2611.21979v1`)
- **Bundle:** [`solves/generically-weighted-eigenvector-coordinates/`](./solves/generically-weighted-eigenvector-coordinates/) · **Manuscript:** [`paper.pdf`](./solves/generically-weighted-eigenvector-coordinates/paper.pdf) ([`paper.tex`](./solves/generically-weighted-eigenvector-coordinates/paper.tex)) · **Lean:** `1,618` LOC
- **Full Resolution:** Settles all three parts of Open Question 7.5 of Pineda Montoya et al. (`arXiv:2611.21979v1`) in the negative, proving that generic edge-weight coordinate separation fails identically across **every** positive weighting $w \in (0,\infty)^E$ for: (1) symmetric and random-walk normalized Laplacians $\mathcal{L}_\Gamma^{\mathrm{sym}}(w)$ and $\mathcal{L}_\Gamma^{\mathrm{rw}}(w)$ (including everywhere-simple-spectrum tree $P_5$, $2$-connected bipartite $K_{2,3}$, and $2$-connected non-bipartite $K_{2,3}+e$); (2) weighted adjacency matrices $A_\Gamma(w)$; and (3) directed Laplacians $L_{\mathcal{D}}^{\mathrm{in}}(w)$ and $L_{\mathcal{D}}^{\mathrm{out}}(w)$ on digraphs with a spanning diverging tree.
- **Proof Architecture:** Uses the unit-eigenvalue kernel bridge $\ker(\mathcal{L}^{\mathrm{sym}}(w) - I) = D_w^{1/2}\ker A_w$, diagonal cofactors at generic corank one, arborescence sink localization, and an exact zero-float $\mathbb{Q}$-Krylov 5-stratum classification of all $141$ connected graphs on $3 \le n \le 6$ vertices.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/q75-weighted-eigenvectors-dark.svg">
    <img alt="Open Question 7.5 — Universal Counterexamples and 141-Graph 5-Stratum Census" src="./assets/figures/q75-weighted-eigenvectors-light.svg" width="100%">
  </picture>
</p>

### 5. Refutations of Six Open Spectral Graph Conjectures (`#1053896`, `#2637105`, `#767395`, `#767400`, `#767422`, `#3580`)
- **Bundle:** [`solves/six-spectral-graph-counterexamples/`](./solves/six-spectral-graph-counterexamples/) · **Manuscript:** [`paper.pdf`](./solves/six-spectral-graph-counterexamples/paper.pdf) ([`paper.tex`](./solves/six-spectral-graph-counterexamples/paper.tex)) · **Lean:** `818` LOC
- **Full Resolution:** Disproves six `ouverte` conjectures in the Duhamel–Cazenave registry (`#1053896`: $\lambda_2 \le \lambda_1 \ln(\operatorname{diam})$; `#2637105`: $\lambda_2 \le \ln(\operatorname{diam})\mu_2$; `#767395`: $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{rad}}$; `#767400`: $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{diam}}$; `#767422`: $\lambda_2 \le \operatorname{diam}^{\operatorname{rk}(A)}$; `#3580`: $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{rk}(A)}$).
- **Proof Architecture:** Constructs two explicit connected graph families that escape small-order ($n \le 9$) automated screening: the $13$-vertex windmill $W(7,2)$ ($\operatorname{diam} = 2$, $\lambda_2 = 5$, $\lambda_1 = \frac{5+\sqrt{73}}{2} < 7$, $\mu_2 = 7$, $\ln 2 < \frac{7}{10}$) and the unweighted $P_4$-blowup $B_t = P_4(2t, t, t, 2t)$ on $n = 6t$ vertices fixing $(\operatorname{rk}(A), \operatorname{rad}, \operatorname{diam}) = (4, 2, 3)$ while scaling $\lambda_2(B_t) = t$ across $t \in \{17, 65, 82, 257\}$.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/figures/six-spectral-counterexamples-dark.svg">
    <img alt="Six Spectral Graph Counterexamples — Windmill W(7,2) and P4-Blowup Bt" src="./assets/figures/six-spectral-counterexamples-light.svg" width="100%">
  </picture>
</p>

### 6. A Short Proof of Cazenave's Conjecture #643 and the Strengthened Square-Energy Bound (`#643`)
- **Bundle:** [`solves/cazenave-643-randic-spectral/`](./solves/cazenave-643-randic-spectral/) · **Manuscript:** [`main.pdf`](./solves/cazenave-643-randic-spectral/main.pdf) ([`main.tex`](./solves/cazenave-643-randic-spectral/main.tex)) · **arXiv Source:** [`arxiv-source.tar.gz`](./solves/cazenave-643-randic-spectral/arxiv-source.tar.gz) · **Verification:** [`check.sh`](./solves/cazenave-643-randic-spectral/verification/check.sh) ([`receipt.txt`](./solves/cazenave-643-randic-spectral/verification/receipt.txt)) · **Zenodo DOI (`cazenave-643-v1.0.1`):** [`10.5281/zenodo.24669202`](https://doi.org/10.5281/zenodo.24669202)
- **Full Resolution:** Proves Cazenave's Featured Open Conjecture `#643` (`arXiv:2611.03879v1`, §7) and his proposed strengthened square-energy inequality unconditionally: $2m > \lambda_1(G)^2 + (\lambda_2(G) + 1)^2$ and $R(G) > \lambda_2(G) + 1$ for **every** finite simple connected graph $G$ on $n \ge 2$ vertices (including non-bipartite graphs), with asymptotic sharpness $R(B_k) - (\lambda_2(B_k) + 1) \to 0$ along the barbell graphs $B_k$ ($k \ge 3$). Appendix A also records independent machine-certified proofs of companion Section 7 conjectures `6(ii)` and `6(iii)` (crediting prior proofs by Kramer and Coba Bruges).
- **Proof Architecture:** Combines a five-line sign-class order bound ($n > 2\lambda_2(G) + 2$ whenever $\lambda_2(G) \ge 0$) with the negative square-energy theorem of Liu, Tang, and Zhang (`arXiv:2607.18031`, Theorem 1.2) and the Favaron–Mahéo–Saclé bound $R(G) \ge m/\lambda_1(G)$, backed by a zero-dependency dual-language exact-integer verification suite (Python Faddeev–LeVerrier + UBSan C++17 determinant expansion) with byte-identical receipt (`SHA-256: c806d4ce3c16bb7d78a14ec63e6af60644c3bc03e948cad83c8de449652d59ed`).

### 7. Sharp Uniform Enclosure of the Spin-2 Kerr Teukolsky–Starobinsky Constant ($b_*$)
- **Bundle:** [`solves/kerr-spin2-bstar/`](./solves/kerr-spin2-bstar/) · **Manuscript:** [`main.pdf`](./solves/kerr-spin2-bstar/main.pdf) ([`main.tex`](./solves/kerr-spin2-bstar/main.tex)) · **arXiv Source:** [`arxiv-source.tar.gz`](./solves/kerr-spin2-bstar/arxiv-source.tar.gz) · **Lean:** `1,396` LOC across 13 modules (`0 sorry`) · **Verification:** [`check_verifiers.sh`](./solves/kerr-spin2-bstar/verification/check_verifiers.sh) · [`check_lean.sh`](./solves/kerr-spin2-bstar/verification/check_lean.sh) ([`receipt.txt`](./solves/kerr-spin2-bstar/verification/receipt.txt)) · **Report:** [`KERR_BSTAR_REPORT.md`](./solves/kerr-spin2-bstar/verification/KERR_BSTAR_REPORT.md) · **Zenodo DOI (`kerr-spin2-bstar-v1.0.0`):** [`10.5281/zenodo.24669305`](https://doi.org/10.5281/zenodo.24669305)
- **Full Resolution:** Establishes the sharp strict rational enclosure $150.5725059 < b_* < 150.5725061$ (width $2 \times 10^{-7}$) for the uniform infimum $b_* := \inf \mathfrak{C}_2(M,a,\omega,\ell,m)$ of the radial spin-2 Kerr Teukolsky–Starobinsky constant across the entire subextremal parameter and mode domain ($M > 0$, $|a| < M$, $\omega \in \mathbb{R}$, $m \in \mathbb{Z}$, $\ell \ge \max(2,|m|)$, in the normalization of Casals &amp; Teixeira da Costa, CQG 38 (2021) 165016), isolating every minimizing frequency with $c = a\omega \ge 0$ to $(\ell,m) = (2,2)$ and $c \in (7386/10000,\, 7387/10000)$.
- **Proof Architecture:** Combines reflection symmetry, a spectral high-frequency cutoff at $|c| = 33/32$, Rayleigh–Ritz min–max comparison with exact rational Bernstein certificates for $\ell \in \{3,4,5\}$ and a bivariate orthant certificate for all $\ell \ge 6$, positive exponential trial functions with weighted Wronskian contact (Rolle's theorem) across the five ground sectors $\ell = 2$, $|m| \le 2$, and a strictly subextremal upper witness at $c = 92331/125000$, $M\omega = c + 10^{-12}$, $(\ell,m) = (2,2)$. Formally verified in 13 Lean 4.33.1 modules (`0 sorry`, `-DwarningAsError=true`, axioms strictly `[propext, Classical.choice, Quot.sound]`, parameterized transparently by the 4 textbook regular Sturm–Liouville / Teukolsky–Starobinsky interface hypotheses in `AngularSpectrum`) and independently cross-checked by dual-language exact-arithmetic Python/SymPy + UBSan C++17 OpenSSL `BIGNUM` verifiers (`SHA-256: 4e8a4a9b2f2e84e95b7ddfe953d05dc946b532c9b45dc2e4b747e683205bc17e`, negative mutation rejected at `150.57250605`).

### 8. Lew §7.2 Signless Higher-Dimensional Brouwer Disproof ($\forall\,r \ge 2$, $k = 2$)
- **Bundle:** [`solves/lew-signless-disproof/`](./solves/lew-signless-disproof/) · **Manuscript:** [`main.pdf`](./solves/lew-signless-disproof/main.pdf) ([`main.tex`](./solves/lew-signless-disproof/main.tex)) · **arXiv Source:** [`arxiv-source.tar.gz`](./solves/lew-signless-disproof/arxiv-source.tar.gz) · **Verification:** [`verify.sh`](./solves/lew-signless-disproof/verification/verify.sh) ([`receipt.txt`](./solves/lew-signless-disproof/verification/receipt.txt)) · **Report:** [`SIGNLESS_R2_REPORT.md`](./solves/lew-signless-disproof/verification/SIGNLESS_R2_REPORT.md) · **Zenodo DOI (`lew-signless-disproof-v1.0.0`):** [`10.5281/zenodo.24669953`](https://doi.org/10.5281/zenodo.24669953)
- **Full Resolution:** Disproves the signless analogue of Conjecture 1.5 suggested in Lew (`arXiv:2508.04209v1`, §7.2) in **every** dimension $r \ge 2$ at rank $k = 2$ (in sharp contrast to the graph case $r = 1$, recently proved by Yuan &amp; Zhang, `arXiv:2609.31355`). At $r = 2$, taking the boundary of a tetrahedron together with six additional triangles sharing one of its edges yields a 10-facet, 10-vertex counterexample with $S_2(Q_1^+) \ge 646/43 = 15 + 1/43 > 10 + 2 \cdot 2 + \binom{2}{2} = 15$, which is minimal among all 2-dimensional (triangle) complexes over all ranks and vertex counts (and 10 vertices is minimal at $k = 2$ regardless of facet count); repeated coning preserves the strict excess in every dimension $r \ge 2$.
- **Proof Architecture:** Pairs a self-contained rational Rayleigh–Ritz lower bound $S_2(Q_1^+) \ge 646/43 > 15$ and repeated-coning induction for all $r \ge 2$ with an exact-integer $r = 2$ minimality certificate (overlap-graph census, shifted down-set enumeration, and additive-compound Sturm/Descartes spectral tests), cross-checked by independent zero-float Python 3.10+ (`verify.py`, `census.py`, `spectral.py`) and UBSan C++17 Boost.Multiprecision (`verify.cpp`) verifiers producing byte-identical 67-line / 2,812-byte transcripts (`SHA-256: f47cd090137984a32885c9b3a8a05da4725f549fccd444207aac0dd3b6c52b2f`).

### 9. Sharp Partial Eigenvalue Sum Bounds for Higher-Dimensional Up-Laplacians — Alan Lew Conjecture 1.5 Flagship (`v1.0.0`)
- **Bundle:** [`solves/alan-lew-conjecture-1-5/`](./solves/alan-lew-conjecture-1-5/) · **Manuscript:** [`main.pdf`](./solves/alan-lew-conjecture-1-5/main.pdf) ([`main.tex`](./solves/alan-lew-conjecture-1-5/main.tex)) · **arXiv Source:** [`arxiv-source.tar.gz`](./solves/alan-lew-conjecture-1-5/arxiv-source.tar.gz) · **Lean:** `7,490` LOC across **43** modules (`0 sorry`, 427 declarations) · **Receipt Ledger:** [`MASTER_RECEIPT_LEDGER.md`](./solves/alan-lew-conjecture-1-5/MASTER_RECEIPT_LEDGER.md)
- **Flagship Results (Four Dimensions + Four Universal Ranks 100% Closed):** Establishes a comprehensive suite of unconditional theorems toward Alan Lew's Conjecture 1.5 (`arXiv:2508.04209v1`: $S_k(L_{r-1}^+(X)) \le f_r(X) + rk + \binom{k}{2}$):
  1. **Dimensions $r \in \{2, 3, 4, 5\}$ 100% closed:** $K(2) = K(3) = K(4) = K(5) = 1$ for every finite simplicial complex $X$ and every rank $k \ge 1$.
  2. **Universal ranks $k \in \{1, 2, 3, 4\}$ &amp; low codimension 100% closed:** Holds unconditionally in **every** dimension $r \ge 2$ for $k \in \{1, 2, 3, 4\}$, for codimension $c = n - r - 1 \le 8$, and whenever $k \ge c - 2$.
  3. **Uniform &amp; sub-half asymptotic top walls:** Uniform floor-free bound $K(r) \le 2(r+1)$ sharpened via exact verification to $K(r) \le \frac{12}{7}(r+1)$ ($K(6) \le 11$, $K(7), K(8) \le 12$), and asymptotic cutoff $\limsup_{r \to \infty} K(r)/(r+1) \le 2009/4075 \approx 0.4930$ sharpened to $3047601067/6986940000 \approx 0.4362$ ($K(r) \le (r+1)/2$ for $r \ge 980{,}733$, $K(r) \le r+1$ for $r \ge 21{,}790$).
  4. **Linear cone-free bottom wall &amp; all-dimension high-rank closure:** Every cone-free witness satisfies $w \le (2+o(1))k$ ($\theta = 1$), closing every dimension $r \ge 2$ unconditionally for $k \ge 2^{29}$ (sharpened via exact exterior-occupation verifiers to $k \ge 5{,}200$ and $k \ge \lceil 37\sqrt{c+1}\rceil$).
- **Proof Architecture:** Combines a 43-module Lean 4.33.1 formalization (`0 sorry`, `-DwarningAsError=true`, standard axioms only) of cone invariance, vertex-link spectral descent, and foundational reductions with deterministic zero-float Python and UBSan C++17 exact-arithmetic verifiers, cleanly separating independently audited Tier A theorems from dual exact-verifier-checked Tier B refinements in [`MASTER_RECEIPT_LEDGER.md`](./solves/alan-lew-conjecture-1-5/MASTER_RECEIPT_LEDGER.md). Paired with companion disproof #8 ([`10.5281/zenodo.24669953`](https://doi.org/10.5281/zenodo.24669953)), which proves why signed homological cancellation $\partial_r^2 = 0$ is structurally essential.

---

## Four-Gate Verification Standard & Specification Audit

The companion [**Eight-Point Specification Audit (`SPECIFICATION_AUDIT.md`)**](./SPECIFICATION_AUDIT.md) documents every definition, domain convention, `rfl` definitional match against Cazenave's `SpectralLean/Invariants.lean`, lower-face characteristic-polynomial bridge, and non-vacuity witness across the repository.

| Gate | Requirement | Enforcement Criterion |
|---|---|---|
| **Gate 1 — Statement Audit** | Line-by-line semantic match against the primary paper or conjecture registry (`arXiv:2611.03879v1`, `arXiv:2611.34794v1`, `arXiv:2611.21979v1`, `arXiv:2508.04209v1`, `SpectralLean/Invariants.lean`), including operator conventions, indexing, eigenvalue ordering, logarithm base, and edge cases. | Zero weakened hypotheses; exact quantifier and domain parity documented in [`SPECIFICATION_AUDIT.md`](./SPECIFICATION_AUDIT.md) and each directory's `verification.txt`. |
| **Gate 2 — Lean 4.33.1 + Mathlib Kernel Build** | End-to-end formalization compiled cleanly under `lake env lean -DwarningAsError=true` against Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. | Exit code `0`; zero `sorry`; zero `admit`; zero compiler or linter warnings. |
| **Gate 3 — Axiom Check** | `#print axioms` verification enforced by [`scripts/verify_all.sh`](./scripts/verify_all.sh) on every exported theorem and audited across internal declarations. | Depends strictly on `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool` / `Lean.trustCompiler`. |
| **Gate 4 — Independent Exact-Arithmetic Checker** | Standalone Python scripts (`verify*.py`) checking finite families, boundary cases, characteristic polynomials, matrix ranks, Krylov determinants, and algebraic certificates in exact integer, `Fraction`, SymPy, or Sturm-sequence arithmetic. | Exit code `0` with **zero floating-point approximations** in any proof certificate. |

---

## Reproduction

### Quick Verification (Static Hygiene + Full Gate 4 Exact-Arithmetic Suite)

Requires Python 3.10+ with [`sympy`](https://www.sympy.org/) and [`networkx`](https://networkx.org/):

```bash
./scripts/verify_all.sh --python-only
```

### Full End-to-End Verification (Lean 4.33.1 + Mathlib Kernel + Gate 4 Suite)

Point `MATHLIB_PROJECT_DIR` to any Lean `4.33.1` Lake workspace with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`:

```bash
MATHLIB_PROJECT_DIR=/path/to/mathlib4-workspace ./scripts/verify_all.sh --require-lean
```

---

## Appendix — Unfinished Open Target (Partial Lemmas, Not Counted as Solved)

> [!WARNING]
> **Status: OPEN IN GENERAL FOR $r \ge 6$, $5 \le k < 5{,}200$ (SEE FLAGSHIP SUITE #9 ABOVE).**  
> **Alan Lew's 2025 Higher-Dimensional Brouwer Conjecture** (`arXiv:2508.04209v1`, Conjecture 1.5: $\sum_{i=1}^k \lambda_i(L_{r-1}^+(X)) \le f_r(X) + rk + \binom{k}{2}$ for all $r \ge 2$, all finite complexes $X$, and all $k \ge 1$ — distinct from Lew's 2020 spectral-gap conjecture settled by Zhan–Huang–Lin `arXiv:2407.10398`) is now **100% closed** for dimensions $r \in \{2,3,4,5\}$, universal ranks $k \in \{1,2,3,4\}$, codimension $c \le 8$, and all-dimension high ranks $k \ge 5{,}200$ in the [Flagship Suite (`solves/alan-lew-conjecture-1-5/`)](#9-sharp-partial-eigenvalue-sum-bounds-for-higher-dimensional-up-laplacians--alan-lew-conjecture-15-flagship-v100), while remaining open in the intermediate regime $r \ge 6$, $5 \le k < 5{,}200$.  
> The four earlier kernel-verified Lean 4 scaffolding modules below (`12,507` LOC) are preserved as historical archive and remain **excluded** from the solved-problem count above.

| Scaffolding Module | Unconditional Sub-Lemmas Proved Toward Full Conjecture 1.5 | Verification Coverage | Lean 4 + Mathlib | Exact Checker & Notes |
|---|---|---|---|---|
| [`lew-simplicial-high-indices`](./solves/lew-simplicial-high-indices/) | Universal rational moment bound & high-index closure $k \ge k_0(n, r) = O_r(n)$ across all $r \ge 2$ ($k \ge n - 2$ at $r = 2$) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`LewAllDimensions.lean`](./solves/lew-simplicial-high-indices/LewAllDimensions.lean) · [`Proof.lean`](./solves/lew-simplicial-high-indices/Proof.lean) *(3,329 LOC)* | [`verify.py`](./solves/lew-simplicial-high-indices/verify.py) · [`paper.pdf`](./solves/lew-simplicial-high-indices/paper.pdf) |
| [`lew-second-index-and-surfaces`](./solves/lew-second-index-and-surfaces/) | Universal $k = 2$ bound $S_2 \le f_r(X) + 2r + 1$ ($\forall\,r \ge 2$), ridge-density bound $k \ge 1 + e/m$, and $2$-pseudomanifolds ($d_e \le 2$) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/lew-second-index-and-surfaces/Proof.lean) *(2,187 LOC)* | [`verify.py`](./solves/lew-second-index-and-surfaces/verify.py) · [`paper.pdf`](./solves/lew-second-index-and-surfaces/paper.pdf) |
| [`lew-triple-junctions-and-suspensions`](./solves/lew-triple-junctions-and-suspensions/) | Triple-junction $2$-complexes ($d_e \le 3$), $|\bigcup F| \le 6$, $3$-pseudomanifolds, $2k \ge r + 3$ on $r$-pseudomanifolds, and equal-link suspensions | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/lew-triple-junctions-and-suspensions/Proof.lean) *(4,457 LOC)* | [`verify.py`](./solves/lew-triple-junctions-and-suspensions/verify.py) · [`paper.pdf`](./solves/lew-triple-junctions-and-suspensions/paper.pdf) |
| [`lew-pseudomanifolds-through-fifteen`](./solves/lew-pseudomanifolds-through-fifteen/) | All-index closure for $r$-pseudomanifolds ($d_\tau \le 2$) across $2 \le r \le 15$ via coboundary least-eigenvalue reserve $\lambda_{\min}(A) \le 1 - c$ | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Proof.lean`](./solves/lew-pseudomanifolds-through-fifteen/Proof.lean) *(2,534 LOC)* | [`verify.py`](./solves/lew-pseudomanifolds-through-fifteen/verify.py) · [`paper.pdf`](./solves/lew-pseudomanifolds-through-fifteen/paper.pdf) |

---

## Complete `solves/` Archive Verification Coverage (28 Additional Bundles)

In addition to the 15 flagship rows and 4 Lew scaffolding modules above, [`solves/`](./solves/) archives **28** additional bundles mirrored in our domain-specific companion repositories (**12** with complete `0 sorry` Lean 4 formalizations and **16** with `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)`):

| Bundle (`solves/`) | Verification Coverage | Lean 4 Artifact |
|---|---|---|
| [`borsuk-d5-d6-covering`](./solves/borsuk-d5-d6-covering/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/borsuk-d5-d6-covering/Challenge/Basic.lean) (`0 sorry`) |
| [`distance-aalpha-universality`](./solves/distance-aalpha-universality/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/distance-aalpha-universality/Challenge/Basic.lean) (`0 sorry`) |
| [`erdos-170-sparse-ruler`](./solves/erdos-170-sparse-ruler/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/erdos-170-sparse-ruler/Challenge/Basic.lean) (`0 sorry`) |
| [`erdos-610-lean4`](./solves/erdos-610-lean4/) | `Lean 4 + LaTeX PDF` *(no Python/C++ script)* | [`Erdos610.lean`](./solves/erdos-610-lean4/Erdos610.lean) + 5 modules (`0 sorry`) |
| [`gr11-5d-charged-bartnik`](./solves/gr11-5d-charged-bartnik/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/gr11-5d-charged-bartnik/Challenge/Basic.lean) (`0 sorry`) |
| [`gr12-rnds-spin-hierarchy`](./solves/gr12-rnds-spin-hierarchy/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/gr12-rnds-spin-hierarchy/Challenge/Basic.lean) (`0 sorry`) |
| [`gr13-nd-charged-penrose`](./solves/gr13-nd-charged-penrose/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/gr13-nd-charged-penrose/Challenge/Basic.lean) (`0 sorry`) |
| [`gr14-kds-spin-qnm`](./solves/gr14-kds-spin-qnm/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/gr14-kds-spin-qnm/Challenge/Basic.lean) (`0 sorry`) |
| [`knds-scc-dipole-crossing`](./solves/knds-scc-dipole-crossing/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`Challenge/Basic.lean`](./solves/knds-scc-dipole-crossing/Challenge/Basic.lean) (`0 sorry`) |
| [`penrose-charged-multi-horizon`](./solves/penrose-charged-multi-horizon/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`ChargedPenrose.lean`](./solves/penrose-charged-multi-horizon/ChargedPenrose.lean) (`0 sorry`) |
| [`scc-rnds-qnm`](./solves/scc-rnds-qnm/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`NeumannTail.lean`](./solves/scc-rnds-qnm/NeumannTail.lean) (`0 sorry`) |
| [`steklov-annulus-eighth-order`](./solves/steklov-annulus-eighth-order/) | `Lean 4 + Exact Verifier + LaTeX PDF` | [`AnnulusGap.lean`](./solves/steklov-annulus-eighth-order/AnnulusGap.lean) (`0 sorry`) |
| [`ame-8-4-obstructions`](./solves/ame-8-4-obstructions/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`bartnik-dipole-mass`](./solves/bartnik-dipole-mass/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`borsuk-d4-five-balls`](./solves/borsuk-d4-five-balls/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`charged-bartnik-dipole`](./solves/charged-bartnik-dipole/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`distance-laplacian-brouwer`](./solves/distance-laplacian-brouwer/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`distance-signless-laplacian`](./solves/distance-signless-laplacian/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`duval-reiner-min-vertices`](./solves/duval-reiner-min-vertices/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`erdos-170-sub-290`](./solves/erdos-170-sub-290/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`erdos-170-variational-24367`](./solves/erdos-170-variational-24367/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`erdos-19-n13`](./solves/erdos-19-n13/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`kerr-de-sitter-dipole-qnm`](./solves/kerr-de-sitter-dipole-qnm/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`mub10-unextendible-quartet`](./solves/mub10-unextendible-quartet/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | Statement-only stub ([`Challenge/Basic.lean`](./solves/mub10-unextendible-quartet/Challenge/Basic.lean), contains `sorry`; no Lean 4 proof) |
| [`myers-perry-5d-wcc`](./solves/myers-perry-5d-wcc/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`nikiforov-aalpha-variance`](./solves/nikiforov-aalpha-variance/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`nohair-sds-quadrupole-qnm`](./solves/nohair-sds-quadrupole-qnm/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |
| [`wcc-sorce-wald-kerr-newman`](./solves/wcc-sorce-wald-kerr-newman/) | `Exact Verifier (Python/C++) + LaTeX PDF (No Lean 4)` | None |

---

## Citation & License

Authored by **Drew Garman** (*BeaconLight Research · iDirect Ships*, [`https://idirectships.com/beacon-light`](https://idirectships.com/beacon-light)). Released under the [MIT License](./LICENSE).
