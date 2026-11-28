# Universal Moment Bounds and High-Index Resolution of Lew's Higher-Dimensional Brouwer Conjecture

**Author:** Drew Garman (*Beacon Light · iDirect Ships*, [`drewgarman.dev`](https://drewgarman.dev) · [`idirectships.com/beacon-light`](https://idirectships.com/beacon-light))  
**Date:** November 28, 2026  
**MSC 2020:** Primary `05E45`, `05C50`; Secondary `15A42`, `68V20` (`math.CO`)  
**Target Problem:** Alan Lew, *"Sums of Laplacian eigenvalues and sums of degrees"*, [`arXiv:2508.04209v1`](https://arxiv.org/abs/2508.04209) (Conjecture 1.5, August 2025)  
**Formal Verification:** Lean 4.33.1 + Mathlib (`3,329` lines across [`LewAllDimensions.lean`](./LewAllDimensions.lean) and [`Proof.lean`](./Proof.lean), `0` warnings, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) + exact symbolic SymPy checkers ([`verify.py`](./verify.py), [`verify_lew_general_r.py`](./verify_lew_general_r.py))

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/lew-simplicial-high-indices-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="../../assets/figures/lew-simplicial-high-indices-light.svg">
    <img alt="Universal rational moment bound vs. Lew's higher-dimensional Brouwer bound and unique cone extremizer" src="../../assets/figures/lew-simplicial-high-indices-light.svg" width="100%">
  </picture>
</p>

---

## Overview

In August 2025, Alan Lew ([`arXiv:2508.04209v1`](https://arxiv.org/abs/2508.04209), Conjecture 1.5) proposed a simplicial generalization of Brouwer's Laplacian eigenvalue sum conjecture: for every finite simplicial complex $X$, every dimension $1 \le r \le \dim X$, and every $1 \le k \le f_{r-1}(X)$, the sum $S_k(L_{r-1}^+(X))$ of the $k$ largest eigenvalues of the upper $(r-1)$-dimensional Hodge Laplacian $L_{r-1}^+(X) = \partial_r \partial_r^{\mathsf T}$ satisfies

$$S_k\bigl(L_{r-1}^+(X)\bigr) \;\le\; f_r(X) + \binom{k}{2} + r k.$$

While Kothari and Tudose ([`arXiv:2606.12197`](https://arxiv.org/abs/2606.12197), June 2026) recently settled the graph case ($r = 1$), Conjecture 1.5 remained open for $r \ge 2$ aside from $k = 1$ (Lew, Proposition 7.4) and link-based bounds with leading coefficient $\frac{r+1}{2} f_r(X)$ (Zhang–Song–Fan, [`arXiv:2607.20910`](https://arxiv.org/abs/2607.20910), Theorem 1.6).

This repository and archival bundle establish a **universal rational moment bound in every dimension $r \ge 2$** via an unsigned-incidence recursion on the fourth-order boundary overlap kernel $K_{tu} = \langle b_t, b_u \rangle^2$, resolving Lew's Conjecture 1.5 across all high spectral indices $k \ge k_0(n, r) = O_r(n)$ out of $R = \binom{n-1}{r} = \Theta_r(n^r)$ ambient cycle-space indices (at most $R$ positive eigenvalues) without invoking the graph Brouwer theorem:

1. **Theorem 1.1 — All-Dimension Universal Rational Moment Bound (`LewAllDimensions.lew_moment_bound_general`):** For every $r \ge 2$, every simplicial complex $X$ on $n \ge r + 1$ vertices, and every $1 \le k \le R = \binom{n-1}{r}$,
   $$S_k\bigl(L_{r-1}^+(X)\bigr) - f_r(X) \;\le\; M_{n,r}(k) \;\coloneqq\; \frac{n k \bigl((r - 1)R + k\bigr)}{r R + k}.$$
   At $k=R$, the complete family attains $M_{n,r}(R)=\frac{n r R}{r+1}=r\binom{n}{r+1}$. For $k>R$, the sum has reached the trace and $H_r(k)>H_r(R)\ge M_{n,r}(R)$, where $H_r(k)=\binom{k}{2}+rk$. The envelope is also attained at the cone multiplicity index $k = d = \binom{n-2}{r-1}$ by the simplicial cone $v_0 * K_{n-1}^{(r)}$ in every dimension $r \ge 2$.
2. **Theorem 1.2 — High-Index Resolution in Every Dimension $r \ge 2$ (`lew_high_indices_general`, `lew_high_indices_general_strict`, `lew_high_indices_from_cone_dim`):** Letting $a = rR + 2r - 1 - 2n$, $b = R\bigl(r(2r-1) - 2n(r-1)\bigr)$, $\kappa(n, r) = \frac{1}{2}(-a + \sqrt{a^2 - 4b})$, and $k_0(n, r) = \lceil \kappa(n, r) \rceil$, we have $1 \le k_0(n, r) \le d \le R$, and Conjecture 1.5 holds for all $k \ge k_0(n, r)$ (strictly for $k > \kappa(n, r)$). At fixed $r \ge 2$, $k_0(n, r) = \frac{2(r-1)}{r} n + O_r(1) = O_r(n)$, strictly below $d = \binom{n-2}{r-1} = \Theta_r(n^{r-1})$ whenever $r \ge 3$, $n \ge r + 2$, and $(r, n) \ne (3, 5)$.
3. **Theorem 1.3 — Moment-Comparison Threshold & Strictness for Triangle Complexes ($r = 2$, `Proof.lean`):** At $r = 2$, the threshold polynomial factors over $\mathbb{Z}$ as $(k - n + 2)\bigl(k + (n - 1)(n - 3)\bigr)$, proving $S_k(L_1^+(X)) \le f_2(X) + \binom{k}{2} + 2k$ for all $k \ge n - 2$ (`lew_high_indices`) and strict inequality for all $k > n - 2$ (`lew_high_indices_strict`).
4. **Theorem 1.4 — Endpoint Equality Rigidity ($r = 2$, $k = n - 2$):** Equality holds at $r = 2$, $k = n - 2$ if and only if $X_2$ consists of all $\binom{n-1}{2}$ triangles containing one fixed apex vertex ($v_0 * K_{n-1}$).

---

## Verification Matrix & Scope Disclosure

The kernel proves the polynomial implications directly. Section 4 identifies their real root and integer ceiling and proves the threshold asymptotics. Sections 4 and 5 prove cone saturation and endpoint rigidity. SymPy checks the symbolic identities, 17 admissible parameter pairs and the finite triangle census.

| Result | Formal / Symbolic Artifact | Scope | Verification Tier |
|---|---|---|---|
| **Theorem 1.1** (Moment bound $M_{n,r}(k)$) | `LewAllDimensions.lew_moment_bound_general` | $\forall r \ge 2,\, n \ge r+1,\, 1 \le k \le R$ | **Lean 4.33.1 Kernel** |
| **Theorem 1.2(a)** (nonnegative polynomial) | `LewAllDimensions.lew_high_indices_general` | $\forall r \ge 2,\, k \ge 1,\, k^2+ak+b \ge 0$ | **Lean 4.33.1 Kernel** |
| **Theorem 1.2(a)** (positive polynomial) | `LewAllDimensions.lew_high_indices_general_strict` | $\forall r \ge 2,\, k \ge 1,\, k^2+ak+b > 0$ | **Lean 4.33.1 Kernel** |
| **Theorem 1.2(a)** (all $k \ge d$) | `LewAllDimensions.lew_high_indices_from_cone_dim` | $\forall r \ge 2,\, n \ge r+1,\, k \ge \binom{n-2}{r-1}$ | **Lean 4.33.1 Kernel** |
| **Theorem 1.3(a)** ($r = 2$ moment bound) | `LewHighIndices.lew_moment_bound` | $\forall n \ge 3,\, F,\, 1 \le k \le \binom{n-1}{2}$ | **Lean 4.33.1 Kernel** |
| **Theorem 1.3(b)** ($r = 2$, $k \ge n - 2$) | `LewHighIndices.lew_high_indices` | $\forall n \ge 3,\, F,\, k \ge n - 2$ | **Lean 4.33.1 Kernel** |
| **Theorem 1.3(b)** ($r = 2$, $k > n - 2$ strict) | `LewHighIndices.lew_high_indices_strict` | $\forall n \ge 3,\, F,\, k > n - 2$ | **Lean 4.33.1 Kernel** |
| **Lower-face spectrum** | `referee_face_spectrum` | Any lower-face set containing the facets of every selected simplex. Its descending spectrum gains exactly one trailing zero per omitted face. | **Lean 4.33.1 Kernel** |
| **Prop. 4.1 & Thm. 1.2(b,c)** (Cone saturation & $k_0 < d$) | `paper.pdf` §4 + `verify_lew_general_r.py` | $\forall r \ge 2,\, n \ge r+1$ (exact grid $r \le 4, n \le 9$) | **Analytic + SymPy** |
| **Theorem 1.4** ($r = 2$ cone necessity at $k = n - 2$) | `paper.pdf` §5 + `verify.py` | $\forall n \ge 3$ (exhaustive census $n \le 6$, $1{,}048{,}576$ families) | **Analytic + SymPy** |

The seven inequalities and the three spectrum bridge theorems use only `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms).

---

## Exact Threshold Grid ($r \in \{2, 3, 4\}$, $4 \le n \le 9$)

Verified by exact rational matrix arithmetic in [`verify_lew_general_r.py`](./verify_lew_general_r.py):

| $r$ | $n$ | $N = \binom{n}{r+1}$ | $R = \binom{n-1}{r}$ | $\max_{\mathbf{1}^\perp} \lambda(K)$ | $k_0(n, r)$ | Cone $d = \binom{n-2}{r-1}$ | Regime |
|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 4 | 4 | 3 | 8 | 2 | 2 | $k_0 = d = n - 2$ |
| 2 | 5 | 10 | 6 | 10 | 3 | 3 | $k_0 = d = n - 2$ |
| 2 | 6 | 20 | 10 | 12 | 4 | 4 | $k_0 = d = n - 2$ |
| 2 | 7 | 35 | 15 | 14 | 5 | 5 | $k_0 = d = n - 2$ |
| 2 | 8 | 56 | 21 | 16 | 6 | 6 | $k_0 = d = n - 2$ |
| 2 | 9 | 84 | 28 | 18 | 7 | 7 | $k_0 = d = n - 2$ |
| 3 | 4 | 1 | 1 | none | 1 | 1 | single $3$-simplex |
| 3 | 5 | 5 | 4 | 15 | 3 | 3 | exceptional equality $k_0 = d$ |
| 3 | 6 | 15 | 10 | 18 | 4 | 6 | $k_0 < d$ ($7 / 10$ cycle indices) |
| 3 | 7 | 35 | 20 | 21 | 5 | 10 | $k_0 < d$ ($16 / 20$ cycle indices) |
| 3 | 8 | 70 | 35 | 24 | 6 | 15 | $k_0 < d$ ($30 / 35$ cycle indices) |
| 3 | 9 | 126 | 56 | 27 | 8 | 21 | $k_0 < d$ ($49 / 56$ cycle indices) |
| 4 | 4 | — | — | — | — | — | inapplicable ($n < r + 1$) |
| 4 | 5 | 1 | 1 | none | 1 | 1 | single $4$-simplex |
| 4 | 6 | 6 | 5 | 24 | 3 | 4 | $k_0 < d$ ($3 / 5$ cycle indices) |
| 4 | 7 | 21 | 15 | 28 | 4 | 10 | $k_0 < d$ ($12 / 15$ cycle indices) |
| 4 | 8 | 56 | 35 | 32 | 6 | 20 | $k_0 < d$ ($30 / 35$ cycle indices) |
| 4 | 9 | 126 | 70 | 36 | 7 | 35 | $k_0 < d$ ($64 / 70$ cycle indices) |

### Exhaustive $r = 2$ Finite Census (`verify.py`)

| $n$ | $\binom{n}{3}$ | $S_n$-Isomorphism Orbits | Labeled Families $2^{\binom{n}{3}}$ | Labeled Endpoint Equalities ($k = n - 2$) |
|---:|---:|---:|---:|---:|
| 3 | 1 | 2 | 2 | 1 |
| 4 | 4 | 5 | 16 | 4 |
| 5 | 10 | 34 | 1,024 | 5 |
| 6 | 20 | 2,136 | 1,048,576 | 6 |

---

## Reproducing All Checks

### 1. Lean 4 Kernel Verification
In any Lean `4.33.1` + Mathlib workspace:

```bash
lake env lean -DwarningAsError=true LewAllDimensions.lean
lake env lean -DwarningAsError=true Proof.lean
```

Both files print the `#print axioms` audit for every public theorem and exit with code `0`.

### 2. Exact Symbolic & Census Verification (Python 3 + SymPy)

```bash
python3 -B verify_lew_general_r.py   # ~2s: all-dimension recursion, cone saturation & 18-row grid
python3 verify.py                    # ~90s: exact n<=8 frame checks + exhaustive n<=6 census (1,048,576 families)
```

### 3. Manuscript Compilation (`paper.tex` → `paper.pdf`)

```bash
tectonic -X compile paper.tex
```

---

## Repository Bundle Manifest

| File | Description | Lines / Size | SHA-256 |
|---|---|---|---|
| [`paper.pdf`](./paper.pdf) | Compiled `amsart` manuscript (12 pages, 0 warnings/errors) | 12 pp (191 KiB) | `4099afaab232c64a42e923a2b80e4d27a6708577500f9ab5dca57e2b77b79d11` |
| [`paper.tex`](./paper.tex) | Self-contained `arXiv` (`math.CO`) LaTeX + TikZ source | 839 lines | `e5e7ad78e3731f762df1c7f36dab2298e0f71123f46d0c3a3b5b465f662e6f87` |
| [`LewAllDimensions.lean`](./LewAllDimensions.lean) | Lean 4.33.1 + Mathlib proof for all dimensions $r \ge 2$ | 1,593 lines | `e16627a64d8e275d0fce41814022d4f47d227add6a28dcd0d75dd0a74d4f534b` |
| [`Proof.lean`](./Proof.lean) | Lean 4.33.1 + Mathlib proof for triangle complexes ($r = 2$) | 1,736 lines | `121a6fd1d5873b6c8a2e7ccfc90e6b2d6e8af48635a73b917b18f4d15a84ae94` |
| [`verify.py`](./verify.py) | Exact SymPy frame verifier ($n \le 8$) & exhaustive census ($n \le 6$) | 190 lines | `27719a0e820880fa45f5b5a46011f18057b457e0df9ce2df64d1287dab041d43` |
| [`verify_lew_general_r.py`](./verify_lew_general_r.py) | Exact SymPy all-dimension verifier ($r \in \{2,3,4\}, n \le 9$) | 133 lines | `0f3ffa692b6c2a252732ec7f1617896564f8a7894d8d36700b2e8c2dad8fd1ff` |
| [`verification.txt`](./verification.txt) | Complete 4-Gate formal verification receipt & axiom audit | — | — |
| [`lew-simplicial-high-indices-light.svg`](../../assets/figures/lew-simplicial-high-indices-light.svg) | Light-theme mathematical figure (bounds crossing & cone extremizer) | SVG | `3adc926f1c27260a9014be9c93c53907b5dd64dda54a6ba96dd3b41b38b10ada` |
| [`lew-simplicial-high-indices-dark.svg`](../../assets/figures/lew-simplicial-high-indices-dark.svg) | Dark-theme mathematical figure (bounds crossing & cone extremizer) | SVG | `b62c4d939459c33e5b3603fa581fb42ad48a34fbd715bd2c53cd5fd309dc73b7` |

---

## Citation

```bibtex
@misc{garman2026lew,
  author       = {Drew Garman},
  title        = {Universal Moment Bounds and High-Index Resolution of {L}ew's Higher-Dimensional {B}rouwer Conjecture},
  year         = {2026},
  month        = nov,
  institution  = {Beacon Light, iDirect Ships},
  url          = {https://idirectships.com/beacon-light},
  note         = {Beacon Light Archival Proof Bundle BL-003-01; Lean 4.33.1 + Mathlib formalization}
}
```
