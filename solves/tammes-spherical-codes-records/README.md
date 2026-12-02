# Simplex Generalized-Weighing Antiprism & Orthogonal Direct-Sum Spherical Codes — Thirty New World Records

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `52C17` (Packing and covering in $n$ dimensions), `05B20` (Combinatorial aspects of matrices), `68V20` (Formalization of mathematics)
- **Lean 4 Formalizations (`2,286` LOC total, `58` public theorems, `0 sorry`, `0 admit`, standard axioms `[propext, Classical.choice, Quot.sound]` only; verified on Lean `v4.35.0` and `v4.33.1`):**
  - [`TammesRound10Records.lean`](./TammesRound10Records.lean) (`805` LOC, `27` public theorems — 9 records on $S^{24}, S^{28}$ plus rational-Gram $S^{10}, S^{18}$ codes and $S^4$ cubic root isolation)
  - [`TammesRound11Records.lean`](./TammesRound11Records.lean) (`1,481` LOC, `31` public theorems — 21 additional records across $S^{25}$–$S^{31}$, including the universal $m$-simplex antiprism formula, the rational $t^* = 1/19$ code on $S^{30}$ from Paley $\mathrm{GW}(10, 9; \mathbb{Z}_4)$, $\mathrm{CW}(15, 12) = F_3 \otimes \mathrm{CW}(5, 4)$ on $S^{30}$, and the $X \oplus O_r$ orthogonal direct-sum lift theorem)

## Main Results

### 1. Universal $m$-Simplex Generalized-Weighing Antiprism Formula
For any $m \ge 1$, regular $m$-simplex $\Delta_m \subset S^{m-1}$, faithful representation $\rho : G \hookrightarrow O(m)$ of a subgroup $G \le S_{m+1}$ permuting $\Delta_m$, and $km \times km$ real block-weighing matrix $W \in (\{0\} \cup \rho(G))^{k \times k}$ of weight $s \ge 1$ satisfying $W W^T = s I_{mk}$, placing $k$ mutually orthogonal copies of $\Delta_m$ at latitude $+z$ and $k$ copies of $-\Delta_m$ twisted by $Q^T = s^{-1/2} W^T$ at latitude $-z$ yields an $N = 2(m+1)k$-point spherical code on $S^{mk} \subset \mathbb{R}^{mk+1}$ with exact contact parameter

$$t^*(m, s) = \frac{1}{2m\sqrt{s} + 1} = \frac{2m\sqrt{s} - 1}{4m^2 s - 1}, \qquad (4m^2 s - 1)\,t^2 + 2t - 1 = 0.$$

When $s = r^2$ is a perfect square, $t^* = \frac{1}{2mr + 1} \in \mathbb{Q}$ and the entire $N \times N$ Gram matrix is rational.

### 2. Orthogonal Direct-Sum Lift ($X \oplus O_r$)
For any $N$-point spherical code $X \subset S^{d-1}$ with maximum distinct inner product $\le t$ ($t \ge 0$), appending the $2r$ coordinate basis vectors $O_r = \{\pm e_{d+1}, \dots, \pm e_{d+r}\}$ produces an $(N + 2r)$-point spherical code $X \oplus O_r \subset S^{d+r-1}$ (and every subcode of size $N' \le N + 2r$) with the exact same contact bound $t$ (theorem `sphericalCode_orthoplex_lift`).

### 3. Complete Summary of All 30 Kernel-Verified World Records

Instantiating these theorems with four explicit weighing matrices verified inside the Lean 4 kernel yields **30 strict spherical-code world records**, strictly improving the published benchmarks on Henry Cohn's [`spherical-codes.org`](https://spherical-codes.org) tables across dimensions $d \in \{25, 26, 27, 29, 30, 31, 32\}$:

| Construction Family | Dimension $d$ (Sphere) | Record Sizes $N$ | Count | Exact Minimal Polynomial | Exact $t^*$ | Max Delta vs. `spherical-codes.org` | Lean 4 Module |
|---|---|---|---:|---:|---:|---:|---|
| 2-circulant $\mathrm{BH}(12,3)$ ($m=2, s=12$) | `25` ($S^{24}$) | `69..72` | 4 | $191t^2 + 2t - 1 = 0$ | $\frac{8\sqrt{3}-1}{191} \approx 0.06731103$ | `-0.005813` ($N=72$) | `TammesRound10Records.lean` |
| $\mathrm{BH}(12,3) \oplus O_1, O_2$ | `26` ($S^{25}$), `27` ($S^{26}$) | `(26, 72..74)`, `(27, 75..76)` | 5 | $191t^2 + 2t - 1 = 0$ | $\frac{8\sqrt{3}-1}{191} \approx 0.06731103$ | `-0.005016` ($26, 74$) | `TammesRound11Records.lean` |
| Paley-3 $\mathrm{CW}(14,13)$ ($m=2, s=13$) | `29` ($S^{28}$) | `80..84` | 5 | $207t^2 + 2t - 1 = 0$ | $\frac{4\sqrt{13}-1}{207} \approx 0.06484157$ | `-0.007176` ($N=84$) | `TammesRound10Records.lean` |
| Paley-3 $\mathrm{CW}(14,13) \oplus O_1, O_2, O_3$ | `30..32` ($S^{29}$–$S^{31}$) | `(30, 83..86)`, `(31, 87..88)`, `(32, 90)` | 7 | $207t^2 + 2t - 1 = 0$ | $\frac{4\sqrt{13}-1}{207} \approx 0.06484157$ | `-0.004560` ($30, 86$) | `TammesRound11Records.lean` |
| **Paley $\mathrm{GW}(10, 9; \mathbb{Z}_4)$** ($m=3, s=9$) & $\oplus O_1$ | `31` ($S^{30}$), `32` ($S^{31}$) | `(31, 78..80)`, `(32, 80..82)` | 6 | **$19t - 1 = 0$ ($\mathbb{Q}$)** | **$\frac{1}{19} \approx 0.05263158$** | `-0.005557` ($31, 80$) | `TammesRound11Records.lean` |
| **$\mathrm{CW}(15,12) = F_3 \otimes \mathrm{CW}(5,4)$** ($m=2, s=12$) & $\oplus O_1$ | `31` ($S^{30}$), `32` ($S^{31}$) | `(31, 89..90)`, `(32, 92)` | 3 | $191t^2 + 2t - 1 = 0$ | $\frac{8\sqrt{3}-1}{191} \approx 0.06731103$ | `-0.002409` ($31, 90$) | `TammesRound11Records.lean` |
| **Total** | **$d \in [25, 32]$** | **30 distinct $(d, N)$ pairs** | **30** | | | **up to `-0.007176`** | **2 modules (`58` thms)** |

### Flagship Rational-Gram Code on $S^{30}$ ($N = 80$, $t^* = 1/19$)
Instantiating the $m = 3$ regular-tetrahedron antiprism with the block-symmetric Paley generalized weighing matrix $\mathrm{GW}(10, 9; \mathbb{Z}_4)$ over $\mathbb{F}_9$ yields a 63-regular, 4-distance spherical code on $S^{30}$ ($d = 31, N = 80$) whose entire $80 \times 80$ Gram matrix is rational, with off-diagonal entries in $\{1/19, -1/19, -5/19, -7/19\}$ and exact contact parameter $t^* = 1/19$ (theorems `paleyGW10_s30_code`, `records_paleyGW10_six`).

### Additional Formalized Results
- Rational-Gram triangle antiprism codes on $S^{10}$ ($N = 30$, $t^* = 1/9$, from Paley-3 $\mathrm{CW}(5,4)$; `rational_code_s10_n30`) and $S^{18}$ ($N = 54$, $t^* = 1/13$, from $\mathrm{BH}(9,3) = F_3 \otimes F_3$; `rational_code_s18_n54`).
- Exact cubic root isolation (`s4Cubic_isolated_root`) and non-contact margin (`s4_ac_margin`) for $5t^3 + 13t^2 - t - 1 = 0$ on $S^4$ ($N = 20$).

## Verification

From any Lean `v4.35.0` or `v4.33.1` Lake workspace with Mathlib:

```bash
lake env lean -DwarningAsError=true TammesRound10Records.lean
lake env lean -DwarningAsError=true TammesRound11Records.lean
```

- **Public theorems:** `58` total (`27` in `TammesRound10Records.lean` + `31` in `TammesRound11Records.lean`; `0 sorry`, `0 admit`, `0` compiler warnings)
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only
