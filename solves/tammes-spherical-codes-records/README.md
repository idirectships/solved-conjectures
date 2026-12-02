# Complex Butson-3 & Paley-3 Triangle Antiprism Spherical Codes — Nine New World Records

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `52C17` (Packing and covering in $n$ dimensions), `05B20` (Combinatorial aspects of matrices), `68V20` (Formalization of mathematics)
- **Lean 4 Formalization:** [`TammesRound10Records.lean`](./TammesRound10Records.lean) (`805` LOC, `27` public theorems, `0 sorry`, `0 admit`, standard axioms `[propext, Classical.choice, Quot.sound]` only; verified on Lean `v4.35.0` and `v4.33.1`)

## Main Results

Using the complex Butson-3 / Paley-3 $k$-triangle antiprism construction on $S^{2k} \subset \mathbb{R}^{2k+1}$, any $k \times k$ weighing matrix $W$ over $\{0, 1, \omega, \omega^2\} \subset \mathbb{Z}[\omega]$ satisfying $W W^* = s I_k$ yields $N = 6k$ unit vectors on $S^{2k}$ whose maximum distinct pairwise inner product is

$$t^*(s) = \frac{4\sqrt{s} - 1}{16s - 1},$$

the unique positive root of the quadratic equation

$$(16s - 1)\,t^2 + 2t - 1 = 0.$$

Instantiating this theorem with two explicit matrices verified over $\mathbb{Z}[\omega]$ in the Lean 4 kernel yields **nine new spherical-code world records**, strictly improving the published benchmarks on Henry Cohn's [`spherical-codes.org`](https://spherical-codes.org) tables:

| Dimension $d$ | Sphere | Matrix Construction | Code Sizes $N$ | Exact Algebraic Equation | Exact $t^*$ | Max Delta vs. `spherical-codes.org` |
|---:|---|---|---|---:|---:|---:|
| `25` | $S^{24}$ | 2-block circulant $\mathrm{BH}(12,3)$ ($k=12, s=12$) | $N \in \{69, 70, 71, 72\}$ | $191t^2 + 2t - 1 = 0$ | $\dfrac{8\sqrt{3} - 1}{191} \approx 0.06731103$ | `-0.005813` (at $N=72$) |
| `29` | $S^{28}$ | Paley-3 $\mathrm{CW}(14,13)$ ($k=14, s=13$) | $N \in \{80, 81, 82, 83, 84\}$ | $207t^2 + 2t - 1 = 0$ | $\dfrac{4\sqrt{13} - 1}{207} \approx 0.06484156$ | `-0.007176` (at $N=84$) |

### Benchmark Comparison (All 9 Certified Improvements)

- **$d = 25$ ($S^{24}$, $t^*(12) < 0.067312$, theorem `record_d25_beats_benchmarks`):**
  - $N = 69$: $t^*(12) < 0.068627665916$
  - $N = 70$: $t^*(12) < 0.070498203367$
  - $N = 71$: $t^*(12) < 0.071653670437$
  - $N = 72$: $t^*(12) < 0.073123871178$ ($\Delta \approx -0.005813$)
- **$d = 29$ ($S^{28}$, $t^*(13) < 0.064842$, theorem `record_d29_beats_benchmarks`):**
  - $N = 80$: $t^*(13) < 0.065598673678$
  - $N = 81$: $t^*(13) < 0.066870334612$
  - $N = 82$: $t^*(13) < 0.068320020913$
  - $N = 83$: $t^*(13) < 0.070354694071$
  - $N = 84$: $t^*(13) < 0.072017737577$ ($\Delta \approx -0.007176$)

### Additional Formalized Results in `TammesRound10Records.lean`

- Rational-Gram antiprism codes on $S^{10}$ ($N = 30$, $t^* = 1/9$, from Paley-3 $\mathrm{CW}(5,4)$; theorem `rational_code_s10_n30`) and $S^{18}$ ($N = 54$, $t^* = 1/13$, from $\mathrm{BH}(9,3) = F_3 \otimes F_3$; theorem `rational_code_s18_n54`).
- Exact cubic root isolation (`s4Cubic_isolated_root`) and non-contact margin (`s4_ac_margin`) for $5t^3 + 13t^2 - t - 1 = 0$ on $S^4$ ($N = 20$).

## Verification

From any Lean `v4.35.0` or `v4.33.1` Lake workspace with Mathlib:

```bash
lake env lean -DwarningAsError=true TammesRound10Records.lean
```

- **Public theorems:** `27` (`0 sorry`, `0 admit`, `0` compiler warnings)
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only
