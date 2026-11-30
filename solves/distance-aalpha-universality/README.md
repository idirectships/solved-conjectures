# Universality and Monotone Nesting of Brouwer-Type Rank Transitions for Distance $A_\alpha$-Matrices

**Author:** Drew Garman (BeaconLight Research)

This bundle certifies the Brouwer-type eigenvalue-sum rank transition behavior of the Cui--He--Tian distance $A_\alpha$-matrix $D_\alpha(G) = \alpha \operatorname{Tr}(G) + (1 - \alpha) D(G)$ across the full open interval $\alpha \in (0, 1)$, extending the distance signless Laplacian ($\alpha = 1/2$, [10.5281/zenodo.24680588](https://doi.org/10.5281/zenodo.24680588)) via $\alpha$-normalized scaling $D_\alpha / \alpha = T + \theta D$, $\theta = (1-\alpha)/\alpha$.

## Key Results

1. **Uniform Estimate on $\alpha \in (0, 1)$:** $|E_r(\alpha) - n^3 F_b(r/n)| \le \Theta(\alpha)\bigl(n^2 + (n-1)R\bigr)$ with $\Theta(\alpha) = \max(1, (1-\alpha)/\alpha)$ (assuming the $bn^2/4$ line-table discretization bound of [10.5281/zenodo.24680588](https://doi.org/10.5281/zenodo.24680588)).
2. **Universality ($\alpha$-Free Limiting Thresholds):** For every fixed $\alpha \in (0, 1)$, the limiting violating rank interval normalized by $n$ converges to $[c(\beta), \beta]$ with $c(b) = \bigl(\sqrt{9+18b-3b^2} - (3+b)\bigr)/2$, recovering $3 - \sqrt{6} \approx 55.05\%$ ($b=1$) and $(9 - \sqrt{69})/4 \approx 17.33\%$ ($b=1/2$) identically across all $\alpha \in (0, 1)$.
3. **Monotone Nesting:** Because $\theta \mapsto E_r^\theta$ is convex and minimized at $\theta = 0$, the violating rank sets obey $V(\alpha') \subseteq V(\alpha)$ whenever $0 < \alpha < \alpha' \le 1$.
4. **Finite Witnesses & Mutation Controls:** Certified across `book124`, `comet122` (tree), and `P_64` (tree) at seven rational $\alpha \in [1/10, 9/10]$, with exact $n^2$-sharpness and $O(\Theta(\alpha))$ window growth.

## Verification

```sh
python3 -I -S verify_distance_aalpha.py           # exit 0 (~50 s, exact integer/rational only)
python3 -I -S verify_distance_aalpha.py --mutate  # exit 1 (6/6 corrupted claims rejected)
```

- **Lean 4.33.1 (`Challenge/Basic.lean`):** 20 algebraic and convexity-to-nesting theorems compiled with `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only (recorded in `LEAN_AXIOMS.txt`).
