# Verification Summary — Cazenave Conjecture #643 & Companion Section 7 Inequalities

The **Randić index** of a simple graph $G = (V, E)$ is $R(G) = \sum_{uv \in E(G)} (d_u d_v)^{-1/2}$.

| Conjecture | Priority / Role | Verdict |
|---|---|---|
| **#643** | **Main new result** (Theorem 1) | Proved in the strict form $R(G) > \lambda_2(G) + 1$ and $2m > \lambda_1(G)^2 + (\lambda_2(G) + 1)^2$ for every connected simple graph of order $n \ge 2$, including all non-bipartite graphs. |
| **6(ii)** | Appendix A.1 (independent proof; prior proof by [Kramer](https://hexagonmath.org/pdf/2611.00232v1)) | Proved: $\mu_2^2 \ge 4\lambda_2 + 1$, with equality iff $G \cong K_{1,k}$ ($k \ge 2$). |
| **6(iii)** | Appendix A.2 (independent proof; prior proof by [Coba Bruges](https://hexagonmath.org/pdf/2611.01102v1)) | Proved: $\mu_1^2 \ge 4\lambda_2 + 8$; every double-diamond-plus-path graph satisfies $\mu_1^2 - 4\lambda_2 - 8 \ge 521/8836 > 0$ for every positive path length. |

For **#643**, the two sign classes of a $\lambda_2$-eigenvector give $n > 2\lambda_2 + 2$ whenever $\lambda_2 \ge 0$. Combining this with the negative square-energy theorem of [Liu, Tang, and Zhang (`arXiv:2607.18031`, Theorem 1.2)](https://arxiv.org/abs/2607.18031) yields $2m > \lambda_1^2 + (\lambda_2 + 1)^2$, proving [Cazenave’s (`arXiv:2611.03879v1`, §7)](https://arxiv.org/html/2611.03879v1#S7) proposed strengthening and establishing $R(G) > \lambda_2(G) + 1$ via Favaron–Mahéo–Saclé.

The exact Python (`verify.py`) and UBSan C++17 (`verify.cpp`) verifiers produced **byte-identical output** (`receipt.txt`, SHA-256 `c806d4ce3c16bb7d78a14ec63e6af60644c3bc03e948cad83c8de449652d59ed`), and both rejected all three negative mutations.

[Full proof report](CAZENAVE_SEC7_REPORT.md) · [Reproduction script](check.sh) · [Verification receipt](receipt.txt)
