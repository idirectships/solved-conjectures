# Proof of Cazenave’s Conjecture #643 and Companion Section 7 Inequalities

| Conjecture | Priority / Attribution | Verdict | Sharpness |
|---|---|---|---|
| **#643** | **Main new result** (proves Cazenave’s proposed strengthening via Liu–Tang–Zhang Theorem 1.2) | Proved | Strict on every graph in scope; gap $\to 0$ on barbells $B_k$ |
| 6(ii) (Appendix) | Independent self-contained proof; prior proof by [Kramer](https://hexagonmath.org/pdf/2611.00232v1) | Proved | Equality exactly on stars $K_{1,k}$ ($k \ge 2$) |
| 6(iii) (Appendix) | Independent self-contained proof; prior proof by [Coba Bruges](https://hexagonmath.org/pdf/2611.01102v1) | Proved | Equality at $K_2$; gap $\to 0$ on paths $P_n$ |

Throughout, $G = (V, E)$ is a finite, connected, simple, undirected graph of order $n = |V| \ge 2$ and size $m = |E|$. Write $d_v$ for the degree of vertex $v$, $\Delta = \Delta(G)$ for the maximum degree, $r = \lambda_1(A)$ and $t = \lambda_2(A)$ for the two largest adjacency eigenvalues, and $\mu_1 \ge \mu_2 \ge \dots \ge \mu_n = 0$ for the ordinary Laplacian eigenvalues of $L = D - A$. The **Randić index** of $G$ is defined by
$$
R(G) = \sum_{uv \in E(G)} \frac{1}{\sqrt{d_u d_v}}.
$$
The one-vertex graph has no second adjacency eigenvalue.

The primary new result of this bundle is **Theorem 1** (Section 2), which resolves **Cazenave’s Featured Conjecture #643** ([Cazenave, `arXiv:2611.03879v1`, §7](https://arxiv.org/html/2611.03879v1#S7)) in strict form for all connected simple graphs of order $n \ge 2$—including non-bipartite graphs—and establishes Cazenave’s stronger square-energy inequality $2m > \lambda_1^2 + (\lambda_2 + 1)^2$ via the negative square-energy theorem of Liu, Tang, and Zhang ([`arXiv:2607.18031`, Theorem 1.2](https://arxiv.org/abs/2607.18031)). Independent, self-contained, machine-certified proofs of the companion Section 7 conjectures **6(ii)** (first proved by [Kramer](https://hexagonmath.org/pdf/2611.00232v1)) and **6(iii)** (first proved by [Coba Bruges](https://hexagonmath.org/pdf/2611.01102v1)) are included in the Appendix.

## 1. Shared Lemma: Sign-Class Order Bound

**Lemma 1.** For every connected simple graph $G$ of order $n \ge 2$ with $t = \lambda_2(A) \ge 0$, we have
$$
n > 2t + 2.
$$

*Proof.* A real $t$-eigenvector $x$ has both positive and negative entries by orthogonality to the strictly positive Perron eigenvector of $A$. At a vertex achieving the positive maximum $M = \max_v x_v > 0$, the eigenvalue equation gives $tM \le kM$, where $k$ counts its positive neighbors. Thus the positive support has at least $t + 1$ vertices. Applying the same argument to $-x$ gives at least $t + 1$ negative vertices, so $n \ge 2t + 2$.

If equality $n = 2t + 2$ held, the vertex set would partition into two sign classes of size $t + 1$ each. To attain $tM$, a maximum vertex must be adjacent to every other positive vertex (each also having value $M$) and have no negative neighbor. Then every positive vertex attains $M$, so no edge crosses between the two classes, contradicting connectivity. $\square$

## 2. Main Theorem: Cazenave’s Conjecture #643

**Theorem 1.** Every connected simple graph $G$ of order $n \ge 2$ and size $m$ satisfies
$$
2m > \lambda_1(G)^2 + (\lambda_2(G) + 1)^2 \qquad \text{and} \qquad R(G) > \lambda_2(G) + 1.
$$
Both inequalities are strict for every graph in scope, and the gap $R(G) - (\lambda_2(G) + 1)$ tends to $0$ along the barbell graphs $B_k$ formed by joining two copies of $K_k$ with a single bridge ($k \ge 3$).

*Proof.* Let $s^- = \sum_{\lambda_i < 0} \lambda_i^2$ be the sum of squares of all strictly negative adjacency eigenvalues, counted with multiplicity. Theorem 1.2 of [Liu, Tang, and Zhang (`arXiv:2607.18031`)](https://arxiv.org/abs/2607.18031) gives $s^- \ge n - 1$ for every connected graph.

If $t \ge 0$, the contributions of $r$, $t$, and the negative eigenvalues are disjoint in $\operatorname{tr}(A^2) = 2m$. Applying Lemma 1 ($n - 1 > 2t + 1$) gives
$$
2m \;\ge\; r^2 + t^2 + s^- \;\ge\; r^2 + t^2 + n - 1 \;>\; r^2 + (t + 1)^2 \;\ge\; 2r(t + 1).
$$

To pass to $R(G) = \sum_{uv \in E(G)} (d_u d_v)^{-1/2}$, take $w_v = \sqrt{d_v}$ in the adjacency Rayleigh quotient. Since $w^T w = \sum_v d_v = 2m$, we have $\sum_{uv \in E} \sqrt{d_u d_v} \le mr$. Cauchy–Schwarz on the edge set gives
$$
m^2 \;\le\; \left(\sum_{uv \in E} \sqrt{d_u d_v}\right)\left(\sum_{uv \in E} \frac{1}{\sqrt{d_u d_v}}\right) \;\le\; mr\,R(G).
$$
Thus $R(G) \ge m/r > t + 1$.

If $t < 0$, then $G$ is complete, since a pair of nonadjacent vertices would yield $t \ge 0$ by interlacing with their $2 \times 2$ zero principal submatrix. For $G = K_n$ ($n \ge 2$), we have $t = -1$, $r = n - 1$, $2m = n(n - 1) > (n - 1)^2 = r^2 + (t + 1)^2$, and $R(K_n) = n/2 > 0 = t + 1$. This completes the proof for both signs. The Rayleigh–Cauchy step is the Favaron–Mahéo–Saclé inequality used in Cazenave’s proposed chain ([Cazenave, Theorem 2 and Conjecture 1](https://arxiv.org/html/2611.03879v1#S7)). $\square$

---

## Appendix A: Independent Proofs of Companion Conjectures 6(ii) and 6(iii)

The two theorems below provide independent, self-contained, machine-certified proofs of the other two inequalities in [Cazenave, §7](https://arxiv.org/html/2611.03879v1#S7), with full priority credit to [Kramer](https://hexagonmath.org/pdf/2611.00232v1) for 6(ii) and [Coba Bruges](https://hexagonmath.org/pdf/2611.01102v1) for 6(iii).

### A.1. Conjecture 6(ii) (prior proof: Kramer)

**Theorem A.1.** Every connected simple graph $G$ of order $n \ge 2$ satisfies $\mu_2^2 \ge 4t + 1$, with equality if and only if $G \cong K_{1,k}$ for some $k \ge 2$.

We use Laplacian subgraph monotonicity throughout: adjoining isolated vertices and then adding edges adds positive semidefinite rank-one forms $(x_u - x_v)^2$, so the min–max principle preserves every lower bound on $\mu_j$ for any fixed $j$.

**If $t > 1$**, put $k = \lceil t \rceil$. The sign argument of Lemma 1 supplies two vertex-disjoint $k$-leaf stars. Their union has two Laplacian eigenvalues equal to $k + 1$, so
$$
\mu_2^2 \ge (k + 1)^2 = 4k + 1 + k(k - 2) \ge 4t + 1.
$$
Equality could occur here only at $t = k = 2$, in which case $n > 6$ by Lemma 1. In the two-dimensional top eigenspace of the two disjoint copies of $P_3$, choose a nonzero vector $z$ orthogonal to a top eigenvector of $L(G)$. If $\mu_2 = 3$, the energy of $z$ is already $3\|z\|^2$ on the two stars, so every additional edge must join equal coordinates. Each active star has coordinates proportional to $(2, -1, -1)$—all nonzero—while $z$ vanishes off the two stars. Thus no edge can leave its nonempty support of size at most $6$, contradicting connectivity.

**If $t \le 1$**, a triangle suffices because its second Laplacian eigenvalue is $3$. A five-vertex path $P_5$ or a claw with one edge subdivided also suffices: for these two trees, the characteristic polynomials of $L^2 - 5I$ have descending coefficient sign sequences
$$
++--++,\qquad ++---+.
$$
Each has exactly two positive roots, so $\mu_2^2 > 5 \ge 4t + 1$. Here and in the verifiers, Descartes’ sign count is exact for a real-rooted polynomial: after removing zero roots, applying the rule to $p(x)$ and $p(-x)$ gives two variation counts summing to at most the degree while every root lies in one of the two sets. The full integer coefficients are in `receipt.txt`.

For completeness, suppose $G$ is triangle-free. A nonstar with a vertex of degree at least $3$ contains the subdivided claw (some neighbor must have a second neighbor, which lies outside the center’s neighborhood by triangle-freeness). If instead $\Delta \le 2$, every path or cycle on at least $5$ vertices contains $P_5$. The remaining nonstars are $P_4$ and $C_4$, both with $\mu_2 = 2$ and $t = (\sqrt{5} - 1)/2 < 3/4$ and $t = 0$, respectively. Finally, $K_{1,k}$ ($k \ge 2$) has $(t, \mu_2) = (0, 1)$, while $K_2$ has $(-1, 0)$. This proof uses Kramer’s signed-star and small-subgraph reductions with integer spectral certificates ([Kramer, Theorem 1](https://hexagonmath.org/pdf/2611.00232v1)). $\square$

### A.2. Conjecture 6(iii) (prior proof: Coba Bruges)

**Theorem A.2.** Every connected simple graph $G$ of order $n \ge 2$ satisfies $\mu_1^2 \ge 4t + 8$, with equality at $K_2$ and gap tending to $0$ on paths $P_n$.

**The double diamonds.** Join degree-two corners of two diamonds by a path of any positive length. One diamond and the first edge leaving it give the five-vertex subgraph with edges $01,02,12,03,13,24$. The vector $(-4,-4,7,3,-2)$ has squared norm $94$ and Laplacian energy $421$ on this subgraph. Thus, for every path length,
$$
\mu_1^2 - (4t + 8) \;\ge\; (421/94)^2 - 20 = 521/8836 > 0,
$$
since $t \le \Delta = 3$. This also gives a one-vector certificate for the eleven-vertex example that refutes #20829 ([Wang and Zhu, Theorem 1](https://hexagonmath.org/pdf/2611.01139v1) · [Coba Bruges, Table 1](https://hexagonmath.org/pdf/2611.01102v1)).

**Degrees other than three.** The maximum-degree star gives $\mu_1 \ge \Delta + 1$. For $\Delta \ge 4$, $(\Delta + 1)^2 - (4\Delta + 8) = (\Delta - 1)^2 - 8 \ge 1$, and $t \le \Delta$.

For a path $P_n$, the standard sine modes of $A$ and cosine modes of $L$ give $t = 2\cos(2\pi/(n+1))$ and $\mu_1 = 2 + 2\cos(\pi/n)$. Taking nonnegative square roots reduces the claim to
$$
\sin^2\!\left(\frac{\pi}{2n}\right) \le 2\sin^2\!\left(\frac{\pi}{2(n+1)}\right).
$$
For $n \ge 3$, concavity of sine from zero bounds the ratio of the two sines by $(n+1)/n \le 4/3 < \sqrt{2}$. For $n = 2$, both sides of the original inequality equal $4$. The path formulas also give the stated limiting gap of $0$. On a cycle $C_n$, $t = 2\cos(2\pi/n)$, and Fourier modes give $\mu_1 = 4$ for even $n$ and $2 + 2\cos(\pi/n)$ for odd $n$; in both cases $\mu_1 > 4\cos(\pi/n) = \sqrt{4t + 8}$.

**Maximum degree three.** Call a degree-three vertex *cubic*. We have $\mu_1 \ge 4$, which suffices whenever $t \le 2$; this includes $n \le 6$ by Lemma 1. Assume $n \ge 7$. The small-graph certificates used below are listed immediately after the proof.

1. **Two adjacent cubic vertices.** Choose their edge. If the endpoints have no common neighbor, their five incident edges form a double star and $\mu_1^2 > 20$. If they have two common neighbors, there is a diamond; connectivity gives an outgoing edge at a degree-two corner, so the five-vertex certificate above applies. The same conclusions apply whenever either configuration occurs anywhere in $G$.
2. **Cubic–cubic edge with a unique common neighbor (no double star or diamond).** Suppose neither configuration in Case 1 occurs. Each cubic vertex has at most two cubic neighbors: if all three neighbors were cubic, each would have to be adjacent to another of the three to avoid a double star, and two edges among the three produce a diamond with the center. Give cubic vertices weight $4$ and other vertices weight $3$. The weighted adjacency row sums $(Aw)_v / w_v$ are at most $11/4$ and $8/3$, respectively, so $t \le r \le 11/4$ by diagonal similarity. If there is a cubic–cubic edge, its endpoints have exactly one common neighbor, so its five incident edges form the bull $01,02,12,03,14$. Extend this connected subgraph by two vertices, one edge at a time, retaining only the edges needed for the extension (guaranteed by connectivity and $n \ge 7$). Every resulting subcubic graph satisfies $\mu_1^2 > 19 \ge 4t + 8$ by the finite certificate.
3. **Independent cubic vertices (no cubic–cubic edge).** Every row sum of $A^2$ is at most $6$: a cubic vertex sees three vertices of degree at most $2$, and any other vertex sees at most two of degree at most $3$. Hence $t \le r \le \sqrt{6} < 5/2$. If a cubic vertex outside triangles has two nonleaf neighbors, extend one edge past each of them. The new endpoints lie outside the original star and may coincide; both resulting graphs satisfy $\mu_1^2 > 18 > 4t + 8$.
4. **Remaining independent-cubic graphs (at most two cubic vertices).** Otherwise each cubic vertex has at least two leaf neighbors or belongs to a triangle whose other two vertices have degree $2$. Delete the original leaves and both degree-two corners of each such triangle; every deleted piece attaches at a single retained vertex. The remaining graph is connected with maximum degree at most $2$, and every original cubic vertex remains with degree at most $1$. Thus the remainder is a path or singleton and there were at most two cubic vertices. Delete one cubic vertex from $G$. In the resulting graph, assign weight $4$ to the remaining cubic vertex (if present) and $3$ elsewhere; the largest weighted row sum is at most $7/3$ (with value $9/4$ at a cubic vertex). Adjacency interlacing gives $t \le 7/3$. A three-leaf star in $G$ extends by one outgoing edge since $n \ge 7$, and the resulting subdivided claw satisfies $3\mu_1^2 > 52$, so $\mu_1^2 > 4t + 8$.

This covers all maximum degrees and all orders. The local subcubic cases follow the approach of [Coba Bruges, Theorem 1](https://hexagonmath.org/pdf/2611.01102v1); the bull-extension test replaces the triangle cases by one finite determinant list. $\square$

### A.3. Integer Determinants for the Subcubic Cases

A negative determinant of $bI - aL(H)^2$ implies an eigenvalue of $aL(H)^2$ exceeds $b$. All omitted edges, including edges between vertices of $H$, preserve the resulting lower bound on $\mu_1(G)$ by Laplacian subgraph monotonicity.

| Subgraph $H$ | $(a,b)$ | $\det(bI - aL(H)^2)$ |
|---|---|---:|
| Double star $01,02,03,14,15$ | $(1,20)$ | $-1270720$ |
| Diamond with outgoing edge $01,02,12,03,13,24$ | $(1,20)$ | $-1600$ |
| Star extended on two arms $01,02,03,14,25$ | $(1,18)$ | $-451332$ |
| Same endpoint for both extensions $01,02,03,14,24$ | $(1,18)$ | $-97776$ |
| Star extended once $01,02,03,14$ | $(3,52)$ | $-792428$ |

For the bull $01,02,12,03,14$, attach vertex $5$ at $u$, then vertex $6$ at $v$. The possible ordered choices with maximum degree at most $3$ are exhausted below; the table gives $\det(19I - L^2)$.

| $uv$ | $\det(19I - L^2)$ |
|---|---:|
| $23, 24, 25, 32, 42$ | $-313272$ |
| $33, 44$ | $-12828420$ |
| $34, 43$ | $-4912773$ |
| $35, 45$ | $-2626560$ |

---

## Appendix B: Exact Verification Receipts

Run `./check.sh` from this directory (`verification/`). To compare with the saved run, execute:
```sh
./check.sh > /tmp/cazenave-sec7.receipt && cmp /tmp/cazenave-sec7.receipt receipt.txt
```

1. **Universal proof.** The sign-class lemma, the cited negative square-energy theorem, Laplacian subgraph monotonicity, and the exhaustive degree and extension cases above cover unbounded graph order. Theorem 1.2 of Liu, Tang, and Zhang is the sole external theorem used.
2. **Exact Python (`verify.py`).** Constructs integer matrices from edge lists and computes characteristic polynomials by Faddeev–LeVerrier with checked exact division. Outputs graph label, positive root count, nullity, and coefficients in descending degree, plus the #643 algebraic identity and five exact barbell comparisons.
3. **C++17 twin (`verify.cpp`).** Independently computes each characteristic polynomial by signed determinant expansion over column subsets. Compiled by `check.sh` with `-std=c++17 -pedantic-errors -Wall -Wextra -Werror -O1 -fsanitize=undefined -fno-sanitize-recover=undefined`, requiring an empty sanitizer error stream and byte-identical output to `verify.py`.
4. **Negative mutations.** `check.sh` increases the additive constant by $1$ in each inequality (`--mutate ii|iii|643`). Both verifiers must exit $1$ at the named witness (`star-L2` for 6(ii), `K2-L2` for 6(iii), `barbell-3` for #643) with identical partial output and the expected rejection message.

For #643, the checked polynomial identity is
$$
2\bigl[m - r(t + 1)\bigr] = (2m - r^2 - t^2 - s^-) + (s^- - n + 1) + (n - 2 - 2t) + (r - t - 1)^2.
$$
All four summands are nonnegative for $t \ge 0$, and the third is strictly positive. The verifiers check the identity on a $3^5 = 243$-point grid, which determines it identically since its degree in each variable is at most $2$.

The independent barbell check uses $B_k$ (two $K_k$'s joined by one bridge) for $k \in \{3, 4, 20, 80, 1000\}$. Direct edge counting gives $R(B_k) = k - 2 + 2\sqrt{(k-1)/k} + 1/k$. On vectors constant on the ordinary vertices within each clique and antisymmetric under clique exchange, the bridge and ordinary coordinates $(b, a)$ transform as $(-b + (k-1)a,\; b + (k-2)a)$. The larger eigenvalue of this block is $t = \lambda_2(B_k)$: the symmetric block adds $2$ to its $(1,1)$ entry and, after symmetrizing by the cell sizes, rank-one interlacing places its smaller eigenvalue below this root, while all remaining eigenvectors have eigenvalue $-1$. Hence $t + 1$ is the positive root of $z^2 - (k-1)z - (k-1) = 0$. Evaluating at $z = k$ gives $1$, so factoring gives $k - (t + 1) = 1/(t + 2)$. Since $R(B_k) \le k$ (summing $2/\sqrt{d_u d_v} \le 1/d_u + 1/d_v$ over all edges) and $t + 1 > k - 1$, the strictly positive gap is less than $1/k$. The verifiers evaluate this polynomial at $R(B_k)$ using exact integer sign comparisons in $\mathbb{Q}(\sqrt{k(k-1)})$; replacing $R$ by $R - 1$ tests the mutated claim.

The 35-line `receipt.txt` has SHA-256 `c806d4ce3c16bb7d78a14ec63e6af60644c3bc03e948cad83c8de449652d59ed`.
