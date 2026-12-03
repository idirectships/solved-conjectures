# Mathematical Equivalence & Scope Boundary: `Challenge.lean` vs. Erdős Problem #128

The Lean specification covers two explicit sparse halves, the arithmetic step for mixing two pentagons, and the rational inequalities used in the Round 9 bound. The graph certificates have separate exact-arithmetic verifiers. [Challenge.lean](Challenge.lean)

---

## 1. Classical Problem Context

Building on Erdős’s Sparse Half Conjecture (Problem #128), Razborov’s completion framework (`27/1024 ≈ 0.026367`), and the triangle-free max-cut budgets of Balogh, Clemen, and Lidický (`arXiv:2103.14179`, Theorem 2), the conjecture asks whether every finite triangle-free graph $G$ on $n$ vertices has an induced subgraph on $\lfloor n/2 \rfloor$ vertices spanning at most $n^2/50$ edges:
$$\beta(G) := \frac{1}{n^2} \min_{\substack{S \subseteq V(G) \\ |S| = \lfloor n/2 \rfloor}} e(G[S]) \le \frac{1}{50}.$$

Our Round 9 manuscript establishes the universal upper bound $\beta(G) \le 487/20000 = 0.024350$ (leaving the sharp $1/50$ conjecture open in general, while certifying $1/50$ for weighted blow-ups of the Andrásfai graph $A_3$ and two-pentagon mixtures).

---

## 2. Statements in `Challenge.lean`

These statements use exact rational arithmetic. The receipt identifies the revised kernel checks by export digest and the earlier Linux comparator run by source hash. [Dual-kernel receipt](../DUAL_KERNEL_RECEIPT.md)

| `Challenge.lean` Theorem | Classical Meaning |
|---|---|
| `pentagon_witness` | The explicit vertex-weight vector `[1/5, 0, 1/5, 0, 1/10]` on $C_5$ has total mass $1/2$ and weighted induced edge density exactly $1/50$. |
| `a3_face_witness` | The explicit vertex-weight vector `[0, 1/5, 0, 1/5, 1/10, 0, 0, 0]` on the 8-vertex Andrásfai graph $A_3$ has total mass $1/2$ and weighted induced edge density exactly $1/50$. |
| `two_pentagon_mixture` | For two pentagon weight vectors with internal costs $1/50$ and crossing cost $c \le 1/25$, the combined edge cost $a^2/50 + b^2/50 + ab c$ is at most $1/50$ for all nonnegative rational $a,b$ with $a+b=1$. |
| `universal_487_20000_comparison` & `universal_487_20000_margins` | Exact rational ordering $1/50 < 76/3125 < 487/20000 < 61/2500 < 489/20000 < 2449/100000 < 27/1024$ and exact improvement margins. |
| `universal_487_20000_thresholds` | Exact verification that the conservative max-degree cap $D = 1473/4000$ satisfies the Razborov completion envelope $P(D) = 779187/32000000 < 487/20000$ with positive margin $13/32000000$, and that the dense-branch density threshold $2M = 3197/10000 > 8T$ and Balogh–Clemen–Lidický budget comparison $4T(2/3)^2 = 487/11250 > 2/47$ hold strictly. |

---

## 3. Transparent Verification Boundary (No Overclaiming)

For the mixture theorem, `crossCost h k edges` sums $h_i k_j$ over crossing edges from the first cycle to the second. Each internal edge contributes a factor of $a^2$ or $b^2$, and each crossing edge contributes $ab$. Lean assumes the three cost conditions for the supplied vectors and crossing list, then proves the upper bound.

The choice of feasible half-mass vectors for each triangle-free crossing relation is made by `pentagon_pairs()`. It enumerates all 25,531 relations and finds two vectors with entries in $\{0,1,2\}/10$, each of mass $1/2$ and internal cost $1/50$, whose crossing cost is at most $4/100$. This external finite check supplies the hypotheses for each relation. [Python verifier](../../solves/erdos-128-sparse-half/hard_certificate_v2.py) · [Manuscript](../../solves/erdos-128-sparse-half/paper.tex)

- **Checked in Lean.** The two explicit witness evaluations, the conditional mixture bound, the envelope and threshold evaluations, and the comparisons in the table above.
- **Checked outside Lean (standalone zero-float `python3 -O` exact `Fraction`/`int` verifier):** The **905 exact-rational Cholesky SDP Farkas dual certificates** covering all 1,400 general-branch and 65 dense-branch leaves of the three-colored order-5 flag-algebra partition (archived with SHA-256 receipts in `BeaconLight-Research/beaconlight-lean4-preprints-2027/2027-02-erdos-128/`).
- **External published inputs (cited explicitly in the manuscript):** Theorem 2 of Balogh–Clemen–Lidický (`arXiv:2103.14179`) for the triangle-free max-cut budgets (`q + j ≤ 2/47` in general; `q + j ≤ 1/25` for edge density `≥ 3197/20000`).

Future work may lift the finite flag-algebra Farkas dot-product checks directly into Lean; until then, this `EQUIVALENCE.md` defines the exact boundary transparently.
