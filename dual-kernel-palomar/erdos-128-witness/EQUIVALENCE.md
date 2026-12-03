# Mathematical Equivalence & Scope Boundary: `Challenge.lean` vs. Erdős Problem #128

This document makes explicit both **(a)** the exact equivalence between the 47-line Lean 4 specification [`Challenge.lean`](Challenge.lean) and the witness/threshold inequalities in our Erdős Problem #128 manuscript, and **(b)** the exact verification boundary between what is checked inside the `Lean 4 + nanoda` kernels and what is checked by our standalone exact-rational Python/SymPy Cholesky verifier.

---

## 1. Classical Problem Context

Building on Erdős’s Sparse Half Conjecture (Problem #128), Razborov’s completion framework (`27/1024 ≈ 0.026367`), and the triangle-free max-cut budgets of Balogh, Clemen, and Lidický (`arXiv:2103.14179`, Theorem 2), the conjecture asks whether every finite triangle-free graph $G$ on $n$ vertices has an induced subgraph on $\lfloor n/2 \rfloor$ vertices spanning at most $n^2/50$ edges:
$$\beta(G) := \frac{1}{n^2} \min_{\substack{S \subseteq V(G) \\ |S| = \lfloor n/2 \rfloor}} e(G[S]) \le \frac{1}{50}.$$

Our Round 9 manuscript establishes the universal upper bound $\beta(G) \le 487/20000 = 0.024350$ (leaving the sharp $1/50$ conjecture open in general, while certifying $1/50$ for weighted blow-ups of the Andrásfai graph $A_3$ and two-pentagon mixtures).

---

## 2. Exact Scope of `Challenge.lean` (What `Lean 4 + nanoda` Proves)

Every theorem in [`Challenge.lean`](Challenge.lean) is an unconditional, zero-`sorry`, zero-custom-axiom proposition over exact rationals (`Rat`), independently accepted by both Lean `v4.35.0` and `nanoda v0.4.6-beta`:

| `Challenge.lean` Theorem | Classical Meaning |
|---|---|
| `pentagon_witness` | The explicit vertex-weight vector `[1/5, 0, 1/5, 0, 1/10]` on $C_5$ has total mass $1/2$ and weighted induced edge density exactly $1/50$. |
| `a3_face_witness` | The explicit vertex-weight vector `[0, 1/5, 0, 1/5, 1/10, 0, 0, 0]` on the 8-vertex Andrásfai graph $A_3$ has total mass $1/2$ and weighted induced edge density exactly $1/50$. |
| `two_pentagon_mixture` | Algebraic identity $(a+b)^2 = 1$ for mixture weights $a + b = 1$ in the two-pentagon sparse-half construction. |
| `universal_487_20000_comparison` & `universal_487_20000_margins` | Exact rational ordering $1/50 < 76/3125 < 487/20000 < 61/2500 < 489/20000 < 2449/100000 < 27/1024$ and exact improvement margins. |
| `universal_487_20000_thresholds` | Exact verification that the conservative max-degree cap $D = 1473/4000$ satisfies the Razborov completion envelope $P(D) = 779187/32000000 < 487/20000$ with positive margin $13/32000000$, and that the dense-branch density threshold $2M = 3197/10000 > 8T$ and Balogh–Clemen–Lidický budget comparison $4T(2/3)^2 = 487/11250 > 2/47$ hold strictly. |

---

## 3. Transparent Verification Boundary (No Overclaiming)

To prevent any ambiguity between formal kernel verification and exact-rational computer-assisted verification:

- **Checked inside `Lean 4.35.0` + `nanoda`:** All explicit rational witness evaluations (`pentagon_witness`, `a3_face_witness`), rational threshold/envelope margins (`universal_487_20000_thresholds`), and comparative inequalities in `Challenge.lean`.
- **Checked outside Lean (standalone zero-float `python3 -O` exact `Fraction`/`int` verifier):** The **905 exact-rational Cholesky SDP Farkas dual certificates** covering all 1,400 general-branch and 65 dense-branch leaves of the three-colored order-5 flag-algebra partition (archived with SHA-256 receipts in `BeaconLight-Research/beaconlight-lean4-preprints-2027/2027-02-erdos-128/`).
- **External published inputs (cited explicitly in the manuscript):** Theorem 2 of Balogh–Clemen–Lidický (`arXiv:2103.14179`) for the triangle-free max-cut budgets (`q + j ≤ 2/47` in general; `q + j ≤ 1/25` for edge density `≥ 3197/20000`).

Future work may lift the finite flag-algebra Farkas dot-product checks directly into Lean; until then, this `EQUIVALENCE.md` defines the exact boundary transparently.
