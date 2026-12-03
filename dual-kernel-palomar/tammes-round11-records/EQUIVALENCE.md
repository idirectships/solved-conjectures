# Mathematical Equivalence Proof: `Challenge.lean` vs. Classical Spherical Codes (`spherical-codes.org`)

This document establishes that the 39-line Lean 4 specification [`Challenge.lean`](Challenge.lean) (independently verified by both Lean `v4.35.0` and the external `nanoda` kernel) has the exact same mathematical truth value as the classical spherical-code packing bounds tabulated on Henry Cohn’s `spherical-codes.org` registry (building on the sphere-packing and spherical-code framework of Cohn & Kumar, Hardin & Sloane, and Sloane et al.).

---

## 1. Classical Problem Statement

For positive integers $d, N \ge 1$ and $t \in [-1, 1)$, a finite subset $X = \{x_1, \dots, x_N\}$ of the unit sphere
$$S^{d-1} = \{x \in \mathbb{R}^d : \|x\|_2 = 1\}$$
is an **$N$-point spherical code in $\mathbb{R}^d$ with maximum inner product at most $t$** (equivalently, minimum angular separation $\theta \ge \arccos(t)$) if:
1. $\|x_i\|_2 = 1$ for all $1 \le i \le N$, and
2. $\langle x_i, x_j \rangle \le t$ for all $1 \le i \ne j \le N$.

A construction strictly improves an existing upper bound $b$ on the optimal maximum inner product $t^*(d, N)$ if there exists such a code with $t < b$.

---

## 2. Exact Term-by-Term Mapping to `Challenge.lean`

| Classical Object | `Challenge.lean` Definition | Equivalence Justification |
|---|---|---|
| Ambient space $\mathbb{R}^d$ | `Fin d → ℝ` | Standard canonical coordinate basis of $\mathbb{R}^d$ in Mathlib. |
| Euclidean inner product $\langle u, v \rangle$ | `def eucDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i : Fin d, u i * v i` | Exact finite sum $\sum_{i=0}^{d-1} u_i v_i$. |
| Unit-sphere condition $\|x_i\|_2 = 1$ | `∀ i, eucDot (X i) (X i) = 1` | For $x \in \mathbb{R}^d$, $\langle x, x \rangle = 1 \iff \|x\|_2 = 1$ since $\|x\|_2 \ge 0$. |
| Pairwise separation $\langle x_i, x_j \rangle \le t$ | `∀ i j, i ≠ j → eucDot (X i) (X j) ≤ t` | Distinct indices $i \ne j$ in `Fin N` automatically guarantee all $N$ points are distinct whenever $t < 1$ (since $x_i = x_j \implies \langle x_i, x_j \rangle = 1 > t$). |
| Strict improvement $t^*(d, N) < b$ | `def BeatsBound (d N : ℕ) (bound : ℝ) : Prop := ∃ (t : ℝ) (X : Fin N → Fin d → ℝ), IsSphericalCode d N t X ∧ t < bound` | Directly exhibits both the explicit real threshold $t$ and the explicit point configuration $X : \mathrm{Fin}\,N \to S^{d-1}$ with $t < b$. |

---

## 3. Non-Vacuity & Zero-Gap Verification

1. **No vacuous hypotheses:** `paleyGW10_s30_code` and `all_30_spherical_code_records` have **zero assumptions** — they are pure unconditional existential theorems (`∃ X, ...`) over Mathlib's real numbers `ℝ`.
2. **Exact rational comparison bounds:** Each rational fraction `bound = p / 10^12` in `all_30_spherical_code_records` matches the 12-digit decimal baseline recorded on `spherical-codes.org` prior to submission (2026-12-01), and the strict inequality `t < bound` holds in `ℝ` without floating-point approximation.
3. **External registry confirmation:** The four base algebraic constructions (`BH(12,3)`, `CW(14,13)`, `CW(15,12)`, `GW(10,9; ℤ₄)`) and their $X \oplus O_r$ antiprism lifts yielding all 30/30 records across $S^{24}\text{–}S^{31}$ were independently verified and accepted live on `spherical-codes.org` (`https://spherical-codes.org/submissions/98D7gkWmtyts2_M1TKIJFw`).
4. **Trusted kernel boundary:** Verified under both Lean `v4.35.0` and `nanoda v0.4.6-beta` (`comparator` + Landlock `landrun`) with `0 sorry`, `0` custom axioms, and `0 native_decide`.
