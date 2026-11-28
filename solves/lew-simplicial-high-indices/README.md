# Lew's Simplicial High-Index Conjecture for Triangle Complexes ($k \ge n - 2$)

**Status:** **PROVED** (Universal Theorems 1–3 Machine-Verified in Lean 4.33.1 + Mathlib; Endpoint Equality Classification Proved in Prose & Exhaustively Verified for $n \le 6$)  
**Author:** Drew Garman (*LIGHTHOUSE Research · iDirect Ships*)  
**Primary Source Conjecture:** Alan Lew, *"Spectral gaps, higher-dimensional Brouwer conjecture, and..."* (`arXiv:2508.04209v1`, Conjecture 1.5, $r = 2$)

---

## Statement Settled

Let $n \ge 3$, let $F \subseteq \binom{[n]}{3}$ be any family of $m = |F|$ triangles on $n$ vertices with oriented edge–triangle boundary $B_F \in \mathbb{R}^{\binom{[n]}{2} \times F}$, and let $L_F = B_F B_F^\top$ be the upper $1$-dimensional combinatorial Laplacian. Write $S_k(L_F)$ for the sum of the $k$ largest eigenvalues of $L_F$ (extended by zeros for $k > \binom{n}{2}$) and put $R = \binom{n-1}{2}$.

1. **Theorem 1 (`lew_moment_bound` — Universal Rational Moment Bound):** For every $1 \le k \le R$,
   $$S_k(L_F) - |F| \le \frac{n k (R + k)}{2R + k}.$$
2. **Theorem 2 (`lew_high_indices` — Lew's Conjecture 1.5 for $r = 2$, $k \ge n - 2$):** For every integer $k \ge n - 2$,
   $$S_k(L_F) \le |F| + \binom{k}{2} + 2k.$$
3. **Theorem 3 (`lew_high_indices_strict` — Strictness Above Threshold):** For every integer $k > n - 2$,
   $$S_k(L_F) < |F| + \binom{k}{2} + 2k.$$
4. **Endpoint Rigidity ($k = n - 2$):** Equality holds at $k = n - 2$ if and only if $F$ consists of all $\binom{n-1}{2}$ triangles containing one fixed apex vertex (the cone over $K_{n-1}$).

---

## Artifacts in This Directory

| File | Description |
|---|---|
| [`Proof.lean`](./Proof.lean) | Self-contained 1,736-line Lean 4.33.1 + Mathlib formalization proving `lew_moment_bound`, `lew_high_indices`, and `lew_high_indices_strict` with zero `sorry` and standard axioms only. |
| [`verify.py`](./verify.py) | Standalone exact rational/symbolic checker verifying complete-boundary identities ($3 \le n \le 8$) and exhaustively checking all $1{,}048{,}576$ labeled triangle families ($2{,}136$ isomorphism classes) up to $n = 6$. |
| [`verification.txt`](./verification.txt) | Complete Four-Gate verification receipt (`lake env lean -DwarningAsError=true`, `#print axioms`, exact `verify.py` transcript, and SHA-256 digests). |

---

## Reproduction

```bash
# Gate 2 & 3: Lean 4.33.1 + Mathlib kernel & axiom verification
lake env lean -DwarningAsError=true solves/lew-simplicial-high-indices/Proof.lean

# Gate 4: Independent exact-arithmetic verification
python3 solves/lew-simplicial-high-indices/verify.py
```
