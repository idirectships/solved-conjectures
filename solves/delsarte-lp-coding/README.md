# Binary Codes, Krawtchouk Polynomials, and the Delsarte Linear Programming Bound

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `94B65` (Bounds on codes), `05E30` (Association schemes), `33C45` (Orthogonal polynomials), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`443` LOC, `30` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`DelsarteLPCore.lean`](./DelsarteLPCore.lean)

## Summary of Verified Results

Formalizes the Delsarte dual inequalities and classical coding-theory upper bounds for arbitrary (not necessarily linear) binary codes `C ⊆ {0, 1}ⁿ`:

- **Walsh Characters & Binary Krawtchouk Polynomials:** Sums fixed-weight Walsh characters to binary Krawtchouk polynomials `K_k(i)` and proves the Delsarte pair-character sum-of-squares identity.
- **Delsarte Dual Inequalities & Weak-Duality LP Bound:** Proves `∑_{i=0}^n K_k(i) B_i ≥ 0` for the normalized distance distribution `B_i` of any binary code, yielding the weak-duality Delsarte LP upper bound `|C| ≤ F(0) / f(0)` for any nonnegative certificate `f` whose Krawtchouk transform is nonpositive on `[d, n]`.
- **Classical Coding-Theory Bounds:**
  - Degree-one **Plotkin bound** `|C| ≤ 2d / (2d - n)` (both real and `ℕ` floor forms for `2d > n`).
  - **Singleton bound** `|C| ≤ 2^(n + 1 - d)` via coordinate restriction.
  - **Hamming sphere-packing bound** via disjoint Hamming balls.

### Scope Note

The Delsarte LP theorem formalized here is the weak-duality upper-bound certificate for arbitrary binary codes, not a primal LP optimizer or the sharper `2⌊d/(2d - n)⌋` even-code Plotkin refinement.

## Reproduction

```bash
lake env lean -DwarningAsError=true DelsarteLPCore.lean
```
