# Dvir's Polynomial-Method Proof of the Finite-Field Kakeya Conjecture

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05B25` (Combinatorial aspects of finite geometries), `11T06` (Polynomials over finite fields), `52C10` (Erdős problems and related topics of discrete geometry), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`719` LOC, `35` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FiniteFieldKakeyaCore.lean`](./FiniteFieldKakeyaCore.lean)

## Summary of Verified Results

Formalizes Zeev Dvir's 2009 polynomial-method proof (*J. Amer. Math. Soc.* 22 (2009), 1093–1097) of the finite-field Kakeya conjecture: every Kakeya set `K ⊆ F^n` over a finite field `F` of cardinality `q` (containing a line `{a + t • v | t ∈ F}` in every nonzero direction `v ∈ F^n \ {0}`) satisfies `Nat.choose (q + n - 1) n ≤ K.card` and `q^n ≤ n.factorial · K.card`:

- **Bounded-Degree Polynomial Dimension & Vanishing Lemma:** Counts exponent vectors `e : Fin n → ℕ` with `∑ i, e i ≤ d`, constructs an explicit `F`-linear equivalence proving `Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F d) = (d + n).choose n`, and extracts a nonzero polynomial of total degree at most `d` vanishing on any set `K` with `K.card < (d + n).choose n`.
- **Line Restriction & Leading Homogeneous Component:** Restricts a multivariate polynomial to an affine line `t ↦ a + t • v`, proves that its leading coefficient evaluates the top homogeneous component at `v`, and shows that vanishing on the line forces the leading homogeneous component to vanish at `v`.
- **Multivariate Vanishing Lemma & Dvir's Bounds:** Proves the finite-field Schwartz–Zippel vanishing lemma on `F^n` for total degree `< q` and derives `dvir_kakeya_binomial_bound`, `dvir_kakeya_factorial_bound`, and `dvir_kakeya_real_bound`.

### Scope Note

This module formalizes Dvir's 2009 bound `|K| ≥ C(q + n - 1, n)` via standard polynomial vanishing. It does not formalize the sharper `(q / 2)^n` method-of-multiplicities bound of Dvir–Kopparty–Saraf–Sudan (2013) or Euclidean Kakeya problems.

## Reproduction

```bash
lake env lean -DwarningAsError=true FiniteFieldKakeyaCore.lean
```
