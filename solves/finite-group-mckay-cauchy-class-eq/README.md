# Classical Finite Group Theory: McKay's Proof of Cauchy's Theorem, Class Equation, and `p²`-Group Dichotomy

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `20D15` (Finite nilpotent groups, `p`-groups), `20D20` (Sylow subgroups, Sylow properties, Cauchy's theorem), `20E45` (Conjugacy classes for groups), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`331` LOC, `20` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FiniteGroupClassicCore.lean`](./FiniteGroupClassicCore.lean)

## Summary of Verified Results

Formalizes foundational finite group theory results from cyclic tuple actions and conjugacy class decompositions:

- **McKay's Proof of Cauchy's Theorem (1959):** Constructs the cyclic rotation action on ordered product-one `p`-tuples (respecting list order for nonabelian groups), proves divisibility `p ∣ |fixed|` (`mckay_divisibility`), and deduces Cauchy's theorem (`cauchy`).
- **Class Equation & Finite `p`-Groups:** Splits conjugacy classes into central singletons and noncentral orbits (`class_equation`, `class_size_eq_index`, `noncentral_class_size`), proving `p ∣ |Z(G)|` (`prime_dvd_center`) and existence of a nonidentity central element (`exists_nonidentity_central`).
- **Small-Group Structure & `p²` Dichotomy:** Proves that groups with cyclic central quotient are abelian (`abelian_of_cyclic_central_quotient`), exponent-2 groups are abelian (`exponent_two_abelian`), prime-order groups are cyclic (`prime_order_cyclic`), groups of order `p²` are abelian (`prime_square_abelian`), and every group of order `p²` satisfies the exhaustive isomorphism dichotomy `G ≃* ℤ/p²` or `G ≃* ℤ/p × ℤ/p` (`classify_prime_square`).

## Honest Scope Notice

In `classify_prime_square`, the theorem proves the exhaustive isomorphism dichotomy `Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))` for any finite group of order `p²`, rather than separately proving non-isomorphism between `ℤ/p²` and `ℤ/p × ℤ/p`. General Sylow theorems and the structure theorem for finite abelian groups are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true FiniteGroupClassicCore.lean
```
