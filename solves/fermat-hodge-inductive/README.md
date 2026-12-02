# Combinatorial Shioda–Aoki Hodge Characters on Fermat Varieties (`X_2^2..X_6^2` & `X_2^4, X_3^4`)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `14C30` (Transcendental methods, Hodge theory), `14J25` (Special surfaces), `11L05` (Gauss and Kloosterman sums), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`427` LOC, `40` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FermatHodgeInductive.lean`](./FermatHodgeInductive.lean)

## Summary of Verified Results

Formalizes the finite combinatorial Shioda–Aoki weight criterion for ordered primitive Hodge-type characters on Fermat varieties `X_m^n` (`IsFermatChar`, `shiodaWeight`, `IsHodgeChar`):

- **Inductive Reduction & Composition:** Pair-cancellation reduction, combinatorial tuple concatenation (`charJoin`), the `m = 3` multiplicity theorem, and the odd-`(m, n)` parity obstruction (`2 * shiodaWeight m a t ≠ (n + 2) * m`).
- **Kernel-Checked Exact Cardinalities (`decide +kernel`):** Exact ordered primitive Hodge-character counts and explicit witnesses for surfaces `X_2^2` through `X_6^2` and fourfolds `X_2^4, X_3^4`.

### Scope & Terminology Notes

- **Combinatorial criterion only:** Every predicate and cardinality concerns *ordered* primitive character tuples `a : Fin (n + 2) → ZMod m` with all entries nonzero and `∑ i, a i = 0`. No claim regarding the Hodge conjecture, algebraicity of cohomology classes, or the geometric Shioda–Katsura correspondence is made here.
- **Pair-free vs. Aoki–Shioda indecomposability:** `IsDecomposableSurfaceChar` and `IsIndecomposableHodgeChar` denote specifically having or lacking a canceling pair `a i + a j = 0` (`i ≠ j`). The `m = 6` pair-free witnesses `![1, 3, 4, 4]` and `![5, 3, 2, 2]` contain the half-period entry `3 = m/2` and should be read strictly as pair-free.

## Reproduction

```bash
lake env lean -DwarningAsError=true FermatHodgeInductive.lean
```
