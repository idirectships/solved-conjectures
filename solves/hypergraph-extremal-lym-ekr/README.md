# Extremal Set-Family Inequalities: LYM, Sperner, Katona's Cycle Lemma, and Erdős–Ko–Rado

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05D05` (Extremal set theory), `05C65` (Hypergraphs), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`291` LOC, `18` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`HypergraphExtremalCore.lean`](./HypergraphExtremalCore.lean)

## Summary of Verified Results

Formalizes four foundational extremal set-family theorems on finite subsets of `Fin n`:

- **Lubell–Yamamoto–Meshalkin (LYM) Inequality:** Maps antichain members to disjoint sets of permutation initial segments to prove `lym_factorial`, `lym_inequality`, and `lym_inequality_real`: `∑_{A ∈ ℱ} 1 / C(n, |A|) ≤ 1` for every antichain `ℱ ⊆ 𝒫(Fin n)`.
- **Sperner's Theorem:** Deduces `|ℱ| ≤ C(n, ⌊n/2⌋)` (`sperner_theorem`) directly from LYM and central-binomial maximality.
- **Katona's Cycle Lemma & Erdős–Ko–Rado Theorem:** Defines cyclic `k`-arcs on `ZMod n`, proves Katona's cycle bound (`katona_cycle_lemma`) that any intersecting family of `k`-arcs (`2k ≤ n`) has size at most `k`, and double-counts over all permutations of `Fin n` to prove the Erdős–Ko–Rado theorem `|ℱ| ≤ C(n - 1, k - 1)` (`erdos_ko_rado_count`, `erdos_ko_rado`) for intersecting `k`-uniform families when `1 ≤ k` and `2k ≤ n`.

### Scope Note

This module proves the LYM inequality, Sperner's theorem, Katona's cycle lemma, and the Erdős–Ko–Rado upper bound for `2k ≤ n`. Equality characterizations (e.g., strict star uniqueness for `2k < n`), Hilton–Milner stability, and `t`-intersecting generalizations are outside the scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true HypergraphExtremalCore.lean
```
