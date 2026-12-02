# Spectral Bounds for Regular Graphs: Expander Mixing, Hoffman Ratio & Coloring, and Discrete Cheeger

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra), `05C48` (Expander graphs), `05C15` (Coloring of graphs and hypergraphs), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`516` LOC, `44` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ExpanderMixingCore.lean`](./ExpanderMixingCore.lean)

## Summary of Verified Results

Formalizes core spectral-graph inequalities for finite `d`-regular simple graphs in Lean 4 + Mathlib using orthogonal decomposition into constant and zero-mean components:

- **Expander Mixing Lemma:** Bounds the deviation between the ordered edge count `e(S, T)` and its uniform expectation `(d / n) |S| |T|` by `λ · √(|S| |T| (1 - |S|/n)(1 - |T|/n))` (and the standard `λ · √(|S| |T|)` form).
- **Hoffman Independence (Ratio) Bound & Hoffman Coloring Bound:** Proves `|I| ≤ -n · λ_min / (d - λ_min)` for any independent set `I` in a nonempty `d`-regular graph, together with the chromatic-number lower bound `χ(G) ≥ 1 - d / λ_min`.
- **Discrete Cheeger (Cut) Inequality:** Relates the edge boundary of vertex subsets to the spectral gap `d - λ₂` via the centered indicator quadratic form.

## Reproduction

```bash
lake env lean -DwarningAsError=true ExpanderMixingCore.lean
```
