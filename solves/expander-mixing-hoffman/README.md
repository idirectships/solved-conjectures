# Spectral Bounds for Regular Graphs: Expander Mixing, Hoffman Ratio & Coloring, Discrete Cheeger, and Tight Families

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra), `05C48` (Expander graphs), `05C15` (Coloring of graphs and hypergraphs), `05C69` (Vertex subsets with special properties), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Modules (`893` combined LOC, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ExpanderMixingCore.lean`](./ExpanderMixingCore.lean) (`516` LOC, `44` theorems/lemmas)
  - [`ExpanderMixingHoffmanCore.lean`](./ExpanderMixingHoffmanCore.lean) (`377` LOC, `36` public theorems/lemmas)

## Summary of Verified Results

Formalizes core spectral-graph inequalities for finite `d`-regular simple graphs in Lean 4 + Mathlib using orthogonal decomposition into constant and zero-mean (`1^⊥`) components:

- **Expander Mixing Lemma (`ExpanderMixingCore.lean`, `ExpanderMixingHoffmanCore.lean`):** Bounds the deviation between the ordered edge count `e(S, T)` and its uniform expectation `(d / n) |S| |T|` by `λ · √(|S| |T| (1 - |S|/n)(1 - |T|/n))` (and the standard `λ · √(|S| |T|)` form), together with the spectral independent-set corollary `|S| ≤ λ n / (d + λ)`.
- **Hoffman Independence (Ratio) Bound & Hoffman Coloring Bound (`ExpanderMixingCore.lean`, `ExpanderMixingHoffmanCore.lean`):** Proves `|I| ≤ -n · λ_min / (d - λ_min)` for any independent set `I` in a nonempty `d`-regular graph, together with the chromatic-number lower bound `χ(G) ≥ 1 - d / λ_min`.
- **Discrete Cheeger (Cut) Inequality (`ExpanderMixingCore.lean`):** Relates the edge boundary of vertex subsets to the spectral gap `d - λ₂` via the centered indicator quadratic form.
- **Tightness Witnesses (`ExpanderMixingHoffmanCore.lean`):** Verifies exact regularity, Rayleigh lower bounds on `1^⊥`, Hoffman bounds, and matching tightness witnesses for complete graphs `K_n` (`n ≥ 2`, `α = 1`, `χ = n`) and balanced complete bipartite graphs `K_{m,m}` (`m ≥ 1`, `α = m`, `χ = 2`).

## Honest Scope Notice

In `ExpanderMixingHoffmanCore.lean`, spectral hypotheses are formulated directly as bilinear (`BilinearBound`) and Rayleigh (`RayleighLowerBound`) bounds on the zero-sum subspace `1^⊥` rather than via an explicit eigenvalue list from the spectral theorem, and the concrete tightness witnesses (`K_n` and `K_{m,m}`) cover Hoffman's independent-set and chromatic bounds directly.

## Reproduction

```bash
lake env lean -DwarningAsError=true ExpanderMixingCore.lean
lake env lean -DwarningAsError=true ExpanderMixingHoffmanCore.lean
```
