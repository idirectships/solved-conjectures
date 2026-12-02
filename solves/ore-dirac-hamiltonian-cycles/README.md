# Ore's Theorem, Dirac's Theorem, and Bondy–Chvátal Edge-Addition Invariance

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C45` (Eulerian and Hamiltonian graphs), `05C38` (Paths and cycles), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`375` LOC, `25` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`OreDiracHamiltonianCore.lean`](./OreDiracHamiltonianCore.lean)

## Summary of Verified Results

Formalizes the classical degree-sum sufficient conditions for Hamiltonian cycles in finite simple graphs:

- **Crossover & Suffix-Reversal Closure:** Formalizes Hamiltonian paths and cycles as bijections `Fin n → V` with consecutive adjacency, proves rotation and edge-cutting lemmas (`IsHamiltonianCycle.rotate`, `IsHamiltonianCycle.cutEdge`), and establishes the pigeonhole crossover and suffix-reversal cycle construction (`pigeonhole_crossover`, `cycle_of_crossover`, `cycle_of_endpoint_degree_sum`).
- **Bondy–Chvátal Edge-Addition Invariance:** Proves `addEdge_cycle_iff`, showing that for `|V| ≥ 3`, adding a non-edge `{u, v}` with `deg u + deg v ≥ |V|` preserves Hamiltonicity.
- **Ore's & Dirac's Theorems:** Proves Ore's theorem (`ore_theorem`: `deg u + deg v ≥ |V|` for all non-adjacent `u ≠ v` implies a Hamiltonian cycle for `|V| ≥ 3`) and Dirac's theorem (`dirac_theorem`: `2 * deg v ≥ |V|` for all `v` implies a Hamiltonian cycle for `|V| ≥ 3`).
- **Sharpness Witness (`K_{m, m+1}`):** Proves that the complete bipartite graph `K_{m, m+1}` has `2m + 1` vertices, minimum degree `m`, and no Hamiltonian cycle (`completeBipartiteGraph_card`, `completeBipartiteGraph_degree_ge`, `completeBipartiteGraph_no_cycle`).

## Honest Scope Notice

Hamiltonian cycles are represented via index bijections `Fin n → V` with cyclic adjacency; for `n ≥ 3` (assumed by all main theorems), this coincides with the standard graph-theoretic definition of a Hamiltonian cycle. Chvátal's degree-sequence condition and Pósa's condition are not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true OreDiracHamiltonianCore.lean
```
