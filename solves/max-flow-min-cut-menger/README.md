# Max-Flow Min-Cut Theorem, Flow Integrality, and Edge-Disjoint Menger's Theorem

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C40` (Connectivity), `90C35` (Programming involving graphs or networks), `05C20` (Directed graphs), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`504` LOC, `28` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`MaxFlowMinCutCore.lean`](./MaxFlowMinCutCore.lean)

## Summary of Verified Results

Formalizes finite-network max-flow min-cut duality and directed edge-disjoint Menger's theorem over finite vertex types:

- **Flow–Cut Weak Duality & Residual Augmentation:** Proves the cut net-flow identity (`flowVal_eq_cut_net_flow`), weak duality `flowVal s f ≤ cutCap cap S` (`flowVal_le_cutCap`), saturation characterization (`flowVal_eq_cutCap_iff`), simple residual-path extraction (`exists_simple_path_of_resReachable`), and flow augmentation (`exists_augment_of_resReachable`).
- **Ford–Fulkerson Max-Flow Min-Cut & Integrality:** Proves existence of an integral maximum flow achieving equality with the minimum `s`-`t` cut capacity (`ford_fulkerson_max_flow_min_cut`, `ford_fulkerson_integrality`).
- **Directed Edge-Disjoint Menger's Theorem:** Models simple directed graphs via 0/1 unit capacities (`unitCap E`), proves unit-flow path decomposition (`unit_flow_path_decomposition`), and derives Menger's edge-disjoint path-packing theorem (`menger_edge_disjoint`).

## Honest Scope Notice

Capacities and flows are `ℕ`-valued functions `V → V → ℕ` (building integrality into the flow type), and all main results are classical existence theorems rather than executable polynomial-time algorithms (e.g., Edmonds–Karp or Dinic). Real-valued capacities, parallel edges, and vertex-disjoint Menger's theorem are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true MaxFlowMinCutCore.lean
```
