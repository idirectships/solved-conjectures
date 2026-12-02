# Euler–Hierholzer Characterization of Eulerian Circuits and Trails

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C45` (Eulerian and Hamiltonian graphs), `05C38` (Paths and cycles), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`334` LOC, `27` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`EulerianCircuitCore.lean`](./EulerianCircuitCore.lean)

## Summary of Verified Results

Formalizes the complete Euler–Hierholzer necessary and sufficient characterizations of Eulerian circuits and Eulerian trails on finite simple graphs (`SimpleGraph V` with `[Fintype V]`):

- **Degree-Parity & Reachability Necessities:** Proves the handshaking odd-degree parity lemma (`even_card_odd_degree`), reachability of all non-isolated vertices along any Eulerian trail or circuit (`reachable_of_eulerian_trail`, `reachable_of_eulerian_circuit`), evenness of all degrees in an Eulerian circuit (`even_degree_of_eulerian_circuit`), and odd endpoint / even internal degrees in an open Eulerian trail (`odd_degree_endpoints_of_open_eulerian_trail`, `even_degree_internal_of_open_eulerian_trail`).
- **Hierholzer Circuit Splicing & Euler's Theorem:** Proves that a maximum-length trail in an even-degree graph is closed (`maximum_trail_closed_of_even_degree`), constructs circuit splicing after deleting a closed trail (`even_degree_deleteEdges_of_closed_trail`, `splice_closed_trail`), and proves the full biconditional characterization of Eulerian circuits (`exists_eulerian_circuit_of_even_degree_of_reachable`, `hasEulerianCircuit_of_connected_of_even_degree`, `hasEulerianCircuit_iff_even_degree`).
- **Open Eulerian Trails & Königsberg-Type Obstruction:** Proves the exact characterizations of Eulerian trails with fixed endpoints (`hasEulerianTrailBetween_iff_odd_endpoints`) and general Eulerian trails (`hasEulerianTrail_iff_card_odd_degree`, `hasEulerianTrail_iff_card_odd_degree_le_two`), and verifies that `K_4` admits neither an Eulerian circuit nor an Eulerian trail (`k4_degree_eq_three`, `k4_not_hasEulerianCircuit`, `k4_not_hasEulerianTrail`).

## Honest Scope Notice

This module treats finite undirected simple graphs (`SimpleGraph V`) without parallel edges or self-loops; multigraphs (such as the original Königsberg bridge multigraph, which has parallel edges) and directed Eulerian digraphs are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true EulerianCircuitCore.lean
```
