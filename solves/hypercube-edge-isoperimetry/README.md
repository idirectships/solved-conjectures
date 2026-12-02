# Edge Isoperimetry of the Boolean Hypercube (Harper–Bernstein–Hart)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C35` (Extremal problems in graph theory), `06E30` (Boolean functions), `94A17` (Measures of information, entropy), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`354` LOC, `31` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`HypercubeIsoperimetryCore.lean`](./HypercubeIsoperimetryCore.lean)

## Summary of Verified Results

Formalizes the Harper–Bernstein–Hart edge-isoperimetric inequality on the `n`-dimensional Boolean hypercube `{0, 1}ⁿ`, subcube sharpness, and the entropic total-influence lower bound:

- **Coordinate Slice Recurrence & Two-Variable Entropy Inequality:** Splits `A ⊆ {0, 1}ⁿ` along a coordinate slice to prove `|∂A| ≥ |∂A₀| + |∂A₁| + ||A₀| - |A₁||` (`edgeBoundary_card_split`, `edgeBoundary_card_split_ge`), and proves the elementary two-variable logarithmic inequality (`two_variable_log`, `two_variable_logb`, `isoperimetric_step`).
- **Harper–Bernstein–Hart Edge-Isoperimetric Inequality:** Proves by induction on dimension `n` that `|A| (n - log₂ |A|) ≤ |∂A|` for every nonempty subset `A ⊆ {0, 1}ⁿ` (`edge_isoperimetric_inequality`, `edge_isoperimetric_inequality_add`).
- **Subcube Sharpness & Total-Influence Entropy Bound:** Proves exact attainment on every subcube (`edgeBoundary_subcube_eq_isoperimetric_bound`), establishes the `2^(n - 1)` boundary lower bound for balanced sets (`edgeBoundary_balanced_ge`) with dictator attainment (`edgeBoundary_dictator_card`), and derives the total-influence entropy lower bound `2 μ(A) log₂(1 / μ(A)) ≤ I[1_A]` (`totalInfluence_ge_entropy_bound`, `totalInfluence_balanced_ge_one`, `totalInfluence_dictator_eq_one`).

## Honest Scope Notice

Boundary edges are oriented from `A` to `Aᶜ`, so each undirected cut edge is counted once. Exact equality is verified for all subcubes (including balanced dictator half-cubes), whereas a full characterization of all equality cases (that subcubes are the unique minimizers at powers of two) and vertex isoperimetry (Harper's Hamming-ball theorem) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true HypercubeIsoperimetryCore.lean
```
