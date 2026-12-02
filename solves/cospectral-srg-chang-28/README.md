# Cospectral Strongly Regular Graphs: Triangular Graph `T(8)` vs. the Three Chang Graphs (`SRG(28, 12, 6, 4)`)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05E30` (Association schemes, strongly regular graphs), `05C50` (Graphs and linear algebra), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`1,411` LOC, `151` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CospectralSRGChang28.lean`](./CospectralSRGChang28.lean)

## Summary of Verified Results

Constructs and compares all four Chang–Connor `SRG(28, 12, 6, 4)` graphs on `Fin 28`—the triangular graph `T(8)` and the three Chang graphs obtained by Seidel switching `T(8)` on a 4-matching, an 8-cycle, and `C₃ ⊔ C₅`:

- **Strong Regularity & Diameter:** Proves `SimpleGraph.IsSRGWith 28 12 6 4` for all four graphs (`t8Graph_isSRG`, `chang1Graph_isSRG`, `chang2Graph_isSRG`, `chang3Graph_isSRG`), complement parameters `SRG(28, 15, 6, 10)`, and exact extended diameter `2`.
- **Five-Matrix Bose–Mesner Spectral Decomposition:** For any `G : SimpleGraph (Fin 28)` satisfying `G.IsSRGWith 28 12 6 4`, bridges `L`, `Q`, `D`, and `DL` to Mathlib's `lapMatrix`, `degMatrix`, `G.dist`, and constant transmission `42`; constructs the three orthogonal spectral idempotents `E₀, E₁, E₂` (traces `1, 7, 20`); and proves exact power, power-trace moment, annihilating-cubic, and exponential trace series (Estrada index) identities across all five matrices (`A, L, Q, D, DL`).
- **Pairwise Non-Isomorphism:** Separates all six pairs via exact common-neighborhood degree invariants (`four_srg28_pairwise_nonisomorphic`).

## Honest Scope Notice

This module constructs and certifies the four Chang–Connor `SRG(28, 12, 6, 4)` graphs, proves their five-matrix power-trace and Estrada-index cospectrality (which is equivalent over `ℝ` to equal characteristic polynomials via Newton's identities), and proves pairwise non-isomorphism. The external Chang–Connor classification theorem stating that no fifth `SRG(28, 12, 6, 4)` exists is not formalized here.

## Reproduction

```bash
lake env lean -DwarningAsError=true CospectralSRGChang28.lean
```
