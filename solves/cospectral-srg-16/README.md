# Cospectral Non-Isomorphic Strongly Regular Graphs: Shrikhande vs. 4×4 Rook Graph (`SRG(16, 6, 2, 2)`)

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra), `05E30` (Association schemes, strongly regular graphs), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`962` LOC, `101` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CospectralSRGPhase2.lean`](./CospectralSRGPhase2.lean)

## Summary of Verified Results

Formalizes the classical pair of cospectral, non-isomorphic strongly regular graphs on `ZMod 4 × ZMod 4` with parameters `SRG(16, 6, 2, 2)` — the `4 × 4` Rook graph `L₂(4)` (`rookGraph`) and the Shrikhande graph (`shrikhandeGraph`):

- **Strongly Regular & Metric Structure:** Both graphs satisfy Mathlib's `SimpleGraph.IsSRGWith 16 6 2 2` and have extended diameter `ediam = 2`.
- **Five-Matrix Bose–Mesner Spectral Decomposition & Cospectrality:** Constructs the three orthogonal spectral idempotents `E₀, E₁, E₂` for any `G : SimpleGraph (ZMod 4 × ZMod 4)` satisfying `IsSRGWith 16 6 2 2`, proving exact power formulas, trace moments, annihilating cubics, spectral energies, and Estrada series across all five graph matrices:
  - Adjacency matrix `A`: spectrum `{6¹, 2⁶, (-2)⁹}`, energy `36`.
  - Laplacian `L = 6I - A` (bridged to Mathlib's `G.lapMatrix ℝ`): spectrum `{0¹, 4⁶, 8⁹}`, shifted energy `36`.
  - Signless Laplacian `Q = 6I + A`: spectrum `{12¹, 8⁶, 4⁹}`.
  - Distance matrix `D = 2J - 2I - A` (proved entrywise equal to `G.dist`): spectrum `{24¹, (-4)⁶, 0⁹}`, distance energy `48`.
  - Distance-Laplacian `DL = 24I - D` (bridged to constant transmission `24`): spectrum `{0¹, 28⁶, 24⁹}`, shifted energy `48`.
- **Non-Isomorphism:** Proves `IsEmpty (rookGraph ≃g shrikhandeGraph)` via the `K₄` / neighborhood-triangle obstruction (`HasK4` holds in `rookGraph` and fails in `shrikhandeGraph`).

## Reproduction

```bash
lake env lean -DwarningAsError=true CospectralSRGPhase2.lean
```
