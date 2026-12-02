import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cospectral Strongly Regular Graphs: Shrikhande vs. 4×4 Rook Graph

This file formalizes the classic pair of cospectral, non-isomorphic strongly regular graphs
with parameters `SRG(16, 6, 2, 2)`:
1. The `4 × 4` Rook graph `L₂(4)` (`rookGraph`), and
2. The Shrikhande graph (`shrikhandeGraph`), realized as a Cayley graph on `ZMod 4 × ZMod 4`.

## Main Results
- Both `rookGraph` and `shrikhandeGraph` satisfy Mathlib's `SimpleGraph.IsSRGWith 16 6 2 2`
  and have extended diameter `2` (`ediam = 2`).
- For any `G : SimpleGraph (ZMod 4 × ZMod 4)` satisfying `G.IsSRGWith 16 6 2 2`, we construct
  the three orthogonal spectral idempotents `E₀, E₁, E₂` of its Bose–Mesner algebra and prove
  exact power, trace-moment, annihilating-cubic, Estrada-series, and Bose–Mesner spectral-energy
  identities (`tr(|M|)` with `|M|² = M²`) for:
  * Adjacency matrix `A`: spectrum `{6¹, 2⁶, (-2)⁹}`, energy `36`,
    Estrada index `exp 6 + 6 * exp 2 + 9 * exp (-2)`
  * Laplacian matrix `L = 6I - A` (proved equal to Mathlib's `G.lapMatrix ℝ`):
    spectrum `{0¹, 4⁶, 8⁹}`, Gutman–Zhou shifted Laplacian energy `∑ |μᵢ - 2m/n| = 36`
    (unshifted trace `96`), Laplacian Estrada index `1 + 6 * exp 4 + 9 * exp 8`
  * Signless Laplacian `Q = 6I + A` (proved equal to `G.degMatrix ℝ + G.adjMatrix ℝ`):
    spectrum `{12¹, 8⁶, 4⁹}`, Estrada index `exp 12 + 6 * exp 8 + 9 * exp 4`
  * Distance matrix `D = 2J - 2I - A` (proved entrywise equal to `G.dist`):
    spectrum `{24¹, (-4)⁶, 0⁹}`, distance energy `48`,
    distance Estrada index `exp 24 + 6 * exp (-4) + 9`
  * Distance-Laplacian `DL = 24I - D` (bridged to constant vertex transmission
    `∑ w, G.dist u w = 24`): spectrum `{0¹, 28⁶, 24⁹}`, shifted distance-Laplacian energy
    `∑ |δᵢ - 24| = 48`, distance-Laplacian Estrada index `1 + 6 * exp 28 + 9 * exp 24`
- Consequently, `rookGraph` and `shrikhandeGraph` are trace-power cospectral
  (`∀ m, (M₁ ^ m).trace = (M₂ ^ m).trace`, which over `ℝ` determines the characteristic polynomial
  via Newton's identities) and share identical Estrada series across all five graph matrices
  (`A, L, Q, D, DL`).
- We prove non-isomorphism `IsEmpty (rookGraph ≃g shrikhandeGraph)` via the clique/neighborhood
  obstruction (`HasK4` ↔ existence of a triangle in some vertex neighborhood `N(v)`):
  `rookGraph` contains a `K₄` clique (every vertex neighborhood contains a triangle), whereas
  `shrikhandeGraph` is `K₄`-free (every vertex neighborhood is triangle-free and 2-regular).
-/

namespace CospectralSRGPhase2

open SimpleGraph Matrix Finset

/-- The 16-element torus vertex set `ℤ/4ℤ × ℤ/4ℤ`. -/
abbrev V := ZMod 4 × ZMod 4

theorem card_V : Fintype.card V = 16 := by decide

/-! ### 1. Explicit Constructions of `L₂(4)` (Rook) and Shrikhande Graphs -/

/-- The `4 × 4` Rook graph `L₂(4)`: two distinct cells are adjacent iff they share a row or column. -/
def rookGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
  symm := ⟨fun _ _ ⟨hne, hrc⟩ => ⟨hne.symm, hrc.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance : DecidableRel rookGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)))

/-- Connection set of the Shrikhande Cayley graph on `ℤ/4ℤ × ℤ/4ℤ`. -/
def shrikhandeDiff (d : V) : Prop :=
  d = (1, 0) ∨ d = (3, 0) ∨ d = (0, 1) ∨ d = (0, 3) ∨ d = (1, 1) ∨ d = (3, 3)

instance : DecidablePred shrikhandeDiff := fun d =>
  inferInstanceAs (Decidable (d = (1, 0) ∨ d = (3, 0) ∨ d = (0, 1) ∨ d = (0, 3) ∨ d = (1, 1) ∨ d = (3, 3)))

private theorem shrikhandeDiff_neg {d : V} (hd : shrikhandeDiff d) : shrikhandeDiff (-d) := by
  revert d hd
  decide

private theorem shrikhandeDiff_zero : ¬ shrikhandeDiff (0 : V) := by decide

/-- The Shrikhande graph as a Cayley graph on `ℤ/4ℤ × ℤ/4ℤ` with generating set
`{±(1,0), ±(0,1), ±(1,1)}`. -/
def shrikhandeGraph : SimpleGraph V where
  Adj u v := shrikhandeDiff (u - v)
  symm := ⟨fun u v h => by
    have hneg : -(u - v) = v - u := by ring
    rw [← hneg]
    exact shrikhandeDiff_neg h⟩
  loopless := ⟨fun u h => by
    rw [sub_self] at h
    exact shrikhandeDiff_zero h⟩

instance : DecidableRel shrikhandeGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (shrikhandeDiff (u - v)))

/-! ### 2. Strongly Regular `SRG(16, 6, 2, 2)` and Extended Diameter 2 -/

private theorem rook_regular : ∀ v : V, (Finset.univ.filter (rookGraph.Adj v)).card = 6 := by
  decide

private theorem rook_common_adj :
    ∀ u v : V, rookGraph.Adj u v →
      (Finset.univ.filter (fun w => rookGraph.Adj u w ∧ rookGraph.Adj v w)).card = 2 := by
  decide

private theorem rook_common_not_adj :
    ∀ u v : V, u ≠ v → ¬ rookGraph.Adj u v →
      (Finset.univ.filter (fun w => rookGraph.Adj u w ∧ rookGraph.Adj v w)).card = 2 := by
  decide

private theorem shrikhande_regular :
    ∀ v : V, (Finset.univ.filter (shrikhandeGraph.Adj v)).card = 6 := by
  decide

private theorem shrikhande_common_adj :
    ∀ u v : V, shrikhandeGraph.Adj u v →
      (Finset.univ.filter (fun w => shrikhandeGraph.Adj u w ∧ shrikhandeGraph.Adj v w)).card = 2 := by
  decide

private theorem shrikhande_common_not_adj :
    ∀ u v : V, u ≠ v → ¬ shrikhandeGraph.Adj u v →
      (Finset.univ.filter (fun w => shrikhandeGraph.Adj u w ∧ shrikhandeGraph.Adj v w)).card = 2 := by
  decide

private theorem card_neighborFinset_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborFinset v).card = (Finset.univ.filter (G.Adj v)).card := by
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private theorem card_commonNeighbors_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) =
      (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card := by
  rw [Fintype.card_subtype]
  congr 1

/-- The `4 × 4` Rook graph `L₂(4)` is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem rookGraph_isSRG : rookGraph.IsSRGWith 16 6 2 2 where
  card := card_V
  regular := by
    intro v
    rw [SimpleGraph.degree, card_neighborFinset_eq_filter]
    exact rook_regular v
  of_adj := by
    intro u v h
    rw [card_commonNeighbors_eq_filter]
    exact rook_common_adj u v h
  of_not_adj := by
    intro u v hne hna
    rw [card_commonNeighbors_eq_filter]
    exact rook_common_not_adj u v hne hna

/-- The Shrikhande graph is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem shrikhandeGraph_isSRG : shrikhandeGraph.IsSRGWith 16 6 2 2 where
  card := card_V
  regular := by
    intro v
    rw [SimpleGraph.degree, card_neighborFinset_eq_filter]
    exact shrikhande_regular v
  of_adj := by
    intro u v h
    rw [card_commonNeighbors_eq_filter]
    exact shrikhande_common_adj u v h
  of_not_adj := by
    intro u v hne hna
    rw [card_commonNeighbors_eq_filter]
    exact shrikhande_common_not_adj u v hne hna

/-- The complement of `rookGraph` is `SRG(16, 9, 4, 6)`. -/
theorem rookGraph_compl_isSRG : rookGraphᶜ.IsSRGWith 16 9 4 6 := by
  simpa using rookGraph_isSRG.compl

/-- The complement of `shrikhandeGraph` is `SRG(16, 9, 4, 6)`. -/
theorem shrikhandeGraph_compl_isSRG : shrikhandeGraphᶜ.IsSRGWith 16 9 4 6 := by
  simpa using shrikhandeGraph_isSRG.compl

theorem rookGraph_ne_top : rookGraph ≠ ⊤ := by
  intro h
  have hadj : rookGraph.Adj (0, 0) (1, 1) := by
    rw [h]
    decide
  revert hadj
  decide

theorem shrikhandeGraph_ne_top : shrikhandeGraph ≠ ⊤ := by
  intro h
  have hadj : shrikhandeGraph.Adj (0, 0) (2, 0) := by
    rw [h]
    decide
  revert hadj
  decide

/-- `rookGraph` has extended diameter `2`. -/
theorem rookGraph_ediam_eq_two : rookGraph.ediam = 2 := by
  have : Nontrivial V := ⟨⟨(0, 0), (1, 0), by decide⟩⟩
  exact rookGraph_isSRG.ediam_eq_two rookGraph_ne_top (by norm_num)

/-- `shrikhandeGraph` has extended diameter `2`. -/
theorem shrikhandeGraph_ediam_eq_two : shrikhandeGraph.ediam = 2 := by
  have : Nontrivial V := ⟨⟨(0, 0), (1, 0), by decide⟩⟩
  exact shrikhandeGraph_isSRG.ediam_eq_two shrikhandeGraph_ne_top (by norm_num)

/-! ### 3. General Bose–Mesner Algebra & Spectral Theory for `SRG(16, 6, 2, 2)` -/

noncomputable section BoseMesner

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `16 × 16` all-ones matrix `J` over `ℝ`. -/
def J : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- Adjacency matrix `A` of `G` over `ℝ`. -/
abbrev A : Matrix V V ℝ := G.adjMatrix ℝ

/-- Algebraic combinatorial Laplacian `L = 6I - A`.
Agrees with Mathlib's `G.lapMatrix ℝ` whenever `G.IsSRGWith 16 6 2 2` (see `L_eq_lapMatrix`). -/
def L : Matrix V V ℝ := (6 : ℝ) • (1 : Matrix V V ℝ) - A G

/-- Algebraic signless Laplacian `Q = 6I + A`.
Agrees with `G.degMatrix ℝ + G.adjMatrix ℝ` whenever `G.IsSRGWith 16 6 2 2`
(see `Q_eq_degMatrix_add_adjMatrix`). -/
def Q : Matrix V V ℝ := (6 : ℝ) • (1 : Matrix V V ℝ) + A G

/-- Algebraic distance matrix `D = 2J - 2I - A`.
Agrees entrywise with `G.dist` whenever `G.IsSRGWith 16 6 2 2` (see `D_apply_eq_dist`). -/
def D : Matrix V V ℝ := (2 : ℝ) • J - (2 : ℝ) • (1 : Matrix V V ℝ) - A G

/-- Algebraic distance-Laplacian `DL = 24I - D`.
Agrees entrywise with `diag(transmission) - distMatrix` whenever `G.IsSRGWith 16 6 2 2`
(see `vertex_transmission_eq` and `DL_apply_eq_transmission_sub_dist`). -/
def DL : Matrix V V ℝ := (24 : ℝ) • (1 : Matrix V V ℝ) - D G

/-- Principal spectral idempotent `E₀ = (1/16) J` (eigenvalue `6` of `A`, multiplicity `1`). -/
def E0 : Matrix V V ℝ := ((1 : ℝ) / 16) • J

/-- Second spectral idempotent `E₁ = (1/4) A + (1/2) I - (1/8) J` (eigenvalue `2` of `A`, multiplicity `6`). -/
def E1 : Matrix V V ℝ :=
  ((1 : ℝ) / 4) • A G + ((1 : ℝ) / 2) • (1 : Matrix V V ℝ) - ((1 : ℝ) / 8) • J

/-- Third spectral idempotent `E₂ = (1/2) I - (1/4) A + (1/16) J` (eigenvalue `-2` of `A`, multiplicity `9`). -/
def E2 : Matrix V V ℝ :=
  ((1 : ℝ) / 2) • (1 : Matrix V V ℝ) - ((1 : ℝ) / 4) • A G + ((1 : ℝ) / 16) • J

theorem J_apply (u v : V) : J u v = 1 := rfl

theorem J_mul_J : J * J = (16 : ℝ) • J := by
  ext u v
  simp [Matrix.mul_apply, J]

theorem J_trace : J.trace = 16 := by
  simp [Matrix.trace, J]

theorem one_trace : (1 : Matrix V V ℝ).trace = 16 := by
  simp [Matrix.trace]

theorem A_trace : (A G).trace = 0 := by
  simp [Matrix.trace, A, SimpleGraph.adjMatrix_apply]

theorem compl_adjMatrix_eq : Gᶜ.adjMatrix ℝ = J - (1 : Matrix V V ℝ) - A G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [J, A, SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj u v
    · simp [J, A, SimpleGraph.adjMatrix_apply, huv, hadj]
    · simp [J, A, SimpleGraph.adjMatrix_apply, huv, hadj]

/-- Every entry of `D G` equals `0` on the diagonal, `1` on edges, and `2` on non-edges. -/
theorem D_apply (u v : V) :
    D G u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv
    simp [D, J, A, SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj u v
    · simp [D, J, A, SimpleGraph.adjMatrix_apply, huv, hadj]
      norm_num
    · simp [D, J, A, SimpleGraph.adjMatrix_apply, huv, hadj]

/-- For any `SRG(16, 6, 2, 2)`, the algebraic distance matrix `D G` agrees entrywise with
the exact graph distance `G.dist`. -/
theorem D_apply_eq_dist (h : G.IsSRGWith 16 6 2 2) (u v : V) :
    D G u v = (G.dist u v : ℝ) := by
  rw [D_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : G.Adj u v
    · simp only [huv, ite_false, hadj, ite_true]
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      norm_num
    · simp only [huv, ite_false, hadj, ite_false]
      have hcomm : Fintype.card (G.commonNeighbors u v) = 2 := h.of_not_adj huv hadj
      have hne_empty : Nonempty (G.commonNeighbors u v) :=
        Fintype.card_pos_iff.mp (by omega)
      obtain ⟨⟨w, hwu, hwv⟩⟩ := hne_empty
      have hreach : G.Reachable u v :=
        SimpleGraph.Adj.reachable hwu |>.trans (SimpleGraph.Adj.reachable hwv.symm)
      have hle2 : G.dist u v ≤ 2 := by
        let hp : G.Walk u v := SimpleGraph.Walk.cons hwu (SimpleGraph.Walk.cons hwv.symm .nil)
        have hlen : hp.length = 2 := rfl
        exact hlen ▸ G.dist_le hp
      have hne0 : G.dist u v ≠ 0 := by
        intro h0
        exact huv ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right (not_not.mpr hreach))
      have hne1 : G.dist u v ≠ 1 := by
        intro h1
        exact hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      have hdist2 : G.dist u v = 2 := by omega
      rw [hdist2]
      norm_num

theorem A_mul_J (h : G.IsSRGWith 16 6 2 2) : A G * J = (6 : ℝ) • J := by
  ext u v
  simp only [Matrix.mul_apply, A, J, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  have hsum : ∑ x : V, (G.adjMatrix ℝ) u x = ((G.neighborFinset u).card : ℝ) := by
    calc
      ∑ x : V, (G.adjMatrix ℝ) u x
          = ∑ x : V, if G.Adj u x then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [SimpleGraph.adjMatrix_apply]
      _ = ∑ _x ∈ Finset.univ.filter (fun x => G.Adj u x), (1 : ℝ) := by
            rw [Finset.sum_filter]
      _ = ((G.neighborFinset u).card : ℝ) := by
            have hfilt : Finset.univ.filter (fun x => G.Adj u x) = G.neighborFinset u := by
              ext x
              simp [SimpleGraph.mem_neighborFinset]
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hdeg : (G.neighborFinset u).card = 6 := h.regular u
  rw [hdeg]
  norm_num

theorem J_mul_A (h : G.IsSRGWith 16 6 2 2) : J * A G = (6 : ℝ) • J := by
  have hT : (A G * J)ᵀ = ((6 : ℝ) • J)ᵀ := congrArg Matrix.transpose (A_mul_J G h)
  have hJT : Jᵀ = J := by ext u v; rfl
  have hAT : (A G)ᵀ = A G := G.isSymm_adjMatrix
  simpa [Matrix.transpose_mul, hJT, hAT] using hT

/-- For any `SRG(16, 6, 2, 2)`, the algebraic Laplacian `L G = 6I - A` agrees with Mathlib's
graph Laplacian `G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ`. -/
theorem L_eq_lapMatrix (h : G.IsSRGWith 16 6 2 2) : L G = G.lapMatrix ℝ := by
  ext u v
  simp only [L, A, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    have hdeg : G.degree u = 6 := h.regular u
    simp [hdeg]
  · simp [huv]

/-- For any `SRG(16, 6, 2, 2)`, the signless Laplacian `Q G = 6I + A` equals
`G.degMatrix ℝ + G.adjMatrix ℝ`. -/
theorem Q_eq_degMatrix_add_adjMatrix (h : G.IsSRGWith 16 6 2 2) :
    Q G = G.degMatrix ℝ + G.adjMatrix ℝ := by
  ext u v
  simp only [Q, A, SimpleGraph.degMatrix, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    have hdeg : G.degree u = 6 := h.regular u
    simp [hdeg]
  · simp [huv]

/-- For any `SRG(16, 6, 2, 2)`, every vertex `u` has transmission `∑ w, G.dist u w = 24`. -/
theorem vertex_transmission_eq (h : G.IsSRGWith 16 6 2 2) (u : V) :
    ∑ w : V, (G.dist u w : ℝ) = 24 := by
  have h1 : ∑ w : V, (G.dist u w : ℝ) = ∑ w : V, D G u w :=
    Finset.sum_congr rfl fun w _ => (D_apply_eq_dist G h u w).symm
  rw [h1]
  have h2 : ∑ w : V, D G u w = (D G * J) u u := by
    simp [Matrix.mul_apply, J]
  rw [h2]
  have hDJ : D G * J = (24 : ℝ) • J := by
    calc
      D G * J = ((2 : ℝ) • J - (2 : ℝ) • (1 : Matrix V V ℝ) - A G) * J := rfl
      _ = (2 : ℝ) • (J * J) - (2 : ℝ) • J - A G * J := by
            simp [Matrix.sub_mul]
      _ = (2 : ℝ) • ((16 : ℝ) • J) - (2 : ℝ) • J - (6 : ℝ) • J := by
            rw [J_mul_J, A_mul_J G h]
      _ = (24 : ℝ) • J := by
            ext x y
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
  rw [hDJ]
  simp [J]

/-- For any `SRG(16, 6, 2, 2)`, `DL G = 24I - D` agrees entrywise with the graph
distance-Laplacian `diag(transmission) - distMatrix`. -/
theorem DL_apply_eq_transmission_sub_dist (h : G.IsSRGWith 16 6 2 2) (u v : V) :
    DL G u v = (if u = v then ∑ w : V, (G.dist u w : ℝ) else 0) - (G.dist u v : ℝ) := by
  rw [vertex_transmission_eq G h u, ← D_apply_eq_dist G h u v]
  simp [DL, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

/-- Quadratic SRG matrix identity: `A² = 4I + 2J` for every `SRG(16, 6, 2, 2)`. -/
theorem A_sq_eq (h : G.IsSRGWith 16 6 2 2) :
    A G ^ 2 = (4 : ℝ) • (1 : Matrix V V ℝ) + (2 : ℝ) • J := by
  have hmat := h.matrix_eq (α := ℝ)
  rw [compl_adjMatrix_eq G] at hmat
  ext u v
  have h1 := congrFun (congrFun hmat u) v
  simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1
  linarith

theorem A_mul_A (h : G.IsSRGWith 16 6 2 2) :
    A G * A G = (4 : ℝ) • (1 : Matrix V V ℝ) + (2 : ℝ) • J := by
  rw [← sq]
  exact A_sq_eq G h

/-! #### Bose–Mesner Idempotent Algebra -/

theorem E0_add_E1_add_E2 : E0 + E1 G + E2 G = 1 := by
  ext u v
  simp only [E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem A_eq_spectral : A G = (6 : ℝ) • E0 + (2 : ℝ) • E1 G + (-2 : ℝ) • E2 G := by
  ext u v
  simp only [E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem E0_mul_E0 : E0 * E0 = E0 := by
  simp only [E0, Matrix.smul_mul, Matrix.mul_smul, J_mul_J, smul_smul]
  norm_num

theorem E0_mul_A (h : G.IsSRGWith 16 6 2 2) : E0 * A G = (6 : ℝ) • E0 := by
  simp only [E0, Matrix.smul_mul, J_mul_A G h, smul_smul]
  ring_nf

theorem A_mul_E0 (h : G.IsSRGWith 16 6 2 2) : A G * E0 = (6 : ℝ) • E0 := by
  simp only [E0, Matrix.mul_smul, A_mul_J G h, smul_smul]
  ring_nf

theorem E0_mul_E1 (h : G.IsSRGWith 16 6 2 2) : E0 * E1 G = 0 := by
  have h1 : E0 * (A G) = (6 : ℝ) • E0 := E0_mul_A G h
  have h2 : E0 * J = J := by
    simp only [E0, Matrix.smul_mul, J_mul_J, smul_smul]
    norm_num
  calc
    E0 * E1 G
        = ((1 : ℝ) / 4) • (E0 * A G) + ((1 : ℝ) / 2) • E0 - ((1 : ℝ) / 8) • (E0 * J) := by
          simp [E1, Matrix.mul_add, Matrix.mul_sub]
    _ = ((1 : ℝ) / 4) • ((6 : ℝ) • E0) + ((1 : ℝ) / 2) • E0 - ((1 : ℝ) / 8) • J := by
          rw [h1, h2]
    _ = 0 := by
          ext u v
          simp [E0]
          ring

theorem E1_mul_E0 (h : G.IsSRGWith 16 6 2 2) : E1 G * E0 = 0 := by
  have h1 : A G * E0 = (6 : ℝ) • E0 := A_mul_E0 G h
  have h2 : J * E0 = J := by
    simp only [E0, Matrix.mul_smul, J_mul_J, smul_smul]
    norm_num
  calc
    E1 G * E0
        = ((1 : ℝ) / 4) • (A G * E0) + ((1 : ℝ) / 2) • E0 - ((1 : ℝ) / 8) • (J * E0) := by
          simp [E1, Matrix.add_mul, Matrix.sub_mul]
    _ = ((1 : ℝ) / 4) • ((6 : ℝ) • E0) + ((1 : ℝ) / 2) • E0 - ((1 : ℝ) / 8) • J := by
          rw [h1, h2]
    _ = 0 := by
          ext u v
          simp [E0]
          ring

theorem E0_mul_E2 (h : G.IsSRGWith 16 6 2 2) : E0 * E2 G = 0 := by
  have hsum : E0 * (E0 + E1 G + E2 G) = E0 := by rw [E0_add_E1_add_E2 G, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, E0_mul_E0, E0_mul_E1 G h, add_zero] at hsum
  have : E0 * E2 G = E0 - E0 := eq_sub_of_add_eq' hsum
  simpa using this

theorem E2_mul_E0 (h : G.IsSRGWith 16 6 2 2) : E2 G * E0 = 0 := by
  have hsum : (E0 + E1 G + E2 G) * E0 = E0 := by rw [E0_add_E1_add_E2 G, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.add_mul, E0_mul_E0, E1_mul_E0 G h, add_zero] at hsum
  have : E2 G * E0 = E0 - E0 := eq_sub_of_add_eq' hsum
  simpa using this

theorem E1_mul_E1 (h : G.IsSRGWith 16 6 2 2) : E1 G * E1 G = E1 G := by
  have hAA := A_mul_A G h
  have hAJ := A_mul_J G h
  have hJA := J_mul_A G h
  have hJJ := J_mul_J
  have hE1 :
      E1 G * E1 G =
        ((1 : ℝ) / 16) • (A G * A G) + ((1 : ℝ) / 4) • A G + ((1 : ℝ) / 4) • (1 : Matrix V V ℝ)
          - ((1 : ℝ) / 32) • (A G * J) - ((1 : ℝ) / 32) • (J * A G)
          - ((1 : ℝ) / 8) • J + ((1 : ℝ) / 64) • (J * J) := by
    simp only [E1, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hE1, hAA, hAJ, hJA, hJJ]
  ext u v
  simp only [E1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem E1_mul_E2 (h : G.IsSRGWith 16 6 2 2) : E1 G * E2 G = 0 := by
  have hsum : E1 G * (E0 + E1 G + E2 G) = E1 G := by rw [E0_add_E1_add_E2 G, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, E1_mul_E0 G h, E1_mul_E1 G h, zero_add] at hsum
  have : E1 G * E2 G = E1 G - E1 G := eq_sub_of_add_eq' hsum
  simpa using this

theorem E2_mul_E1 (h : G.IsSRGWith 16 6 2 2) : E2 G * E1 G = 0 := by
  have hsum : (E0 + E1 G + E2 G) * E1 G = E1 G := by rw [E0_add_E1_add_E2 G, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.add_mul, E0_mul_E1 G h, E1_mul_E1 G h, zero_add] at hsum
  have : E2 G * E1 G = E1 G - E1 G := eq_sub_of_add_eq' hsum
  simpa using this

theorem E2_mul_E2 (h : G.IsSRGWith 16 6 2 2) : E2 G * E2 G = E2 G := by
  have hsum : E2 G * (E0 + E1 G + E2 G) = E2 G := by rw [E0_add_E1_add_E2 G, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, E2_mul_E0 G h, E2_mul_E1 G h, zero_add, zero_add] at hsum
  exact hsum

/-- Trace (eigenvalue multiplicity) of `E₀` is `1`. -/
theorem E0_trace : E0.trace = 1 := by
  simp [E0, Matrix.trace_smul, J_trace]

/-- Trace (eigenvalue multiplicity) of `E₁` is `6`. -/
theorem E1_trace : (E1 G).trace = 6 := by
  simp only [E1, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    A_trace, one_trace, J_trace, smul_eq_mul]
  norm_num

/-- Trace (eigenvalue multiplicity) of `E₂` is `9`. -/
theorem E2_trace : (E2 G).trace = 9 := by
  simp only [E2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    A_trace, one_trace, J_trace, smul_eq_mul]
  norm_num

/-- Multiplication rule in the 3-dimensional Bose–Mesner spectral basis `{E₀, E₁, E₂}`. -/
theorem spectral_combo_mul (h : G.IsSRGWith 16 6 2 2) (a0 a1 a2 b0 b1 b2 : ℝ) :
    (a0 • E0 + a1 • E1 G + a2 • E2 G) * (b0 • E0 + b1 • E1 G + b2 • E2 G) =
      (a0 * b0) • E0 + (a1 * b1) • E1 G + (a2 * b2) • E2 G := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    E0_mul_E0, E0_mul_E1 G h, E0_mul_E2 G h,
    E1_mul_E0 G h, E1_mul_E1 G h, E1_mul_E2 G h,
    E2_mul_E0 G h, E2_mul_E1 G h, E2_mul_E2 G h,
    smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm b0 a0, mul_comm b1 a1, mul_comm b2 a2]

/-- Exact power formula in the Bose–Mesner basis for all `m : ℕ`. -/
theorem spectral_combo_pow (h : G.IsSRGWith 16 6 2 2) (c0 c1 c2 : ℝ) :
    ∀ m : ℕ, (c0 • E0 + c1 • E1 G + c2 • E2 G) ^ m =
      c0 ^ m • E0 + c1 ^ m • E1 G + c2 ^ m • E2 G
  | 0 => by
      simp [E0_add_E1_add_E2 G]
  | m + 1 => by
      rw [pow_succ, spectral_combo_pow h c0 c1 c2 m, spectral_combo_mul G h]
      simp [pow_succ]

/-- Exact trace-moment formula in the Bose–Mesner basis for all `m : ℕ`. -/
theorem spectral_combo_pow_trace (h : G.IsSRGWith 16 6 2 2) (c0 c1 c2 : ℝ) (m : ℕ) :
    ((c0 • E0 + c1 • E1 G + c2 • E2 G) ^ m).trace =
      c0 ^ m + 6 * c1 ^ m + 9 * c2 ^ m := by
  rw [spectral_combo_pow G h c0 c1 c2 m]
  simp only [Matrix.trace_add, Matrix.trace_smul, E0_trace, E1_trace, E2_trace, smul_eq_mul]
  ring

/-- Annihilating cubic for any Bose–Mesner matrix `M = c₀ E₀ + c₁ E₁ + c₂ E₂`. -/
theorem spectral_combo_cubic (h : G.IsSRGWith 16 6 2 2) (c0 c1 c2 : ℝ) :
    let M := c0 • E0 + c1 • E1 G + c2 • E2 G
    (M - c0 • 1) * (M - c1 • 1) * (M - c2 • 1) = 0 := by
  intro M
  have hsub : ∀ r : ℝ,
      M - r • (1 : Matrix V V ℝ) =
        (c0 - r) • E0 + (c1 - r) • E1 G + (c2 - r) • E2 G := by
    intro r
    rw [← E0_add_E1_add_E2 G]
    ext u v
    simp [M]
    ring
  rw [hsub c0, hsub c1, hsub c2, spectral_combo_mul G h, spectral_combo_mul G h]
  simp

private theorem hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  have h1 : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ • x ^ m) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  rw [← Real.exp_eq_exp_ℝ] at h1
  refine h1.congr_fun ?_
  intro m
  simp [div_eq_inv_mul]

/-- Exact Estrada-type exponential trace series for any Bose–Mesner matrix
`M = c₀ E₀ + c₁ E₁ + c₂ E₂`. -/
theorem spectral_combo_estrada (h : G.IsSRGWith 16 6 2 2) (c0 c1 c2 : ℝ) :
    HasSum
      (fun m : ℕ => ((c0 • E0 + c1 • E1 G + c2 • E2 G) ^ m).trace / (m.factorial : ℝ))
      (Real.exp c0 + 6 * Real.exp c1 + 9 * Real.exp c2) := by
  have h0 := hasSum_real_exp_div c0
  have h1 := (hasSum_real_exp_div c1).mul_left 6
  have h2 := (hasSum_real_exp_div c2).mul_left 9
  have hsum := (h0.add h1).add h2
  refine hsum.congr_fun ?_
  intro m
  rw [spectral_combo_pow_trace G h c0 c1 c2 m]
  ring

/-! #### Spectral Identities for `A`, `L`, `Q`, `D`, and `DL` -/

/-- Annihilating cubic polynomial of `A`: `(A - 6I)(A - 2I)(A + 2I) = 0`. -/
theorem A_annihilating_cubic (h : G.IsSRGWith 16 6 2 2) :
    (A G - (6 : ℝ) • 1) * (A G - (2 : ℝ) • 1) * (A G + (2 : ℝ) • 1) = 0 := by
  have hc := spectral_combo_cubic G h 6 2 (-2)
  rw [← A_eq_spectral G] at hc
  simpa [sub_neg_eq_add] using hc

/-- Exact adjacency power formula: `Aᵐ = 6ᵐ E₀ + 2ᵐ E₁ + (-2)ᵐ E₂`. -/
theorem A_pow_eq (h : G.IsSRGWith 16 6 2 2) (m : ℕ) :
    A G ^ m = (6 : ℝ) ^ m • E0 + (2 : ℝ) ^ m • E1 G + (-2 : ℝ) ^ m • E2 G := by
  rw [A_eq_spectral G]
  exact spectral_combo_pow G h 6 2 (-2) m

/-- Exact adjacency trace moments (spectrum `{6¹, 2⁶, (-2)⁹}`). -/
theorem A_pow_trace (h : G.IsSRGWith 16 6 2 2) (m : ℕ) :
    (A G ^ m).trace = (6 : ℝ) ^ m + 6 * (2 : ℝ) ^ m + 9 * (-2 : ℝ) ^ m := by
  rw [A_eq_spectral G]
  exact spectral_combo_pow_trace G h 6 2 (-2) m

/-- Exact adjacency Estrada index: `∑ (tr Aᵐ) / m! = exp 6 + 6 exp 2 + 9 exp (-2)`. -/
theorem A_estrada_hasSum (h : G.IsSRGWith 16 6 2 2) :
    HasSum (fun m : ℕ => (A G ^ m).trace / (m.factorial : ℝ))
      (Real.exp 6 + 6 * Real.exp 2 + 9 * Real.exp (-2)) := by
  rw [A_eq_spectral G]
  exact spectral_combo_estrada G h 6 2 (-2)

/-- Exact Laplacian spectral decomposition: `L = 0·E₀ + 4·E₁ + 8·E₂`. -/
theorem L_eq_spectral : L G = (0 : ℝ) • E0 + (4 : ℝ) • E1 G + (8 : ℝ) • E2 G := by
  ext u v
  simp only [L, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Laplacian annihilating cubic: `L (L - 4I) (L - 8I) = 0`. -/
theorem L_annihilating_cubic (h : G.IsSRGWith 16 6 2 2) :
    L G * (L G - (4 : ℝ) • 1) * (L G - (8 : ℝ) • 1) = 0 := by
  have hc := spectral_combo_cubic G h 0 4 8
  rw [← L_eq_spectral G] at hc
  simpa using hc

/-- Exact Laplacian trace moments (spectrum `{0¹, 4⁶, 8⁹}`). -/
theorem L_pow_trace (h : G.IsSRGWith 16 6 2 2) (m : ℕ) :
    (L G ^ m).trace = (0 : ℝ) ^ m + 6 * (4 : ℝ) ^ m + 9 * (8 : ℝ) ^ m := by
  rw [L_eq_spectral G]
  exact spectral_combo_pow_trace G h 0 4 8 m

/-- Exact Laplacian Estrada index: `∑ (tr Lᵐ) / m! = 1 + 6 exp 4 + 9 exp 8`. -/
theorem L_estrada_hasSum (h : G.IsSRGWith 16 6 2 2) :
    HasSum (fun m : ℕ => (L G ^ m).trace / (m.factorial : ℝ))
      (1 + 6 * Real.exp 4 + 9 * Real.exp 8) := by
  rw [L_eq_spectral G]
  simpa [Real.exp_zero] using spectral_combo_estrada G h 0 4 8

/-- Exact signless Laplacian spectral decomposition: `Q = 12·E₀ + 8·E₁ + 4·E₂`. -/
theorem Q_eq_spectral : Q G = (12 : ℝ) • E0 + (8 : ℝ) • E1 G + (4 : ℝ) • E2 G := by
  ext u v
  simp only [Q, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact signless Laplacian trace moments (spectrum `{12¹, 8⁶, 4⁹}`). -/
theorem Q_pow_trace (h : G.IsSRGWith 16 6 2 2) (m : ℕ) :
    (Q G ^ m).trace = (12 : ℝ) ^ m + 6 * (8 : ℝ) ^ m + 9 * (4 : ℝ) ^ m := by
  rw [Q_eq_spectral G]
  exact spectral_combo_pow_trace G h 12 8 4 m

/-- Exact signless Laplacian Estrada index: `exp 12 + 6 exp 8 + 9 exp 4`. -/
theorem Q_estrada_hasSum (h : G.IsSRGWith 16 6 2 2) :
    HasSum (fun m : ℕ => (Q G ^ m).trace / (m.factorial : ℝ))
      (Real.exp 12 + 6 * Real.exp 8 + 9 * Real.exp 4) := by
  rw [Q_eq_spectral G]
  exact spectral_combo_estrada G h 12 8 4

/-- Exact distance matrix spectral decomposition: `D = 24·E₀ + (-4)·E₁ + 0·E₂`. -/
theorem D_eq_spectral : D G = (24 : ℝ) • E0 + (-4 : ℝ) • E1 G + (0 : ℝ) • E2 G := by
  ext u v
  simp only [D, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Distance matrix annihilating cubic: `(D - 24I)(D + 4I)D = 0`. -/
theorem D_annihilating_cubic (h : G.IsSRGWith 16 6 2 2) :
    (D G - (24 : ℝ) • 1) * (D G + (4 : ℝ) • 1) * D G = 0 := by
  have hc := spectral_combo_cubic G h 24 (-4) 0
  rw [← D_eq_spectral G] at hc
  simpa [sub_neg_eq_add] using hc

/-- Exact distance matrix trace moments (spectrum `{24¹, (-4)⁶, 0⁹}`). -/
theorem D_pow_trace (h : G.IsSRGWith 16 6 2 2) (m : ℕ) :
    (D G ^ m).trace = (24 : ℝ) ^ m + 6 * (-4 : ℝ) ^ m + 9 * (0 : ℝ) ^ m := by
  rw [D_eq_spectral G]
  exact spectral_combo_pow_trace G h 24 (-4) 0 m

/-- Exact distance Estrada index: `exp 24 + 6 exp (-4) + 9`. -/
theorem D_estrada_hasSum (h : G.IsSRGWith 16 6 2 2) :
    HasSum (fun m : ℕ => (D G ^ m).trace / (m.factorial : ℝ))
      (Real.exp 24 + 6 * Real.exp (-4) + 9) := by
  rw [D_eq_spectral G]
  simpa [Real.exp_zero] using spectral_combo_estrada G h 24 (-4) 0

/-- Exact Distance-Laplacian spectral decomposition: `DL = 0·E₀ + 28·E₁ + 24·E₂`. -/
theorem DL_eq_spectral : DL G = (0 : ℝ) • E0 + (28 : ℝ) • E1 G + (24 : ℝ) • E2 G := by
  ext u v
  simp only [DL, D, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Distance-Laplacian annihilating cubic: `DL (DL - 28I) (DL - 24I) = 0`. -/
theorem DL_annihilating_cubic (h : G.IsSRGWith 16 6 2 2) :
    DL G * (DL G - (28 : ℝ) • 1) * (DL G - (24 : ℝ) • 1) = 0 := by
  have hc := spectral_combo_cubic G h 0 28 24
  rw [← DL_eq_spectral G] at hc
  simpa using hc

/-- Exact Distance-Laplacian trace moments (spectrum `{0¹, 28⁶, 24⁹}`). -/
theorem DL_pow_trace (h : G.IsSRGWith 16 6 2 2) (m : ℕ) :
    (DL G ^ m).trace = (0 : ℝ) ^ m + 6 * (28 : ℝ) ^ m + 9 * (24 : ℝ) ^ m := by
  rw [DL_eq_spectral G]
  exact spectral_combo_pow_trace G h 0 28 24 m

/-- Exact Distance-Laplacian Estrada index: `1 + 6 exp 28 + 9 exp 24`. -/
theorem DL_estrada_hasSum (h : G.IsSRGWith 16 6 2 2) :
    HasSum (fun m : ℕ => (DL G ^ m).trace / (m.factorial : ℝ))
      (1 + 6 * Real.exp 28 + 9 * Real.exp 24) := by
  rw [DL_eq_spectral G]
  simpa [Real.exp_zero] using spectral_combo_estrada G h 0 28 24

/-- Spectral modulus matrix `|M| = |c₀| E₀ + |c₁| E₁ + |c₂| E₂` in the Bose–Mesner basis. -/
def spectralAbs (c0 c1 c2 : ℝ) : Matrix V V ℝ :=
  |c0| • E0 + |c1| • E1 G + |c2| • E2 G

/-- Under `G.IsSRGWith 16 6 2 2`, `spectralAbs G c0 c1 c2` squares to `(c₀ E₀ + c₁ E₁ + c₂ E₂)²`. -/
theorem spectralAbs_sq (h : G.IsSRGWith 16 6 2 2) (c0 c1 c2 : ℝ) :
    (spectralAbs G c0 c1 c2) ^ 2 = (c0 • E0 + c1 • E1 G + c2 • E2 G) ^ 2 := by
  rw [spectralAbs, spectral_combo_pow G h |c0| |c1| |c2| 2,
      spectral_combo_pow G h c0 c1 c2 2, sq_abs, sq_abs, sq_abs]

/-- Graph energy `tr(|M|)` computed as the trace of the Bose–Mesner spectral modulus
`spectralAbs G c0 c1 c2`. -/
def spectralEnergy (c0 c1 c2 : ℝ) : ℝ :=
  (spectralAbs G c0 c1 c2).trace

theorem spectralEnergy_eq_sum (c0 c1 c2 : ℝ) :
    spectralEnergy G c0 c1 c2 =
      E0.trace * |c0| + (E1 G).trace * |c1| + (E2 G).trace * |c2| := by
  simp only [spectralEnergy, spectralAbs, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Adjacency energy of any `SRG(16, 6, 2, 2)`: `|A|² = A²` and `tr(|A|) = 36`. -/
theorem adjacency_energy_eq (h : G.IsSRGWith 16 6 2 2) :
    (spectralAbs G 6 2 (-2)) ^ 2 = A G ^ 2 ∧ spectralEnergy G 6 2 (-2) = 36 := by
  refine ⟨?_, ?_⟩
  · rw [A_eq_spectral G]
    exact spectralAbs_sq G h 6 2 (-2)
  · simp only [spectralEnergy_eq_sum, E0_trace, E1_trace, E2_trace]
    norm_num

/-- Gutman–Zhou shifted Laplacian energy `∑ |μᵢ - 2m/n|` (with average degree `6`) of any
`SRG(16, 6, 2, 2)`: `|L - 6I|² = (L - 6I)²` and `tr(|L - 6I|) = 36`.
(The unshifted Laplacian trace `tr(L)` is `96`, as given by `L_pow_trace G h 1`.) -/
theorem laplacian_energy_eq (h : G.IsSRGWith 16 6 2 2) :
    (spectralAbs G (0 - 6) (4 - 6) (8 - 6)) ^ 2 = (L G - (6 : ℝ) • 1) ^ 2 ∧
      spectralEnergy G (0 - 6) (4 - 6) (8 - 6) = 36 := by
  refine ⟨?_, ?_⟩
  · have hLshift : L G - (6 : ℝ) • (1 : Matrix V V ℝ) =
        (0 - 6 : ℝ) • E0 + (4 - 6 : ℝ) • E1 G + (8 - 6 : ℝ) • E2 G := by
      rw [L_eq_spectral G, ← E0_add_E1_add_E2 G]
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hLshift]
    exact spectralAbs_sq G h (0 - 6) (4 - 6) (8 - 6)
  · simp only [spectralEnergy_eq_sum, E0_trace, E1_trace, E2_trace]
    norm_num

/-- Distance energy of any `SRG(16, 6, 2, 2)`: `|D|² = D²` and `tr(|D|) = 48`. -/
theorem distance_energy_eq (h : G.IsSRGWith 16 6 2 2) :
    (spectralAbs G 24 (-4) 0) ^ 2 = D G ^ 2 ∧ spectralEnergy G 24 (-4) 0 = 48 := by
  refine ⟨?_, ?_⟩
  · rw [D_eq_spectral G]
    exact spectralAbs_sq G h 24 (-4) 0
  · simp only [spectralEnergy_eq_sum, E0_trace, E1_trace, E2_trace]
    norm_num

/-- Shifted Distance-Laplacian energy `∑ |δᵢ - 24|` (with mean transmission `24`) of any
`SRG(16, 6, 2, 2)`: `|DL - 24I|² = (DL - 24I)²` and `tr(|DL - 24I|) = 48`. -/
theorem distance_laplacian_energy_eq (h : G.IsSRGWith 16 6 2 2) :
    (spectralAbs G (0 - 24) (28 - 24) (24 - 24)) ^ 2 = (DL G - (24 : ℝ) • 1) ^ 2 ∧
      spectralEnergy G (0 - 24) (28 - 24) (24 - 24) = 48 := by
  refine ⟨?_, ?_⟩
  · have hDLshift : DL G - (24 : ℝ) • (1 : Matrix V V ℝ) =
        (0 - 24 : ℝ) • E0 + (28 - 24 : ℝ) • E1 G + (24 - 24 : ℝ) • E2 G := by
      rw [DL_eq_spectral G, ← E0_add_E1_add_E2 G]
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hDLshift]
    exact spectralAbs_sq G h (0 - 24) (28 - 24) (24 - 24)
  · simp only [spectralEnergy_eq_sum, E0_trace, E1_trace, E2_trace]
    norm_num

end BoseMesner

/-! ### 4. Trace-Power Cospectrality and Estrada Series Equality of `rookGraph` and `shrikhandeGraph`

Each `*_cospectral` theorem below establishes trace-power cospectrality
`∀ m : ℕ, (M₁ ^ m).trace = (M₂ ^ m).trace` (over `ℝ`, equal power traces determine the
characteristic polynomial via Newton's identities; `Matrix.charpoly` is not constructed here). -/

/-- Adjacency trace-power cospectrality: `∀ m, tr(A(rook)^m) = tr(A(shrikhande)^m)`. -/
theorem rook_shrikhande_A_cospectral (m : ℕ) :
    (A rookGraph ^ m).trace = (A shrikhandeGraph ^ m).trace := by
  rw [A_pow_trace rookGraph rookGraph_isSRG m,
      A_pow_trace shrikhandeGraph shrikhandeGraph_isSRG m]

/-- Laplacian trace-power cospectrality: `∀ m, tr(L(rook)^m) = tr(L(shrikhande)^m)`. -/
theorem rook_shrikhande_L_cospectral (m : ℕ) :
    (L rookGraph ^ m).trace = (L shrikhandeGraph ^ m).trace := by
  rw [L_pow_trace rookGraph rookGraph_isSRG m,
      L_pow_trace shrikhandeGraph shrikhandeGraph_isSRG m]

/-- Signless-Laplacian trace-power cospectrality: `∀ m, tr(Q(rook)^m) = tr(Q(shrikhande)^m)`. -/
theorem rook_shrikhande_Q_cospectral (m : ℕ) :
    (Q rookGraph ^ m).trace = (Q shrikhandeGraph ^ m).trace := by
  rw [Q_pow_trace rookGraph rookGraph_isSRG m,
      Q_pow_trace shrikhandeGraph shrikhandeGraph_isSRG m]

/-- Distance-matrix trace-power cospectrality: `∀ m, tr(D(rook)^m) = tr(D(shrikhande)^m)`. -/
theorem rook_shrikhande_D_cospectral (m : ℕ) :
    (D rookGraph ^ m).trace = (D shrikhandeGraph ^ m).trace := by
  rw [D_pow_trace rookGraph rookGraph_isSRG m,
      D_pow_trace shrikhandeGraph shrikhandeGraph_isSRG m]

/-- Distance-Laplacian trace-power cospectrality: `∀ m, tr(DL(rook)^m) = tr(DL(shrikhande)^m)`. -/
theorem rook_shrikhande_DL_cospectral (m : ℕ) :
    (DL rookGraph ^ m).trace = (DL shrikhandeGraph ^ m).trace := by
  rw [DL_pow_trace rookGraph rookGraph_isSRG m,
      DL_pow_trace shrikhandeGraph shrikhandeGraph_isSRG m]

theorem rook_shrikhande_estrada_equal :
    (∑' m : ℕ, (A rookGraph ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (A shrikhandeGraph ^ m).trace / (m.factorial : ℝ)) := by
  rw [(A_estrada_hasSum rookGraph rookGraph_isSRG).tsum_eq,
      (A_estrada_hasSum shrikhandeGraph shrikhandeGraph_isSRG).tsum_eq]

theorem rook_shrikhande_L_estrada_equal :
    (∑' m : ℕ, (L rookGraph ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (L shrikhandeGraph ^ m).trace / (m.factorial : ℝ)) := by
  rw [(L_estrada_hasSum rookGraph rookGraph_isSRG).tsum_eq,
      (L_estrada_hasSum shrikhandeGraph shrikhandeGraph_isSRG).tsum_eq]

theorem rook_shrikhande_Q_estrada_equal :
    (∑' m : ℕ, (Q rookGraph ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (Q shrikhandeGraph ^ m).trace / (m.factorial : ℝ)) := by
  rw [(Q_estrada_hasSum rookGraph rookGraph_isSRG).tsum_eq,
      (Q_estrada_hasSum shrikhandeGraph shrikhandeGraph_isSRG).tsum_eq]

theorem rook_shrikhande_D_estrada_equal :
    (∑' m : ℕ, (D rookGraph ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (D shrikhandeGraph ^ m).trace / (m.factorial : ℝ)) := by
  rw [(D_estrada_hasSum rookGraph rookGraph_isSRG).tsum_eq,
      (D_estrada_hasSum shrikhandeGraph shrikhandeGraph_isSRG).tsum_eq]

theorem rook_shrikhande_DL_estrada_equal :
    (∑' m : ℕ, (DL rookGraph ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (DL shrikhandeGraph ^ m).trace / (m.factorial : ℝ)) := by
  rw [(DL_estrada_hasSum rookGraph rookGraph_isSRG).tsum_eq,
      (DL_estrada_hasSum shrikhandeGraph shrikhandeGraph_isSRG).tsum_eq]

/-! ### 5. Non-Isomorphism via `K₄` / Neighborhood-Triangle Obstruction

Note: `HasK4 G` is logically equivalent to the existence of a vertex `v` whose neighborhood
`N(v)` contains a triangle (`K₃`). We formalize both the `K₄` formulation and the universal
neighborhood-triangle formulation (plus 2-regularity of `shrikhandeGraph` neighborhoods). -/

/-- A graph contains a `K₄` clique if there exist 4 pairwise adjacent vertices. -/
def HasK4 (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d

/-- `HasK4` is an isomorphism invariant. -/
theorem HasK4.map {G H : SimpleGraph V} (e : G ≃g H) (h : HasK4 G) : HasK4 H := by
  rcases h with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  exact ⟨e a, e b, e c, e d,
    e.map_rel_iff.mpr hab, e.map_rel_iff.mpr hac, e.map_rel_iff.mpr had,
    e.map_rel_iff.mpr hbc, e.map_rel_iff.mpr hbd, e.map_rel_iff.mpr hcd⟩

/-- `rookGraph` contains a `K₄` clique: the first row `{(0,0), (0,1), (0,2), (0,3)}`. -/
theorem rookGraph_hasK4 : HasK4 rookGraph := by
  refine ⟨(0, 0), (0, 1), (0, 2), (0, 3), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `shrikhandeGraph` is `K₄`-free. -/
theorem shrikhandeGraph_K4_free : ¬ HasK4 shrikhandeGraph := by
  intro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  have hall : ∀ x y z w : V,
      ¬ (shrikhandeGraph.Adj x y ∧ shrikhandeGraph.Adj x z ∧ shrikhandeGraph.Adj x w ∧
         shrikhandeGraph.Adj y z ∧ shrikhandeGraph.Adj y w ∧ shrikhandeGraph.Adj z w) := by
    decide
  exact hall a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩

/-- **Non-isomorphism (via `K₄`)**: `rookGraph` and `shrikhandeGraph` are not isomorphic. -/
theorem rookGraph_not_iso_shrikhandeGraph_via_K4 : IsEmpty (rookGraph ≃g shrikhandeGraph) :=
  ⟨fun e => shrikhandeGraph_K4_free (rookGraph_hasK4.map e)⟩

/-- Logical equivalence between `HasK4 G` and the existence of a vertex `v` whose neighborhood
`N(v)` contains a triangle (`K₃`). -/
theorem hasK4_iff_exists_neighborhood_triangle (G : SimpleGraph V) :
    HasK4 G ↔ ∃ v a b c : V,
      G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c :=
  Iff.rfl

/-- Every vertex neighborhood in `G` contains a triangle (`K₃`). -/
def EveryNeighborhoodHasTriangle (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ a b c : V,
    G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

/-- Every vertex neighborhood in `G` is triangle-free. -/
def EveryNeighborhoodTriangleFree (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V,
    G.Adj v a → G.Adj v b → G.Adj v c → ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

/-- In `rookGraph`, every vertex neighborhood contains a triangle. -/
theorem rookGraph_every_neighborhood_has_triangle :
    EveryNeighborhoodHasTriangle rookGraph := by
  intro v
  refine ⟨(v.1, v.2 + 1), (v.1, v.2 + 2), (v.1, v.2 + 3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    revert v
    decide

/-- In `shrikhandeGraph`, every vertex neighborhood is triangle-free. -/
theorem shrikhandeGraph_every_neighborhood_triangle_free :
    EveryNeighborhoodTriangleFree shrikhandeGraph := by
  unfold EveryNeighborhoodTriangleFree
  decide

/-- In `shrikhandeGraph`, every vertex neighborhood is 2-regular (each neighbor of `v` has
exactly 2 neighbors inside `N(v)`). -/
theorem shrikhandeGraph_neighborhood_2regular :
    ∀ v u : V, shrikhandeGraph.Adj v u →
      (Finset.univ.filter (fun w => shrikhandeGraph.Adj v w ∧ shrikhandeGraph.Adj u w)).card = 2 :=
  shrikhande_common_adj

/-- **Non-isomorphism (via neighborhood-triangle obstruction)** (equivalent to the `K₄`
obstruction via `hasK4_iff_exists_neighborhood_triangle`). -/
theorem rookGraph_not_iso_shrikhandeGraph_via_neighborhood :
    IsEmpty (rookGraph ≃g shrikhandeGraph) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, b, c, hva, hvb, hvc, hab, hac, hbc⟩ :=
    rookGraph_every_neighborhood_has_triangle (0, 0)
  exact shrikhandeGraph_every_neighborhood_triangle_free
    (e (0, 0)) (e a) (e b) (e c)
    (e.map_rel_iff.mpr hva) (e.map_rel_iff.mpr hvb) (e.map_rel_iff.mpr hvc)
    ⟨e.map_rel_iff.mpr hab, e.map_rel_iff.mpr hac, e.map_rel_iff.mpr hbc⟩

/-!
## Axiom Audit Note
All public theorems in `CospectralSRGPhase2` are verified via `#print axioms` under
`leanprover/lean4:v4.35.0` to depend strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

end CospectralSRGPhase2
