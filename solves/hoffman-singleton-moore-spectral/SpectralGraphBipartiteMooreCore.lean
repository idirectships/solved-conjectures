import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Adjacency spectra, bipartite graphs, and the Moore bound

Main results for finite simple graphs `G`:
- **Degree–spectral sandwich**: `minDegree ≤ avgDegree ≤ maxEigenvalue ≤ maxDegree`,
  with `maxEigenvalue = d` for `d`-regular graphs.
- **Bipartite spectral symmetry and converse**: diagonal sign conjugation `D A D = -A`
  gives spectral symmetry (`t ↦ -t`) for bipartite graphs, and a connected `d`-regular
  graph with eigenvalue `-d` is bipartite.
- **Moore bound and Hoffman–Singleton degree restriction**: upper/lower Moore bounds
  (`1 + d + d * (d - 1) = d ^ 2 + 1`), girth ≥ 5 and `A² + A - (d - 1) I = J` for
  diameter-two Moore graphs, and the necessary condition `d ∈ {2, 3, 7, 57}` for
  `d ≥ 2` (necessary only; existence for `d = 57` remains open).
-/

set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace SpectralGraphBipartiteMoore

open Finset Matrix
open scoped BigOperators Matrix

noncomputable section

variable {V : Type*} (G : SimpleGraph V)

section Degrees

variable [Fintype V] [DecidableRel G.Adj]

/-- Maximum vertex degree of `G`. -/
abbrev maxDegree := G.maxDegree
/-- Minimum vertex degree of a nonempty graph `G`. -/
abbrev minDegree [Nonempty V] := G.minDegree

/-- Average vertex degree `(∑ v, deg v) / |V|` of `G`. -/
def avgDegree : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V

omit [Fintype V] in
/-- The real adjacency matrix of a simple graph is Hermitian (symmetric). -/
theorem adjMatrix_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, G.adj_comm]

/-- Every real adjacency eigenvalue satisfies `|t| ≤ maxDegree G`. -/
theorem abs_eigenvalue_le_maxDegree {t : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (he : G.adjMatrix ℝ *ᵥ x = t • x) : |t| ≤ (maxDegree G : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by simpa [funext_iff] using hx
  let : Nonempty V := ⟨a⟩
  obtain ⟨b, _, hb⟩ := univ.exists_max_image (fun v ↦ |x v|) univ_nonempty
  have hp := (abs_pos.mpr ha).trans_le (hb a (mem_univ a))
  apply le_of_mul_le_mul_right (a := |x b|) _ hp
  calc
    |t| * |x b| = |∑ u ∈ G.neighborFinset b, x u| := by
      rw [← abs_mul, ← G.adjMatrix_mulVec_apply, he]; rfl
    _ ≤ ∑ u ∈ G.neighborFinset b, |x u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ G.neighborFinset b, |x b| := sum_le_sum fun u _ ↦ hb u (mem_univ u)
    _ ≤ (maxDegree G : ℝ) * |x b| := by
      simp only [sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree b) hp.le

/-- The Rayleigh quotient of the all-ones vector equals the average degree. -/
theorem rayleigh_allOnes_eq_avgDegree :
    ((1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ 1)) / (1 ⬝ᵥ (1 : V → ℝ)) = avgDegree G := by
  simp [avgDegree, one_dotProduct]

variable {d : ℕ}

/-- In a `d`-regular graph, the all-ones vector is an eigenvector with eigenvalue `d`. -/
theorem regular_adjMatrix_mulVec_ones (hd : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ 1 = (d : ℝ) • 1 := by
  funext i
  simp [hd i]

/-- Every adjacency eigenvalue of a `d`-regular graph lies in `[-d, d]`. -/
theorem regular_eigenvalue_bounds (hd : G.IsRegularOfDegree d) {t : ℝ} {x : V → ℝ}
    (hx : x ≠ 0) (he : G.adjMatrix ℝ *ᵥ x = t • x) : -(d : ℝ) ≤ t ∧ t ≤ d := by
  apply abs_le.mp
  refine (abs_eigenvalue_le_maxDegree G hx he).trans ?_
  exact_mod_cast G.maxDegree_le_of_forall_degree_le d fun v ↦ (hd v).le

variable [DecidableEq V]

private abbrev ev := (adjMatrix_isHermitian G).eigenvalues
private abbrev vec (i : V) : V → ℝ := (adjMatrix_isHermitian G).eigenvectorBasis i

private theorem vec_ne (i : V) : vec G i ≠ 0 :=
  (WithLp.ofLp_eq_zero 2).ne.2 ((adjMatrix_isHermitian G).eigenvectorBasis.orthonormal.ne_zero i)

/-- Largest adjacency eigenvalue of a nonempty graph `G`, taken as the supremum over
the Hermitian eigenvalues indexed by `V`. -/
def maxEigenvalue [Nonempty V] : ℝ := univ.sup' univ_nonempty (ev G)

/-- Each indexed adjacency eigenvalue is bounded in absolute value by `maxDegree G`. -/
theorem eigenvalue_le_maxDegree_and_ge_neg (i : V) :
    |(adjMatrix_isHermitian G).eigenvalues i| ≤ (maxDegree G : ℝ) ∧
      -(maxDegree G : ℝ) ≤ (adjMatrix_isHermitian G).eigenvalues i ∧
      (adjMatrix_isHermitian G).eigenvalues i ≤ (maxDegree G : ℝ) := by
  have h := abs_eigenvalue_le_maxDegree G (vec_ne G i)
    ((adjMatrix_isHermitian G).mulVec_eigenvectorBasis i)
  exact ⟨h, abs_le.mp h⟩

private theorem parseval (v w : V → ℝ) :
    v ⬝ᵥ w = ∑ i, (vec G i ⬝ᵥ v) * (vec G i ⬝ᵥ w) := by
  have h := (adjMatrix_isHermitian G).eigenvectorBasis.sum_inner_mul_inner
    (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm v w]
  refine h.symm.trans (sum_congr rfl fun i _ ↦ ?_)
  rw [dotProduct_comm w]

/-- The average degree is at most the largest adjacency eigenvalue. -/
theorem avgDegree_le_maxEigenvalue [Nonempty V] : avgDegree G ≤ maxEigenvalue G := by
  rw [← rayleigh_allOnes_eq_avgDegree]
  apply (div_le_iff₀ (by simp [one_dotProduct, Fintype.card_pos])).2
  rw [parseval G 1 (G.adjMatrix ℝ *ᵥ 1), parseval G 1 1, mul_sum]
  apply sum_le_sum
  intro i hi
  have h : vec G i ⬝ᵥ (G.adjMatrix ℝ *ᵥ 1) = ev G i * (vec G i ⬝ᵥ 1) := by
    rw [← dotProduct_transpose_mulVec, G.transpose_adjMatrix,
      (adjMatrix_isHermitian G).mulVec_eigenvectorBasis, dotProduct_smul]
    rw [dotProduct_comm (1 : V → ℝ)]
    rfl
  rw [h, ← mul_assoc, mul_comm _ (ev G i), mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_sup' (ev G) hi) (mul_self_nonneg _)

/-- Degree–spectral sandwich: `minDegree G ≤ avgDegree G ≤ maxEigenvalue G ≤ maxDegree G`. -/
theorem degree_spectral_sandwich [Nonempty V] :
    (minDegree G : ℝ) ≤ avgDegree G ∧ avgDegree G ≤ maxEigenvalue G ∧
      maxEigenvalue G ≤ (maxDegree G : ℝ) := by
  refine ⟨?_, avgDegree_le_maxEigenvalue G,
    sup'_le _ _ fun i _ ↦ (eigenvalue_le_maxDegree_and_ge_neg G i).2.2⟩
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := V))).2
  calc
    _ = ∑ _ : V, (minDegree G : ℝ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun v _ ↦ by exact_mod_cast G.minDegree_le_degree v

/-- The largest adjacency eigenvalue of a nonempty `d`-regular graph equals `d`. -/
theorem regular_maxEigenvalue_eq [Nonempty V] (hd : G.IsRegularOfDegree d) :
    maxEigenvalue G = (d : ℝ) := by
  obtain ⟨h₁, h₂, h₃⟩ := degree_spectral_sandwich G
  exact le_antisymm (hd.maxDegree_eq ▸ h₃) (hd.minDegree_eq ▸ h₁.trans h₂)

end Degrees

section Bipartite

/-- A graph is bipartite if its vertices admit a proper 2-coloring. -/
def IsBipartite : Prop :=
  ∃ color : V → Bool, ∀ u v, G.Adj u v → color u ≠ color v

/-- Signed indicator `±1` associated with a 2-coloring. -/
def bipSign (color : V → Bool) (v : V) : ℝ := if color v then 1 else -1

private theorem sign_edge {color : V → Bool} {u v : V} (h : color u ≠ color v) :
    bipSign color v = -bipSign color u := by
  cases hu : color u <;> cases hv : color v <;> simp_all [bipSign]

variable [Fintype V] [DecidableRel G.Adj]

/-- Conjugating the adjacency matrix of a bipartite graph by the diagonal `±1` sign
matrix negates it (`D A D = -A`), which preserves multiplicities under `t ↦ -t`. -/
theorem bipartite_diagonal_conjugation [DecidableEq V] {color : V → Bool}
    (hc : ∀ u v, G.Adj u v → color u ≠ color v) :
    diagonal (bipSign color) * G.adjMatrix ℝ * diagonal (bipSign color) = -G.adjMatrix ℝ := by
  ext u v
  rw [mul_diagonal, diagonal_mul, Matrix.neg_apply, SimpleGraph.adjMatrix_apply]
  by_cases ha : G.Adj u v
  · rw [ite_eq_left ha, mul_one, sign_edge (hc u v ha)]
    cases h : color u <;> norm_num [bipSign, h]
  · simp [ha]

/-- Multiplying a `t`-eigenvector of a bipartite graph by `bipSign color` yields a
`(-t)`-eigenvector of the same squared norm. -/
theorem bipartite_neg_eigenvector {color : V → Bool}
    (hc : ∀ u v, G.Adj u v → color u ≠ color v) {x : V → ℝ} {t : ℝ}
    (he : G.adjMatrix ℝ *ᵥ x = t • x) :
    let y := fun v ↦ bipSign color v * x v
    G.adjMatrix ℝ *ᵥ y = (-t) • y ∧ (y ≠ 0 ↔ x ≠ 0) ∧ y ⬝ᵥ y = x ⬝ᵥ x := by
  dsimp only
  refine ⟨funext fun v ↦ ?_, not_congr ?_, sum_congr rfl fun v _ ↦ ?_⟩
  · rw [G.adjMatrix_mulVec_apply]
    calc
      _ = ∑ u ∈ G.neighborFinset v, (-bipSign color v) * x u :=
        sum_congr rfl fun u hu ↦ by rw [sign_edge (hc v u ((G.mem_neighborFinset _ _).mp hu))]
      _ = _ := by
        rw [← mul_sum, ← G.adjMatrix_mulVec_apply, he]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
  · simp only [funext_iff, Pi.zero_apply]
    exact forall_congr' fun v ↦ by cases h : color v <;> simp [bipSign, h]
  · cases h : color v <;> simp [bipSign, h]

/-- Set-level spectral symmetry of bipartite graphs: if `t` is an eigenvalue, so is `-t`
(multiplicity-preserving similarity follows from `bipartite_diagonal_conjugation`). -/
theorem bipartite_spectrum_symmetric (hb : IsBipartite G) {t : ℝ}
    (ht : ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = t • x) :
    ∃ y : V → ℝ, y ≠ 0 ∧ G.adjMatrix ℝ *ᵥ y = (-t) • y := by
  obtain ⟨color, hc⟩ := hb
  obtain ⟨x, hx, he⟩ := ht
  obtain ⟨he', hn, _⟩ := bipartite_neg_eigenvector G hc he
  exact ⟨_, hn.mpr hx, he'⟩

variable {d : ℕ} {x : V → ℝ}

/-- At a component-wise maximum of `|x|` for a `(-d)`-eigenvector of a `d`-regular graph,
every neighbor takes the negated value. -/
theorem regular_neg_d_eigenvector_adj_neg (hd : G.IsRegularOfDegree d)
    (he : G.adjMatrix ℝ *ᵥ x = (-(d : ℝ)) • x) {v u : V}
    (hm : ∀ w, G.Reachable v w → |x w| ≤ |x v|) (ha : G.Adj v u) : x u = -x v := by
  have hs : ∑ w ∈ G.neighborFinset v, x w = ∑ _w ∈ G.neighborFinset v, -x v := by
    rw [← G.adjMatrix_mulVec_apply, he]
    simp [hd v]
  have hb (w) (hw : w ∈ G.neighborFinset v) := abs_le.mp
    (hm w ((G.mem_neighborFinset _ _).mp hw).reachable)
  by_cases hp : 0 ≤ x v
  · simp only [abs_of_nonneg hp] at hb
    exact ((sum_eq_sum_iff_of_le fun w hw ↦ (hb w hw).1).mp hs.symm u
      ((G.mem_neighborFinset _ _).mpr ha)).symm
  · simp only [abs_of_neg (lt_of_not_ge hp)] at hb
    exact (sum_eq_sum_iff_of_le fun w hw ↦ (hb w hw).2).mp hs u ((G.mem_neighborFinset _ _).mpr ha)

/-- Along any walk from a component-wise maximizer of `|x|`, a `(-d)`-eigenvector of a
`d`-regular graph keeps constant magnitude and alternates sign across every edge. -/
theorem regular_neg_d_eigenvector_reachable (hd : G.IsRegularOfDegree d)
    (he : G.adjMatrix ℝ *ᵥ x = (-(d : ℝ)) • x) {v : V}
    (hm : ∀ w, G.Reachable v w → |x w| ≤ |x v|) {u : V} (hu : G.Reachable v u) :
    |x u| = |x v| ∧ ∀ w, G.Adj u w → x w = -x u := by
  have step {a b} (ha : G.Reachable v a) (hm' : |x a| = |x v|) (hab : G.Adj a b) :=
    regular_neg_d_eigenvector_adj_neg G hd he
      (fun z hz ↦ (hm z (ha.trans hz)).trans_eq hm'.symm) hab
  have habs : |x u| = |x v| := by
    induction (G.reachable_iff_reflTransGen v u).mp hu with
    | refl => rfl
    | tail h ha ih =>
      have hr := (G.reachable_iff_reflTransGen _ _).mpr h
      rw [step hr (ih hr) ha, abs_neg, ih hr]
  exact ⟨habs, fun _ ↦ step hu habs⟩

/-- The sign of a `(-d)`-eigenvector properly 2-colors every connected component on which
it does not vanish identically. -/
theorem regular_neg_d_eigenvector_component_bipartite (hd : G.IsRegularOfDegree d)
    (he : G.adjMatrix ℝ *ᵥ x = (-(d : ℝ)) • x) {a : V} (ha : x a ≠ 0)
    {u w : V} (hu : G.Reachable a u) (huw : G.Adj u w) :
    decide (0 < x u) ≠ decide (0 < x w) := by
  classical
  let s := univ.filter (G.Reachable a)
  have mem (z : V) : z ∈ s ↔ G.Reachable a z := by simp [s]
  obtain ⟨b, hb, hmax⟩ := s.exists_max_image (fun v ↦ |x v|) ⟨a, (mem a).2 .rfl⟩
  have hab := (mem b).1 hb
  obtain ⟨habs, hneg⟩ := regular_neg_d_eigenvector_reachable G hd he
    (fun z hz ↦ hmax z ((mem z).2 (hab.trans hz))) (hab.symm.trans hu)
  have hp := (abs_pos.mpr ha).trans_le (hmax a ((mem a).2 .rfl))
  have hne := abs_pos.mp (habs.symm ▸ hp)
  rw [hneg w huw]
  rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.asymm]

/-- Spectral converse for regular graphs: a connected `d`-regular graph having `-d` as an
adjacency eigenvalue is bipartite. -/
theorem regular_connected_neg_d_eigenvalue_imp_bipartite (hd : G.IsRegularOfDegree d)
    (hc : G.Connected) (ht : ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = (-(d : ℝ)) • x) :
    IsBipartite G := by
  obtain ⟨x, hx, he⟩ := ht
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by simpa [funext_iff] using hx
  exact ⟨fun u ↦ decide (0 < x u), fun u _ ↦
    regular_neg_d_eigenvector_component_bipartite G hd he ha (hc.preconnected a u)⟩

end Bipartite

section Moore

/-- Every pair of vertices lies at distance at most two. -/
def HasDiameterLeTwo : Prop :=
  ∀ u v, u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

/-- `G` has girth at least five (contains no 3-cycles and no 4-cycles). -/
def HasGirthGeFive : Prop :=
  (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj a c) ∧
  (∀ a b c e, a ≠ c → b ≠ e → G.Adj a b → G.Adj b c → G.Adj c e → ¬G.Adj e a)

variable [Fintype V] [DecidableRel G.Adj]

/-- A diameter-two Moore graph of degree `d`: `d`-regular, diameter at most two,
and achieving the Moore bound `|V| = d ^ 2 + 1`. -/
def IsMooreGraph (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧ HasDiameterLeTwo G ∧ Fintype.card V = d ^ 2 + 1

private def middle (u v : V) := (G.neighborFinset u).filter (fun w ↦ G.Adj w v)

private theorem mem_middle {u v w : V} : w ∈ middle G u v ↔ G.Adj u w ∧ G.Adj w v := by
  simp [middle]

variable [DecidableEq V] {d : ℕ}

/-- Counts paths of length at most two from the row vertex to the column vertex.
On the diagonal the length-zero path replaces the backtracking walks. -/
private def pathCounts (d : ℕ) : Matrix V V ℝ :=
  G.adjMatrix ℝ ^ 2 + G.adjMatrix ℝ - ((d : ℝ) - 1) • 1

private theorem counts_diag (hd : G.IsRegularOfDegree d) (u : V) :
    pathCounts G d u u = 1 := by
  simp only [pathCounts, Matrix.sub_apply, Matrix.add_apply, sq, G.adjMatrix_mul_self_apply_self,
    Matrix.smul_apply, hd u]
  simp

private theorem counts_off {u v : V} (hne : u ≠ v) :
    pathCounts G d u v = ((middle G u v).card : ℝ) + (if G.Adj u v then 1 else 0) := by
  simp [pathCounts, sq, -SimpleGraph.mul_adjMatrix_apply, middle, hne]

private theorem counts_row (hd : G.IsRegularOfDegree d) (u : V) :
    ∑ v, pathCounts G d u v = (d : ℝ) ^ 2 + 1 := by
  have h := regular_adjMatrix_mulVec_ones G hd
  rw [← dotProduct_one]
  change (pathCounts G d *ᵥ 1) u = _
  simp only [pathCounts, sub_mulVec, add_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul,
    smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  ring

private theorem counts_ge_one (hd : G.IsRegularOfDegree d) (h : HasDiameterLeTwo G) (u v : V) :
    1 ≤ pathCounts G d u v := by
  rcases eq_or_ne u v with rfl | hn
  · rw [counts_diag G hd]
  rw [counts_off G hn]
  by_cases ha : G.Adj u v
  · simp [ha]
  obtain ⟨w, hw⟩ := ((h u v).resolve_left hn).resolve_left ha
  have hp := card_pos.mpr (show (middle G u v).Nonempty from ⟨w, (mem_middle G).2 hw⟩)
  simp only [ite_eq_right ha, add_zero]
  exact_mod_cast hp

private theorem counts_le_one (hd : G.IsRegularOfDegree d) (h : HasGirthGeFive G) (u v : V) :
    pathCounts G d u v ≤ 1 := by
  rcases eq_or_ne u v with rfl | hn
  · rw [counts_diag G hd]
  rw [counts_off G hn]
  by_cases ha : G.Adj u v
  · have h0 : middle G u v = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦
      h.1 u w v ((mem_middle G).1 hw).1 ((mem_middle G).1 hw).2 ha
    simp [ha, h0]
  · simp only [ite_eq_right ha, add_zero]
    exact_mod_cast (card_le_one_iff.mpr fun {a b} ha' hb' ↦ Classical.byContradiction fun hne ↦
      h.2 u a v b hn hne ((mem_middle G).1 ha').1 ((mem_middle G).1 ha').2
        ((mem_middle G).1 hb').2.symm ((mem_middle G).1 hb').1.symm :
          (middle G u v).card ≤ 1)

private theorem moore_size (d : ℕ) : 1 + d + d * (d - 1) = d ^ 2 + 1 := by
  cases d <;> simp
  ring

/-- Diameter-two Moore upper bound: `|V| ≤ 1 + d + d * (d - 1) = d ^ 2 + 1`
(both equivalent forms are given; `d - 1` is natural-number subtraction). -/
theorem moore_upper_bound [Nonempty V] (hd : G.IsRegularOfDegree d) (h : HasDiameterLeTwo G) :
    Fintype.card V ≤ 1 + d + d * (d - 1) ∧ Fintype.card V ≤ d ^ 2 + 1 := by
  classical
  let u : V := Classical.choice ‹Nonempty V›
  have hs := sum_le_sum (s := univ) fun v _ ↦ counts_ge_one G hd h u v
  rw [counts_row G hd] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  rw [moore_size, and_self]
  exact_mod_cast hs

/-- Girth-five Moore lower bound: `1 + d + d * (d - 1) = d ^ 2 + 1 ≤ |V|`
(both equivalent forms are given; `d - 1` is natural-number subtraction). -/
theorem moore_lower_bound [Nonempty V] (hd : G.IsRegularOfDegree d) (h : HasGirthGeFive G) :
    1 + d + d * (d - 1) ≤ Fintype.card V ∧ d ^ 2 + 1 ≤ Fintype.card V := by
  classical
  let u : V := Classical.choice ‹Nonempty V›
  have hs := sum_le_sum (s := univ) fun v _ ↦ counts_le_one G hd h u v
  rw [counts_row G hd] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  rw [moore_size, and_self]
  exact_mod_cast hs

private theorem moore_counts (h : IsMooreGraph G d) (u v : V) :
    pathCounts G d u v = 1 := by
  have hs : ∑ _ : V, (1 : ℝ) = ∑ w, pathCounts G d u w := by simp [counts_row G h.1, h.2.2]
  exact ((sum_eq_sum_iff_of_le fun w _ ↦ counts_ge_one G h.1 h.2.1 u w).mp hs v (mem_univ v)).symm

private theorem moore_middle (h : IsMooreGraph G d) {u v : V} (hn : u ≠ v) :
    (middle G u v).card = if G.Adj u v then 0 else 1 := by
  have he := moore_counts G h u v
  rw [counts_off G hn] at he
  split_ifs at * <;> norm_cast at he
  omega

/-- Every diameter-two Moore graph has girth at least five. -/
theorem moore_graph_hasGirthGeFive (h : IsMooreGraph G d) : HasGirthGeFive G := by
  constructor
  · intro a b c hab hbc hac
    have hp := card_pos.mpr (show (middle G a c).Nonempty from ⟨b, (mem_middle G).2 ⟨hab, hbc⟩⟩)
    simp [moore_middle G h hac.ne, hac] at hp
  · intro a b c e hn hne hab hbc hce hea
    have he := moore_middle G h hn
    have hl : (middle G a c).card ≤ 1 := by split_ifs at he <;> omega
    exact hne (card_le_one_iff.mp hl ((mem_middle G).2 ⟨hab, hbc⟩)
      ((mem_middle G).2 ⟨hea.symm, hce.symm⟩))

/-- Any two distinct nonadjacent vertices in a diameter-two Moore graph share a unique
common neighbor. -/
theorem moore_graph_unique_common_neighbor (h : IsMooreGraph G d) {u v : V}
    (hn : u ≠ v) (ha : ¬G.Adj u v) : ∃! w, G.Adj u w ∧ G.Adj w v := by
  have he := moore_middle G h hn
  rw [ite_eq_right ha, card_eq_one_iff_existsUnique] at he
  simpa only [mem_middle] using he

/-- Matrix identity for a diameter-two Moore graph: `A ^ 2 + A - (d - 1) • I = J`. -/
theorem moore_graph_matrix_eq (h : IsMooreGraph G d) :
    G.adjMatrix ℝ ^ 2 + G.adjMatrix ℝ - ((d : ℝ) - 1) • (1 : Matrix V V ℝ) =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) :=
  Matrix.ext (moore_counts G h)

/-- The matrix identity, applied to one basis vector and evaluated at one vertex. -/
private theorem eigen_coordinate (h : IsMooreGraph G d) (i v : V) :
    (ev G i ^ 2 + ev G i - ((d : ℝ) - 1)) * vec G i v = ∑ w, vec G i w := by
  have he : G.adjMatrix ℝ *ᵥ vec G i = ev G i • vec G i :=
    (adjMatrix_isHermitian G).mulVec_eigenvectorBasis i
  have hh := congrArg (fun M : Matrix V V ℝ ↦ (M *ᵥ vec G i) v) (moore_graph_matrix_eq G h)
  simp only [sub_mulVec, add_mulVec, sq, ← mulVec_mulVec, he, mulVec_smul, smul_mulVec,
    one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
  simpa only [mulVec, dotProduct, of_apply, one_mul, sub_mul, add_mul, sq, mul_assoc] using hh

/-- Removing the constant direction leaves the two roots of the Moore quadratic. -/
private theorem moore_roots (h : IsMooreGraph G d) :
    ∃ j, ev G j = d ∧ ∀ i, i ≠ j →
      (2 * ev G i + 1) ^ 2 = 4 * (d : ℝ) - 3 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.2.2]; omega)
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (s := (univ : Finset V)) univ_nonempty (ev G)
  have hd : ev G j = d := hj.symm.trans (regular_maxEigenvalue_eq G h.1)
  obtain ⟨a, ha⟩ : ∃ a, vec G j a ≠ 0 := Function.ne_iff.mp (vec_ne G j)
  have hconst (v : V) : vec G j v = vec G j a := by
    have he := (eigen_coordinate G h j v).trans (eigen_coordinate G h j a).symm
    rw [hd] at he
    exact mul_left_cancel₀ (by nlinarith [sq_nonneg (d : ℝ)]) he
  refine ⟨j, hd, fun i hij ↦ ?_⟩
  have orth := (adjMatrix_isHermitian G).eigenvectorBasis.orthonormal.inner_eq_zero hij
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at orth
  change vec G j ⬝ᵥ vec G i = 0 at orth
  have hs : ∑ v, vec G i v = 0 := by
    unfold dotProduct at orth
    simp_rw [hconst, ← mul_sum] at orth
    exact (mul_eq_zero.mp orth).resolve_left ha
  obtain ⟨b, hb⟩ : ∃ b, vec G i b ≠ 0 := Function.ne_iff.mp (vec_ne G i)
  have he := eigen_coordinate G h i b
  rw [hs] at he
  have := (mul_eq_zero.mp he).resolve_right hb
  linarith only [show (2 * ev G i + 1)^2 - (4 * (d : ℝ) - 3) =
    4 * (ev G i ^ 2 + ev G i - (d - 1)) by ring, this]

private theorem moore_multiplicities (h : IsMooreGraph G d) (hd : 1 ≤ d) :
    ∃ m₁ m₂ : ℕ, m₁ + m₂ = d ^ 2 ∧
      ((m₁ : ℝ) - m₂) * √(4 * (d : ℝ) - 3) = (d : ℝ)^2 - 2 * d := by
  classical
  obtain ⟨j, hj, roots⟩ := moore_roots G h
  let s := (univ : Finset V).erase j
  let r := √(4 * (d : ℝ) - 3)
  have hr : r ^ 2 = 4 * (d : ℝ) - 3 :=
    Real.sq_sqrt (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  let p := fun i ↦ 2 * ev G i + 1 = r
  have hroot (i) (hi : i ∈ s) : 2 * ev G i + 1 = if p i then r else -r := by
    have he := (roots i (mem_erase.mp hi).1).trans hr.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h₁ | h₂
    · simp [p, h₁]
    · split_ifs with hp
      · exact hp
      · exact h₂
  have hcard : s.card = d ^ 2 := by simp [s, h.2.2]
  have hm := s.card_filter_add_card_filter_not p
  refine ⟨_, _, hm.trans hcard, ?_⟩
  have trace0 : ∑ i, ev G i = 0 :=
    (adjMatrix_isHermitian G).trace_eq_sum_eigenvalues.symm.trans (G.trace_adjMatrix ℝ)
  have hsum : (∑ i ∈ s, ev G i) + d = 0 := by
    rw [← hj]
    exact (univ.sum_erase_add (ev G) (mem_univ j)).trans trace0
  have he := sum_congr (s₁ := s) rfl hroot
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, hcard,
    Nat.cast_pow, sum_ite, mul_neg] at he
  linarith only [he, hsum]

/-- Rationality of the square root forces an integral square. Reducing the
trace relation modulo its square root then leaves only the divisors of 15. -/
private theorem moore_arithmetic {d m₁ m₂ : ℕ} (hd : 3 ≤ d)
    (he : ((m₁ : ℝ) - m₂) * √(4 * (d : ℝ) - 3) = (d : ℝ)^2 - 2 * d) :
    d = 3 ∨ d = 7 ∨ d = 57 := by
  let n := 4 * d - 3
  have hn : (n : ℝ) = 4 * (d : ℝ) - 3 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [← hn] at he
  have hpos : 0 < (d : ℝ)^2 - 2 * d := by
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (Nat.cast_nonneg (α := ℝ) d)]
  have hne : (m₁ : ℝ) - m₂ ≠ 0 := by intro hz; rw [hz, zero_mul] at he; linarith
  have hs : IsSquare n := by
    by_contra hns
    apply ((irrational_iff_ne_rational _).mp (irrational_sqrt_natCast_iff.mpr hns))
      ((d : ℤ)^2 - 2 * d) ((m₁ : ℤ) - m₂) (by exact_mod_cast hne)
    push_cast
    exact (eq_div_iff hne).mpr ((mul_comm _ _).trans he)
  obtain ⟨k, hk⟩ := hs
  have hroot : √(n : ℝ) = k := by rw [hk, Nat.cast_mul, Real.sqrt_mul_self (by positivity)]
  rw [hroot] at he
  have hkZ : (k : ℤ) * k = 4 * d - 3 := by
    have hnZ : (n : ℤ) = 4 * (d : ℤ) - 3 := by exact_mod_cast hn
    rw [hk, Nat.cast_mul] at hnZ
    exact hnZ
  have heZ : ((m₁ : ℤ) - m₂) * k = (d : ℤ)^2 - 2 * d := by exact_mod_cast he
  have hdvd : (k : ℤ) ∣ 15 := by
    refine ⟨k * (4 * (d : ℤ) - 5) - 16 * ((m₁ : ℤ) - m₂), ?_⟩
    linear_combination (5 - 4 * (d : ℤ)) * hkZ + 16 * heZ
  have hdvd' : k ∣ 15 := by exact_mod_cast hdvd
  have hmem : k ∈ (15 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd', by decide⟩
  have hset : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
  rw [hset] at hmem
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> simp [n] at hk <;> omega

/-- Hoffman–Singleton theorem (necessary condition): any diameter-two Moore graph of
degree `d ≥ 1` has `d ∈ {1, 2, 3, 7, 57}` (existence for `d = 57` remains open). -/
theorem hoffman_singleton_degree_restriction (h : IsMooreGraph G d) (hd : 1 ≤ d) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  by_cases h3 : 3 ≤ d
  · obtain ⟨_, _, _, he⟩ := moore_multiplicities G h hd
    exact Or.inr (Or.inr (moore_arithmetic h3 he))
  · omega

/-- Hoffman–Singleton degree restriction for `d ≥ 2`: `d ∈ {2, 3, 7, 57}`
(necessary condition only; existence for `d = 57` remains open). -/
theorem hoffman_singleton_degree_restriction_ge_two (h : IsMooreGraph G d) (hd : 2 ≤ d) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 :=
  (hoffman_singleton_degree_restriction G h (by omega)).resolve_left (by omega)

end Moore
end
end SpectralGraphBipartiteMoore
