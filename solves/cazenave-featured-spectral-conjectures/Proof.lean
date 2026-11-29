import Mathlib

/-!
# Featured spectral conjectures of Duhamel and Cazenave

The eigenvalues are indexed in descending order as in
`SpectralLean/Invariants.lean` (Cazenave, arXiv:2611.03879v1).
Resolves four featured open problems from Section 7 of arXiv:2611.03879v1:
#501193, mined Randić-edge conjecture (i), #112951, and #20829 (for all n ≥ 11).
-/

namespace CazenaveFeaturedSuite

open Matrix SimpleGraph

section Invariants

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private theorem adj_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

private theorem lap_isHermitian : (G.lapMatrix ℝ).IsHermitian :=
  (G.posSemidef_lapMatrix ℝ).isHermitian

noncomputable def adjEig (i : Fin (Fintype.card (Fin n))) : ℝ :=
  (adj_isHermitian G).eigenvalues₀ i

noncomputable def lapEig (i : Fin (Fintype.card (Fin n))) : ℝ :=
  (lap_isHermitian G).eigenvalues₀ i

end Invariants

section SpectralHelpers

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)

private lemma herm_T (hA : A.IsHermitian) : Aᵀ = A := by
  have : Aᴴ = A := hA
  rwa [conjTranspose_eq_transpose_of_trivial] at this

private noncomputable abbrev eqv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private lemma eigenvalues_eq (i : Fin n) : hA.eigenvalues i = hA.eigenvalues₀ ((eqv n).symm i) := rfl

private noncomputable def ev (k : Fin (Fintype.card (Fin n))) : Fin n → ℝ :=
  ⇑(hA.eigenvectorBasis (eqv n k))

private lemma ev_eig (k : Fin (Fintype.card (Fin n))) :
    A *ᵥ ev hA k = hA.eigenvalues₀ k • ev hA k := by
  unfold ev; rw [hA.mulVec_eigenvectorBasis, eigenvalues_eq]; simp

private lemma ev_dot (k l : Fin (Fintype.card (Fin n))) :
    ev hA k ⬝ᵥ ev hA l = if k = l then 1 else 0 := by
  have h := (hA.eigenvectorBasis).orthonormal
  rw [orthonormal_iff_ite] at h
  have := h (eqv n l) (eqv n k)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  unfold ev
  convert this using 1
  simp [eq_comm]

private lemma ev_self (k : Fin (Fintype.card (Fin n))) : ev hA k ⬝ᵥ ev hA k = 1 := by
  simp [ev_dot]

private lemma ev_orth {k l : Fin (Fintype.card (Fin n))} (h : k ≠ l) :
    ev hA k ⬝ᵥ ev hA l = 0 := by
  simp [ev_dot, h]

private lemma parseval (y z : Fin n → ℝ) :
    ∑ i, (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * (⇑(hA.eigenvectorBasis i) ⬝ᵥ z) = y ⬝ᵥ z := by
  have := (hA.eigenvectorBasis).sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  simpa [dotProduct_comm] using this

private lemma rayleigh_second (h : 1 < n) (z : Fin n → ℝ)
    (hz : z ⬝ᵥ ev hA ⟨0, by simp; omega⟩ = 0) :
    z ⬝ᵥ (A *ᵥ z) ≤ hA.eigenvalues₀ ⟨1, by simp; omega⟩ * (z ⬝ᵥ z) := by
  rw [← parseval hA z (A *ᵥ z), ← parseval hA z z, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have e : ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ z) =
      hA.eigenvalues i * (⇑(hA.eigenvectorBasis i) ⬝ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, herm_T hA, hA.mulVec_eigenvectorBasis,
      smul_dotProduct, smul_eq_mul]
  rw [e, dotProduct_comm z]
  by_cases hi : (eqv n).symm i = ⟨0, by simp; omega⟩
  · have hi' : i = eqv n ⟨0, by simp; omega⟩ := by rw [← hi]; simp
    have : ⇑(hA.eigenvectorBasis i) ⬝ᵥ z = 0 := by
      rw [dotProduct_comm, hi']; exact hz
    rw [this]; simp
  · have hle : hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨1, by simp; omega⟩ := by
      rw [eigenvalues_eq]
      apply hA.eigenvalues₀_antitone
      have : ((eqv n).symm i).val ≠ 0 := fun h0 => hi (Fin.ext h0)
      rw [Fin.le_def]; simp only; omega
    have := mul_self_nonneg (⇑(hA.eigenvectorBasis i) ⬝ᵥ z)
    nlinarith

private lemma cf2_lower (h : 1 < n) (c : ℝ) (f1 f2 : Fin n → ℝ)
    (hf1 : 0 < f1 ⬝ᵥ f1) (hf2 : 0 < f2 ⬝ᵥ f2) (horth : f1 ⬝ᵥ f2 = 0)
    (hlb : ∀ a b : ℝ,
      c * ((a • f1 + b • f2) ⬝ᵥ (a • f1 + b • f2)) ≤ (a • f1 + b • f2) ⬝ᵥ (A *ᵥ (a • f1 + b • f2))) :
    c ≤ hA.eigenvalues₀ ⟨1, by simp; omega⟩ := by
  let e0 := ev hA ⟨0, by simp; omega⟩
  by_cases h0 : f1 ⬝ᵥ e0 = 0
  · have h1 := hlb 1 0
    have h2 := rayleigh_second hA h f1 h0
    simp only [one_smul, zero_smul, add_zero] at h1
    nlinarith
  · let a : ℝ := f2 ⬝ᵥ e0
    let b : ℝ := -(f1 ⬝ᵥ e0)
    let z : Fin n → ℝ := a • f1 + b • f2
    have hze0 : z ⬝ᵥ e0 = 0 := by
      simp only [z, add_dotProduct, smul_dotProduct, smul_eq_mul, a, b]
      ring
    have hzz : z ⬝ᵥ z = a ^ 2 * (f1 ⬝ᵥ f1) + b ^ 2 * (f2 ⬝ᵥ f2) := by
      have horth' : f2 ⬝ᵥ f1 = 0 := by rw [dotProduct_comm]; exact horth
      simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        horth, horth']
      ring
    have hzpos : 0 < z ⬝ᵥ z := by
      rw [hzz]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.2 h0)
      nlinarith [sq_nonneg a]
    have h1 := hlb a b
    have h2 := rayleigh_second hA h z hze0
    nlinarith

end SpectralHelpers

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The Randić index, counting each unordered edge once. -/
noncomputable def randic : ℝ :=
  (1 / 2 : ℝ) * ∑ u, ∑ v ∈ G.neighborFinset u,
    1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)

private noncomputable def edgeWeight : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v ↦ 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v),
    fun u v ↦ by dsimp; rw [mul_comm]⟩

/-- The ordered-pair formula with real exponent $-1/2$. -/
theorem randic_eq_rpow : randic G = (1 / 2 : ℝ) * ∑ u, ∑ v,
    if G.Adj u v then ((G.degree u : ℝ) * G.degree v) ^ (-(1/2 : ℝ)) else 0 := by
  simp (disch := positivity) only [randic, neighborFinset_eq_filter, Finset.sum_filter,
    Real.rpow_neg, Real.sqrt_eq_rpow, one_div]

/-- Summing the symmetric weight on the edge finset gives the same index. -/
theorem randic_eq_edgeFinset : randic G = ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v),
      fun u v ↦ by dsimp; rw [mul_comm]⟩ e := by
  classical
  let E : G.Dart ≃ (Σ u, G.neighborSet u) :=
    { toFun := fun d ↦ ⟨d.fst, d.snd, d.adj⟩
      invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h₁ : ∑ d : G.Dart, edgeWeight G d.edge =
      ∑ u, ∑ v ∈ G.neighborFinset u, 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) := by
    rw [← Equiv.sum_comp E.symm, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro u _
    change ∑ v : G.neighborSet u, (1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)) = _
    exact (Finset.sum_subtype (G.neighborFinset u) (fun v ↦ G.mem_neighborFinset u v)
      (fun v ↦ 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v))).symm
  have h₂ : ∑ d : G.Dart, edgeWeight G d.edge = 2 * ∑ e ∈ G.edgeFinset, edgeWeight G e := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := Dart.edge)
      (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    calc
      _ = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), edgeWeight G e :=
        Finset.sum_congr rfl fun d hd ↦ congrArg _ (Finset.mem_filter.mp hd).2
      _ = _ := by simp [G.dart_edge_fiber_card e (mem_edgeFinset.mp he)]
  change (1/2 : ℝ) * _ = ∑ e ∈ G.edgeFinset, edgeWeight G e
  rw [← h₁, h₂]
  ring

#print axioms randic_eq_rpow
#print axioms randic_eq_edgeFinset

private lemma randic_nonneg : 0 ≤ randic G := by unfold randic; positivity

private lemma neighbor_degree_sum (hn : 2 ≤ n) (hc : G.Connected) (u : Fin n) :
    (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) ≤ 2 * G.edgeFinset.card - n + 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let S := Finset.univ \ G.neighborFinset u
  have hu : u ∈ S := by simp [S]
  have hcard : S.card = n - G.degree u := by
    simp [S, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hrest : (S.erase u).card ≤ ∑ v ∈ S.erase u, G.degree v := by
    simpa using Finset.sum_le_sum (s := S.erase u)
      (f := fun _ ↦ 1) (g := fun v ↦ G.degree v) (fun v _ ↦ hc.preconnected.degree_pos_of_nontrivial v)
  have hd := G.degree_lt_card_verts u
  simp only [Fintype.card_fin] at hd
  rw [Finset.card_erase_of_mem hu, hcard] at hrest
  have h₁ := S.sum_erase_add (fun v ↦ G.degree v) hu
  have h₂ := Finset.sum_sdiff (f := fun v ↦ G.degree v) (Finset.subset_univ (G.neighborFinset u))
  change (∑ v ∈ S, G.degree v) + _ = _ at h₂
  rw [G.sum_degrees_eq_twice_card_edges] at h₂
  have hh : (∑ v ∈ G.neighborFinset u, G.degree v) + n ≤ 2 * G.edgeFinset.card + 1 := by omega
  have hh' : (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) + n ≤ 2 * G.edgeFinset.card + 1 := by
    exact_mod_cast hh
  linarith

private lemma edge_count_lower (hc : G.Connected) : n ≤ G.edgeFinset.card + 1 := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, ← SimpleGraph.edgeFinset_card] using
    hc.card_vert_le_card_edgeSet_add_one

/-- A tangent bound for the reciprocal square root, with the denominators cleared. -/
private lemma reciprocal_estimate {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    3 * s^2 - x^2 ≤ 2 * s^3 * (1 / x) := by
  rw [mul_one_div, le_div_iff₀ hx]
  nlinarith only [mul_nonneg (sq_nonneg (x-s)) (show 0 ≤ x+2*s by linarith)]

private lemma randic_estimate (hn : 2 ≤ n) (hc : G.Connected) :
    (G.edgeFinset.card : ℝ)^2 ≤ (2 * G.edgeFinset.card - n + 1) * randic G ^ 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let Q : ℝ := 2 * G.edgeFinset.card - n + 1
  let s := Real.sqrt Q
  have hm : (n : ℝ) ≤ G.edgeFinset.card + 1 := by exact_mod_cast edge_count_lower G hc
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hs : 0 < s := Real.sqrt_pos.mpr hQ
  have hs2 : s^2 = Q := Real.sq_sqrt hQ.le
  have hrow (u : Fin n) : 2 * s^2 * G.degree u ≤
      2 * s^3 * ∑ v ∈ G.neighborFinset u, 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) := by
    have hp (v : Fin n) : 0 < (G.degree v : ℝ) := by
      exact_mod_cast hc.preconnected.degree_pos_of_nontrivial v
    have h := Finset.sum_le_sum (s := G.neighborFinset u) fun v _ ↦
      reciprocal_estimate hs (Real.sqrt_pos.mpr (mul_pos (hp u) (hp v)))
    simp only [Real.sq_sqrt (mul_pos (hp _) (hp _)).le, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, ← Finset.mul_sum] at h
    have h' := mul_le_mul_of_nonneg_left (neighbor_degree_sum G hn hc u) (hp u).le
    change _ ≤ _ * Q at h'
    nlinarith only [h, h', hs2]
  have H := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hrow u
  rw [← Finset.mul_sum, ← Finset.mul_sum] at H
  have Hdeg : ∑ u, (G.degree u : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Hdeg] at H
  have Hrad : (G.edgeFinset.card : ℝ) ≤ s * randic G := by
    apply le_of_mul_le_mul_left (a := 4*s^2) _ (by positivity)
    unfold randic
    linarith only [H]
  have HH := mul_self_le_mul_self (by positivity) Hrad
  calc
    _ ≤ (s * randic G)^2 := by nlinarith only [HH]
    _ = _ := by rw [mul_pow, hs2]

private lemma sqrt_order_le_randic (hn : 2 ≤ n) (hc : G.Connected) :
    Real.sqrt ((n : ℝ) - 1) ≤ randic G := by
  have h := randic_estimate G hn hc
  have hm : (n : ℝ) ≤ G.edgeFinset.card + 1 := by exact_mod_cast edge_count_lower G hc
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply (Real.sqrt_le_iff).mpr
  refine ⟨randic_nonneg G, ?_⟩
  by_contra! hlt
  have := mul_lt_mul_of_pos_left hlt (show 0 < 2*(G.edgeFinset.card : ℝ)-n+1 by linarith)
  nlinarith only [this, h, sq_nonneg ((G.edgeFinset.card : ℝ)-n+1)]

/-- For at least three vertices, $m+1<2R^2$. -/
theorem conjecture_randic_squared_edges_strict (hn : 3 ≤ n) (hc : G.Connected) :
    (G.edgeFinset.card + 1 : ℝ) < 2 * randic G ^ 2 := by
  have h := randic_estimate G (by omega) hc
  have hm : (n : ℝ) ≤ G.edgeFinset.card + 1 := by exact_mod_cast edge_count_lower G hc
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hle
  have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*(G.edgeFinset.card : ℝ)-n+1 by linarith)
  nlinarith only [this, h, hn', mul_nonneg (Nat.cast_nonneg (α := ℝ) G.edgeFinset.card)
    (sub_nonneg.mpr hn')]

/-- Every connected graph on at least two vertices satisfies $m+1≤2R^2$. -/
theorem conjecture_randic_squared_edges (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.edgeFinset.card + 1 : ℝ) ≤ 2 * (randic G)^2 := by
  by_cases h : 3 ≤ n
  · exact (conjecture_randic_squared_edges_strict G h hconn).le
  have hn2 : n = 2 := by omega
  subst n
  have hm := G.card_edgeFinset_le_card_choose_two
  norm_num at hm
  have hR := sqrt_order_le_randic G hn hconn
  norm_num at hR
  exact_mod_cast (show (G.edgeFinset.card : ℝ) + 1 ≤ 2 * randic G ^ 2 by
    have hm' : (G.edgeFinset.card : ℝ) ≤ 1 := by exact_mod_cast hm
    nlinarith [sq_nonneg (randic G - 1)])

#print axioms conjecture_randic_squared_edges_strict
#print axioms conjecture_randic_squared_edges

private lemma rayleigh_top {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 0 < n) (z : Fin n → ℝ) :
    z ⬝ᵥ (A *ᵥ z) ≤ hA.eigenvalues₀ ⟨0, by simpa⟩ * (z ⬝ᵥ z) := by
  rw [← parseval hA z (A *ᵥ z), ← parseval hA z z, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [dotProduct_mulVec, ← mulVec_transpose, herm_T hA, hA.mulVec_eigenvectorBasis,
    smul_dotProduct, smul_eq_mul, dotProduct_comm z]
  have h := hA.eigenvalues₀_antitone (show (⟨0, by simpa⟩ : Fin (Fintype.card (Fin n)))
      ≤ (eqv n).symm i from Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [← eigenvalues_eq] at h
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (⇑(hA.eigenvectorBasis i) ⬝ᵥ z))]

private lemma abs_adj_form (z : Fin n → ℝ) :
    |z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z)| ≤ (fun u ↦ |z u|) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun u ↦ |z u|) := by
  simp only [dotProduct_mulVec_adjMatrix]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp [abs_mul]

private lemma abs_adj_eig (hn : 0 < n) (i : Fin n) :
    |(adj_isHermitian G).eigenvalues i| ≤ adjEig G ⟨0, by simpa⟩ := by
  let hA := adj_isHermitian G
  let z : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
  have hnorm : z ⬝ᵥ z = 1 := by simpa [ev, z] using ev_self hA ((eqv n).symm i)
  have habs : (fun u ↦ |z u|) ⬝ᵥ (fun u ↦ |z u|) = 1 := by
    simpa only [dotProduct, abs_mul_abs_self] using hnorm
  have h := (abs_adj_form G z).trans (rayleigh_top hA hn _)
  have he : G.adjMatrix ℝ *ᵥ z = hA.eigenvalues i • z := hA.mulVec_eigenvectorBasis i
  change |hA.eigenvalues i| ≤ hA.eigenvalues₀ _
  simpa only [he, dotProduct_smul, smul_eq_mul, hnorm, habs, mul_one] using h

private lemma spectral_entry {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (u v : Fin n) :
    A u v = ∑ i, hA.eigenvectorBasis i u * hA.eigenvalues i * hA.eigenvectorBasis i v := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, hA.eigenvectorUnitary_apply]

private lemma swap_neighbors (f : Fin n → Fin n → ℝ) :
    ∑ u, ∑ v ∈ G.neighborFinset u, f u v = ∑ u, ∑ v ∈ G.neighborFinset u, f v u := by
  simp only [neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [G.adj_comm]

private lemma normalized_abs_bound (hn : 2 ≤ n) (hc : G.Connected) (z : Fin n → ℝ) :
    (∑ u, ∑ v ∈ G.neighborFinset u, |z u| * |z v| /
        Real.sqrt ((G.degree u : ℝ) * G.degree v)) ≤ z ⬝ᵥ z := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hp (u : Fin n) : 0 < (G.degree u : ℝ) := by
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial u
  let y (u : Fin n) := |z u| / Real.sqrt (G.degree u)
  have hy (u : Fin n) : (G.degree u : ℝ) * y u ^ 2 = z u * z u := by
    dsimp [y]
    rw [div_pow, Real.sq_sqrt (hp u).le, sq_abs]
    field_simp [(hp u).ne']
  have H : (∑ u, ∑ v ∈ G.neighborFinset u, 2 * (|z u| * |z v| /
        Real.sqrt ((G.degree u : ℝ) * G.degree v))) ≤
      ∑ u, ∑ v ∈ G.neighborFinset u, (y u ^ 2 + y v ^ 2) := by
    gcongr with u _ v _
    rw [Real.sqrt_mul (hp u).le, mul_div_mul_comm]
    exact show 2 * (y u * y v) ≤ _ by nlinarith only [sq_nonneg (y u-y v)]
  have Hswap := swap_neighbors G (fun u _ ↦ y u ^ 2)
  simp only [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hy] at Hswap
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
    hy, ← Hswap, ← Finset.mul_sum] at H
  unfold dotProduct
  linarith

/-- Twice the Randić index is at most the adjacency rank times the largest adjacency eigenvalue. -/
theorem conjecture_501193 (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    2 * randic G ≤ ((G.adjMatrix ℝ).rank : ℝ) * adjEig G ⟨0, by simpa using (by omega : 0<n)⟩ := by
  classical
  let hA := adj_isHermitian G
  let z (i : Fin n) : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
  let w (u v : Fin n) := Real.sqrt ((G.degree u : ℝ) * G.degree v)
  have entry (u v : Fin n) (hv : v ∈ G.neighborFinset u) :
      1 / w u v ≤ ∑ i, |hA.eigenvalues i| * (|z i u| * |z i v| / w u v) := by
    have h := spectral_entry hA u v
    rw [adjMatrix_apply, if_pos ((G.mem_neighborFinset u v).mp hv)] at h
    have ht := Finset.abs_sum_le_sum_abs (fun i ↦ z i u * hA.eigenvalues i * z i v) Finset.univ
    change (1:ℝ) = ∑ i, z i u * hA.eigenvalues i * z i v at h
    rw [← h, abs_one] at ht
    apply (div_le_div_of_nonneg_right ht (Real.sqrt_nonneg _)).trans_eq
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_mul]; ring
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ Finset.sum_le_sum (entry u))
  have h₂ : 2 * randic G ≤ ∑ i, |hA.eigenvalues i| := by
    calc
      2 * randic G = ∑ u, ∑ v ∈ G.neighborFinset u, 1 / w u v := by unfold randic w; ring
      _ ≤ _ := h₁
      _ = ∑ i, |hA.eigenvalues i| * ∑ u, ∑ v ∈ G.neighborFinset u,
          |z i u| * |z i v| / w u v := by
        simp_rw [Finset.sum_comm (s := G.neighborFinset _ ) (t := Finset.univ)]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        have H := normalized_abs_bound G hn hconn (z i)
        have hnrm : z i ⬝ᵥ z i = 1 := by simpa [z, ev] using ev_self hA ((eqv n).symm i)
        rw [hnrm] at H
        exact mul_le_of_le_one_right (abs_nonneg _) H
  apply h₂.trans
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_const]
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · exact abs_adj_eig G (by omega) i
  · simp [not_ne_iff.mp hi]

#print axioms conjecture_501193

/-- An entrywise positive supersolution bounds the largest adjacency eigenvalue. -/
private lemma weighted_upper (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ u, 0 < x u) (c : ℝ)
    (hrow : ∀ u, (∑ v ∈ G.neighborFinset u, x v) ≤ c * x u) :
    adjEig G ⟨0, by simpa⟩ ≤ c := by
  let k : Fin (Fintype.card (Fin n)) := ⟨0, by simpa⟩
  let z := ev (adj_isHermitian G) k
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, _, hmax⟩ := Finset.univ.exists_max_image (fun i ↦ |z i| / x i) Finset.univ_nonempty
  let t := |z u| / x u
  have hm (v : Fin n) : |z v| ≤ t * x v := (div_le_iff₀ (hx v)).mp (hmax v (Finset.mem_univ v))
  have ht : 0 < t := by
    by_contra! h
    have hz : z = 0 := funext fun v ↦ abs_nonpos_iff.mp ((hm v).trans (mul_nonpos_of_nonpos_of_nonneg h (hx v).le))
    have H : z ⬝ᵥ z = 1 := ev_self _ _
    simp [hz] at H
  have he := congrFun (ev_eig (adj_isHermitian G) k) u
  change (G.adjMatrix ℝ *ᵥ z) u = adjEig G k * z u at he
  rw [adjMatrix_mulVec_apply] at he
  have H : |adjEig G k| * |z u| ≤ t * (c * x u) := calc
    _ = |∑ v ∈ G.neighborFinset u, z v| := by rw [he, abs_mul]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ G.neighborFinset u, t * x v := Finset.sum_le_sum fun v _ ↦ hm v
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow u) ht.le
  have hu : |z u| = t * x u := (div_mul_cancel₀ _ (hx u).ne').symm
  rw [hu] at H
  exact (le_abs_self _).trans (le_of_mul_le_mul_right (a := t*x u)
    (show |adjEig G k| * (t*x u) ≤ c*(t*x u) by linarith only [H]) (mul_pos ht (hx u)))

private lemma lap_second_pair (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) (c : ℝ)
    (hform : ∀ a b : ℝ, c * (a^2 + b^2) ≤ G.degree u * a^2 + G.degree v * b^2 -
      (if G.Adj u v then 2*a*b else 0)) :
    c ≤ lapEig G ⟨1, by simp; omega⟩ := by
  apply cf2_lower (lap_isHermitian G) hn c (Pi.single u 1) (Pi.single v 1)
  · simp
  · simp
  · simp [huv]
  intro a b
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, single_dotProduct, mulVec_single_one, col_apply,
    Pi.single_apply, if_neg huv, if_neg huv.symm, one_mul, mul_zero,
    add_zero, zero_add]
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply,
    G.loopless.irrefl, if_false, sub_zero, if_neg huv, if_neg huv.symm,
    zero_sub, G.adj_comm v u]
  specialize hform a b
  split_ifs at * <;> nlinarith only [hform]

private lemma largest_two (hn : 2 ≤ n) :
    ∃ u v : Fin n, u ≠ v ∧ (∀ i, G.degree i ≤ G.degree u) ∧ (∀ i, i ≠ u → G.degree i ≤ G.degree v) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_max_image (fun i ↦ G.degree i) Finset.univ_nonempty
  obtain ⟨v, hv, h⟩ := (Finset.univ.erase u).exists_max_image (fun i ↦ G.degree i)
    (Finset.univ_nontrivial.erase_nonempty)
  exact ⟨u, v, (Finset.mem_erase.mp hv).1.symm, fun i ↦ hu i (Finset.mem_univ _),
    fun i hi ↦ h i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)⟩

private lemma adj_split_bound (hn : 2 ≤ n) (hc : G.Connected) {u v : Fin n}
    (hmax : ∀ i, i ≠ u → G.degree i ≤ G.degree v) :
    adjEig G ⟨0, by simp; omega⟩ ≤ Real.sqrt ((n : ℝ)-1) + G.degree v - 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let s := Real.sqrt ((n : ℝ)-1)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ s := by dsimp [s]; exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs2 : s^2 = (n : ℝ)-1 := Real.sq_sqrt (by linarith)
  have hd : (1:ℝ) ≤ G.degree v := by exact_mod_cast hc.preconnected.degree_pos_of_nontrivial v
  let x (i : Fin n) : ℝ := 1 + if i = u then s-1 else 0
  apply weighted_upper G (by omega) x (fun i ↦ by dsimp [x]; split_ifs <;> linarith)
  intro i
  simp only [x, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_neighborFinset_eq_degree, Finset.sum_ite_eq']
  by_cases hi : i = u
  · subst i
    have hdeg : G.degree u < n := by simpa using G.degree_lt_card_verts u
    have hdeg' : (G.degree u : ℝ) + 1 ≤ n := by exact_mod_cast hdeg
    simp
    nlinarith only [hs2, hdeg', mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ s by linarith)]
  · have hh : (G.degree i : ℝ) ≤ G.degree v := by exact_mod_cast hmax i hi
    simp only [if_neg hi, add_zero, mul_one]
    split_ifs <;> linarith

/-- For $n≥3$ the adjacency bound $λ₁<R+μ₂$ is strict. -/
theorem conjecture_112951_strict (hn : 3 ≤ n) (hc : G.Connected) :
    adjEig G ⟨0, by simp; omega⟩ < randic G + lapEig G ⟨1, by simp; omega⟩ := by
  obtain ⟨u,v,huv,hu,hv⟩ := largest_two G (by omega)
  have hR := sqrt_order_le_randic G (by omega) hc
  by_cases heq : G.degree u = G.degree v
  · have h₁ := weighted_upper G (by omega) (fun _ ↦ 1) (by simp) (G.degree v)
      (fun i ↦ by simpa [← heq] using (show (G.degree i : ℝ) ≤ G.degree u by exact_mod_cast hu i))
    have h₂ := lap_second_pair G (by omega) huv ((G.degree v : ℝ)-1) (fun a b ↦ by
      rw [heq]; split_ifs <;> nlinarith only [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b])
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hs : 1 < Real.sqrt ((n:ℝ)-1) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    linarith
  · have hd : G.degree v + 1 ≤ G.degree u := by have := hu v; omega
    have hd' : (G.degree v : ℝ)+1 ≤ G.degree u := by exact_mod_cast hd
    have h₂ := lap_second_pair G (by omega) huv ((G.degree v : ℝ)-3/4) (fun a b ↦ by
      split_ifs <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg a),
        sq_nonneg (4*a-3*b), sq_nonneg a, sq_nonneg b])
    have h₁ := adj_split_bound G (by omega) hc hv
    linarith

/-- Every connected graph with $n≥2$ satisfies $λ₁≤R+μ₂$. -/
theorem conjecture_112951 (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) : adjEig G ⟨0, by simp; omega⟩ ≤ randic G + lapEig G ⟨1, by simp; omega⟩ := by
  by_cases h : 3 ≤ n
  · exact (conjecture_112951_strict G h hconn).le
  obtain rfl : n = 2 := by omega
  have h₁ := weighted_upper G (by decide) (fun _ ↦ 1) (by simp) 1 (fun u ↦ by
    have hdeg : G.degree u < 2 := by simpa using G.degree_lt_card_verts u
    simpa using (show (G.degree u : ℝ) ≤ 1 by exact_mod_cast (by omega : G.degree u ≤ 1)))
  have hR := sqrt_order_le_randic G hn hconn
  norm_num at hR
  let k : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
  have h₂ := (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg (eqv 2 k)
  rw [eigenvalues_eq, Equiv.symm_apply_apply] at h₂
  change 0 ≤ lapEig G k at h₂
  linarith

#print axioms conjecture_112951
#print axioms conjecture_112951_strict

section Diamonds

open scoped Classical
noncomputable section

/-- Adjoin a new vertex at index zero, with neighborhood $S$ among the old vertices. -/
private def addVertex {m : ℕ} (T : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    SimpleGraph (Fin (m+1)) where
  Adj := Fin.cases (Fin.cases False (· ∈ S)) (fun i ↦ Fin.cases (i ∈ S) (T.Adj i))
  symm := ⟨by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> first | exact id | exact T.adj_symm⟩
  loopless := ⟨by intro i; cases i using Fin.cases <;> first | exact id | exact T.irrefl⟩

private lemma addVertex_connected {m : ℕ} {T : SimpleGraph (Fin m)} (hc : T.Connected)
    {S : Finset (Fin m)} (hs : S.Nonempty) : (addVertex T S).Connected := by
  obtain ⟨a, ha⟩ := hs
  let f : T →g addVertex T S := ⟨Fin.succ, fun h ↦ h⟩
  have h : ∀ i, (addVertex T S).Reachable a.succ i := by
    intro i
    cases i using Fin.cases with
    | zero => exact (show (addVertex T S).Adj a.succ 0 from ha).reachable
    | succ j => exact (hc a j).map f
  exact ⟨fun i j ↦ (h i).symm.trans (h j)⟩

/-- Half the directed sum of a symmetric edge contribution. -/
private def edgeForm {m : ℕ} (T : SimpleGraph (Fin m)) (F : ℝ → ℝ → ℝ) (z : Fin m → ℝ) :=
  (∑ i, ∑ j, if T.Adj i j then F (z i) (z j) else 0) / 2

private lemma edgeForm_add {m : ℕ} (T : SimpleGraph (Fin m)) (S : Finset (Fin m))
    {F : ℝ → ℝ → ℝ} (hF : ∀ a b, F a b = F b a) (a : ℝ) (z : Fin m → ℝ) :
    edgeForm (addVertex T S) F (Fin.cons a z) =
      (∑ j ∈ S, F a (z j)) + edgeForm T F z := by
  unfold edgeForm
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := m)]
  simp only [addVertex, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
    if_false, zero_add, Finset.sum_add_distrib, hF _ a]
  have hsum : (∑ j, if j ∈ S then F a (z j) else 0) = ∑ j ∈ S, F a (z j) := by
    rw [← Finset.sum_filter]; simp
  rw [hsum]
  ring

private def diffSq (a b : ℝ) := (a-b)^2
private def twiceProd (a b : ℝ) := 2*a*b
private lemma diff_symm (a b : ℝ) : diffSq a b = diffSq b a := by unfold diffSq; ring
private lemma prod_symm (a b : ℝ) : twiceProd a b = twiceProd b a := by unfold twiceProd; ring

private lemma lap_form {m : ℕ} (T : SimpleGraph (Fin m)) (z : Fin m → ℝ) :
    z ⬝ᵥ (T.lapMatrix ℝ *ᵥ z) = edgeForm T diffSq z := by
  rw [← toLinearMap₂'_apply', lapMatrix_toLinearMap₂']
  rfl

private lemma adj_form {m : ℕ} (T : SimpleGraph (Fin m)) (z : Fin m → ℝ) :
    z ⬝ᵥ (T.adjMatrix ℝ *ᵥ z) = edgeForm T twiceProd z := by
  rw [dotProduct_mulVec_adjMatrix, edgeForm, eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Finset.sum_mul, ite_mul, zero_mul, twiceProd]
  congr 1 with i
  congr 1 with j
  split_ifs <;> ring

/-- The five new coordinates are $q,s,r,p,x$, with $x$ adjacent to the old root. -/
private def cap {m : ℕ} (T : SimpleGraph (Fin m)) (u : Fin m) : SimpleGraph (Fin (m+5)) :=
  let X := addVertex T {u}
  let P := addVertex X {0}
  let R := addVertex P {0}
  let S := addVertex R {0, (0 : Fin (m+2)).succ}
  addVertex S {0, (0 : Fin (m+3)).succ}

private lemma cap_connected {m : ℕ} (T : SimpleGraph (Fin m)) (u : Fin m) (hc : T.Connected) :
    (cap T u).Connected := by
  unfold cap
  repeat' apply addVertex_connected
  all_goals first | exact hc | simp

private abbrev pack {m : ℕ} (q s r p x : ℝ) (z : Fin m → ℝ) : Fin (m+5) → ℝ :=
  Fin.cons q (Fin.cons s (Fin.cons r (Fin.cons p (Fin.cons x z))))

private lemma exists_pack {m : ℕ} (y : Fin (m+5) → ℝ) :
    ∃ q s r p x z, y = pack q s r p x z := by
  obtain ⟨q, y, rfl⟩ := Fin.exists_cons y
  obtain ⟨s, y, rfl⟩ := Fin.exists_cons y
  obtain ⟨r, y, rfl⟩ := Fin.exists_cons y
  obtain ⟨p, y, rfl⟩ := Fin.exists_cons y
  obtain ⟨x, z, rfl⟩ := Fin.exists_cons y
  exact ⟨q,s,r,p,x,z,rfl⟩

private lemma cap_form {m : ℕ} (T : SimpleGraph (Fin m)) (u : Fin m)
    {F : ℝ → ℝ → ℝ} (hF : ∀ a b, F a b = F b a) (q s r p x : ℝ) (z : Fin m → ℝ) :
    edgeForm (cap T u) F (pack q s r p x z) =
      F q s + F q r + F s r + F s p + F r p + F p x + F x (z u) + edgeForm T F z := by
  simp [cap, pack, edgeForm_add _ _ hF]
  ring

private lemma cons_dot {m : ℕ} (a b : ℝ) (y z : Fin m → ℝ) :
    Fin.cons a y ⬝ᵥ Fin.cons b z = a*b + y ⬝ᵥ z := by
  rw [dotProduct, Fin.sum_univ_succ]; rfl

/-- Completing squares at $x,p,q$ leaves the symmetric and antisymmetric
coordinates $r+s,r-s$. The rational coefficient $578/125$ is below $37/8$. -/
private lemma cap_energy (q s r p x t : ℝ) :
    diffSq q s + diffSq q r + diffSq s r + diffSq s p + diffSq r p + diffSq p x +
      diffSq x t ≤ 578/125*(q*q+s*s+r*r+p*p+x*x) + 9/4*t^2 := by
  let X : ℝ := 578/125 - 14/5
  let P : ℝ := 578/125 - 3 - 1/X
  let Q : ℝ := 578/125 - 2
  have hrem : 0 ≤ Q/2 - 1/P - 1/Q := by norm_num [Q, P, X]
  have H := add_nonneg (mul_nonneg hrem (sq_nonneg (r+s))) (show 0 ≤
      X*(x+p/X)^2 + P*(p+(r+s)/P)^2 + Q*(q+(r+s)/Q)^2 +
      ((578/125-4)/2)*(r-s)^2 + (1/20)*(4*x+5*t)^2 by
    dsimp [X,P,Q]; positivity)
  norm_num [X,P,Q] at H
  unfold diffSq
  linear_combination H

private lemma cap_upper {m : ℕ} (T : SimpleGraph (Fin m)) (u : Fin m) (q s r p x : ℝ)
    (z : Fin m → ℝ) :
    edgeForm (cap T u) diffSq (pack q s r p x z) ≤
      578/125*(q*q+s*s+r*r+p*p+x*x) + 9/4*(z u)^2 + edgeForm T diffSq z := by
  rw [cap_form T u diff_symm]
  linarith only [cap_energy q s r p x (z u)]

private structure DiamondCore (m : ℕ) where
  graph : SimpleGraph (Fin m)
  root : Fin m
  connected : graph.Connected
  lap_bound : ∀ z, edgeForm graph diffSq z ≤ 578/125*(z ⬝ᵥ z) - 9/4*(z root)^2
  vector : Fin m → ℝ
  at_root : vector root = 0
  norm_sq : vector ⬝ᵥ vector = 51
  adj_quad : edgeForm graph twiceProd vector = 134

private def initialCore : DiamondCore 6 where
  graph := cap (⊥ : SimpleGraph (Fin 1)) 0
  root := (0 : Fin 1).succ.succ.succ.succ.succ
  connected := cap_connected _ _ .of_subsingleton
  vector := pack 3 4 4 3 1 0
  at_root := by rfl
  norm_sq := by norm_num [pack, cons_dot]
  adj_quad := by rw [cap_form _ _ prod_symm]; norm_num [twiceProd, edgeForm]
  lap_bound := by
    intro y
    obtain ⟨q,s,r,p,x,z,rfl⟩ := exists_pack y
    have H := cap_upper (⊥ : SimpleGraph (Fin 1)) 0 q s r p x z
    rw [show edgeForm ⊥ diffSq z = 0 by simp [edgeForm], add_zero] at H
    simp only [pack, cons_dot, Fin.cons_succ]
    have hz : z ⬝ᵥ z = z 0 * z 0 := by simp [dotProduct]
    rw [hz]
    linarith only [H, sq_nonneg (z 0)]

private def extendCore {m : ℕ} (C : DiamondCore m) : DiamondCore (m+1) where
  graph := addVertex C.graph {C.root}
  root := 0
  connected := addVertex_connected C.connected (Finset.singleton_nonempty _)
  vector := Fin.cons 0 C.vector
  at_root := by simp
  norm_sq := by simp [cons_dot, C.norm_sq]
  adj_quad := by simp [edgeForm_add _ _ prod_symm, twiceProd, C.adj_quad]
  lap_bound := by
    intro y
    obtain ⟨a, z, rfl⟩ := Fin.exists_cons y
    rw [edgeForm_add _ _ diff_symm, Finset.sum_singleton, cons_dot, Fin.cons_zero]
    change (a - z C.root)^2 + edgeForm C.graph diffSq z ≤ _
    linarith only [C.lap_bound z, sq_nonneg (a + z C.root), sq_nonneg a, sq_nonneg (z C.root)]

private def diamondCore : (k : ℕ) → DiamondCore (6+k)
  | 0 => initialCore
  | k+1 => extendCore (diamondCore k)

private lemma completed_lap {m : ℕ} (C : DiamondCore m) :
    lapEig (cap C.graph C.root) ⟨0, by simp⟩ ≤ 578/125 := by
  let T := cap C.graph C.root
  let hA := lap_isHermitian T
  let k : Fin (Fintype.card (Fin (m+5))) := ⟨0, by simp⟩
  have hb (y : Fin (m+5) → ℝ) : y ⬝ᵥ (T.lapMatrix ℝ *ᵥ y) ≤ 578/125*(y ⬝ᵥ y) := by
    obtain ⟨q,s,r,p,x,z,rfl⟩ := exists_pack y
    rw [lap_form]
    simp only [pack, cons_dot]
    linarith only [cap_upper C.graph C.root q s r p x z, C.lap_bound z]
  have h := hb (ev hA k)
  rw [ev_eig, dotProduct_smul, smul_eq_mul, ev_self, mul_one, mul_one] at h
  exact h

private lemma lincomb_cons {m : ℕ} (a b x y : ℝ) (f g : Fin m → ℝ) :
    a • Fin.cons x f + b • Fin.cons y g = Fin.cons (a*x+b*y) (a • f + b • g) := by
  ext i
  cases i using Fin.cases <;> simp

private lemma completed_adj {m : ℕ} (C : DiamondCore m) :
    134/51 ≤ adjEig (cap C.graph C.root) ⟨1, by simp⟩ := by
  let f := pack 3 4 4 3 1 (0 : Fin m → ℝ)
  let g := pack 0 0 0 0 0 C.vector
  apply cf2_lower (adj_isHermitian _) (by omega) (134/51) f g
  · norm_num [f, pack, cons_dot]
  · norm_num [g, pack, cons_dot, C.norm_sq]
  · norm_num [f, g, pack, cons_dot]
  intro a b
  have hlin : a • f + b • g = pack (a*3) (a*4) (a*4) (a*3) a (b • C.vector) := by
    simp only [f, g, pack, lincomb_cons, mul_zero, add_zero, mul_one, smul_zero, zero_add]
  rw [hlin, adj_form, cap_form _ _ prod_symm, ← adj_form, mulVec_smul, smul_dotProduct,
    dotProduct_smul, adj_form, C.adj_quad]
  simp only [pack, cons_dot, smul_dotProduct, dotProduct_smul, C.norm_sq, Pi.smul_apply,
    C.at_root, smul_eq_mul, twiceProd]
  linarith

/-- Two diamonds joined by a path disprove $μ₁-2≥λ₂$ at every order $n≥11$. -/
theorem conjecture_20829_disproved_all_orders (n : ℕ) (hn : 11 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ lapEig G ⟨0, by simp; omega⟩ - 2 < adjEig G ⟨1, by simp; omega⟩ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n = (6+k)+5 := by omega
  clear hk
  subst n
  let C := diamondCore k
  exact ⟨cap C.graph C.root, inferInstance, cap_connected _ _ C.connected,
    by linarith only [completed_lap C, completed_adj C]⟩

#print axioms conjecture_20829_disproved_all_orders

end
end Diamonds
end CazenaveFeaturedSuite
