import AlanLewEngine
import LewTetraContacts
import LewRookWalks
import LewShifted

/-!
# Rank five on 28 facets in Alan Lew's Conjecture 1.5

After subtracting the constant diagonal from the facet Gram matrix, the target
for the five largest eigenvalues is 33. The trace is zero and each adjacent
facet pair contributes two to the trace of the square. This already gives the
bound through 132 edges. Above that threshold the trace of the cube distinguishes
positive ridge triangles from negative coface triangles. We compare it to the
cubic moment forced by a leading sum greater than 33. The mixed fourth moment
of the adjacency controls families with at most six facets per ridge. Removing
a large carrier leaves at most two crossing edges per exterior facet, and
interlacing controls the spectrum when a coface contains at least ten facets.
-/

namespace AlanLewM28K5

open Finset
open AlanLewEngine

abbrev I28 := Fin 28

/-- Sum in decreasing spectral order on the facet side. -/
noncomputable def topFive {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 28).symm (i.castAdd 23))

def tableU28 := buildTableU 28

set_option maxRecDepth 100000 in
/-- The cached small rows used by the exterior searches agree with the
28-facet recurrence at every admissible index. -/
theorem exterior_table_m28 :
    (List.range 22).all (fun n => (List.range (n+1)).all fun j =>
      RowChecks.uSmall n j == U_sharp tableU28 n j &&
      RowChecks.wSmall n j == W_sharp tableU28 n j) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem edge_caps_m28 :
    (List.range 29).map (U_sharp tableU28 28) =
      [0, 0, 126, 138, 152, 168, 175, 171, 168, 166, 165, 169, 173, 183, 199,
       209, 210, 213, 218, 225, 234, 245, 258, 273, 290, 309, 330, 353, 378] ∧
    (List.range 29).map (W_sharp tableU28 28) =
      [0, 0, 126, 138, 152, 168, 175, 175, 175, 175, 175, 175, 175, 183, 199,
       209, 210, 213, 218, 225, 234, 245, 258, 273, 290, 309, 330, 353, 378] := by
  decide +kernel

theorem global_variance_cutoff_m28 (e : ℕ) :
    2 * 5 * 23 * e ≤ 28 * 33 ^ 2 ↔ e ≤ 132 := by omega

theorem global_variance_matrix_m28 {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace ≤ 2 * 132) : topFive hA ≤ 33 :=
  global_variance_matrix (k := 5) (l := 23) hA (by decide) (by norm_num) tr₁ tr₂ (by norm_num)

set_option maxRecDepth 100000 in
/-- The projector test first passes above the variance range at clique size 22. -/
theorem rank_one_range_m28 :
    ((List.range 29).filter fun h => testRankOne 28 5 h (U_sharp tableU28 28 h)) =
      [0, 1, 2, 22, 23, 24, 25, 26, 27, 28] := by
  decide +kernel

private theorem sum_deviations {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    ∑ i, (x i - a) ^ 2 = (∑ i, x i ^ 2) - 2 * a * (∑ i, x i) + n * a ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A quadratic minorant of the cubic on a block whose squared deviation is small. -/
private theorem cubic_minorant {n : ℕ} (x : Fin n → ℝ) (c M K : ℝ)
    (hM : 0 ≤ M) (slope : M ≤ 3 * c + K) (v : ∑ i, (x i - c) ^ 2 < M ^ 2) :
    n * c ^ 3 + 3 * c ^ 2 * ((∑ i, x i) - n * c) - K * (∑ i, (x i - c) ^ 2)
      ≤ ∑ i, x i ^ 3 := by
  have bound (i : Fin n) : c ^ 3 + 3 * c ^ 2 * (x i - c) - K * (x i - c) ^ 2 ≤ x i ^ 3 := by
    have hi := single_le_sum (f := fun j => (x j - c) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have lo : -M ≤ x i - c := by nlinarith only [hi.trans_lt v, hM, sq_nonneg (M + (x i - c))]
    nlinarith only [mul_nonneg (sq_nonneg (x i - c)) (show 0 ≤ x i + 2*c + K by linarith)]
  simpa only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => bound i)

/-- Center the upper five eigenvalues at 33/5 and the remaining 23 at −33/23.
If the upper sum exceeds 33, the total squared deviation is strictly below the
energy allowance. Tangency of the cubic at each center then bounds the third moment. -/
theorem cubic_matrix_m28 {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian) (E M T : ℝ)
    (hM : 0 ≤ M) (near : E - 30492 / 115 ≤ M ^ 2)
    (gap : T ≤ 18112248 / 13225 - (M + 99 / 23) * (E - 30492 / 115))
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace ≤ E) (tr₃ : (A ^ 3).trace ≤ T) :
    topFive hA ≤ 33 := by
  let f (i : I28) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 28).symm i)
  let x (i : Fin 5) := f (i.castAdd 23)
  let y (j : Fin 23) := f (j.natAdd 5)
  have t1 : (∑ i, x i) + (∑ j, y j) = 0 := by
    simpa [x, y, f] using (split_matrix_moment (k := 5) (l := 23) hA 1).symm.trans (by simpa using tr₁)
  have t2 : (∑ i, x i ^ 2) + (∑ j, y j ^ 2) ≤ E :=
    (split_matrix_moment (k := 5) (l := 23) hA 2).symm.le.trans tr₂
  have t3 : (∑ i, x i ^ 3) + (∑ j, y j ^ 3) ≤ T :=
    (split_matrix_moment (k := 5) (l := 23) hA 3).symm.le.trans tr₃
  change (∑ i, x i) ≤ 33
  by_contra! excess
  have vx := sum_deviations x (33 / 5)
  have vy := sum_deviations y (-33 / 23)
  have budget : (∑ i, (x i - 33/5) ^ 2) + (∑ j, (y j - (-33/23)) ^ 2) < E - 30492 / 115 := by
    norm_num at vx vy ⊢
    linarith
  have px := sum_nonneg (s := univ) (fun (i : Fin 5) _ => sq_nonneg (x i - 33/5))
  have py := sum_nonneg (s := univ) (fun (j : Fin 23) _ => sq_nonneg (y j - (-33/23)))
  have kpos : 0 ≤ M + 99 / 23 := by linarith
  have cx := cubic_minorant x (33/5) M (M + 99/23) hM (by linarith) (by linarith)
  have cy := cubic_minorant y (-33/23) M (M + 99/23) hM (by linarith) (by linarith)
  have loss := mul_le_mul_of_nonneg_left budget.le kpos
  norm_num at cx cy loss
  nlinarith only [cx, cy, t1, t3, loss, gap, excess]


/-- Coordinates inside a facet and outside it have widths at least seven
    and nine in the reduced 28-facet problem. The strong induction therefore
    uses the offsets 21 and 19 for every subfamily. -/
private abbrev fullCuts (star coface : ℕ) (caps : Array ℕ) :=
  AlanLewEngine.allCutsGen
    (fun m h bound => AlanLewEngine.W_sharp (AlanLewEngine.buildTableU 28) m h ≤ bound)
    28 star coface 21 19 caps

private def cutCaps44 : Array ℕ :=
  #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 66, 73, 81, 90, 93, 97, 102, 108, 113, 119, 122, 126]

set_option maxRecDepth 100000 in
theorem coord_cut_4_4 :
    fullCuts 4 4 cutCaps44 = true ∧ cutCaps44[28]! = 126 := by
  decide +kernel

private def cutCaps55 : Array ℕ :=
  #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 90, 96, 100, 107, 112, 120, 124, 129, 135]

set_option maxRecDepth 100000 in
theorem coord_cut_5_5 :
    fullCuts 5 5 cutCaps55 = true ∧ cutCaps55[28]! = 135 := by
  decide +kernel

private def cutCaps63 : Array ℕ :=
  #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 86, 95, 105, 110, 114, 116, 119, 125, 132, 137]

set_option maxRecDepth 100000 in
theorem coord_cut_6_3 :
    fullCuts 6 3 cutCaps63 = true ∧ cutCaps63[28]! = 137 := by
  decide +kernel

private def cutCaps64 : Array ℕ :=
  #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 86, 95, 105, 110, 114, 118, 123, 130, 138, 143]

set_option maxRecDepth 100000 in
theorem coord_cut_6_4 :
    fullCuts 6 4 cutCaps64 = true ∧ cutCaps64[28]! = 143 := by
  decide +kernel

private def cutCaps65 : Array ℕ :=
  #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 80, 86, 95, 105, 110, 114, 120, 127, 135, 140, 146]

set_option maxRecDepth 100000 in
theorem coord_cut_6_5 :
    fullCuts 6 5 cutCaps65 = true ∧ cutCaps65[28]! = 146 := by
  decide +kernel

private def cutCaps66 : Array ℕ :=
  #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 73, 80, 87, 95, 105, 111, 118, 125, 131, 137, 143, 149]

set_option maxRecDepth 100000 in
theorem coord_cut_6_6 :
    fullCuts 6 6 cutCaps66 = true ∧ cutCaps66[28]! = 149 := by
  decide +kernel


/-- For a genuine facet family the ridge degrees count adjacent pairs twice.
Through 132 pairs, the facet Gram moment criterion gives Lew's bound for the
ridge up-Laplacian in every dimension. -/
theorem sparse_family_m28 {n r : ℕ}
    (F : Finset (LewScissorsAndBookCovers.KSub n (r + 1))) (hm : F.card = 28)
    (sparse : LewScissorsAndBookCovers.twiceRidgePairs F ≤ 264) :
    LewScissorsAndBookCovers.sumTopEigs F 5 ≤ F.card + 5 * (r : ℝ) + 10 := by
  have h := LewScissorsAndBookCovers.lew_ridge_moment_criterion F 5
  have bound : (LewScissorsAndBookCovers.twiceRidgePairs F : ℝ) ≤ 264 := by exact_mod_cast sparse
  rw [hm, show Nat.choose 5 2 = 10 by decide] at h
  rw [hm]
  norm_num at h ⊢
  linarith [h (by linarith)]

/-- With at most five facets on any ridge, the number of positive triangles is
at most the number of edges. With at most four, it is at most two thirds as large. -/
theorem small_ridges_m28 {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ neg : ℕ) (edges : r₂ + 3*r₃ + 6*r₄ + 10*r₅ = e)
    (cap : e ≤ 135 ∨ (r₅ = 0 ∧ e ≤ 152))
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4*r₄ + 10*r₅ : ℕ) - (neg : ℝ))) :
    topFive hA ≤ 33 := by
  rcases cap with he | ⟨rfl, he⟩
  · apply cubic_matrix_m28 hA 270 3 810 (by norm_num) (by norm_num) (by norm_num) tr₁
    · rw [tr₂]; exact_mod_cast Nat.mul_le_mul_left 2 he
    · rw [tr₃]
      have ht : r₃ + 4*r₄ + 10*r₅ ≤ 135 := by omega
      have ht' : ((r₃ + 4*r₄ + 10*r₅ : ℕ) : ℝ) ≤ 135 := by exact_mod_cast ht
      linarith [Nat.cast_nonneg (α := ℝ) neg]
  · apply cubic_matrix_m28 hA 304 7 608 (by norm_num) (by norm_num) (by norm_num) tr₁
    · rw [tr₂]; exact_mod_cast Nat.mul_le_mul_left 2 he
    · rw [tr₃]
      have ht : 3*(r₃ + 4*r₄ + 10*0) ≤ 304 := by omega
      have ht' : 3*((r₃ + 4*r₄ + 10*0 : ℕ) : ℝ) ≤ 304 := by exact_mod_cast ht
      linarith [Nat.cast_nonneg (α := ℝ) neg]

/-- At a six-star the surplus of positive triangles is controlled by the
number of ridges of degrees two through five. A six-facet coface supplies
twenty negative triangles and needs just five such lower-degree ridges for
the last energy comparison. -/
theorem six_star_m28 {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ neg : ℕ) (edges : r₂ + 3*r₃ + 6*r₄ + 10*r₅ + 15*r₆ = e)
    (branch : e ≤ 143 ∨ (e ≤ 146 ∧ 10 ≤ neg) ∨
      (e ≤ 149 ∧ 20 ≤ neg ∧ 5 ≤ r₂ + r₃ + r₄ + r₅))
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4*r₄ + 10*r₅ + 20*r₆ : ℕ) - (neg : ℝ))) :
    topFive hA ≤ 33 := by
  let t := r₃ + 4*r₄ + 10*r₅ + 20*r₆
  have deficit : 3*t + 4*(r₂ + r₃ + r₄ + r₅) ≤ 4*e := by dsimp [t]; omega
  have traceCap {c : ℕ} (ht : 6*t ≤ c + 6*neg) : (A^3).trace ≤ c := by
    rw [tr₃]
    have h : 6*(t : ℝ) ≤ c + 6*(neg : ℝ) := by exact_mod_cast ht
    linarith only [h]
  rcases branch with he | ⟨he, hn⟩ | ⟨he, hn, hlow⟩
  · apply cubic_matrix_m28 hA 286 5 1144 (by norm_num) (by norm_num) (by norm_num) tr₁
    · rw [tr₂]; exact_mod_cast Nat.mul_le_mul_left 2 he
    · exact traceCap (c := 1144) (by omega)
  · apply cubic_matrix_m28 hA 292 (26/5) 1108 (by norm_num) (by norm_num) (by norm_num) tr₁
    · rw [tr₂]; exact_mod_cast Nat.mul_le_mul_left 2 he
    · exact traceCap (c := 1108) (by omega)
  · apply cubic_matrix_m28 hA 298 (29/5) 1032 (by norm_num) (by norm_num) (by norm_num) tr₁
    · rw [tr₂]; exact_mod_cast Nat.mul_le_mul_left 2 he
    · exact traceCap (c := 1032) (by omega)

/-! ## Spectral bounds from signed cliques -/

open scoped RealInnerProductSpace

/-- A lower Rayleigh bound throughout a subspace survives up to the ordered
eigenvalue of index one less than its dimension. -/
theorem lower_eigenvalue_of_subspace {n : ℕ} {ι : Type*} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (T : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective T)
    {z : ℝ} (form : ∀ x, z * ‖T x‖^2 ≤ ⟪T x, A.toEuclideanLin (T x)⟫)
    (i : Fin n) (hi : i.val < Fintype.card ι) :
    z ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) i := by
  classical
  let H := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let dimV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b := H.eigenvectorBasis dimV
  let d := H.eigenvalues dimV
  let P : (ι → ℝ) →ₗ[ℝ] (Fin i.val → ℝ) := {
    toFun x k := ⟪T x, b (k.castLE i.isLt.le)⟫
    map_add' x y := by ext k; simp [inner_add_left]
    map_smul' r x := by ext k; simp [real_inner_smul_left] }
  have dimlt : Module.finrank ℝ (Fin i.val → ℝ) < Module.finrank ℝ (ι → ℝ) := by simpa using hi
  obtain ⟨x,hx,xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := P) dimlt)
  let v := T x
  have nonzero : v ≠ 0 := fun hv => xne (hinj (hv.trans T.map_zero.symm))
  have orth (k : Fin n) (hk : k < i) : ⟪v, b k⟫ = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) (⟨k.val,hk⟩ : Fin i.val)
  have eig (k : Fin n) : A.toEuclideanLin (b k) = d k • b k := H.apply_eigenvectorBasis dimV k
  have ray : ∑ k, d k * ⟪v, b k⟫^2 = ⟪v, A.toEuclideanLin v⟫ := by
    rw [← b.sum_inner_mul_inner v (A.toEuclideanLin v)]
    apply sum_congr rfl; intro k _
    rw [← H (b k) v, eig, real_inner_smul_left, real_inner_comm (b k) v]
    ring
  have upper := sum_le_sum (s := univ) (f := fun k => d k * ⟪v,b k⟫^2)
    (g := fun k => d i * ⟪v,b k⟫^2) (fun k _ => by
      by_cases hk : k < i
      · simp [orth k hk]
      · exact mul_le_mul_of_nonneg_right (H.eigenvalues_antitone dimV (le_of_not_gt hk)) (sq_nonneg _))
  rw [ray, ← mul_sum, b.sum_sq_inner_left] at upper
  exact le_of_mul_le_mul_right ((form x).trans upper) (sq_pos_of_pos (norm_pos_iff.mpr nonzero))

/-- On a positive clique, the quadratic form of the signed adjacency matrix
plus the identity is the square of the signed coordinate sum. -/
private theorem positive_clique_form {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Finset (Fin n)} {s : Fin n → ℝ}
    (block : AlanLewEngine.SignedCliqueBlock A C 1 s) (x : C → ℝ) :
    let v := ∑ j : C, x j • EuclideanSpace.basisFun (Fin n) ℝ j.val
    ⟪v, A.toEuclideanLin v⟫ + ⟪v, v⟫ = (∑ j : C, x j * s j.val) ^ 2 := by
  classical
  let E := EuclideanSpace.basisFun (Fin n) ℝ
  have entry (i j : C) : ⟪E i.val, A.toEuclideanLin (E j.val)⟫ = A i.val j.val := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change (A.mulVec (Pi.single j.val 1)) i.val = A i.val j.val
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have addId (i j : C) :
      ⟪E i.val, A.toEuclideanLin (E j.val)⟫ + ⟪E i.val, E j.val⟫ = s i.val * s j.val := by
    rw [entry, block.2 i i.property j j.property, E.inner_eq_ite]
    by_cases h : i.val = j.val
    · obtain rfl := Subtype.ext h
      simpa [← sq] using (block.1 i i.property).symm
    · simp [h]
  change ⟪∑ j : C, x j • E j.val, A.toEuclideanLin (∑ j : C, x j • E j.val)⟫ +
    ⟪∑ j : C, x j • E j.val, ∑ j : C, x j • E j.val⟫ = _
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    sq, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  nlinarith only [congrArg (fun z : ℝ => x i * x j * z) (addId i j)]

private noncomputable def onClique {n : ℕ} (C : Finset (Fin n)) :
    (C → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := {

    toFun x := ∑ j : C, x j • EuclideanSpace.basisFun (Fin n) ℝ j.val
    map_add' x y := by simp [add_smul, sum_add_distrib]
    map_smul' r x := by simp [smul_sum, smul_smul] }

private theorem onClique_injective {n : ℕ} (C : Finset (Fin n)) : Function.Injective (onClique C) := by
  let E := EuclideanSpace.basisFun (Fin n) ℝ
  have coeff (x : C → ℝ) (j : C) : ⟪onClique C x, E j.val⟫ = x j := by
    have δ (k : C) : ⟪E k.val, E j.val⟫ = if k = j then (1 : ℝ) else 0 := by
      rw [E.inner_eq_ite]
      simp only [Subtype.val_inj]
    change ⟪∑ j : C, x j • E j.val, E j.val⟫ = x j
    simp only [sum_inner, real_inner_smul_left, δ, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  intro x y xy
  ext j
  rw [← coeff x j, xy, coeff y j]

/-- A positive clique has smallest compressed eigenvalue at least minus one.
A nonzero vector on the clique can be chosen orthogonal to any smaller
initial segment of the ambient eigenbasis. -/
theorem positive_clique_interlacing {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {C : Finset (Fin n)} {s : Fin n → ℝ}
    (block : AlanLewEngine.SignedCliqueBlock A C 1 s)
    (i : Fin n) (hi : i.val < C.card) :
    -1 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) i := by
  classical
  apply lower_eigenvalue_of_subspace hA (onClique C) (onClique_injective C) _ i (by simpa using hi)
  · intro x
    have eq := positive_clique_form block x
    change ⟪onClique C x, A.toEuclideanLin (onClique C x)⟫ + ⟪onClique C x,onClique C x⟫ = _ at eq
    rw [real_inner_self_eq_norm_sq] at eq
    nlinarith only [eq, sq_nonneg (∑ j : C, x j * s j.val)]

/-- A negative clique has eigenvalue one throughout the signed zero-sum
subspace on the clique, whose codimension is at most one. -/
theorem negative_clique_interlacing {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {C : Finset (Fin n)} {s : Fin n → ℝ}
    (block : AlanLewEngine.SignedCliqueBlock A C (-1) s)
    (i : Fin n) (hi : i.val + 1 < C.card) :
    1 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) i := by
  classical
  let f : (C → ℝ) →ₗ[ℝ] ℝ :=
    { toFun x := ∑ j : C, x j * s j.val
      map_add' x y := by simp [add_mul, sum_add_distrib]
      map_smul' r x := by simp [mul_assoc, mul_sum] }
  let K := LinearMap.ker f
  let b := Module.finBasis ℝ K
  let embed := (onClique C).comp (K.subtype.comp b.equivFun.symm.toLinearMap)
  have inj : Function.Injective embed :=
    (onClique_injective C).comp (Subtype.val_injective.comp b.equivFun.symm.injective)
  have rank := f.finrank_range_add_finrank_ker
  have dim := (LinearMap.range f).finrank_le
  simp only [Module.finrank_pi, Module.finrank_self, Fintype.card_coe] at rank dim
  apply lower_eigenvalue_of_subspace hA embed inj _ i
    (by simpa [K] using (show i.val < Module.finrank ℝ (LinearMap.ker f) by omega))
  intro x
  let y := b.equivFun.symm x
  have zero : ∑ j : C, y.val j * s j.val = 0 := LinearMap.mem_ker.mp y.property
  have negBlock : AlanLewEngine.SignedCliqueBlock (-A) C 1 s := by
    refine ⟨block.1, fun j hj k hk => ?_⟩
    rw [Matrix.neg_apply, block.2 j hj k hk]
    split <;> simp
  have eq := positive_clique_form negBlock y.val
  change ⟪embed x, (-A).toEuclideanLin (embed x)⟫ + ⟪embed x,embed x⟫ = _ at eq
  simp only [map_neg, LinearMap.neg_apply, inner_neg_right, zero, zero_pow (by decide : 2 ≠ 0),
    real_inner_self_eq_norm_sq] at eq
  linarith

noncomputable abbrev orderedSpectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
    (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)

private theorem high_rayleigh {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian) :
    let d := orderedSpectrum hA
    (∀ v : EuclideanSpace ℝ (Fin 28), ‖v‖ = 1 → d 27 ≤ ⟪v, A.toEuclideanLin v⟫ ∧
      ⟪v, A.toEuclideanLin v⟫ ≤ d 0) ∧
    (∀ v : Fin 2 → EuclideanSpace ℝ (Fin 28), Orthonormal ℝ v →
      (∑ j, ⟪v j, A.toEuclideanLin (v j)⟫) ≤ d 0 + d 1) :=
  AlanLewEngine.rayleigh_bounds_from_operator (n := 26)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace_fin

/-- The clique indicator is a unit test vector in either sign orientation. -/
theorem signed_clique_extremes {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    {C : Finset (Fin 28)} {σ : ℝ} {s : Fin 28 → ℝ}
    (hc : 0 < C.card) (clique : AlanLewEngine.SignedCliqueBlock A C σ s) :
    orderedSpectrum hA 27 ≤ (C.card - 1 : ℝ)*σ ∧
    (C.card - 1 : ℝ)*σ ≤ orderedSpectrum hA 0 := by
  simpa only [AlanLewEngine.unitSignedVec_ray hc clique] using
    (high_rayleigh hA).1 (AlanLewEngine.unitSignedVec C s) (AlanLewEngine.unitSignedVec_norm hc clique.1)

/-- Testing on two orthogonal positive clique indicators gives the leading pair sum. -/
theorem positive_clique_pair {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    {C D : Finset (Fin 28)} {s t : Fin 28 → ℝ} (hc : 0 < C.card) (hd : 0 < D.card)
    (disj : Disjoint C D) (c : AlanLewEngine.SignedCliqueBlock A C 1 s)
    (d : AlanLewEngine.SignedCliqueBlock A D 1 t) :
    (C.card - 1 : ℝ) + (D.card - 1 : ℝ) ≤ orderedSpectrum hA 0 + orderedSpectrum hA 1 := by
  open AlanLewEngine in
  have ortho : Orthonormal ℝ ![unitSignedVec C s, unitSignedVec D t] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [unitSignedVec_orthogonal disj, unitSignedVec_orthogonal disj.symm,
        unitSignedVec_norm hc c.1, unitSignedVec_norm hd d.1]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    AlanLewEngine.unitSignedVec_ray hc c, AlanLewEngine.unitSignedVec_ray hd d] using
    (high_rayleigh hA).2 _ ortho

theorem ordered_spectral_moments {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (ht : A.trace = 0) :
    (∑ i, orderedSpectrum hA i = 0) ∧ (∑ i, (orderedSpectrum hA i)^2 = (A^2).trace) := by
  have identify (i : Fin 28) : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 28).symm i) =
      orderedSpectrum hA i := rfl
  constructor
  · simpa only [pow_one, identify, ht] using (AlanLewEngine.matrix_moment hA 1).symm
  · simpa only [identify] using (AlanLewEngine.matrix_moment hA 2).symm

/-- A supporting quadratic at the boundary where the leading sum is 33.
The two leading coordinates and the last coordinate can be distinguished.
The first `w` trailing coordinates take the lower center provided by interlacing. -/
theorem spectral_center_at (w : ℕ) (hw : w = 1 ∨ w = 3 ∨ w = 4 ∨ w = 13)
    (d : Fin 28 → ℝ) (p q t m b l : ℝ)
    (top : p + q + 3*t = 33) (bottom : (w : ℝ)*m + (22-(w : ℝ))*b + l = 33)
    (gap : 0 < t+b) (hp : 0 ≤ (p-q)*(d 0-p)) (hq : 0 ≤ (q-t)*(d 0+d 1-p-q))
    (hl : 0 ≤ (l-b)*(-d 27-l)) (hm : 0 ≤ b-m)
    (interlace : m = b ∨ ∀ i : Fin 28, 5 ≤ i.val → i.val < 5 + w → -m ≤ d i)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ p^2 + q^2 + 3*t^2 + (w : ℝ)*m^2 + (22-(w : ℝ))*b^2 + l^2) :
    (∑ i : Fin 5, d (i.castAdd 23)) ≤ 33 := by
  have wmax : w ≤ 13 := by omega
  let c (i : Fin 28) := if i = 0 then p else if i = 1 then q else if i.val < 5 then t
    else if i.val < 5 + w then -m else if i = 27 then -l else -b
  let first (i : Fin 28) := if i.val < 5 then d i else 0
  let middle (i : Fin 28) := if 5 ≤ i.val ∧ i.val < 5 + w then d i + m else 0
  have mid (i : Fin 28) : 0 ≤ (b-m) * middle i := by
    rcases interlace with rfl | h
    · simp
    · dsimp [middle]
      split_ifs with hidx
      · exact mul_nonneg hm (by linarith only [h i hidx.1 hidx.2])
      · simp
  have point (i : Fin 28) :
      c i * d i = -b * d i + (t+b) * first i +
        (if i = 0 then (p-q) * d i else 0) + (if i = 0 then (q-t) * d i else 0) +
        (if i = 1 then (q-t) * d i else 0) - (if i = 27 then (l-b) * d i else 0) +
        (b-m) * middle i - (if 5 ≤ i.val ∧ i.val < 5 + w then (b-m)*m else 0) := by
    by_cases z : i = 0
    · subst i; norm_num [c, first, middle]; ring
    by_cases o : i = 1
    · subst i; norm_num [c, first, middle]; ring
    by_cases u : i = 27
    · subst i
      norm_num [c, first, middle, Fin.val_natCast, show ¬ 27 < 5 + w by omega]
      ring
    by_cases ht : i.val < 5
    · simp [c, first, middle, z, o, u, ht, not_le.mpr ht]; ring
    by_cases hc : i.val < 5 + w <;> simp [c, first, middle, z, o, u, ht, le_of_not_gt ht, hc] ; ring
  have cost : ∑ i, (c i)^2 = p^2 + q^2 + 3*t^2 + (w : ℝ)*m^2 + (22-(w : ℝ))*b^2 + l^2 := by
    rcases hw with rfl | rfl | rfl | rfl <;> simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> norm_num <;> ring
  have penalty : ∑ i : Fin 28, (if 5 ≤ i.val ∧ i.val < 5 + w then (b-m)*m else 0) = (w : ℝ)*((b-m)*m) := by
    rcases hw with rfl | rfl | rfl | rfl <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] <;> norm_num <;> ring
  have lead : ∑ i, first i = ∑ i : Fin 5, d (i.castAdd 23) := by
    rw [Fin.sum_univ_add (a := 5) (b := 23) first]
    simp [first, Fin.is_lt]
  have lower := sum_congr (s₁ := univ) rfl (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero, zero_add,
    sum_ite_eq', mem_univ, ite_true, penalty, lead] at lower
  have midSum := sum_nonneg (s := univ) (fun i _ => mid i)
  rw [← mul_sum] at midSum
  have squares := sum_le_sum (s := univ) (fun (i : Fin 28) _ =>
    show 2*(c i*d i) - (c i)^2 ≤ (d i)^2 by nlinarith only [sq_nonneg (d i-c i)])
  rw [sum_sub_distrib, ← mul_sum, lower, cost] at squares
  by_contra! fail
  nlinarith only [squares, energy, hp, hq, hl, midSum, mul_pos gap (sub_pos.mpr fail),
    congrArg (· * t) top, congrArg (· * b) bottom]
/-- The high-clique center uses thirteen trailing positions. -/
theorem high_spectral_center (d : Fin 28 → ℝ) (p q t m b l : ℝ)
    (top : p + q + 3*t = 33) (bottom : 13*m + 9*b + l = 33)
    (gap : 0 < t+b) (hp : 0 ≤ (p-q)*(d 0-p)) (hq : 0 ≤ (q-t)*(d 0+d 1-p-q))
    (hl : 0 ≤ (l-b)*(-d 27-l)) (hm : 0 ≤ b-m)
    (interlace : m = b ∨ ∀ i : Fin 28, 5 ≤ i.val → i.val < 18 → -m ≤ d i)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ p^2 + q^2 + 3*t^2 + 13*m^2 + 9*b^2 + l^2) :
    (∑ i : Fin 5, d (i.castAdd 23)) ≤ 33 := by
  apply spectral_center_at 13 (by decide) d p q t m b l top (by norm_num; linarith only [bottom]) gap hp hq hl hm interlace traceZero
  norm_num
  linarith only [energy]

private abbrev sharpHigh := U_sharp tableU28

/-- If a second clique is needed, removing the largest clique contributes its
internal edges, at most two contacts per exterior facet, and the exterior edges. -/
def highEdgeCeiling (h j : ℕ) : ℕ :=
  if h ≥ 21 then sharpHigh 28 h else
    min (sharpHigh 28 h) (h.choose 2 + 2 * (28 - h) + sharpHigh (28 - h) j)

def positiveCost (h : ℕ) : ℚ := ((h : ℚ)-1)^2 + (34-h)^2/4
def negativeCost (h : ℕ) : ℚ := ((h : ℚ)-1)^2 + (34-h)^2/22
def pairCost (h j : ℕ) : ℚ :=
  ((h : ℚ)-1)^2 + ((j : ℚ)-1)^2 + (35-h-j)^2/3

/-- The first thirteen trailing eigenvalues cost at least thirteen units of
energy at the supporting center -1. The last ten have center -2. -/
theorem high_edge_budgets (h j : ℕ) (lo : 18 ≤ h) (hi : h ≤ 28) (fit : j ≤ 28 - h) :
    let e : ℚ := 2 * highEdgeCeiling h j
    e ≤ 1089/5 + negativeCost h ∧
      (e ≤ positiveCost h + 53 ∨ (3 ≤ j ∧ 38 ≤ h + 4*j ∧
        e ≤ positiveCost h + negativeCost j ∧ e ≤ pairCost h j + 53)) := by
  have checked : ∀ a : Fin 11, ∀ j : Fin 11,
      let h := a.val + 18
      let e : ℚ := 2 * highEdgeCeiling h j.val
      j.val ≤ 28 - h → e ≤ 1089/5 + negativeCost h ∧
        (e ≤ positiveCost h + 53 ∨ (3 ≤ j.val ∧ 38 ≤ h + 4*j.val ∧
        e ≤ positiveCost h + negativeCost j.val ∧ e ≤ pairCost h j.val + 53)) := by
    decide +kernel
  simpa only [show h - 18 + 18 = h by omega] using checked ⟨h-18, by omega⟩ ⟨j, by omega⟩
    (by simpa only [show h - 18 + 18 = h by omega] using fit)

/-- The large-clique reduction as an inequality for an actual signed matrix.
For a positive largest clique, interlacing places thirteen trailing eigenvalues
above -1. If its exterior contributes a second large clique, its sign determines
whether to bound the leading pair or the most negative eigenvalue. -/
theorem high_clique_matrix_of_budget {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (traceZero : A.trace = 0) {h j p : ℕ} (large : 18 ≤ h) (hi : h ≤ 28) (fit : j ≤ 28 - h)
    (energy : (A^2).trace ≤ (p : ℝ))
    (negBudget : (p : ℚ) ≤ 1089/5 + negativeCost h)
    (other : (p : ℚ) ≤ positiveCost h + 53 ∨ (3 ≤ j ∧ 38 ≤ h + 4*j ∧
      (p : ℚ) ≤ positiveCost h + negativeCost j ∧ (p : ℚ) ≤ pairCost h j + 53))
    {C : Finset (Fin 28)} (hc : C.card = h) {s : Fin 28 → ℝ} {σ : ℝ}
    (sign : σ = 1 ∨ σ = -1) (block : AlanLewEngine.SignedCliqueBlock A C σ s)
    (outside : 3 ≤ j → ∃ (D : Finset (Fin 28)) (t : Fin 28 → ℝ),
      Disjoint C D ∧ D.card = j ∧
      (AlanLewEngine.SignedCliqueBlock A D 1 t ∨ AlanLewEngine.SignedCliqueBlock A D (-1) t)) :
    (∑ i : Fin 5, orderedSpectrum hA (i.castAdd 23)) ≤ 33 := by
  let d := orderedSpectrum hA
  obtain ⟨trace, sqs⟩ := ordered_spectral_moments hA traceZero
  have he : ∑ i, d i ^ 2 ≤ (p : ℝ) := sqs.le.trans energy
  have hl : 18 ≤ (h : ℝ) := by exact_mod_cast large
  have hu : (h : ℝ) ≤ 28 := by exact_mod_cast hi
  have cpos : 0 < C.card := by omega
  have toReal {a b : ℚ} (hab : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast hab
  rcases sign with rfl | rfl
  · have lead := (signed_clique_extremes hA cpos block).2
    rw [hc, mul_one] at lead
    have middle (i : Fin 28) (_h5 : 5 ≤ i.val) (hh : i.val < 18) : -1 ≤ d i :=
      positive_clique_interlacing hA block i (by omega)
    rcases other with single | ⟨jlo, bind, mixed, pair⟩
    · have cost := toReal single
      push_cast [positiveCost] at cost
      apply high_spectral_center d (h-1) ((34-h)/4) ((34-h)/4) 1 2 2
        (by ring) (by norm_num) (by linarith) (mul_nonneg (by linarith) (by linarith only [lead]))
        (by simp) (by simp) (by norm_num) (Or.inr middle) trace
      linarith only [cost, he]
    have low : 3 ≤ (j : ℝ) := by exact_mod_cast jlo
    have joint : (h : ℝ) + j ≤ 28 := by exact_mod_cast (show h+j ≤ 28 by omega)
    have bound : 38 ≤ (h : ℝ) + 4*j := by exact_mod_cast bind
    obtain ⟨D,t,disjoint,hd,positive | negative⟩ := outside jlo
    · have two := positive_clique_pair hA cpos (by omega : 0 < D.card) disjoint block positive
      rw [hc, hd] at two
      have cost := toReal pair
      push_cast [pairCost] at cost
      apply high_spectral_center d (h-1) (j-1) ((35-h-j)/3) 1 2 2
        (by ring) (by norm_num) (by linarith) (mul_nonneg (by linarith) (by linarith only [lead]))
        (mul_nonneg (by linarith) (by linarith only [two])) (by simp) (by norm_num)
        (Or.inr middle) trace
      linarith only [cost, he]
    · have last := (signed_clique_extremes hA (by omega : 0 < D.card) negative).1
      rw [hd, mul_neg_one] at last
      have cost := toReal mixed
      push_cast [positiveCost, negativeCost] at cost
      apply high_spectral_center d (h-1) ((34-h)/4) ((34-h)/4) ((34-j)/22) ((34-j)/22) (j-1)
        (by ring) (by ring) (by linarith) (mul_nonneg (by linarith) (by linarith only [lead]))
        (by simp) (mul_nonneg (by linarith) (by linarith only [last])) (by simp) (Or.inl rfl) trace
      linarith only [cost,he]
  · have last := (signed_clique_extremes hA cpos block).1
    rw [hc, mul_neg_one] at last
    have cost := toReal negBudget
    push_cast [negativeCost] at cost
    apply high_spectral_center d (33/5) (33/5) (33/5) ((34-h)/22) ((34-h)/22) (h-1)
      (by norm_num) (by ring) (by linarith) (by simp) (by simp)
      (mul_nonneg (by linarith) (by linarith only [last])) (by simp) (Or.inl rfl) trace
    linarith only [cost, he]

/-- The recurrence and exterior signed blocks satisfy the high-clique energy test. -/
theorem high_clique_matrix {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (traceZero : A.trace = 0) {h j : ℕ} (large : 18 ≤ h) (hi : h ≤ 28) (fit : j ≤ 28 - h)
    (energy : (A^2).trace ≤ 2 * (highEdgeCeiling h j : ℝ))
    {C : Finset (Fin 28)} (hc : C.card = h) {s : Fin 28 → ℝ} {σ : ℝ}
    (sign : σ = 1 ∨ σ = -1) (block : AlanLewEngine.SignedCliqueBlock A C σ s)
    (outside : 3 ≤ j → ∃ (D : Finset (Fin 28)) (t : Fin 28 → ℝ),
      Disjoint C D ∧ D.card = j ∧
      (AlanLewEngine.SignedCliqueBlock A D 1 t ∨ AlanLewEngine.SignedCliqueBlock A D (-1) t)) :
    (∑ i : Fin 5, orderedSpectrum hA (i.castAdd 23)) ≤ 33 := by
  obtain ⟨neg,other⟩ := high_edge_budgets h j large hi fit
  apply high_clique_matrix_of_budget hA traceZero large hi fit (p := 2*highEdgeCeiling h j)
    (by simpa using energy) (by simpa using neg) (by simpa using other) hc sign block outside

/-- At clique sizes at least twenty-one the largest clique alone suffices. -/
theorem large_clique_matrix {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (traceZero : A.trace = 0) {C : Finset (Fin 28)} (large : 21 ≤ C.card)
    {s : Fin 28 → ℝ} {σ : ℝ} (sign : σ = 1 ∨ σ = -1)
    (block : AlanLewEngine.SignedCliqueBlock A C σ s)
    (energy : (A^2).trace ≤ 2 * (AlanLewEngine.U_sharp (AlanLewEngine.buildTableU 28) 28 C.card : ℝ)) :
    (∑ i : Fin 5, orderedSpectrum hA (i.castAdd 23)) ≤ 33 := by
  have hi : C.card ≤ 28 := by simpa using C.card_le_univ
  apply high_clique_matrix hA traceZero (j := 0) (by omega : 18 ≤ C.card) hi (by omega)
    (by simpa [highEdgeCeiling, sharpHigh, tableU28, large] using energy) rfl sign block
  omega

/-- The remaining quadratic budgets for cliques of sizes seven through nine. -/
def interlacingBudget (h q j e : ℕ) : Bool :=
  (q == 7 && e ≤ 146) ||
  (h == 8 && q ≤ 3 && e ≤ 133) || (h == 8 && q == 4 && e ≤ 134) ||
  (h == 9 && q ≤ 3 && e ≤ 134) || (h == 9 && q ≤ 2 && j == 9 && e ≤ 136) ||
  (h == 9 && q == 6 && j == 8 && e ≤ 141)

/-- The signed clique blocks supply both the extreme eigenvalue bounds and
the short interval of trailing eigenvalues used by each quadratic budget. -/
theorem interlacing_budget_matrix {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (traceZero : A.trace = 0) {h q j e : ℕ} (energy : (A^2).trace ≤ 2*(e : ℝ))
    (coface : 3 ≤ q → ∃ (Q : Finset (Fin 28)) (u : Fin 28 → ℝ),
      Q.card = q ∧ AlanLewEngine.SignedCliqueBlock A Q (-1) u)
    (star : q < h → ∃ (C : Finset (Fin 28)) (s : Fin 28 → ℝ), C.card = h ∧
      AlanLewEngine.SignedCliqueBlock A C 1 s ∧ (3 ≤ j →
        ∃ (D : Finset (Fin 28)) (t : Fin 28 → ℝ), Disjoint C D ∧ D.card = j ∧
        (AlanLewEngine.SignedCliqueBlock A D 1 t ∨
          (j ≤ q ∧ AlanLewEngine.SignedCliqueBlock A D (-1) t))))
    (budget : interlacingBudget h q j e = true) :
    (∑ i : Fin 5, orderedSpectrum hA (i.castAdd 23)) ≤ 33 := by
  let d := orderedSpectrum hA
  obtain ⟨tr,sqs⟩ := ordered_spectral_moments hA traceZero
  have edges {k : ℕ} (cap : e ≤ k) : ∑ i, d i ^ 2 ≤ 2*(k : ℝ) :=
    (sqs.le.trans energy).trans (by exact_mod_cast Nat.mul_le_mul_left 2 cap)
  have neg (size : 3 ≤ q) :
      d 27 ≤ -((q : ℝ)-1) ∧ ∀ i : Fin 28, i.val+1 < q → 1 ≤ d i := by
    obtain ⟨Q,u,hq,qn⟩ := coface size
    have last := (signed_clique_extremes hA (by omega : 0 < Q.card) qn).1
    rw [hq, mul_neg_one] at last
    exact ⟨last, fun i hi => negative_clique_interlacing hA qn i (by omega)⟩
  have pos (small : q < h) :
      (h : ℝ)-1 ≤ d 0 ∧ (∀ i : Fin 28, i.val < h → -1 ≤ d i) ∧
      (3 ≤ j → q < j → (h : ℝ)-1+((j : ℝ)-1) ≤ d 0+d 1) := by
    obtain ⟨C,s,hc,cp,ext⟩ := star small
    have cpos : 0 < C.card := by omega
    have first := (signed_clique_extremes hA cpos cp).2
    rw [hc,mul_one] at first
    refine ⟨first, fun i hi => positive_clique_interlacing hA cp i (by omega), ?_⟩
    intro jlo jq
    obtain ⟨D,t,disjoint,hd,plus | ⟨jle,_⟩⟩ := ext jlo
    · simpa only [hc,hd] using positive_clique_pair hA cpos (by omega : 0 < D.card) disjoint cp plus
    · omega
  simp only [interlacingBudget, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc, or_assoc] at budget
  rcases budget with ⟨rfl,cap⟩ | ⟨rfl,small,cap⟩ | ⟨rfl,rfl,cap⟩ |
    ⟨rfl,small,cap⟩ | ⟨rfl,small,rfl,cap⟩ | ⟨rfl,rfl,rfl,cap⟩
  · obtain ⟨last,mid⟩ := neg (by decide)
    norm_num at last
    apply spectral_center_at 1 (by decide) d (33/5) (33/5) (33/5) (-1) (4/3) 6
      (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp)
      (mul_nonneg (by norm_num) (by linarith)) (by norm_num)
      (Or.inr (fun i _ hi => by simpa using mid i (by omega))) tr
    exact (edges cap).trans (by norm_num)
  · obtain ⟨first,mid,_⟩ := pos (by omega)
    norm_num at first
    apply spectral_center_at 3 (by decide) d 7 (13/2) (13/2) 1 (3/2) (3/2)
      (by norm_num) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) (by linarith))
      (by simp) (by simp) (by norm_num) (Or.inr (fun i _ hi => mid i hi)) tr
    exact (edges cap).trans (by norm_num)
  · obtain ⟨first,mid,_⟩ := pos (by decide)
    have last := (neg (by decide)).1
    norm_num at first last
    apply spectral_center_at 3 (by decide) d 7 (13/2) (13/2) 1 (27/19) 3
      (by norm_num) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) (by linarith))
      (by simp) (mul_nonneg (by norm_num) (by linarith)) (by norm_num)
      (Or.inr (fun i _ hi => mid i hi)) tr
    exact (edges cap).trans (by norm_num)
  · obtain ⟨first,mid,_⟩ := pos (by omega)
    norm_num at first
    apply spectral_center_at 4 (by decide) d 8 (25/4) (25/4) 1 (29/19) (29/19)
      (by norm_num) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) (by linarith))
      (by simp) (by simp) (by norm_num) (Or.inr (fun i _ hi => mid i hi)) tr
    exact (edges cap).trans (by norm_num)
  · obtain ⟨_,mid,both⟩ := pos (by omega)
    have pair := both (by decide) (by omega)
    norm_num at pair
    apply spectral_center_at 4 (by decide) d 8 8 (17/3) 1 (29/19) (29/19)
      (by norm_num) (by norm_num) (by norm_num) (by simp) (mul_nonneg (by norm_num) (by linarith))
      (by simp) (by norm_num) (Or.inr (fun i _ hi => mid i hi)) tr
    exact (edges cap).trans (by norm_num)
  · obtain ⟨first,mid,both⟩ := pos (by decide)
    have pair := both (by decide) (by decide)
    have last := (neg (by decide)).1
    norm_num at first pair last
    apply spectral_center_at 4 (by decide) d 8 7 6 1 (4/3) 5
      (by norm_num) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) (by linarith))
      (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by norm_num) (by linarith))
      (by norm_num) (Or.inr (fun i _ hi => mid i hi)) tr
    exact (edges cap).trans (by norm_num)

/-! ## Edge budgets for the two signs of the exterior clique -/

private def withinEnergy (e : ℕ) (pos neg : ℚ) : Bool := decide (2 * (e : ℚ) ≤ pos + neg)

/-- Test both signs of the exterior block. When its size exceeds every coface,
only a positive exterior block is possible. The central block may itself be a
coface if its size equals the largest clique size. -/
def signBudget (h q j e : ℕ) : Bool :=
  let p := positiveCost h
  let b := (1089 : ℚ) / 23
  let n := if q ≥ 3 then negativeCost q else b
  (q == h && withinEnergy e (1089 / 5) n) ||
    (q < h && (withinEnergy e p n ||
      (3 ≤ j && 38 ≤ h + 4*j && h + j ≤ 28 &&
        withinEnergy e (pairCost h j) n &&
        (q < j || withinEnergy e p (negativeCost j)))))

/-- A row gives the maximum coface size, the interval of exterior clique
sizes, and the edge cap verified throughout that rectangle. -/
private abbrev Stage := ℕ × ℕ × ℕ × ℕ

private def stages : ℕ → List Stage
  | 7 => [(6, 1, 5, 143), (7, 1, 7, 146), (4, 1, 7, 136), (6, 7, 7, 143),
      (5, 7, 7, 139), (6, 1, 7, 146), (5, 1, 7, 140)]
  | 8 => [(8, 1, 8, 148), (3, 1, 8, 133), (7, 1, 8, 146), (4, 1, 7, 134),
      (5, 6, 7, 137), (6, 1, 8, 143), (6, 8, 8, 139), (6, 7, 8, 140),
      (5, 1, 8, 138), (4, 1, 8, 136)]
  | 9 => [(9, 1, 9, 148), (4, 1, 8, 134), (7, 1, 9, 144), (5, 1, 7, 137),
      (6, 9, 9, 139), (3, 1, 9, 136), (6, 7, 7, 140), (6, 7, 9, 141),
      (6, 1, 9, 142), (5, 1, 9, 138), (4, 1, 9, 137)]
  | 10 => [(10, 1, 9, 152), (4, 1, 8, 136), (7, 1, 3, 139), (7, 1, 8, 147),
      (6, 1, 8, 142), (5, 1, 8, 139), (5, 1, 10, 142), (8, 10, 10, 148),
      (4, 1, 9, 139), (10, 1, 10, 162), (7, 1, 10, 149), (6, 1, 10, 145),
      (3, 1, 10, 138)]
  | 11 => [(9, 1, 8, 150), (4, 1, 8, 139), (6, 1, 8, 144), (8, 1, 11, 154),
      (5, 1, 8, 143), (4, 1, 10, 144), (4, 1, 11, 151), (4, 1, 9, 143),
      (10, 1, 9, 159), (6, 1, 9, 149), (5, 1, 9, 146), (6, 1, 10, 153),
      (5, 1, 10, 150)]
  | 12 => [(9, 1, 8, 155), (3, 1, 9, 144), (6, 1, 8, 149), (4, 1, 9, 145),
      (5, 1, 8, 148), (7, 1, 12, 164), (9, 1, 9, 159), (4, 1, 10, 152),
      (4, 1, 12, 158), (6, 1, 9, 152), (8, 1, 10, 163), (6, 1, 10, 156),
      (5, 1, 12, 161)]
  | 13 => [(10, 1, 13, 169), (8, 1, 8, 157), (4, 1, 8, 150), (5, 1, 8, 154),
      (5, 1, 13, 160), (7, 1, 9, 159), (4, 1, 9, 155), (6, 1, 13, 166)]
  | 14 => [(11, 1, 14, 170), (5, 1, 7, 158), (7, 1, 8, 161), (5, 1, 14, 164),
      (5, 1, 8, 160)]
  | 15 => [(11, 1, 13, 177), (6, 1, 7, 166), (6, 1, 13, 170)]
  | 16 => [(7, 1, 12, 176), (10, 1, 12, 192)]
  | 17 => [(9, 1, 11, 189), (3, 1, 11, 187)]
  | _ => []

/-- Induction caps for the exterior of a central star. Rows are indexed by the
star size, exterior clique size and exterior coface bound. -/
private def exteriorRow : ℕ → ℕ → ℕ → Option (Array ℕ)
  | 7, 4, 4 => some #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 66, 73, 81, 84, 88]
  | 7, 5, 4 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 68, 73, 81, 85, 90]
  | 7, 5, 5 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 90, 94]
  | 7, 6, 4 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 81, 85, 93]
  | 7, 6, 5 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 80, 85, 91, 99]
  | 7, 7, 4 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 80, 83, 90, 96]
  | 7, 7, 5 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 80, 87, 95, 100]
  | 8, 4, 3 => some #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 36, 41, 47, 51, 54, 59, 66, 72, 75]
  | 8, 4, 4 => some #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 66, 73, 76, 80]
  | 8, 5, 3 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 67, 69, 74, 80]
  | 8, 5, 4 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 67, 73, 78, 85]
  | 8, 5, 5 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 90]
  | 8, 6, 3 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 73, 76, 80]
  | 8, 6, 4 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 74, 79, 85]
  | 8, 6, 5 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 80, 85, 91]
  | 8, 6, 6 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 73, 80, 86, 95]
  | 8, 7, 3 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 65, 72, 75, 77, 83]
  | 8, 7, 4 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 78, 83, 90]
  | 8, 7, 5 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 80, 87, 93]
  | 9, 4, 4 => some #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 66, 69, 73]
  | 9, 5, 4 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 63, 67, 72, 78]
  | 9, 5, 5 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82]
  | 9, 6, 4 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 68, 74, 79]
  | 9, 6, 5 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 78, 83]
  | 9, 7, 4 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 76, 81]
  | 9, 7, 5 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 78, 85]
  | 9, 8, 4 => some #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 81, 84]
  | 10, 3, 3 => some #[0, 0, 1, 3, 5, 8, 12, 14, 17, 21, 25, 30, 36, 38, 42, 45, 50, 54, 60]
  | 10, 4, 4 => some #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 63, 67]
  | 10, 5, 4 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 63, 67, 72]
  | 10, 5, 5 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75]
  | 10, 6, 4 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 63, 68, 74]
  | 10, 6, 5 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 75]
  | 10, 6, 6 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 71, 78]
  | 10, 7, 4 => some #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 70, 74]
  | 11, 4, 4 => some #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 57, 61]
  | 11, 5, 4 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 55, 59, 64]
  | 11, 5, 5 => some #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69]
  | 11, 6, 4 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 57, 62, 67]
  | 11, 6, 6 => some #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71]
  | _, _, _ => none

private def dualExterior : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 86, 91]

private def exteriorCap (h q j : ℕ) : ℕ :=
  let sharp := RowChecks.uSmall (28 - h) j
  if q < h then
    match exteriorRow h j (min q j) with
    | some a => min sharp (a[28 - h]?.getD sharp)
    | none => sharp
  else if h == 7 && q == h && j == 5 then min sharp (dualExterior[21]?.getD sharp)
  else sharp

private def checkExterior (h j q : ℕ) : Bool :=
  match exteriorRow h j q with
  | none => true
  | some a => allCutsGen (fun m k bound => m ≤ 21 && RowChecks.wSmall m k ≤ bound)
      (28 - h) j q (23 - h) 19 a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem exterior_cuts_m28 :
    [7, 8, 9, 10, 11].all (fun h => (List.range (h + 1)).all fun j =>
      (List.range (j + 1)).all fun q => checkExterior h j q) = true ∧
    allCutsGen (fun m k bound => m ≤ 21 && RowChecks.wSmall m k ≤ bound) 21 5 5 14 21 dualExterior = true := by
  constructor <;> decide +kernel

private def checkStage (h : ℕ) (stage : Stage) : Bool :=
  let (q, lo, hi, e) := stage
  RowChecks.checkInterval RowChecks.uSmall RowChecks.wSmall
    RowChecks.exactSurplusCap2 (exteriorCap h q) 28 (if h == 7 && q == h then 8 else 6) h q lo hi e

/-- At size seven the row for a seven-coface is taken after complementing
the facets. It applies only when that coface actually exists. -/
def middleRowCeiling (h q j : ℕ) : ℕ :=
  (stages h).foldl (fun bound (qMax,lo,hi,cap) =>
    if q ≤ qMax ∧ lo ≤ j ∧ j ≤ hi ∧ (h ≠ 7 ∨ qMax ≠ 7 ∨ q = 7)
    then min bound cap else bound) (U_sharp tableU28 28 h)

/-- For every coface and exterior clique size, one applicable rectangle or the
whole-family recurrence supplies the necessary energy bound for either sign. -/
private def coveredSigns (h : ℕ) : Bool :=
  (List.range (h + 1)).all fun q =>
    (List.range (min h (28 - h))).all fun k =>
      let j := k + 1
      let e := middleRowCeiling h q j
      signBudget h q j e

theorem middle_signs_m28 : (List.range 8).all (fun i => coveredSigns (i + 10)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem middle_row_checks_m28 (h : ℕ) (lo : 7 ≤ h) (hi : h ≤ 17) :
    (stages h).all (checkStage h) = true := by
  interval_cases h <;> simp only [stages, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  all_goals repeat' apply And.intro
  all_goals unfold checkStage
  all_goals rw [RowChecks.surplus_eq_fast]
  all_goals decide +kernel

private def HasLeadingCenter (d : Fin 28 → ℝ) (cost : ℚ) : Prop :=
  ∃ p q t : ℝ, p+q+3*t = 33 ∧ 0 ≤ t ∧ 0 ≤ (p-q)*(d 0-p) ∧
    0 ≤ (q-t)*(d 0+d 1-p-q) ∧ p^2 + q^2 + 3*t^2 = (cost : ℝ)

private def HasTrailingCenter (d : Fin 28 → ℝ) (cost : ℚ) : Prop :=
  ∃ b l : ℝ, 22*b+l = 33 ∧ 0 < b ∧ 0 ≤ (l-b)*(-d 27-l) ∧ 22*b^2 + l^2 = (cost : ℝ)

private theorem single_leading_center {h : ℕ} {d : Fin 28 → ℝ}
    (large : 8 ≤ (h : ℝ)) (limit : (h : ℝ) ≤ 28) (first : (h : ℝ)-1 ≤ d 0) :
    HasLeadingCenter d (positiveCost h) := by
  refine ⟨h-1, (34-h)/4, (34-h)/4, by ring, by linarith,
    mul_nonneg (by linarith) (by linarith), by simp, ?_⟩
  push_cast [positiveCost]
  ring

private theorem pair_leading_center {h j : ℕ} {d : Fin 28 → ℝ}
    (size : (j : ℝ) ≤ h) (bind : 38 ≤ (h : ℝ)+4*j) (limit : (h : ℝ)+j ≤ 28)
    (first : (h : ℝ)-1 ≤ d 0) (both : (h : ℝ)-1+((j : ℝ)-1) ≤ d 0 + d 1) :
    HasLeadingCenter d (pairCost h j) := by
  refine ⟨h-1, j-1, (35-h-j)/3, by ring, by linarith,
    mul_nonneg (by linarith) (by linarith), mul_nonneg (by linarith) (by linarith), ?_⟩
  push_cast [pairCost]
  ring

private theorem negative_trailing_center {q : ℕ} {d : Fin 28 → ℝ}
    (small : 3 ≤ (q : ℝ)) (limit : (q : ℝ) ≤ 28) (last : d 27 ≤ -((q : ℝ)-1)) :
    HasTrailingCenter d (negativeCost q) := by
  refine ⟨(34-q)/22, q-1, by ring, by linarith, mul_nonneg (by linarith) (by linarith), ?_⟩
  push_cast [negativeCost]
  ring

/-- Positive stars, negative cofaces and disjoint exterior blocks realize
the supporting centers tested in the finite sign table. -/
theorem middle_clique_matrix {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (traceZero : A.trace = 0) {h q j e : ℕ} (large : 8 ≤ h) (hi : h ≤ 28)
    (qhi : q ≤ h) (jhi : j ≤ h) (energy : (A^2).trace ≤ 2*(e : ℝ))
    (coface : 3 ≤ q → ∃ (Q : Finset (Fin 28)) (u : Fin 28 → ℝ),
      Q.card = q ∧ AlanLewEngine.SignedCliqueBlock A Q (-1) u)
    (star : q < h → ∃ (C : Finset (Fin 28)) (s : Fin 28 → ℝ), C.card = h ∧
      AlanLewEngine.SignedCliqueBlock A C 1 s ∧ (3 ≤ j →
        ∃ (D : Finset (Fin 28)) (t : Fin 28 → ℝ), Disjoint C D ∧ D.card = j ∧
        (AlanLewEngine.SignedCliqueBlock A D 1 t ∨
          (j ≤ q ∧ AlanLewEngine.SignedCliqueBlock A D (-1) t))))
    (budget : signBudget h q j e = true) :
    (∑ i : Fin 5, orderedSpectrum hA (i.castAdd 23)) ≤ 33 := by
  let d := orderedSpectrum hA
  obtain ⟨tr, sqs⟩ := ordered_spectral_moments hA traceZero
  have close {p n : ℚ} (hp : HasLeadingCenter d p) (hn : HasTrailingCenter d n)
      (en : 2*(e : ℚ) ≤ p+n) : (∑ i : Fin 5, d (i.castAdd 23)) ≤ 33 := by
    obtain ⟨x,y,t,top,pos,hx,hy,tc⟩ := hp
    obtain ⟨b,l,bot,bpos,hl,bc⟩ := hn
    have er : (2 : ℝ)*e ≤ (p : ℝ) + n := by exact_mod_cast en
    apply high_spectral_center d x y t b b l top (by linarith) (by linarith) hx hy hl
      (by simp) (Or.inl rfl) tr
    linarith only [sqs,energy,er,tc,bc]
  have trailing : HasTrailingCenter d (if 3 ≤ q then negativeCost q else 1089/23) := by
    split_ifs with small
    · obtain ⟨Q,u,size,neg⟩ := coface small
      have last := (signed_clique_extremes hA (by omega : 0 < Q.card) neg).1
      rw [size, mul_neg_one] at last
      exact negative_trailing_center (by exact_mod_cast small) (by exact_mod_cast qhi.trans hi) last
    · exact ⟨33/23, 33/23, by norm_num, by norm_num, by simp, by norm_num⟩
  simp only [signBudget, withinEnergy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at budget
  rcases budget with ⟨_,cap⟩ | ⟨qsmall, rest⟩
  · exact close ⟨33/5,33/5,33/5, by norm_num, by norm_num, by simp, by simp, by norm_num⟩ trailing cap
  obtain ⟨C,s,hc,positive,exterior⟩ := star qsmall
  have cpos : 0 < C.card := by omega
  have lead := (signed_clique_extremes hA cpos positive).2
  rw [hc, mul_one] at lead
  have single := single_leading_center (by exact_mod_cast large) (by exact_mod_cast hi) lead
  rcases rest with cap | ⟨⟨⟨⟨jlarge,bind⟩,fit⟩,pair⟩,mixed⟩
  · exact close single trailing cap
  obtain ⟨D,t,disjoint,hd,plus | ⟨jle,minus⟩⟩ := exterior jlarge
  · have both := positive_clique_pair hA cpos (by omega : 0 < D.card) disjoint positive plus
    rw [hc,hd] at both
    exact close (pair_leading_center (by exact_mod_cast jhi) (by exact_mod_cast bind)
      (by exact_mod_cast fit) lead both) trailing pair
  · have last := (signed_clique_extremes hA (by omega : 0 < D.card) minus).1
    rw [hd,mul_neg_one] at last
    exact close single
      (negative_trailing_center (by exact_mod_cast jlarge) (by exact_mod_cast jhi.trans hi) last)
      (mixed.resolve_left (not_lt.mpr jle))


/-! ## Ridge multiplicities in the middle cases -/

open Finset

section Rooted
variable {α : Type*} [DecidableEq α]

private def joinSets : List (Finset α) → Finset α
  | [] => ∅
  | s :: xs => s ∪ joinSets xs

private def pairOverlap : List (Finset α) → ℕ
  | [] => 0
  | s :: xs => (xs.map fun t => (s ∩ t).card).sum + pairOverlap xs

private theorem card_inter_join (s : Finset α) (xs : List (Finset α)) :
    (s ∩ joinSets xs).card ≤ (xs.map fun t => (s ∩ t).card).sum := by
  induction xs with
  | nil => simp [joinSets]
  | cons x xs ih =>
    simp only [joinSets, inter_union_distrib_left, List.map_cons, List.sum_cons]
    exact (card_union_le ..).trans (Nat.add_le_add_left ih _)

private theorem overlap_budget (xs : List (Finset α)) :
    (xs.map card).sum ≤ (joinSets xs).card + pairOverlap xs := by
  induction xs with
  | nil => simp [joinSets, pairOverlap]
  | cons s xs ih =>
    have hu := card_union_add_card_inter s (joinSets xs)
    have hi := card_inter_join s xs
    simp only [joinSets, pairOverlap, List.map_cons, List.sum_cons]
    omega

private theorem le_one_common_facet {r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r + 1) {u v : Finset α}
    (hu : u.card = r) (hv : v.card = r) (ne : u ≠ v) :
    ((F.filter (u ⊆ ·)) ∩ (F.filter (v ⊆ ·))).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro f g hf hg
  obtain ⟨⟨hfF, huf⟩, _, hvf⟩ := (by simpa only [mem_inter, mem_filter] using hf)
  obtain ⟨⟨hgF, hug⟩, _, hvg⟩ := (by simpa only [mem_inter, mem_filter] using hg)
  have hgt : r < (u ∪ v).card := by
    have : u ≠ u ∪ v := by
      intro eq
      have hsub : v ⊆ u := eq ▸ subset_union_right
      exact ne (eq_of_subset_of_card_le hsub (by omega)).symm
    have h := card_lt_card (ssubset_of_subset_of_ne subset_union_left this)
    omega
  exact (eq_of_subset_of_card_le (union_subset huf hvf) (by rw [uniform _ hfF]; omega)).symm.trans
    (eq_of_subset_of_card_le (union_subset hug hvg) (by rw [uniform _ hgF]; omega))

private def outside (F : Finset (Finset α)) (R X : Finset α) :=
  F.filter fun f => X ⊆ f ∧ ¬ R ⊆ f

private theorem split_star {r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r + 1) {R X : Finset α}
    (root : R.card = r) (center : X.card = r) (ne : R ≠ X) :
    (F.filter (X ⊆ ·)).card ≤ (outside F R X).card + 1 := by
  have part := card_filter_add_card_filter_not (s := F.filter (X ⊆ ·)) (R ⊆ ·)
  have ident : (F.filter (X ⊆ ·)).filter (R ⊆ ·) = F.filter (R ⊆ ·) ∩ F.filter (X ⊆ ·) := by
    ext; simp [and_left_comm, and_comm]
  have out : (F.filter (X ⊆ ·)).filter (fun f => ¬ R ⊆ f) = outside F R X := by
    ext; simp [outside, and_assoc]
  rw [ident, out] at part
  have := le_one_common_facet uniform root center ne
  omega

/-- Two neighbours of a central ridge with different omission labels have
no common exterior facet. Their two erased copies already cover the ridge. -/
private theorem pair_outside {r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r + 1) {R X Y : Finset α}
    {x y : α} (hx : R.erase x ⊆ X) (hy : R.erase y ⊆ Y)
    (hX : X.card = r) (hY : Y.card = r) (ne : X ≠ Y) :
    ((outside F R X) ∩ (outside F R Y)).card ≤ if x = y then 1 else 0 := by
  split
  · apply le_trans _ (le_one_common_facet uniform hX hY ne)
    apply card_le_card
    intro f hf
    simp only [outside, mem_inter, mem_filter] at hf ⊢
    exact ⟨⟨hf.1.1,hf.1.2.1⟩,hf.2.1,hf.2.2.1⟩
  · rename_i hxy
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨⟨_, hxf, hnf⟩, _, hyf, _⟩ := (by simpa only [outside, mem_inter, mem_filter] using hf)
    apply hnf
    intro a ha
    by_cases he : a = x
    · exact hyf (hy (mem_erase.mpr ⟨fun h => hxy (he.symm.trans h), ha⟩))
    · exact hxf (hx (mem_erase.mpr ⟨he,ha⟩))

/-- The excess in the degree sum of neighbouring stars is paid by pairwise
intersections, together with at most one root facet per neighbour. -/
theorem rooted_star_union_budget {r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r+1) (R : Finset α) (root : R.card = r)
    (xs : List (Finset α)) (neighbors : ∀ X ∈ xs, X.card = r ∧ R ≠ X) :
    let g := F.filter (R ⊆ ·)
    let os := xs.map (outside F R)
    g.card + (xs.map fun X => (F.filter (X ⊆ ·)).card).sum ≤
      (g ∪ joinSets os).card + xs.length + pairOverlap os := by
  intro g os
  have disj : Disjoint g (joinSets os) := by
    dsimp [g, os]
    induction xs with
    | nil => simp [joinSets]
    | cons x xs ih =>
      simp only [List.map_cons, joinSets, disjoint_union_right]
      refine ⟨disjoint_left.mpr (fun f hf h => (mem_filter.mp h).2.2 (mem_filter.mp hf).2), ?_⟩
      exact ih fun z hz => neighbors z (List.mem_cons_of_mem x hz)
  have split : (xs.map fun X => (F.filter (X ⊆ ·)).card).sum ≤
      (os.map card).sum + xs.length := by
    clear disj
    dsimp [os]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have ⟨hc,ne⟩ := neighbors x (List.mem_cons_self ..)
      have hd := split_star uniform root hc ne
      have ht := ih (fun z hz => neighbors z (List.mem_cons_of_mem x hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  rw [card_union_of_disjoint disj]
  have := overlap_budget os
  omega


private theorem map_sum_bound {β : Type*} (xs : List β) (f g : β → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun z hz => h z (List.mem_cons_of_mem x hz))

private def collisions : List α → ℕ
  | [] => 0
  | a :: as => as.count a + collisions as

private theorem pair_label_bound {r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r+1) {R : Finset α}
    (xs : List (α × Finset α)) (sep : xs.Pairwise (fun a b => a.2 ≠ b.2))
    (hs : ∀ x ∈ xs, R.erase x.1 ⊆ x.2 ∧ x.2.card = r) :
    pairOverlap (xs.map (fun p => outside F R p.2)) ≤ collisions (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [pairOverlap, collisions]
  | cons a xs ih =>
    obtain ⟨ne, pw⟩ := List.pairwise_cons.mp sep
    obtain ⟨hc,ha⟩ := hs a (List.mem_cons_self ..)
    have tail x hx := hs x (List.mem_cons_of_mem a hx)
    have ib := ih pw tail
    have hb := map_sum_bound xs (fun b => ((outside F R a.2) ∩ (outside F R b.2)).card)
      (fun b => if a.1 = b.1 then 1 else 0) (fun b hb => pair_outside uniform hc (tail b hb).1 ha (tail b hb).2 (ne b hb))
    have cnt : (xs.map fun b => if a.1 = b.1 then 1 else 0).sum = (xs.map Prod.fst).count a.1 := by
      clear ib hb tail sep hs ne pw ih
      induction xs with
      | nil => simp
      | cons b xs ih =>
        simp only [List.map_cons, List.sum_cons, List.count_cons]
        rw [ih]
        by_cases hh : a.1 = b.1
        · rw [hh]; simp [Nat.add_comm]
        · simp [hh, Ne.symm hh]
    simp only [List.map_cons, pairOverlap, collisions]
    rw [← cnt]
    apply Nat.add_le_add _ ib
    simpa only [List.map_map, Function.comp_def] using hb

private theorem mem_joinSets (x : α) : ∀ ys : List (Finset α),
    x ∈ joinSets ys ↔ ∃ s ∈ ys, x ∈ s
  | [] => by simp [joinSets]
  | s :: ss => by simp [joinSets, mem_joinSets x ss]

/-- Sum the stars meeting a central ridge. Two of their exterior supports
overlap only when they omit the same root vertex. Their union still contains
every root vertex except the listed omissions. The support-width bound then
limits its size. -/
theorem rooted_degree_sum_m28 {r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r+1) {R : Finset α} (root : R.card = r)
    (width : ∀ T ⊆ R, (F.filter (T ⊆ ·)).card ≤ 28 - T.card)
    (xs : List (α × Finset α)) (sep : xs.Pairwise (fun a b => a.2 ≠ b.2))
    (hs : ∀ x ∈ xs, R.erase x.1 ⊆ x.2 ∧ x.2.card = r ∧ R ≠ x.2) :
    let labels := xs.map Prod.fst
    (F.filter (R ⊆ ·)).card + (xs.map fun p => (F.filter (p.2 ⊆ ·)).card).sum ≤
      28 - (r - labels.toFinset.card) + xs.length + collisions labels := by
  intro labels
  let T := R \ labels.toFinset
  have contained : F.filter (R ⊆ ·) ∪ joinSets (xs.map fun p => outside F R p.2) ⊆ F.filter (T ⊆ ·) := by
    intro f hf
    rcases mem_union.mp hf with main | ext
    · exact mem_filter.mpr ⟨(mem_filter.mp main).1, sdiff_subset.trans (mem_filter.mp main).2⟩
    · obtain ⟨s, hs', hf'⟩ := (mem_joinSets f _).mp ext
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs'
      obtain ⟨hfF,hpf,_⟩ := mem_filter.mp hf'
      refine mem_filter.mpr ⟨hfF, fun x hx => hpf ((hs p hp).1 ?_)⟩
      have hne : x ≠ p.1 := fun eq => (mem_sdiff.mp hx).2
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,eq.symm⟩))
      exact mem_erase.mpr ⟨hne,(mem_sdiff.mp hx).1⟩
  have width' := (card_le_card contained).trans (width T sdiff_subset)
  have size := card_le_card_sdiff_add_card (s := R) (t := labels.toFinset)
  have occupied : (F.filter (R ⊆ ·) ∪ joinSets (xs.map fun p => outside F R p.2)).card ≤
      28 - (r - labels.toFinset.card) := by
    change (R \ labels.toFinset).card + labels.toFinset.card ≥ R.card at size
    dsimp [T] at width'
    omega
  have h := rooted_star_union_budget uniform R root (xs.map Prod.snd) (by
    intro X hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (hs p hp).2)
  simp only [List.map_map, Function.comp_def, List.length_map] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add_right occupied _)
    (pair_label_bound uniform xs sep (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)))


/-- Adding a repeated omission label costs at most one collision for each
older label. A fresh label increases the number of labels by one. -/
private theorem label_budget (xs : List α) :
    xs.toFinset.card + collisions xs ≤ xs.length.choose 2 + 1 := by
  induction xs with
  | nil => simp [collisions]
  | cons x xs ih =>
    cases xs with
    | nil => simp [collisions]
    | cons y ys =>
      let zs := y :: ys
      change (x :: zs).toFinset.card + collisions (x :: zs) ≤ (zs.length + 1).choose 2 + 1
      have h := List.count_le_length (a := x) (l := zs)
      have len : 1 ≤ zs.length := by simp [zs]
      change zs.toFinset.card + collisions zs ≤ zs.length.choose 2 + 1 at ih
      simp only [List.toFinset_cons, collisions, Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]
      by_cases hx : x ∈ zs
      · rw [insert_eq_of_mem (List.mem_toFinset.mpr hx)]
        omega
      · rw [card_insert_of_notMem (by simpa using hx), List.count_eq_zero.mpr hx]
        omega

/-- Three or four neighbouring high-degree ridges obey strong absolute degree
bounds in dimension at least six. This is the estimate used when deleting the
main star lowers the exterior clique number. -/
theorem rooted_multiplicities_m28 {r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r+1) {R : Finset α} (root : R.card = r) (hr : 6 ≤ r)
    (width : ∀ T ⊆ R, (F.filter (T ⊆ ·)).card ≤ 28 - T.card)
    (xs : List (α × Finset α)) (sep : xs.Pairwise (fun a b => a.2 ≠ b.2))
    (hs : ∀ x ∈ xs, R.erase x.1 ⊆ x.2 ∧ x.2.card = r ∧ R ≠ x.2) :
    let total := (F.filter (R ⊆ ·)).card + (xs.map fun p => (F.filter (p.2 ⊆ ·)).card).sum
    (xs.length = 2 → total ≤ 26) ∧ (xs.length = 3 → total ≤ 29) ∧
      (xs.length = 4 → total ≤ 33) := by
  intro total
  have ht := rooted_degree_sum_m28 uniform root width xs sep hs
  have lb := label_budget (xs.map Prod.fst)
  rw [List.length_map] at lb
  change (F.filter (R ⊆ ·)).card + (xs.map fun p => (F.filter (p.2 ⊆ ·)).card).sum ≤ _ at ht
  dsimp only [total]
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩ <;>
    rw [he] at ht lb <;> norm_num [Nat.choose] at lb <;> omega


/-- A ridge whose degree exceeds the exterior clique bound must meet the
root star in a facet. Equal-sized ridges in one facet differ in one vertex. -/
private theorem neighboring_omission {r j : ℕ} {R X : Finset α} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r+1) (hR : R.card = r) (hX : X.card = r)
    (ne : R ≠ X) (outsideCap : (outside F R X).card ≤ j)
    (high : j < (F.filter (X ⊆ ·)).card) : ∃ x, R.erase x ⊆ X := by
  have hn : ¬ (F.filter (X ⊆ ·)) ⊆ outside F R X := fun sub => by
    have := card_le_card sub
    omega
  obtain ⟨f, hf, hout⟩ := not_subset.mp hn
  obtain ⟨hfF, hxf⟩ := mem_filter.mp hf
  have hr : R ⊆ f := by
    by_contra h
    exact hout (mem_filter.mpr ⟨hfF,hxf,h⟩)
  have hnot : ¬ R ⊆ X := fun h => ne (eq_of_subset_of_card_le h (by omega))
  obtain ⟨x,hxr,hxX⟩ := not_subset.mp hnot
  have he : insert x X = f := eq_of_subset_of_card_le (insert_subset (hr hxr) hxf)
    (by rw [card_insert_of_notMem hxX, uniform _ hfF, hX])
  refine ⟨x, fun y hy => ?_⟩
  have hmem : y ∈ insert x X := he ▸ hr (mem_erase.mp hy).2
  exact (mem_insert.mp hmem).resolve_left (mem_erase.mp hy).1

/-- State the neighbouring-star bounds directly on the ridges of the family.
A clique bound on the family outside the main star supplies the omission labels. -/
theorem exterior_high_star_sums_m28 {r j : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r+1) {R : Finset α} (root : R.card = r) (hr : 6 ≤ r)
    (width : ∀ T ⊆ R, (F.filter (T ⊆ ·)).card ≤ 28 - T.card)
    (xs : List (Finset α)) (distinct : xs.Nodup)
    (high : ∀ X ∈ xs, X.card = r ∧ R ≠ X ∧
      (F.filter (fun f => X ⊆ f ∧ ¬ R ⊆ f)).card ≤ j ∧ j < (F.filter (X ⊆ ·)).card) :
    let total := (F.filter (R ⊆ ·)).card + (xs.map fun X => (F.filter (X ⊆ ·)).card).sum
    (xs.length = 2 → total ≤ 26) ∧ (xs.length = 3 → total ≤ 29) ∧
      (xs.length = 4 → total ≤ 33) := by
  classical
  have labels X (hx : X ∈ xs) : ∃ x, R.erase x ⊆ X := by
    obtain ⟨rk,ne,cap,deg⟩ := high X hx
    exact neighboring_omission uniform root rk ne cap deg
  let ps := xs.attach.map fun X => ((labels X.1 X.2).choose,X.1)
  have centers : ps.map Prod.snd = xs := by simp [ps, Function.comp_def]
  have sep : ps.Pairwise (fun a b => a.2 ≠ b.2) := by
    have hd : (ps.map Prod.snd).Nodup := centers ▸ distinct
    exact List.pairwise_map.mp hd
  have sz : ps.length = xs.length := by simp [ps]
  have h := rooted_multiplicities_m28 uniform root hr width ps sep (by
    intro p hp
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(labels X.1 X.2).choose_spec,(high X.1 X.2).1,(high X.1 X.2).2.1⟩)
  rw [sz] at h
  have eqsum : (ps.map fun p => (F.filter (p.2 ⊆ ·)).card) =
      xs.map fun X => (F.filter (X ⊆ ·)).card := by
    calc
      _ = (ps.map Prod.snd).map (fun X => (F.filter (X ⊆ ·)).card) :=
        (List.map_map (f := Prod.snd) (g := fun X => (F.filter (X ⊆ ·)).card) ..).symm
      _ = _ := by rw [centers]
  simpa only [eqsum] using h

end Rooted

section DisjointStars
variable {α : Type*} [DecidableEq α]

private def ridgeStar (F : Finset (Finset α)) (S : Finset α) := F.filter (S ⊆ ·)

/-- Grow one incidence component. Every attached ridge meets an earlier ridge
    inside a uniform facet, so adjoining it loses at most one common vertex. -/
private theorem ridge_component {n r : ℕ} {F : Finset (Finset α)}
    (R : Fin n → Finset α) (dim : ∀ i, (R i).card = r) (uniform : ∀ f ∈ F, f.card = r+1)
    (T : Finset (Fin n)) (ne : T.Nonempty) (C : Finset α)
    (core : ∀ i ∈ T, C ⊆ R i) (width : r+1 ≤ C.card + T.card) :
    ∃ (U : Finset (Fin n)) (D : Finset α), U.Nonempty ∧ (∀ i ∈ U, D ⊆ R i) ∧
      r+1 ≤ D.card + U.card ∧
      ∀ i ∈ U, ∀ j ∉ U, Disjoint (ridgeStar F (R i)) (ridgeStar F (R j)) := by
  classical
  by_cases done' : ∀ i ∈ T, ∀ j ∉ T, Disjoint (ridgeStar F (R i)) (ridgeStar F (R j))
  · exact ⟨T,C,ne,core,width,done'⟩
  push Not at done'
  obtain ⟨i, hi, j, hj, touch⟩ := done'
  obtain ⟨f, hf, hg⟩ := not_disjoint_iff.mp touch
  have incl : C \ R j ⊆ f \ R j :=
    fun a ha => mem_sdiff.mpr ⟨(mem_filter.mp hf).2 (core i hi (mem_sdiff.mp ha).1), (mem_sdiff.mp ha).2⟩
  have cost := card_le_card incl
  rw [card_sdiff_of_subset (mem_filter.mp hg).2,uniform _ (mem_filter.mp hf).1,dim j] at cost
  have hsize := card_sdiff_add_card_inter C (R j)
  exact ridge_component R dim uniform (insert j T) (insert_nonempty ..) (C ∩ R j)
    (fun k hk => (mem_insert.mp hk).elim (fun e => e ▸ inter_subset_right)
      (fun hin => inter_subset_left.trans (core k hin)))
    (by rw [card_insert_of_notMem hj]; omega)
termination_by n - T.card
decreasing_by
  have h := card_le_univ (insert j T)
  rw [card_insert_of_notMem hj,Fintype.card_fin] at h
  rw [card_insert_of_notMem hj]
  omega

private def pairAllowance {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (i j : ι) (xs : List ι) : ℕ :=
  match xs with
  | [] => 0
  | a :: tail => (tail.filter (fun b =>
      (a ∈ C ↔ b ∈ C) ∧ ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i))).length +
      pairAllowance C i j tail

private theorem overlap_allowance {n r : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ f ∈ F, f.card = r+1) (R : Fin n ↪ Finset α) (dim : ∀ i, (R i).card = r)
    (C : Finset (Fin n)) (i j : Fin n) (disj : Disjoint (ridgeStar F (R i)) (ridgeStar F (R j)))
    (separate : ∀ a ∈ C, ∀ b ∉ C, Disjoint (ridgeStar F (R a)) (ridgeStar F (R b)))
    (xs : List (Fin n)) (nodup : xs.Nodup) :
    pairOverlap (xs.map fun k => ridgeStar F (R k)) ≤ pairAllowance C i j xs := by
  classical
  induction xs with
  | nil => simp [pairOverlap,pairAllowance]
  | cons a tail ih =>
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nodup
    have rest := ih nd
    let good (b : Fin n) : Prop := (a ∈ C ↔ b ∈ C) ∧ ¬(a=i ∧ b=j) ∧ ¬(a=j ∧ b=i)
    have localBound (b : Fin n) (hb : b ∈ tail) :
        ((ridgeStar F (R a)) ∩ (ridgeStar F (R b))).card ≤ if good b then 1 else 0 := by
      split
      · exact le_one_common_facet uniform (dim a) (dim b)
          (fun e => na (R.injective e ▸ hb))
      · rename_i no
        have dz : Disjoint (ridgeStar F (R a)) (ridgeStar F (R b)) := by
          by_cases ab : a = i ∧ b = j
          · simpa [ab.1,ab.2] using disj
          by_cases ba : a = j ∧ b = i
          · simpa [ba.1,ba.2] using disj.symm
          by_cases ac : a ∈ C <;> by_cases bc : b ∈ C
          · exact (no ⟨by simp [ac,bc],ab,ba⟩).elim
          · exact separate a ac b bc
          · exact (separate b bc a ac).symm
          · exact (no ⟨by simp [ac,bc],ab,ba⟩).elim
        simp [Finset.disjoint_iff_inter_eq_empty.mp dz]
    have sum := map_sum_bound tail _ _ localBound
    have cnt : (tail.map fun b => if good b then 1 else 0).sum = (tail.filter good).length := by
      clear sum rest localBound nd na nodup ih
      induction tail with
      | nil => simp
      | cons b bs ih => by_cases h : good b <;> simp [h,ih,Nat.add_comm]
    simp only [List.map_cons,pairOverlap,pairAllowance,List.map_map]
    rw [cnt] at sum
    exact Nat.add_le_add sum rest

/-- A group of incident ridges with a common vertex core occupies at most
    the number of facets permitted by the width inequality. For a disconnected
    group, only pairs within its components can overlap. -/
private theorem disjoint_ridge_degree_budget {n r : ℕ} {F : Finset (Finset α)}
    (m : F.card = 28) (hr : 6 ≤ r) (uniform : ∀ f ∈ F, f.card = r+1)
    (width : ∀ D : Finset α, (F.filter (D ⊆ ·)).card ≤ 28 - D.card)
    (R : Fin n ↪ Finset α) (dim : ∀ i, (R i).card = r)
    (i j : Fin n) (disj : Disjoint (ridgeStar F (R i)) (ridgeStar F (R j))) :
    let rows := (List.finRange n).map fun k => ridgeStar F (R k)
    ∃ C : Finset (Fin n), C.Nonempty ∧
      (rows.map card).sum ≤ (joinSets rows).card + pairAllowance C i j (List.finRange n) ∧
      (joinSets rows).card ≤ 28 ∧ (C = univ → (joinSets rows).card ≤ 21+n) := by
  intro rows
  obtain ⟨C,D,ne,held,len,cut⟩ := ridge_component R dim uniform {i} (singleton_nonempty i) (R i)
    (by simp) (by simp [dim])
  refine ⟨C,ne,(overlap_budget rows).trans (Nat.add_le_add_left
    (overlap_allowance uniform R dim C i j disj cut _ (List.nodup_finRange n)) _),?_,?_⟩
  · rw [← m]
    apply card_le_card
    intro f hf
    obtain ⟨z, hz, hzf⟩ := (mem_joinSets f _).mp hf
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
    exact (mem_filter.mp hzf).1
  · intro hc
    have cap : joinSets rows ⊆ F.filter (D ⊆ ·) := by
      intro f hf
      obtain ⟨z, hz, hzf⟩ := (mem_joinSets f _).mp hf
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hzf).1,(held k (hc ▸ mem_univ _)).trans (mem_filter.mp hzf).2⟩
    have h := (card_le_card cap).trans (width D)
    simp [hc] at len
    omega

private theorem joined_subset {n : ℕ} (F : Finset (Finset α)) (R : Fin n → Finset α) :
    joinSets ((List.finRange n).map fun i => ridgeStar F (R i)) ⊆ F := by
  intro f hf
  obtain ⟨z,hz,hfz⟩ := (mem_joinSets f _).mp hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact (mem_filter.mp hfz).1

/-- Four ridges, including a disjoint pair of stars, have total degree
    at most 31 in a reduced 28-facet family. -/
theorem four_ridges_disjoint_pair_m28 {r : ℕ} {F : Finset (Finset α)}
    (m : F.card = 28) (hr : 6 ≤ r) (uniform : ∀ f ∈ F, f.card = r+1)
    (width : ∀ D : Finset α, (F.filter (D ⊆ ·)).card ≤ 28 - D.card)
    (R : Fin 4 ↪ Finset α) (dim : ∀ i, (R i).card = r)
    (disj : Disjoint (ridgeStar F (R 0)) (ridgeStar F (R 1))) :
    ((List.finRange 4).map fun i => (ridgeStar F (R i)).card).sum ≤ 31 := by
  obtain ⟨C,ne,total,size,connected⟩ := disjoint_ridge_degree_budget m hr uniform width R dim 0 1 disj
  simp only [List.map_map, Function.comp_def] at total
  have check : ∀ C : Finset (Fin 4), C.Nonempty →
      pairAllowance C 0 1 (List.finRange 4) ≤ if C = univ then 5 else 3 := by decide +kernel
  have h := check C ne
  by_cases whole : C = univ
  · rw [ite_eq_left whole] at h
    have := connected whole
    omega
  · rw [ite_eq_right whole] at h
    omega

/-- Five ridges, including a disjoint pair of stars, have total degree
    at most 35 in a reduced 28-facet family. -/
theorem five_ridges_disjoint_pair_m28 {r : ℕ} {F : Finset (Finset α)}
    (m : F.card = 28) (hr : 6 ≤ r) (uniform : ∀ f ∈ F, f.card = r+1)
    (width : ∀ D : Finset α, (F.filter (D ⊆ ·)).card ≤ 28 - D.card)
    (R : Fin 5 ↪ Finset α) (dim : ∀ i, (R i).card = r)
    (disj : Disjoint (ridgeStar F (R 0)) (ridgeStar F (R 1))) :
    ((List.finRange 5).map fun i => (ridgeStar F (R i)).card).sum ≤ 35 := by
  obtain ⟨C,ne,total,size,connected⟩ := disjoint_ridge_degree_budget m hr uniform width R dim 0 1 disj
  simp only [List.map_map, Function.comp_def] at total
  have check : ∀ C : Finset (Fin 5), C.Nonempty →
      pairAllowance C 0 1 (List.finRange 5) ≤ if C = univ then 9 else 6 := by decide +kernel
  have h := check C ne
  by_cases whole : C = univ
  · rw [ite_eq_left whole] at h
    have := connected whole
    omega
  · rw [ite_eq_right whole] at h
    omega

/-- If four ridges including two disjoint stars have combined degree 31,
    their stars cover all 28 facets. Each other ridge can meet each of
    those stars in at most one facet. -/
theorem fifth_ridge_degree_m28 {r : ℕ} {F : Finset (Finset α)}
    (m : F.card = 28) (hr : 6 ≤ r) (uniform : ∀ f ∈ F, f.card = r+1)
    (width : ∀ D : Finset α, (F.filter (D ⊆ ·)).card ≤ 28 - D.card)
    (R : Fin 4 ↪ Finset α) (dim : ∀ i, (R i).card = r)
    (disj : Disjoint (ridgeStar F (R 0)) (ridgeStar F (R 1)))
    (large : 31 ≤ ((List.finRange 4).map fun i => (ridgeStar F (R i)).card).sum)
    (X : Finset α) (dimX : X.card = r) (fresh : ∀ i, X ≠ R i) : (ridgeStar F X).card ≤ 4 := by
  let rows := (List.finRange 4).map fun i => ridgeStar F (R i)
  obtain ⟨C,ne,total,size,connected⟩ := disjoint_ridge_degree_budget m hr uniform width R dim 0 1 disj
  simp only [List.map_map,Function.comp_def] at total
  have check : ∀ C : Finset (Fin 4), C.Nonempty →
      pairAllowance C 0 1 (List.finRange 4) ≤ if C = univ then 5 else 3 := by decide +kernel
  have h := check C ne
  have full : 28 ≤ (joinSets rows).card := by
    change _ ≤ (joinSets rows).card + _ at total
    change C = univ → (joinSets rows).card ≤ _ at connected
    by_cases whole : C = univ
    · rw [ite_eq_left whole] at h
      have := connected whole
      omega
    · rw [ite_eq_right whole] at h
      omega
  have same : joinSets rows = F := eq_of_subset_of_card_le (joined_subset F R) (by omega)
  have inc : ridgeStar F X ⊆ joinSets rows := same ▸ filter_subset ..
  have apart := card_inter_join (ridgeStar F X) rows
  rw [inter_eq_left.mpr inc] at apart
  have bound := map_sum_bound (List.finRange 4)
    (fun i => ((ridgeStar F X) ∩ (ridgeStar F (R i))).card) (fun _ => 1)
    (fun i _ => le_one_common_facet uniform dimX (dim i) (fresh i))
  simp only [rows,List.map_map,Function.comp_def] at apart
  exact apart.trans (bound.trans (by decide))

end DisjointStars


/-- Degree classes still available after reserving the distinguished star. -/
def classes (h j : ℕ) : List ℕ :=
  ((List.range (min h (j + 1) - 2)).map (· + 3)).reverse

def ridgeDegrees (ds : List ℕ) (count : ℕ → ℕ) : List ℕ :=
  ds.flatMap fun d => List.replicate (count d) d

def ridgeCost (ds : List ℕ) (count : ℕ → ℕ) : ℕ :=
  (ds.map fun d => count d * d.choose 2).sum

/-- Enumerate ridge multiplicities within an edge budget. Unused edges may all
come from degree-two ridges and therefore add no positive triangles. -/
private def allRidgeProfiles (P : List ℕ → ℕ → Bool) :
    List ℕ → ℕ → List ℕ → Bool
  | [], budget, seen => P seen budget
  | d :: ds, budget, seen =>
      (List.range (budget / d.choose 2 + 1)).all fun n =>
        allRidgeProfiles P ds (budget - n * d.choose 2) (seen ++ List.replicate n d)

private theorem allRidgeProfiles_sound (P : List ℕ → ℕ → Bool)
    (count : ℕ → ℕ) (ds : List ℕ) (pos : ∀ d ∈ ds, 0 < d.choose 2)
    (budget : ℕ) (seen : List ℕ) (fits : ridgeCost ds count ≤ budget)
    (checked : allRidgeProfiles P ds budget seen = true) :
    P (seen ++ ridgeDegrees ds count) (budget - ridgeCost ds count) = true := by
  induction ds generalizing budget seen with
  | nil => simpa [ridgeDegrees, ridgeCost, allRidgeProfiles] using checked
  | cons d ds ih =>
    have hpos := pos d (List.mem_cons_self ..)
    simp only [ridgeCost, List.map_cons, List.sum_cons] at fits
    have hm : count d ≤ budget / d.choose 2 := (Nat.le_div_iff_mul_le hpos).2 (by omega)
    have hc := List.all_eq_true.mp checked (count d) (List.mem_range.mpr (by omega))
    have rest := ih (fun x hx => pos x (List.mem_cons_of_mem d hx))
      (budget - count d * d.choose 2) (seen ++ List.replicate (count d) d)
      (by simpa [ridgeCost] using (show (ds.map fun t => count t * t.choose 2).sum ≤
        budget - count d * d.choose 2 by omega)) hc
    simpa [ridgeDegrees, ridgeCost, Nat.sub_sub, List.append_assoc] using rest

/-- The marked pairs of a coface use disjoint exterior facets. The smallest
degrees give a lower bound for the exterior incidence cost of any set of marks. -/
private def markedBudget (q : ℕ) (degrees : List ℕ) (twos : ℕ) : Bool :=
  let marked := q.choose 2
  let need := marked - twos
  decide (need ≤ degrees.length ∧
    ((degrees.reverse.take need).map (· - 2)).sum ≤ 28 - q)

/-- Ridges are listed in descending order of degree, starting with the
distinguished star. Each prefix budget bounds the sum of its largest degrees. -/
def ridgeBudget (h q j : ℕ) (degrees : List ℕ) (twos : ℕ) : Bool :=
  let count7 := (degrees.filter (· ≥ 7)).length
  let count8 := (degrees.filter (· ≥ 8)).length
  (q < 5 || markedBudget q degrees twos) &&
    (h != 8 || j != 7 || (count8 ≤ 3 && (degrees.take 5).sum ≤ 36 && (degrees.take 6).sum ≤ 41)) &&
    (h != 8 || j != 8 || (2 ≤ count8 && (degrees.take 4).sum ≤ 31 && (degrees.take 5).sum ≤ 35 &&
      ((degrees.take 4).sum ≤ 30 || degrees[4]?.getD 0 ≤ 4))) &&
    (h != 7 || j > 6 || count7 ≤ 4) &&
    (h != 8 || j > 6 || count7 ≤ 4) &&
    (h != 9 || j > 6 || count7 ≤ 3)

def triangleCount (degrees : List ℕ) : ℕ := (degrees.map (·.choose 3)).sum

private def checkCubicProfile (h q j edges cap : ℕ) : Bool :=
  allRidgeProfiles (fun ds twos => triangleCount ds ≤ cap || !ridgeBudget h q j ds twos)
    (classes h j) (edges - h.choose 2) [h]

/-- This table gives the largest exterior clique size, the edge allowance,
and a ceiling on positive triangles for each cubic certificate. -/
def cubicProfiles : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(7,0,7,136,220), (7,4,7,136,224), (7,5,6,140,218), (7,5,7,139,221),
   (7,6,6,146,205), (7,6,7,143,217), (8,5,5,138,224), (8,5,7,137,227),
   (8,6,6,143,217), (8,6,7,140,228), (9,6,6,142,221), (8,4,8,136,223), (8,5,8,138,223)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem cubicProfiles_checked :
    cubicProfiles.all (fun (h,q,j,e,c) => checkCubicProfile h q j e c) = true := by
  simp only [cubicProfiles, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- The counted ridge profile has at most the indicated number of positive
triangles, conditional on the geometric degree and coface budgets. -/
theorem middle_positive_triangles_m28 {h q j edges cap : ℕ}
    (entry : (h,q,j,edges,cap) ∈ cubicProfiles) (count : ℕ → ℕ)
    (cost : ridgeCost (classes h j) count ≤ edges - h.choose 2)
    (budget : ridgeBudget h q j ([h] ++ ridgeDegrees (classes h j) count)
      (edges - h.choose 2 - ridgeCost (classes h j) count) = true) :
    triangleCount ([h] ++ ridgeDegrees (classes h j) count) ≤ cap := by
  have ok := List.all_eq_true.mp cubicProfiles_checked _ entry
  have pos : ∀ d ∈ classes h j, 0 < d.choose 2 := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    exact Nat.choose_pos (by omega)
  have covered := allRidgeProfiles_sound _ count _ pos _ _ cost ok
  change (decide (triangleCount _ ≤ cap) || !ridgeBudget _ _ _ _ _) = true at covered
  rw [budget] at covered
  simpa using covered

private theorem cubicProfiles_gap {h q j edges cap : ℕ}
    (entry : (h,q,j,edges,cap) ∈ cubicProfiles) :
    ∃ M : ℝ, 0 ≤ M ∧ 2 * edges - 30492 / 115 ≤ M ^ 2 ∧
      6 * ((cap : ℝ) - q.choose 3) ≤
        18112248 / 13225 - (M + 99 / 23) * (2 * edges - 30492 / 115) := by
  simp only [cubicProfiles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at entry
  rcases entry with e|e|e|e|e|e|e|e|e|e|e|e|e
  all_goals obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
  · exact ⟨2618/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨2618/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨3854/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨3585/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨5182/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨4567/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨3295/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨2976/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨4567/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨3854/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨4342/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩

  · exact ⟨2618/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩
  · exact ⟨3295/1000, by norm_num, by norm_num, by norm_num [Nat.choose]⟩

/-- Apply the cubic moment estimate to a counted ridge profile. All triangles
on a marked coface have negative sign. -/
theorem middle_cubic_matrix_m28 {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian)
    {h q j edges cap neg : ℕ} (entry : (h,q,j,edges,cap) ∈ cubicProfiles)
    (count : ℕ → ℕ) (cost : ridgeCost (classes h j) count ≤ edges - h.choose 2)
    (budget : ridgeBudget h q j ([h] ++ ridgeDegrees (classes h j) count)
      (edges - h.choose 2 - ridgeCost (classes h j) count) = true)
    (negative : q.choose 3 ≤ neg) (tr₁ : A.trace = 0)
    (tr₂ : (A ^ 2).trace ≤ 2 * edges)
    (tr₃ : (A ^ 3).trace = 6 *
      ((triangleCount ([h] ++ ridgeDegrees (classes h j) count) : ℝ) - neg)) :
    topFive hA ≤ 33 := by
  obtain ⟨M, nonneg, near, gap⟩ := cubicProfiles_gap entry
  apply cubic_matrix_m28 hA _ M _ nonneg near gap tr₁ tr₂
  rw [tr₃]
  gcongr
  · exact_mod_cast middle_positive_triangles_m28 entry count cost budget

section RidgePairs
variable {α : Type*} [DecidableEq α]

/-- For distinct added vertices the common facets gain one intersection
    vertex precisely when each extension belongs to the opposite ridge. -/
private theorem pair_inter_card {R S : Finset α} {x y : α}
    (hx : x ∉ R) (hy : y ∉ S) (hne : x ≠ y) :
    ((insert x R) ∩ (insert y S)).card =
      (R ∩ S).card + (if x ∈ S then 1 else 0) + (if y ∈ R then 1 else 0) := by
  have xr : x ∉ R ∩ S := fun h => hx (mem_inter.mp h).1
  have yr : y ∉ R ∩ S := fun h => hy (mem_inter.mp h).2
  have yins : y ∉ insert x (R ∩ S) := by simp [hne.symm, yr]
  by_cases xs : x ∈ S <;> by_cases yr' : y ∈ R <;>
    simp [hne.symm, xs, yr', xr, yr, yins,
      card_insert_of_notMem, Nat.add_comm]

/-- Outside the opposite ridges, crossing edges between two ridge stars
    can only match two equal extensions. -/
theorem star_cross_matching {r : ℕ} {R S : Finset α} {x y : α}
    (core : (R ∩ S).card < r) (hx : x ∉ R) (hy : y ∉ S)
    (xs : x ∉ S) (yr : y ∉ R) (adj : ((insert x R) ∩ (insert y S)).card = r) :
    x = y := by
  by_contra ne
  rw [pair_inter_card hx hy ne] at adj
  simp [xs, yr] at adj
  omega

/-- At ridge distance at least two, crossing edges are supported on the
    opposite-ridge differences. There are at most two such vertices per side
    at distance two, and at larger distance the support is empty. -/
theorem star_cross_support {r : ℕ} {R S : Finset α} {x y : α}
    (core : (R ∩ S).card + 2 ≤ r) (hx : x ∉ R) (hy : y ∉ S)
    (adj : ((insert x R) ∩ (insert y S)).card = r) :
    (R ∩ S).card + 2 = r ∧ x ∈ S \ R ∧ y ∈ R \ S := by
  by_cases ne : x = y
  · subst y
    rw [← insert_inter_distrib, card_insert_of_notMem (show x ∉ R ∩ S from
      fun h => hx (mem_inter.mp h).1)] at adj
    omega
  rw [pair_inter_card hx hy ne] at adj
  by_cases xs : x ∈ S <;> by_cases yr : y ∈ R <;> simp [xs, yr, hx, hy] at adj ⊢ <;> omega

/-- At ridge distance one, the cross pairs outside the common bridge form
    a matching. A disjoint choice of star facets can contain the bridge in
    at most one block. -/
theorem star_cross_after_bridge {r : ℕ} {R S : Finset α} {x y : α}
    (hr : R.card = r) (hs : S.card = r) (core : (R ∩ S).card + 1 = r)
    (hx : x ∉ R) (hy : y ∉ S) (xb : insert x R ≠ R ∪ S) (yb : insert y S ≠ R ∪ S)
    (adj : ((insert x R) ∩ (insert y S)).card = r) : x = y := by
  have size : (R ∪ S).card = r + 1 := by have := card_union_add_card_inter R S; omega
  apply star_cross_matching (by omega) hx hy _ _ adj
  · intro xs
    apply xb
    exact eq_of_subset_of_card_le (insert_subset (mem_union_right R xs) subset_union_left)
      (by rw [size, card_insert_of_notMem hx, hr])
  · intro yr
    apply yb
    exact eq_of_subset_of_card_le (insert_subset (mem_union_left S yr) subset_union_right)
      (by rw [size, card_insert_of_notMem hy, hs])

end RidgePairs

open Finset
open scoped RealInnerProductSpace

/-- Two signed clique indicators give a sum of two squares in the
    quadratic form on a coordinate subspace. -/
theorem two_squares_compression {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (w : ι → EuclideanSpace ℝ (Fin n)) (u v : ι → ℝ) (z d : ℝ) (hd : 0 < d)
    (orth : ∀ j k, ⟪w j, w k⟫ = if j = k then d else 0)
    (gram : ∀ j k, ⟪w j, A.toEuclideanLin (w k)⟫ - z * ⟪w j, w k⟫ =
      u j * u k + v j * v k) (i : Fin n) (hi : i.val < Fintype.card ι) :
    z ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) i := by
  classical
  let T : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun f => ∑ j, f j • w j
      map_add' := fun x y => by simp [add_smul, sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.smul_sum, mul_smul] }
  have coord (x : ι → ℝ) (k : ι) : ⟪T x, w k⟫ = x k * d := by
    change ⟪∑ j, x j • w j, w k⟫ = _
    simp [sum_inner, real_inner_smul_left, orth, mul_ite]
  apply lower_eigenvalue_of_subspace hA T _ _ i hi
  · intro x y h; ext k
    have h' := congrArg (fun b => ⟪b,w k⟫) h
    exact mul_right_cancel₀ (ne_of_gt hd) ((coord x k).symm.trans (h'.trans (coord y k)))
  · intro x
    rw [← real_inner_self_eq_norm_sq]
    have id : ⟪T x, A.toEuclideanLin (T x)⟫ - z * ⟪T x, T x⟫ =
        (∑ j, x j * u j)^2 + (∑ j, x j * v j)^2 := by
      change ⟪∑ j, x j • w j, A.toEuclideanLin (∑ j, x j • w j)⟫ -
        z * ⟪∑ j, x j • w j, ∑ j, x j • w j⟫ = _
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, sq, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro k _
      linear_combination x j * x k * gram k j
    nlinarith only [id, sq_nonneg (∑ j, x j * u j), sq_nonneg (∑ j, x j * v j)]

private theorem basis_entry' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ⟪EuclideanSpace.basisFun (Fin n) ℝ i, A.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ j)⟫ = A i j := by
  rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  change (A.mulVec (Pi.single j 1)) i = A i j
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- A signed partial matching between two positive cliques gives one
    nonnegative direction for each matched pair. -/
theorem two_stars_matched {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (f g : ι ↪ Fin n) (disj : ∀ j k, f j ≠ g k) (u v σ : ι → ℝ)
    (left : ∀ j k, A (f j) (f k) = u j * u k - if j = k then 1 else 0)
    (right : ∀ j k, A (g j) (g k) = v j * v k - if j = k then 1 else 0)
    (cross : ∀ j k, A (f j) (g k) = if j = k then σ j else 0)
    (unit : ∀ j, σ j ^ 2 = 1) (i : Fin n) (hi : i.val < Fintype.card ι) :
    0 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) i := by
  let E := EuclideanSpace.basisFun (Fin n) ℝ
  let w (j : ι) := E (f j) + σ j • E (g j)
  have rev (j k) : A (g j) (f k) = A (f k) (g j) := by simpa using (hA.apply (f k) (g j))
  apply two_squares_compression hA w u (fun j => σ j * v j) 0 2 (by norm_num) _ _ i hi
  · intro j k
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      E.inner_eq_ite, f.injective.eq_iff, g.injective.eq_iff, ite_eq_right (disj _ _),
      ite_eq_right (Ne.symm (disj _ _))]
    split_ifs with h
    · subst k; nlinarith only [unit j]
    · ring
  · intro j k
    simp only [w, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, zero_mul, sub_zero]
    simp only [E, basis_entry' A]
    rw [left, right, rev, cross, cross]
    by_cases h : j = k
    · subst k; simp; linear_combination unit j
    · simp [h, Ne.symm h]; ring

/-- On a union of two positive subcliques with no crossing edges, the
    shifted adjacency form is a sum of the two squared signed coordinate sums. -/
theorem two_stars_uncoupled {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (f : ι ↪ Fin n) (side : ι → Bool) (s : ι → ℝ)
    (within : ∀ j k, side j = side k →
      A (f j) (f k) = s j * s k - if j = k then 1 else 0)
    (cross : ∀ j k, side j ≠ side k → A (f j) (f k) = 0)
    (i : Fin n) (hi : i.val < Fintype.card ι) :
    -1 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) i := by
  let E := EuclideanSpace.basisFun (Fin n) ℝ
  apply two_squares_compression hA (fun j => E (f j))
    (fun j => if side j then s j else 0) (fun j => if side j then 0 else s j)
    (-1) 1 (by norm_num) _ _ i hi
  · intro j k
    simp only [E.inner_eq_ite, f.injective.eq_iff]
  · intro j k
    rw [show ⟪E (f j), A.toEuclideanLin (E (f k))⟫ = _ from basis_entry' A _ _,
      E.inner_eq_ite]
    simp only [f.injective.eq_iff]
    by_cases same : side j = side k
    · rw [within j k same]
      by_cases h : j = k <;> cases p : side k <;> simp [same, p, h]
    · have ne : j ≠ k := fun e => same (congrArg side e)
      rw [cross _ _ same]
      cases pj : side j <;> cases pk : side k <;> simp_all


open Finset

private theorem block_subtracted {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Finset (Fin n)} {s : Fin n → ℝ} (block : AlanLewEngine.SignedCliqueBlock A C 1 s)
    {ι : Type*} [DecidableEq ι] (f : ι ↪ Fin n) (hf : ∀ i, f i ∈ C) (i j : ι) :
    A (f i) (f j) = s (f i) * s (f j) - if i = j then 1 else 0 := by
  rw [block.2 _ (hf i) _ (hf j)]
  by_cases same : i = j
  · subst j; simp; nlinarith only [block.1 _ (hf i)]
  · simp [same, f.injective.eq_iff]

/-- After the possible bridge is removed the two stars have at least sixteen
    facets. Six matched edges give six nonnegative eigenvalues. With fewer
    matches, dropping their left endpoints leaves eleven uncoupled vertices. -/
theorem matching_dic {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    {H J : Finset (Fin 28)} (size : 16 ≤ H.card + J.card ∨
      (11 ≤ H.card + J.card ∧ ∀ a ∈ H, ∀ b ∈ J, A a b = 0)) (disj : Disjoint H J)
    {s t : Fin 28 → ℝ} (left : AlanLewEngine.SignedCliqueBlock A H 1 s)
    (right : AlanLewEngine.SignedCliqueBlock A J 1 t)
    (row : ∀ a ∈ H, ∀ b ∈ J, ∀ c ∈ J, A a b ≠ 0 → A a c ≠ 0 → b = c)
    (col : ∀ b ∈ J, ∀ a ∈ H, ∀ c ∈ H, A a b ≠ 0 → A c b ≠ 0 → a = c)
    (sign : ∀ a ∈ H, ∀ b ∈ J, A a b ≠ 0 → (A a b)^2 = 1) :
    let d := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 28)) = 28)
    0 ≤ d 5 ∨ ∀ i : Fin 28, 5 ≤ i.val → i.val < 11 → -1 ≤ d i := by
  classical
  let M := H.filter fun a => ∃ b ∈ J, A a b ≠ 0
  have sub : M ⊆ H := filter_subset ..
  by_cases many : 6 ≤ M.card
  · left
    let f : M ↪ Fin 28 := Function.Embedding.subtype _
    have hf (i : M) : f i ∈ H := sub i.property
    have ex (i : M) : ∃ b ∈ J, A (f i) b ≠ 0 := (mem_filter.mp i.property).2
    let get (i : M) := Classical.choose (ex i)
    have valid (i : M) : get i ∈ J ∧ A (f i) (get i) ≠ 0 := Classical.choose_spec (ex i)
    let g : M ↪ Fin 28 := ⟨get, fun {i j} eq => f.injective
      (col (get i) (valid i).1 _ (hf i) _ (hf j) (valid i).2 (eq ▸ (valid j).2))⟩
    have hg (i : M) : g i ∈ J := (valid i).1
    apply two_stars_matched hA f g (fun i j eq =>
      (disjoint_left.mp disj (hf i)) (eq ▸ hg j)) (s ∘ f) (t ∘ g) (fun i => A (f i) (g i))
      (block_subtracted left f hf) (block_subtracted right g hg) _ _ _ (by simpa using (show 5 < M.card by omega))
    · intro i j
      split_ifs with e
      · subst j; rfl
      · by_contra nz
        exact e (g.injective (row _ (hf i) _ (hg i) _ (hg j) (valid i).2 nz))
    · intro i
      exact sign _ (hf i) _ (hg i) (valid i).2
  · right
    let K := H \ M
    let U := K ∪ J
    have disj' : Disjoint K J := disj.mono_left sdiff_subset
    have count : 11 ≤ U.card := by
      rw [show U = K ∪ J from rfl,card_union_of_disjoint disj',
        show K = H \ M from rfl,card_sdiff_of_subset sub]
      have := card_le_card sub
      rcases size with enough | ⟨enough, empty⟩
      · omega
      · have mn : M = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro m hm
          obtain ⟨a, b, hb, ne⟩ := mem_filter.mp hm
          exact ne (empty _ a _ hb)
        simp [mn, enough]
    intro i _ hi
    let f : U ↪ Fin 28 := Function.Embedding.subtype _
    let side (a : U) := decide (f a ∈ K)
    let orientation (a : U) := if f a ∈ K then s (f a) else t (f a)
    have parts (a : U) : f a ∈ K ∨ f a ∈ J := mem_union.mp a.property
    have zero (a : Fin 28) (ha : a ∈ K) (b : Fin 28) (hb : b ∈ J) : A a b = 0 := by
      by_contra ne
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, b, hb, ne⟩)
    have subs {C : Finset (Fin 28)} {v : Fin 28 → ℝ}
        (b : AlanLewEngine.SignedCliqueBlock A C 1 v) (j k : U) (hj : f j ∈ C) (hk : f k ∈ C) :
        A (f j) (f k) = v (f j) * v (f k) - if j = k then 1 else 0 := by
      rw [b.2 _ hj _ hk]
      by_cases he : j = k
      · subst k; simp; nlinarith only [b.1 _ hj]
      · simp [he, f.injective.eq_iff]
    apply two_stars_uncoupled hA f side orientation _ _ i
      (by simpa using hi.trans_le count)
    · intro j k eq
      by_cases hj : f j ∈ K <;> by_cases hk : f k ∈ K
      · simpa [orientation, hj, hk] using subs left j k (mem_sdiff.mp hj).1 (mem_sdiff.mp hk).1
      · simp [side,hj,hk] at eq
      · simp [side,hj,hk] at eq
      · simpa [orientation, hj, hk] using subs right j k ((parts j).resolve_left hj) ((parts k).resolve_left hk)
    · intro j k ne
      by_cases hj : f j ∈ K <;> by_cases hk : f k ∈ K
      · simp [side,hj,hk] at ne
      · exact zero _ hj _ ((parts k).resolve_left hk)
      · have symm : A (f j) (f k) = A (f k) (f j) := by simpa using hA.apply (f k) (f j)
        exact symm.trans (zero _ hk _ ((parts j).resolve_left hj))
      · simp [side,hj,hk] at ne


open Finset

/-- For a disjoint nine-star and eight-star on different ridges, crossing
    contacts force either six nonnegative eigenvalues or eleven eigenvalues
    at least minus one. -/
theorem two_star_interlacing {α : Type*} [DecidableEq α] {r : ℕ}
    {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (F : Fin 28 ↪ Finset α) (R S : Finset α) (distinct : R ≠ S)
    (hr : R.card = r) (hs : S.card = r)
    {H J : Finset (Fin 28)} (nh : H.card = 9) (nj : J.card = 8) (disj : Disjoint H J)
    (x y : Fin 28 → α) (leftF : ∀ a ∈ H, x a ∉ R ∧ F a = insert (x a) R)
    (rightF : ∀ a ∈ J, y a ∉ S ∧ F a = insert (y a) S)
    {s t : Fin 28 → ℝ} (left : AlanLewEngine.SignedCliqueBlock A H 1 s)
    (right : AlanLewEngine.SignedCliqueBlock A J 1 t)
    (contact : ∀ a ∈ H, ∀ b ∈ J, A a b ≠ 0 → (F a ∩ F b).card = r ∧ (A a b)^2 = 1) :
    let d := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 28)) = 28)
    0 ≤ d 5 ∨ ∀ i : Fin 28, 5 ≤ i.val → i.val < 11 → -1 ≤ d i := by
  classical
  have core : (R ∩ S).card < r := by
    by_contra! n
    have eqR := eq_of_subset_of_card_le (inter_subset_left : R ∩ S ⊆ R) (hr ▸ n)
    have eqS := eq_of_subset_of_card_le (inter_subset_right : R ∩ S ⊆ S) (hs ▸ n)
    exact distinct (eqR.symm.trans eqS)
  have short {B C : Finset (Fin 28)} {u : Fin 28 → ℝ}
      (block : AlanLewEngine.SignedCliqueBlock A C 1 u) (sub : B ⊆ C) :
      AlanLewEngine.SignedCliqueBlock A B 1 u :=
    ⟨fun i hi => block.1 i (sub hi), fun i hi j hj => block.2 i (sub hi) j (sub hj)⟩
  have ix : (H : Set (Fin 28)).InjOn x := by
    intro a ha b hb eq
    exact F.injective ((leftF a ha).2.trans ((congrArg (fun v => insert v R) eq).trans (leftF b hb).2.symm))
  have iy : (J : Set (Fin 28)).InjOn y := by
    intro a ha b hb eq
    exact F.injective ((rightF a ha).2.trans ((congrArg (fun v => insert v S) eq).trans (rightF b hb).2.symm))
  by_cases near : (R ∩ S).card + 1 = r
  · let keep (i : Fin 28) := F i ≠ R ∪ S
    let L := H.filter keep
    let B := J.filter keep
    have lsub : L ⊆ H := filter_subset ..
    have bsub : B ⊆ J := filter_subset ..
    have count : 16 ≤ L.card + B.card := by
      let G := H ∪ J
      have one : (G.filter fun i => ¬ keep i).card ≤ 1 := by
        apply card_le_one_iff.mpr
        intro a b ha hb
        have ea : F a = R ∪ S := not_not.mp (mem_filter.mp ha).2
        have eb : F b = R ∪ S := not_not.mp (mem_filter.mp hb).2
        exact F.injective (ea.trans eb.symm)
      have sum := card_filter_add_card_filter_not (s := G) keep
      have same : G.filter keep = L ∪ B := filter_union keep H J
      rw [same, card_union_of_disjoint (disj.mono lsub bsub), show G = H ∪ J from rfl,
        card_union_of_disjoint disj] at sum
      change ((H ∪ J).filter fun a => ¬ keep a).card ≤ 1 at one
      omega
    have match' (a) (ha : a ∈ L) (b) (hb : b ∈ B) (nz : A a b ≠ 0) : x a = y b := by
      obtain ⟨ax, af⟩ := leftF a (lsub ha)
      obtain ⟨by', bf⟩ := rightF b (bsub hb)
      apply star_cross_after_bridge hr hs near ax by'
      · rw [← af]; exact (mem_filter.mp ha).2
      · rw [← bf]; exact (mem_filter.mp hb).2
      · rw [← af, ← bf]; exact (contact _ (lsub ha) _ (bsub hb) nz).1
    exact matching_dic hA (Or.inl count) (disj.mono lsub bsub) (short left lsub) (short right bsub)
      (fun a ha b hb c hc ab ac => iy (bsub hb) (bsub hc) ((match' a ha b hb ab).symm.trans (match' a ha c hc ac)))
      (fun b hb a ha c hc ab cb => ix (lsub ha) (lsub hc) ((match' a ha b hb ab).trans (match' c hc b hb cb).symm))
      (fun a ha b hb nz => (contact a (lsub ha) b (bsub hb) nz).2)
  · let M := H.filter fun a => ∃ b ∈ J, A a b ≠ 0
    let L := H \ M
    have lsub : L ⊆ H := sdiff_subset
    have size : M.card ≤ 2 := by
      by_cases empty : M = ∅
      · simp [empty]
      have bounds (a) (ha : a ∈ M) : (R ∩ S).card + 2 = r ∧ x a ∈ S \ R := by
        obtain ⟨ha, b, hb, nz⟩ := mem_filter.mp ha
        obtain ⟨ax, af⟩ := leftF a ha
        obtain ⟨by', bf⟩ := rightF b hb
        have adjacent := (contact a ha b hb nz).1
        rw [af,bf] at adjacent
        have s := star_cross_support (by omega) ax by' adjacent
        exact ⟨s.1,s.2.1⟩
      obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr empty
      have enough := (bounds a ha).1
      have card := card_sdiff_add_card_inter S R
      rw [inter_comm S R] at card
      have incl := card_le_card_of_injOn x (s := M) (t := S \ R)
        (fun a ha => (bounds a ha).2) (fun _ ha _ hb => ix (mem_filter.mp ha).1 (mem_filter.mp hb).1)
      omega
    have count : 11 ≤ L.card + J.card := by
      rw [show L = H \ M from rfl,card_sdiff_of_subset (show M ⊆ H from filter_subset ..)]; omega
    have zero (a) (ha : a ∈ L) (b) (hb : b ∈ J) : A a b = 0 := by
      by_contra nz
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨lsub ha,b,hb,nz⟩)
    exact matching_dic hA (Or.inr ⟨count,zero⟩) (disj.mono_left lsub) (short left lsub) right
      (fun a ha b hb _ _ nz _ => (nz (zero a ha b hb)).elim)
      (fun b hb a ha _ _ nz _ => (nz (zero a ha b hb)).elim)
      (fun a ha b hb nz => (nz (zero a ha b hb)).elim)

open Finset

/-- The disjoint positive nine- and eight-stars give first and second
    partial sums at least eight and fifteen. The five-facet coface supplies
    the last eigenvalue bound. The two matching alternatives then give the
    spectral target through 138 edges. -/
theorem nine_five_eight_closure (d : Fin 28 → ℝ)
    (first : 8 ≤ d 0) (firstTwo : 15 ≤ d 0 + d 1) (last : d 27 ≤ -4)
    (tr : ∑ i, d i = 0) (en : ∑ i, d i ^ 2 ≤ 276)
    (matching : 0 ≤ d 5 ∨ ∀ i : Fin 28, 5 ≤ i.val → i.val < 11 → -1 ≤ d i) :
    (∑ i : Fin 5, d (i.castAdd 23)) ≤ 33 := by
  have tangent (c : Fin 28 → ℝ) : ∑ i, (2 * c i * d i - (c i)^2) ≤ 276 :=
    (sum_le_sum (fun (i : Fin 28) _ => show 2*c i*d i-(c i)^2 ≤ (d i)^2 by
      nlinarith only [sq_nonneg (d i-c i)])).trans en
  simp only [Fin.sum_univ_succ] at tr ⊢
  norm_num at tr ⊢
  rcases matching with six | eleven
  · let c (i : Fin 28) : ℝ := if i = 0 then 8 else if i = 1 then 7
      else if i.val < 5 then 6 else if i = 5 then 0 else if i = 27 then -4 else -29 / 21
    have support := tangent c
    simp only [Fin.sum_univ_succ, c] at support
    norm_num at support
    linarith only [tr, support, first, firstTwo, last, six]
  · let c (i : Fin 28) : ℝ := if i = 0 then 8 else if i = 1 then 7
      else if i.val < 5 then 6 else if i.val < 11 then -1 else if i = 27 then -4 else -23 / 16
    have support := tangent c
    simp only [Fin.sum_univ_succ, c] at support
    norm_num at support
    linarith only [tr, support, first, firstTwo, last, eleven 5 (by decide) (by decide),
      eleven 6 (by decide) (by decide), eleven 7 (by decide) (by decide),
      eleven 8 (by decide) (by decide), eleven 9 (by decide) (by decide),
      eleven 10 (by decide) (by decide)]

/-- Two disjoint positive stars, a five-facet coface and at most 138 edges close the (9, 5, 8) branch. -/
theorem nine_five_eight_matrix {α : Type*} [DecidableEq α] {r : ℕ}
    {A : Matrix (Fin 28) (Fin 28) ℝ} (hA : A.IsHermitian)
    (F : Fin 28 ↪ Finset α) (R S : Finset α) (distinct : R ≠ S)
    (hr : R.card = r) (hs : S.card = r)
    {H J : Finset (Fin 28)} (nh : H.card = 9) (nj : J.card = 8) (disj : Disjoint H J)
    (x y : Fin 28 → α) (leftF : ∀ a ∈ H, x a ∉ R ∧ F a = insert (x a) R)
    (rightF : ∀ a ∈ J, y a ∉ S ∧ F a = insert (y a) S)
    {s t : Fin 28 → ℝ} (left : AlanLewEngine.SignedCliqueBlock A H 1 s)
    (right : AlanLewEngine.SignedCliqueBlock A J 1 t)
    (contact : ∀ a ∈ H, ∀ b ∈ J, A a b ≠ 0 → (F a ∩ F b).card = r ∧ (A a b)^2 = 1)
    {Q : Finset (Fin 28)} {u : Fin 28 → ℝ} (nq : Q.card = 5)
    (negative : AlanLewEngine.SignedCliqueBlock A Q (-1) u)
    (tr : A.trace = 0) (energy : (A ^ 2).trace ≤ 276) :
    (∑ i : Fin 5, orderedSpectrum hA (i.castAdd 23)) ≤ 33 := by
  obtain ⟨trace, squares⟩ := ordered_spectral_moments hA tr
  apply nine_five_eight_closure _ _ _ _ trace (squares.le.trans energy)
    (two_star_interlacing hA F R S distinct hr hs nh nj disj x y leftF rightF left right contact)
  · have h := (signed_clique_extremes hA (by omega : 0 < H.card) left).2
    norm_num [nh] at h; linarith
  · have h := positive_clique_pair hA (by omega : 0 < H.card) (by omega : 0 < J.card) disj left right
    norm_num [nh,nj] at h; exact h
  · have h := (signed_clique_extremes hA (by omega : 0 < Q.card) negative).1
    norm_num [nq] at h; exact h

/-! ## The signed Gram matrix of a facet family -/

section Family

open LewScissorsAndBookCovers Matrix Polynomial
variable {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F)

/-- Signed facet adjacency in the given enumeration. -/
noncomputable def facetAdjacency : Matrix I28 I28 ℝ :=
  ((LewScissorsAndBookCovers.gram F).submatrix ι ι) - Matrix.scalar I28 ((r : ℝ) + 1)

theorem facetAdjacency_hermitian : (facetAdjacency F ι).IsHermitian := by
  refine ((gram_psd F).1.submatrix _).sub ?_
  simp [Matrix.scalar_apply]

private theorem facetAdjacency_spectrum (i : Fin (Fintype.card I28)) :
    (facetAdjacency_hermitian F ι).eigenvalues₀ i =
      (gram_psd F).1.eigenvalues₀ (Fin.cast (Fintype.card_congr ι) i) - ((r : ℝ) + 1) := by
  let a := (r : ℝ)+1
  let g := (gram_psd F).1
  let f (j : Fin (Fintype.card I28)) := g.eigenvalues₀ (Fin.cast (Fintype.card_congr ι) j) - a
  have desc : Antitone f := fun _ _ h => sub_le_sub_right (g.eigenvalues₀_antitone h) a
  let e := (finCongr (Fintype.card_congr ι)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card F) ≃ F)
  have poly : (facetAdjacency F ι).charpoly = ∏ j, (X - C (f j)) := by
    have reindex : ((LewScissorsAndBookCovers.gram F).submatrix ι ι).charpoly = _ :=
      Matrix.charpoly_reindex ι.symm (LewScissorsAndBookCovers.gram F)
    rw [facetAdjacency, Matrix.charpoly_sub_scalar, reindex,
      g.charpoly_eq, Polynomial.prod_comp, ← e.prod_comp]
    apply prod_congr rfl
    intro j _
    simp only [sub_comp, X_comp, C_comp]
    change X + C a - C (g.eigenvalues₀ _) = X - C (g.eigenvalues₀ _ - a)
    simp [e, map_sub]
    ring
  have roots : (List.ofFn (facetAdjacency_hermitian F ι).eigenvalues₀ : Multiset ℝ) = List.ofFn f := by
    calc _ = (facetAdjacency F ι).charpoly.roots := by
           rw [(facetAdjacency_hermitian F ι).roots_charpoly_eq_eigenvalues₀, Fin.univ_val_map]
           rfl
         _ = _ := by
           rw [poly, Polynomial.roots_prod]
           · simp [Fin.univ_val_map]
           · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  exact congrFun (List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp roots).eq_of_pairwise'
    (r := (· ≥ ·)) (facetAdjacency_hermitian F ι).eigenvalues₀_antitone.sortedGE_ofFn.pairwise
    desc.sortedGE_ofFn.pairwise)) i

/-- The constant shift converts the signed target into Lew's up-Laplacian sum. -/
theorem facet_top_five :
    sumTopEigs F 5 = topFive (facetAdjacency_hermitian F ι) + 5*((r : ℝ)+1) := by
  have cardF : 28 = Fintype.card F := (Fintype.card_fin 28).symm.trans (Fintype.card_congr ι)
  have hi (i : Fin 5) : i.val < Fintype.card F := by rw [← cardF]; omega
  unfold sumTopEigs topFive
  simp_rw [← entry_eq, gram_entry, entry_eq, dite_eq_left (hi _), facetAdjacency_spectrum]
  rw [sum_sub_distrib]
  simp
  ring_nf
  rfl

theorem facet_adjacency_moments :
    (facetAdjacency F ι).trace = 0 ∧ ((facetAdjacency F ι)^2).trace = twiceRidgePairs F := by
  let eqv := finCongr ((Fintype.card_fin 28).symm.trans (Fintype.card_congr ι))
  let v (j : Fin (Fintype.card F)) := (gram_psd F).1.eigenvalues₀ j - ((r : ℝ)+1)
  obtain ⟨one, two⟩ := eigen_moments F
  have moment (k : ℕ) : ((facetAdjacency F ι)^k).trace = ∑ j, v j ^ k := by
    rw [AlanLewEngine.matrix_moment (facetAdjacency_hermitian F ι), ← eqv.sum_comp (fun j => v j ^ k)]
    simp only [facetAdjacency_spectrum]
    rfl
  exact ⟨by simpa [v] using (moment 1).trans (by simpa [v] using one), (moment 2).trans two⟩


end Family

open Finset LewScissorsAndBookCovers Matrix
private theorem adj_abs {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j : I28) :
    |facetAdjacency F ι i j| = if (ι j).val ∈ neighbors F (ι i).val then (1 : ℝ) else 0 := by
    by_cases eq : i = j
    · subst j; simp [facetAdjacency, Matrix.scalar_apply, gram_diag, neighbors]
    · have ne : (ι i).val ≠ (ι j).val := fun h => eq (ι.injective (Subtype.ext h))
      simpa [facetAdjacency, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ eq, eq,
        show (LewScissorsAndBookCovers.gram F) (ι i) (ι j) = kernel (ι i).val (ι j).val from rfl,
        neighbors] using kernel_abs ne
private theorem equiv_indicator {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    (S : Finset (KSub n (r+1))) (sub : S ⊆ F) :
    (∑ k : I28, if (ι k).val ∈ S then (1:ℝ) else 0) = S.card := by
  rw [ι.sum_comp (fun t : F => if t.val ∈ S then (1:ℝ) else 0), Finset.sum_coe_sort (s := F) (f := fun t => if t ∈ S then (1:ℝ) else 0), ← sum_filter]
  simp [Finset.filter_mem_eq_inter, inter_eq_right.mpr sub]

private theorem tally_rows {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (b : ℕ)
    (w : I28 → I28 → I28 → ℝ) (rows : I28 → I28 → Finset (KSub n (r+1))) (sub : ∀ i j, rows i j ⊆ F)
    (near : ∀ i j, (ι j).val ∈ neighbors F (ι i).val → (rows i j).card ≤ b)
    (tri : ∀ i j k, w i j k ≤
      if (ι j).val ∈ neighbors F (ι i).val then (if (ι k).val ∈ rows i j then (1:ℝ) else 0) else 0) :
    (∑ i, ∑ j, ∑ k, w i j k) ≤ (b : ℝ) * twiceRidgePairs F := by
  classical
  let N (i : I28) := neighbors F (ι i).val
  change ∀ i j k, w i j k ≤ if (ι j).val ∈ N i then
    (if (ι k).val ∈ rows i j then (1:ℝ) else 0) else 0 at tri
  have per (i j : I28) : (∑ k, w i j k) ≤
      if (ι j).val ∈ N i then (b : ℝ) else 0 := by
    by_cases ij : (ι j).val ∈ N i
    · have h := sum_le_sum (s := univ) (fun k _ => tri i j k)
      simp only [ij,↓reduceIte] at h ⊢
      rw [equiv_indicator F ι (rows i j) (sub i j)] at h
      exact h.trans (by exact_mod_cast near i j ij)
    · simpa [ij] using sum_le_sum (s := univ) (fun k _ => tri i j k)
  have each (i : I28) : (∑ j, ∑ k, w i j k) ≤ b * ((N i).card : ℝ) := by
    have h := sum_le_sum (s := univ) (fun j _ => per i j)
    rw [← equiv_indicator F ι (N i) (filter_subset ..),mul_sum]
    simpa [mul_ite] using h
  have total := sum_le_sum (s := univ) (fun i _ => each i)
  have deg : ∑ i, ((N i).card : ℝ) = (twiceRidgePairs F : ℝ) := by
    rw [show (fun i => ((N i).card : ℝ)) = (fun i => ((neighbors F (ι i).val).card : ℝ)) from rfl,
      ι.sum_comp (fun t : F => ((neighbors F t.val).card : ℝ)),Finset.sum_coe_sort (s := F) (f := fun t => ((neighbors F t).card : ℝ))]
    exact_mod_cast adjacency_sum F
  rw [← mul_sum,deg] at total
  exact total

/-- Sum a bound on the signed contribution of each oriented triangle. -/
private theorem trace_tally {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (b : ℕ)
    (rows : I28 → I28 → Finset (KSub n (r+1))) (sub : ∀ i j, rows i j ⊆ F)
    (near : ∀ i j, (ι j).val ∈ neighbors F (ι i).val → (rows i j).card ≤ b)
    (tri : ∀ i j k, facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i ≤
      if (ι j).val ∈ neighbors F (ι i).val then (if (ι k).val ∈ rows i j then (1:ℝ) else 0) else 0) :
    ((facetAdjacency F ι)^3).trace ≤ (b : ℝ) * twiceRidgePairs F := by
  have total := tally_rows F ι b _ rows sub near tri
  simpa only [pow_succ,pow_zero,mul_one,one_mul,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply, sum_mul] using total

private theorem triangle_abs {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j k : I28) :
    |facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i| =
      if (ι j).val ∈ neighbors F (ι i).val then
        (if (ι k).val ∈ neighbors (neighbors F (ι i).val) (ι j).val then (1:ℝ) else 0) else 0 := by
  let A := facetAdjacency F ι
  let N (i : I28) := neighbors F (ι i).val
  have sym (i j : I28) : A i j = A j i := by simpa using (facetAdjacency_hermitian F ι).apply j i
  change |A i k * A k j * A j i| = if (ι j).val ∈ N i then
    (if (ι k).val ∈ neighbors (N i) (ι j).val then (1:ℝ) else 0) else 0
  rw [abs_mul,abs_mul,sym k j,sym j i,show |A i k| = _ from adj_abs F ι i k, show |A j k| = _ from adj_abs F ι j k,
    show |A i j| = _ from adj_abs F ι i j]
  have meet : (ι k).val ∈ neighbors (N i) (ι j).val ↔ (ι k).val ∈ N i ∧ (ι k).val ∈ N j := by
      simp [N,neighbors]
  simp only [meet]
  dsimp only [N]
  by_cases ij : (ι j).val ∈ neighbors F (ι i).val <;>
    by_cases ik : (ι k).val ∈ neighbors F (ι i).val <;>
      by_cases jk : (ι k).val ∈ neighbors F (ι j).val <;> norm_num [ij,ik,jk]

private theorem triangle_indicator {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j k : I28) :
    facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i ≤
      if (ι j).val ∈ neighbors F (ι i).val then
        (if (ι k).val ∈ neighbors (neighbors F (ι i).val) (ι j).val then (1:ℝ) else 0) else 0 := by
  exact (le_abs_self _).trans_eq (triangle_abs F ι i j k)

/-- Each oriented triangle contributes at most one to the third trace. -/
theorem facet_triangle_trace {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (b : ℕ)
    (near : ∀ u ∈ F, ∀ t ∈ neighbors F u, (neighbors (neighbors F u) t).card ≤ b) :
    ((facetAdjacency F ι)^3).trace ≤ (b : ℝ) * twiceRidgePairs F := by
  apply trace_tally F ι b (fun i j => neighbors (neighbors F (ι i).val) (ι j).val)
    (fun _ _ => (filter_subset ..).trans (filter_subset ..)) (fun i j hj => near _ (ι i).property _ hj)
    (triangle_indicator F ι)

open LewScissorsAndBookCovers LewLab11


private theorem contacts_after_removal {n r : ℕ} (F S : Finset (KSub n (r+1))) (sub : S ⊆ F)
    (cross : ∀ t ∈ F \ S, (neighbors S t).card ≤ 2) :
    twiceRidgePairs F ≤ S.card*(S.card-1) + 4*(F \ S).card + twiceRidgePairs (F \ S) := by
  let T := F \ S
  have split := contacts_self_split (show Disjoint S T from disjoint_sdiff)
  rw [union_sdiff_of_subset sub] at split
  have cut : contacts T S ≤ T.card * 2 := by simpa [contacts] using sum_le_sum cross
  have inner := contacts_self_le S
  rw [← adjacency_sum F, ← adjacency_sum T]
  change contacts F F ≤ S.card*(S.card-1) + 4*T.card + contacts T T
  omega

/-- Count both interior edge sets and the crossing edges of a carrier. -/
theorem carrier_contacts {n r : ℕ} (F S : Finset (KSub n (r+1)))
    (sub : S ⊆ F)
    (cross : ∀ t ∈ F \ S, (neighbors S t).card ≤ 2) :
    twiceRidgePairs F ≤ S.card * (S.card - 1) + 4 * (F.card - S.card) +
      (F.card - S.card) * (F.card - S.card - 1) := by
  have peeled := contacts_after_removal F S sub cross
  have tail := contacts_self_le (F \ S)
  rw [← adjacency_sum] at peeled
  change contacts F F ≤ _ + twiceRidgePairs (F \ S) at peeled
  rw [← adjacency_sum (F \ S)] at peeled
  change contacts F F ≤ _ + contacts (F \ S) (F \ S) at peeled
  rw [← adjacency_sum, ← card_sdiff_of_subset sub]
  change contacts F F ≤ _
  omega

/-- Count the interior edges on either side of a clique and the crossing edges.
At clique sizes 21 through 28 this elementary count is precisely the shared cap. -/
private theorem large_carrier_contacts {n r : ℕ} (F S : Finset (KSub n (r+1)))
    (hm : F.card = 28) (sub : S ⊆ F) (large : 21 ≤ S.card)
    (cross : ∀ t ∈ F \ S, (neighbors S t).card ≤ 2) :
    twiceRidgePairs F ≤ 2 * AlanLewEngine.U_sharp tableU28 28 S.card := by
  have hi : S.card ≤ 28 := hm ▸ card_le_card sub
  have arithmetic (h : ℕ) (lo : 21 ≤ h) (hi : h ≤ 28) :
      h*(h-1) + 4*(28-h) + (28-h)*(28-h-1) = 2*AlanLewEngine.U_sharp tableU28 28 h := by
    interval_cases h <;> decide +kernel
  rw [← arithmetic S.card large hi]
  simpa only [hm] using carrier_contacts F S sub cross

/-- Transport the boundary signs of a carrier to the enumerated Gram matrix. -/
theorem carrier_block_on {n r : ℕ} (F S : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    (sub : S ⊆ F) (σ : ℝ) (s : KSub n (r+1) → ℝ) (unit : ∀ t ∈ S, s t ^ 2 = 1)
    (signed : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → kernel t u = σ*s t*s u) :
    let C := univ.filter fun i : I28 => (ι i).val ∈ S
    C.card = S.card ∧
      AlanLewEngine.SignedCliqueBlock (facetAdjacency F ι) C σ (fun i => s (ι i).val) := by
  classical
  let A := facetAdjacency F ι
  let C := univ.filter fun i : I28 => (ι i).val ∈ S
  have card : C.card = S.card := by
    refine card_bij (fun i _ => (ι i).val) (fun i hi => (mem_filter.mp hi).2) ?_ ?_
    · intro i _ j _ eq
      exact ι.injective (Subtype.ext eq)
    · intro t ht
      let i := ι.symm ⟨t, sub ht⟩
      exact ⟨i, by simpa [C, i] using ht, by simp [i]⟩
  have block : AlanLewEngine.SignedCliqueBlock A C σ (fun i => s (ι i).val) := by
    refine ⟨fun i hi => unit _ (mem_filter.mp hi).2, ?_⟩
    intro i hi j hj
    by_cases eq : i = j
    · subst j
      simp [A, facetAdjacency, Matrix.scalar_apply, gram_diag]
    · have ne : (ι i).val ≠ (ι j).val := fun h => eq (ι.injective (Subtype.ext h))
      simpa [A, facetAdjacency, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ eq, eq,
        show (LewScissorsAndBookCovers.gram F) (ι i) (ι j) = kernel (ι i).val (ι j).val from rfl] using
        signed _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ne
  exact ⟨card, block⟩

theorem carrier_block {n r : ℕ} (F S : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    (sub : S ⊆ F) (σ : ℝ) (s : KSub n (r+1) → ℝ) (unit : ∀ t ∈ S, s t ^ 2 = 1)
    (signed : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → kernel t u = σ*s t*s u) :
    ∃ C : Finset I28, C.card = S.card ∧
      AlanLewEngine.SignedCliqueBlock (facetAdjacency F ι) C σ (fun i => s (ι i).val) :=
  ⟨_, carrier_block_on F S ι sub σ s unit signed⟩

/-- A carrier with certified boundary signs and at most two contacts per
outside facet gives Lew's bound for the up-Laplacian of the original family. -/
theorem large_carrier_family {n r : ℕ} (F S : Finset (KSub n (r+1)))
    (hm : F.card = 28) (sub : S ⊆ F) (large : 21 ≤ S.card)
    (cross : ∀ t ∈ F \ S, (neighbors S t).card ≤ 2) (σ : ℝ) (sign : σ = 1 ∨ σ = -1)
    (s : KSub n (r+1) → ℝ) (unit : ∀ t ∈ S, s t ^ 2 = 1)
    (signed : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → kernel t u = σ*s t*s u) :
    sumTopEigs F 5 ≤ F.card + 5*(r : ℝ) + 10 := by
  classical
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  let A := facetAdjacency F ι
  obtain ⟨C, card, block⟩ := carrier_block F S ι sub σ s unit signed
  obtain ⟨tr₁, tr₂⟩ := facet_adjacency_moments F ι
  have energy : (A^2).trace ≤ 2*(AlanLewEngine.U_sharp tableU28 28 C.card : ℝ) := by
    rw [show A = _ from rfl, tr₂, card]
    exact_mod_cast large_carrier_contacts F S hm sub large cross
  have bound := large_clique_matrix (facetAdjacency_hermitian F ι) tr₁
    (show 21 ≤ C.card by omega) sign block energy
  change topFive (facetAdjacency_hermitian F ι) ≤ 33 at bound
  calc _ = _ := facet_top_five F ι
       _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left bound _
       _ = _ := by rw [hm]; push_cast; ring

/-- A facet off a ridge meets at most two facets containing the ridge. -/
theorem ridge_carrier_cross {n r : ℕ} (F : Finset (KSub n (r+1))) (R : KSub n r) :
    ∀ u ∈ F \ (F.filter fun i => R.val ⊆ i.val),
      (neighbors (F.filter fun i => R.val ⊆ i.val) u).card ≤ 2 := by
  classical
  let S := F.filter fun i => R.val ⊆ i.val
  intro u hu
  obtain ⟨uf, us⟩ := mem_sdiff.mp hu
  have out : ¬ R.val ⊆ u.val := fun h => us (mem_filter.mpr ⟨uf,h⟩)
  let P := {i : F // R.val ⊆ i.val.val}
  let link : S ≃ P :=
    ⟨fun i => ⟨⟨i.val, (mem_filter.mp i.property).1⟩, (mem_filter.mp i.property).2⟩,
     fun i => ⟨i.val.val, mem_filter.mpr ⟨i.val.property, i.property⟩⟩,
     fun _ => rfl, fun _ => rfl⟩
  have total := ((pages_cross F R).1 ⟨⟨u,uf⟩,out⟩)
  rw [← link.sum_comp (fun i : P => (kernel i.val.val u)^2)] at total
  have eq := squared_neighbors S u us
  simp only [kernel_comm u] at eq
  exact_mod_cast eq ▸ total

/-- Twenty-one facets on one ridge suffice, with no restriction on the
ambient dimension or the remaining facets. -/
theorem large_ridge_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (R : KSub n r) (large : 21 ≤ ridgeDegree F R) :
    sumTopEigs F 5 ≤ F.card + 5*(r : ℝ) + 10 := by
  classical
  let S := F.filter fun i => R.val ⊆ i.val
  apply large_carrier_family F S hm (filter_subset ..) large (ridge_carrier_cross F R) 1 (Or.inl rfl) (Bmat n r R)
  · intro t ht
    rw [sq, Bmat_sq_eq_Cmat]
    simp [Cmat, (mem_filter.mp ht).2]
  · intro t ht u hu ne
    rw [one_mul]
    exact kernel_common ne R (mem_filter.mp ht).2 (mem_filter.mp hu).2


/-- Fix a vertex of the exterior facet outside the coface. Every neighbor in
the coface must replace this vertex. The resulting ridge has just two possible
extensions inside the coface. -/
theorem coface_exterior_contacts {n r : ℕ} (S : Finset (KSub n (r+1))) (Q : KSub n (r+2))
    (inside : ∀ f ∈ S, f.val ⊆ Q.val) (t : KSub n (r+1)) (out : ¬ t.val ⊆ Q.val) :
    (neighbors S t).card ≤ 2 := by
  classical
  obtain ⟨v,hv,hvQ⟩ := Finset.not_subset.mp out
  let R : KSub n r := ⟨t.val.erase v, by rw [card_erase_of_mem hv, t.property]; omega⟩
  let N := neighbors S t
  have sub (u : N) : u.val.val ⊆ Q.val := inside u.val (mem_filter.mp u.property).1
  have core (u : N) : R.val ⊆ u.val.val := by
    obtain ⟨a,ha⟩ := card_eq_one.mp (mem_filter.mp u.property).2
    have av : v = a := mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨hv,fun h => hvQ (sub u h)⟩)
    intro z hz
    by_contra missing
    have za : z = a := mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨(mem_erase.mp hz).2,missing⟩)
    exact (mem_erase.mp hz).1 (za.trans av.symm)
  by_cases empty : N = ∅
  · change N.card ≤ 2; simp [empty]
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
  have inc := (core ⟨u,hu⟩).trans (sub ⟨u,hu⟩)
  choose tip off rep using (fun u : N => page_tip R u.val (core u))
  have bound : N.card ≤ (Q.val \ R.val).card := by
    rw [← Fintype.card_coe N, ← card_univ]
    apply card_le_card_of_injOn tip
    · intro u _
      exact mem_sdiff.mpr ⟨sub u ((rep u).symm ▸ mem_insert_self ..), off u⟩
    · intro u _ w _ eq
      exact Subtype.ext (Subtype.ext ((rep u).trans (eq ▸ (rep w).symm)))
  simpa [card_sdiff_of_subset inc, Q.property, R.property] using bound

/-- Fifteen facets in one coface force Lew's inequality. The signed boundary
of the coface puts the smallest adjacency eigenvalue at most minus fourteen.
Its energy and the two-contact cut then control the five largest eigenvalues. -/
theorem large_coface_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (Q : KSub n (r+2)) (large : 15 ≤ (F.filter fun t => t.val ⊆ Q.val).card) :
    sumTopEigs F 5 ≤ F.card + 5*(r : ℝ) + 10 := by
  classical
  let S := F.filter fun t => t.val ⊆ Q.val
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  let hA := facetAdjacency_hermitian F ι
  have inside (t : KSub n (r+1)) (ht : t ∈ S) : t.val ⊆ Q.val := (mem_filter.mp ht).2
  have sub : S ⊆ F := filter_subset ..
  have hi : S.card ≤ 28 := hm ▸ card_le_card sub
  have cross (u) (hu : u ∈ F \ S) : (neighbors S u).card ≤ 2 := by
    obtain ⟨uf,us⟩ := mem_sdiff.mp hu
    exact coface_exterior_contacts S Q inside u (fun h => us (mem_filter.mpr ⟨uf,h⟩))
  obtain ⟨C,card,block⟩ := carrier_block F S ι sub (-1) (fun t => Bmat n (r+1) t Q)
    (fun t ht => by rw [sq, Bmat_sq_eq_Cmat]; simp [Cmat, inside t ht])
    (fun t ht u hu ne => by rw [kernel_upper ne Q (inside t ht) (inside u hu)]; ring)
  have lo : 15 ≤ S.card := large
  have last := (signed_clique_extremes hA (by omega : 0 < C.card) block).1
  rw [card,mul_neg_one] at last
  have cap (h : ℕ) (lo' : 15 ≤ h) (hi' : h ≤ 28) :
      ((h*(h-1)+4*(28-h)+(28-h)*(28-h-1) : ℕ) : ℝ) ≤
        1089/5 + ((h : ℝ)-1)^2 + (34-(h : ℝ))^2/22 := by
    interval_cases h <;> norm_num
  obtain ⟨tr,ss⟩ := facet_adjacency_moments F ι
  obtain ⟨zero, sqs⟩ := ordered_spectral_moments hA tr
  have contacts := carrier_contacts F S sub cross
  rw [hm] at contacts
  have en := (sqs.trans ss).le.trans
    ((Nat.cast_le (α := ℝ)).mpr contacts |>.trans (cap S.card lo hi))
  have bound : topFive hA ≤ 33 := by
    have low : 15 ≤ (S.card : ℝ) := by exact_mod_cast lo
    have high : (S.card : ℝ) ≤ 28 := by exact_mod_cast hi
    apply high_spectral_center (orderedSpectrum hA) (33/5) (33/5) (33/5)
      ((34-S.card)/22) ((34-S.card)/22) (S.card-1) (by norm_num) (by ring)
      (by linarith) (by simp) (by simp) (mul_nonneg (by linarith) (by linarith only [last]))
      (by simp) (Or.inl rfl) zero
    linarith only [en]
  calc _ = _ := facet_top_five F ι
       _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left bound _
       _ = _ := by rw [hm]; push_cast; ring

/-- Identify a cubic certificate whose exterior and edge allowances cover
the branch. The two eight-star certificates require an exterior eight-star. -/
private def smallCubicBudget (h q j e : ℕ) : Bool :=
  q < h && cubicProfiles.any fun (H,Q,J,E,_) =>
    h == H && Q ≤ q && j ≤ J && e ≤ E && (H != 8 || J != 8 || (j == 8 && q < 8))

private def smallMiddleCases (h : ℕ) : Bool :=
  (List.range (h+1)).all fun q =>
    (List.range (min h (28-h))).all fun k =>
      let j := k+1
      let e := middleRowCeiling h q j
      (8 ≤ h && signBudget h q j e) || smallCubicBudget h q j e ||
        interlacingBudget h q j e || (h == 9 && q == 5 && j == 8 && e ≤ 138)

set_option maxRecDepth 100000 in
private theorem small_middle_cases_m28 : ([7,8,9].all smallMiddleCases) = true := by
  decide +kernel

/-- Numerical conclusion for an admissible largest clique size in the
28-facet reduction. The middle alternatives check every coface size and every
nonempty exterior clique size. -/
def cutoffBranchM28 (h : ℕ) : Prop :=
  if h ≤ 2 then 2 * 5 * 23 * U_sharp tableU28 28 h ≤ 28 * 33^2
  else if h ≤ 4 then U_sharp tableU28 28 h ≤ 152
  else if h = 5 then fullCuts 5 5 cutCaps55 = true ∧ cutCaps55[28]! ≤ 135
  else if h = 6 then
    (fullCuts 6 3 cutCaps63 = true ∧ cutCaps63[28]! ≤ 143) ∧
    (fullCuts 6 4 cutCaps64 = true ∧ cutCaps64[28]! ≤ 143) ∧
    (fullCuts 6 5 cutCaps65 = true ∧ cutCaps65[28]! ≤ 146) ∧
    (fullCuts 6 6 cutCaps66 = true ∧ cutCaps66[28]! ≤ 149)
  else if h ≤ 17 then
    (stages h).all (checkStage h) = true ∧
      (if h ≤ 9 then smallMiddleCases h else coveredSigns h) = true
  else
    (∀ j ≤ 28-h, let e : ℚ := 2 * highEdgeCeiling h j
      e ≤ 1089/5 + negativeCost h ∧ (e ≤ positiveCost h + 53 ∨
        (3 ≤ j ∧ 38 ≤ h + 4*j ∧ e ≤ positiveCost h + negativeCost j ∧ e ≤ pairCost h j + 53))) ∧
    (22 ≤ h → testRankOne 28 5 h (U_sharp tableU28 28 h) = true)

set_option maxRecDepth 100000 in
/-- Every clique size from one through twenty-eight has a verified numerical
branch. Translating a particular facet family into the row and triangle
hypotheses is a separate geometric step. -/
theorem cutoff_branch_coverage_m28 (h : ℕ) (lo : 1 ≤ h) (hi : h ≤ 28) :
    cutoffBranchM28 h := by
  unfold cutoffBranchM28
  split
  · interval_cases h <;> decide +kernel
  rename_i h2
  split
  · have : 3 ≤ h := by omega
    interval_cases h <;> decide +kernel
  rename_i h4
  split
  · exact ⟨coord_cut_5_5.1, coord_cut_5_5.2.le⟩
  rename_i h5
  split
  · exact ⟨⟨coord_cut_6_3.1, coord_cut_6_3.2.trans_le (by decide)⟩,
      ⟨coord_cut_6_4.1, coord_cut_6_4.2.le⟩, ⟨coord_cut_6_5.1, coord_cut_6_5.2.le⟩,
      ⟨coord_cut_6_6.1, coord_cut_6_6.2.le⟩⟩
  rename_i h6
  split
  · rename_i h17
    refine ⟨middle_row_checks_m28 h (by omega) h17, ?_⟩
    split
    · rename_i h9
      exact List.all_eq_true.mp small_middle_cases_m28 h (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · have result := List.all_eq_true.mp middle_signs_m28 (h-10) (List.mem_range.mpr (by omega))
      simpa only [show h-10+10=h by omega] using result
  · refine ⟨fun j hj => high_edge_budgets h j (by omega) hi hj, fun high => ?_⟩
    have mem : h ∈ ((List.range 29).filter fun i => testRankOne 28 5 i (U_sharp tableU28 28 i)) := by
      rw [rank_one_range_m28]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact (List.mem_filter.mp mem).2

open Finset LewScissorsAndBookCovers LewLab11 LewLab13

/-- The exact adjacent contribution to the two-step walk count is the sum of
common-neighbor counts. Each nonadjacent endpoint contributes at most four. -/
theorem facet_wedge_moment {n r : ℕ} (F : Finset (KSub n (r+1))) :
    let p := twiceRidgePairs F
    let C := ∑ u ∈ F, ∑ t ∈ neighbors F u, (neighbors (neighbors F u) t).card
    p^2 + 3*F.card*p + 4*F.card^2 ≤ F.card*C + 4*F.card^3 := by
  let d (u : KSub n (r+1)) := (neighbors F u).card
  have localBound (u) (hu : u ∈ F) :
      contacts (neighbors F u) F + 3*d u + 4 ≤ contacts (neighbors F u) (neighbors F u) + 4*F.card := by
    let N := neighbors F u
    let T := F.erase u \ N
    have nsub : N ⊆ F.erase u := by
      intro t ht
      refine mem_erase.mpr ⟨?_, (mem_filter.mp ht).1⟩
      rintro rfl
      simpa using (mem_filter.mp ht).2
    have dis : Disjoint N T := disjoint_sdiff
    have part : N ∪ T = F.erase u := union_sdiff_of_subset nsub
    have size : N.card + T.card + 1 = F.card := by
      rw [← card_union_of_disjoint dis, part, card_erase_add_one hu]
    obtain ⟨x,y,hx,hy⟩ := neighbor_coordinates N u (fun t ht => (mem_filter.mp ht).2)
    have farCap : contacts T N ≤ T.card*4 := by
      apply le_trans (sum_le_sum (g := fun _ => 4) (fun t (ht : t ∈ T) => ?_)) (by simp)
      apply LewLab13.four_common_neighbors u t N x y hx hy
      obtain ⟨her, hout⟩ := mem_sdiff.mp ht
      obtain ⟨ne, tf⟩ := mem_erase.mp her
      have one : (u.val \ t.val).card ≠ 1 := fun h => hout (mem_filter.mpr ⟨tf,h⟩)
      have zero : (u.val \ t.val).card ≠ 0 := by
        intro h
        have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
        exact ne (Subtype.ext (eq_of_subset_of_card_le sub (by rw [u.property,t.property])).symm)
      omega
    have rootCap : (neighbors N u).card ≤ N.card := card_le_card (filter_subset ..)
    have split : contacts F N = (neighbors N u).card + contacts N N + contacts T N := by
      unfold contacts
      rw [← sum_erase_add _ _ hu, ← part, sum_union dis]
      omega
    rw [contacts_sym N F, split]
    change _ + 3*N.card + 4 ≤ contacts N N + 4*F.card
    omega
  have walks : (∑ u ∈ F, ∑ t ∈ neighbors F u, d t) = ∑ u ∈ F, (d u)^2 := by
    simp only [neighbors, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    simp_rw [diff_sym _ t]
    rw [← sum_filter]
    simp [d, neighbors, sq]
  have total := sum_le_sum localBound
  change (∑ u ∈ F, ((∑ t ∈ neighbors F u, d t) + 3*d u + 4)) ≤
    ∑ u ∈ F, ((∑ t ∈ neighbors F u, (neighbors (neighbors F u) t).card) + 4*F.card) at total
  have deg : (∑ u ∈ F, d u) = twiceRidgePairs F := adjacency_sum F
  simp only [sum_add_distrib, ← mul_sum, walks, deg, sum_const, smul_eq_mul] at total
  have cs := sq_sum_le_card_mul_sum_sq (s := F) (f := d)
  rw [deg] at cs
  dsimp only
  nlinarith only [cs, Nat.mul_le_mul_left F.card total]

/-- Count two-step walks from each facet. An adjacent endpoint contributes
at most `b` common neighbors and a nonadjacent endpoint at most four. -/
theorem facet_wedge_bound {n r : ℕ} (F : Finset (KSub n (r+1))) (b : ℕ)
    (near : ∀ u ∈ F, ∀ t ∈ neighbors F u, (neighbors (neighbors F u) t).card ≤ b) :
    let p := twiceRidgePairs F
    p^2 + 3*F.card*p + 4*F.card^2 ≤ b*F.card*p + 4*F.card^3 := by
  have cap (u) (hu : u ∈ F) :
      (∑ t ∈ neighbors F u, (neighbors (neighbors F u) t).card) ≤ b * (neighbors F u).card := by
    simpa [Nat.mul_comm] using sum_le_sum (near u hu)
  have total := sum_le_sum cap
  rw [← mul_sum, adjacency_sum] at total
  have exactCount := facet_wedge_moment F
  dsimp only at exactCount ⊢
  nlinarith only [exactCount, Nat.mul_le_mul_left F.card total]

/-- If every adjacent pair has at most three common neighbors, counting
two-step walks controls both moments of the signed adjacency. -/
theorem few_common_neighbors_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (near : ∀ u ∈ F, ∀ t ∈ neighbors F u, (neighbors (neighbors F u) t).card ≤ 3) :
    sumTopEigs F 5 ≤ F.card + 5*(r : ℝ) + 10 := by
  classical
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  have wedge := facet_wedge_bound F 3 near
  dsimp only at wedge
  rw [hm] at wedge
  have edges : twiceRidgePairs F ≤ 290 := by
    by_contra! fail
    have tooMany := Nat.pow_le_pow_left (by omega : 291 ≤ twiceRidgePairs F) 2
    nlinarith only [wedge, tooMany]
  have energy : (twiceRidgePairs F : ℝ) ≤ 290 := by exact_mod_cast edges
  obtain ⟨tr₁,tr₂⟩ := facet_adjacency_moments F ι
  have tr₃ := facet_triangle_trace F ι 3 near
  have bound := cubic_matrix_m28 (facetAdjacency_hermitian F ι) 290 5 870
    (by norm_num) (by norm_num) (by norm_num) tr₁ (tr₂.le.trans energy) (by push_cast at tr₃; linarith)
  calc _ = _ := facet_top_five F ι
       _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left bound _
       _ = _ := by rw [hm]; push_cast; ring

open Finset LewScissorsAndBookCovers LewLab11 LewLab21

/-- The small-carrier walk estimate uses size four. A carrier of size five
or more is peeled off and leaves at most a complete graph on the complement. -/
private def smallContactLimit (t j : ℕ) : ℕ :=
  if j = 0 then 4*t*(t+5)/10 else j*(j-1) + 4*(t-j) + (t-j)*(t-j-1)

private theorem exterior_budgets (h j : ℕ) (low : 18 ≤ h) (high : h ≤ 20)
    (fit : j ≤ 28-h) (kind : j=0 ∨ 5 ≤ j) :
    let p : ℚ := (h*(h-1) + 4*(28-h) + smallContactLimit (28-h) j : ℕ)
    p ≤ 1089/5 + negativeCost h ∧ (p ≤ positiveCost h + 53 ∨
      (3 ≤ j ∧ 38 ≤ h+4*j ∧ p ≤ positiveCost h + negativeCost j ∧ p ≤ pairCost h j + 53)) := by
  have checked : ∀ a : Fin 3, ∀ z : Fin 11,
      let h := a.val+18
      let j := z.val
      let p : ℚ := (h*(h-1) + 4*(28-h) + smallContactLimit (28-h) j : ℕ)
      j ≤ 28-h → (j=0 ∨ 5 ≤ j) → p ≤ 1089/5 + negativeCost h ∧ (p ≤ positiveCost h + 53 ∨
        (3 ≤ j ∧ 38 ≤ h+4*j ∧ p ≤ positiveCost h + negativeCost j ∧ p ≤ pairCost h j + 53)) := by
    decide +kernel
  simpa only [show h - 18 + 18 = h by omega] using checked ⟨h-18, by omega⟩ ⟨j, by omega⟩
    (by simpa only [show h - 18 + 18 = h by omega] using fit) kind

/-- Any family of 28 facets with eighteen on a ridge satisfies the
rank-five inequality. At most ten exterior facets remain. Either their
largest carriers have at most four facets, when a two-step walk count
suffices, or a second carrier supplies another signed test block. -/
theorem eighteen_ridge_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (R : KSub n r) (large : 18 ≤ ridgeDegree F R) :
    sumTopEigs F 5 ≤ F.card + 5*(r : ℝ) + 10 := by
  classical
  by_cases veryLarge : 21 ≤ ridgeDegree F R
  · exact large_ridge_family_m28 F hm R veryLarge
  let S := ridgeBlock F R
  let T := F \ S
  have ssub : S ⊆ F := filter_subset ..
  have tsub : T ⊆ F := sdiff_subset
  have low : 18 ≤ S.card := large
  have high : S.card ≤ 20 := by change ridgeDegree F R ≤ 20; omega
  have size : T.card = 28 - S.card := (card_sdiff_of_subset ssub).trans (by rw [hm])
  have contact := contacts_after_removal F S ssub (ridge_carrier_cross F R)
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  let C := univ.filter fun i : I28 => (ι i).val ∈ S
  have ⟨card, pos⟩ := carrier_block_on F S ι ssub 1 (Bmat n r R)
    (fun t ht => by rw [sq, Bmat_sq_eq_Cmat]; simp [Cmat, (mem_filter.mp ht).2])
    (fun t ht u hu ne => by rw [one_mul]; exact kernel_common ne R (mem_filter.mp ht).2 (mem_filter.mp hu).2)
  let A := facetAdjacency F ι
  let hA := facetAdjacency_hermitian F ι
  let Target := sumTopEigs F 5 ≤ F.card + 5*(r : ℝ) + 10
  have finish (j : ℕ) (bound : j ≤ T.card) (kind : j=0 ∨ 5 ≤ j)
      (ext : twiceRidgePairs T ≤ smallContactLimit T.card j)
      (block : 3 ≤ j → ∃ (D : Finset I28) (t : I28 → ℝ), Disjoint C D ∧ D.card = j ∧
       (AlanLewEngine.SignedCliqueBlock A D 1 t ∨ AlanLewEngine.SignedCliqueBlock A D (-1) t)) : Target := by
    let p := S.card*(S.card-1) + 4*(28-S.card) + smallContactLimit (28-S.card) j
    have pcap : twiceRidgePairs F ≤ p := by
      change twiceRidgePairs F ≤ S.card*(S.card-1) + 4*T.card + twiceRidgePairs T at contact
      dsimp only [p]
      rw [← size]
      omega
    obtain ⟨tr,sq⟩ := facet_adjacency_moments F ι
    have energy : (A^2).trace ≤ (p : ℝ) := by rw [show A = _ from rfl,sq]; exact_mod_cast pcap
    have fit := bound.trans_eq size
    obtain ⟨neg,other⟩ := exterior_budgets S.card j low high fit kind
    have top := high_clique_matrix_of_budget hA tr low (by omega) fit energy neg other card
      (Or.inl rfl) pos block
    change topFive hA ≤ 33 at top
    calc sumTopEigs F 5 = _ := facet_top_five F ι
         _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left top _
         _ = _ := by rw [hm]; push_cast; ring
  have peel (B : Finset (KSub n (r+1))) (sub : B ⊆ T) (five : 5 ≤ B.card)
      (cross : ∀ t ∈ T \ B, (neighbors B t).card ≤ 2)
      (σ : ℝ) (sign : σ=1 ∨ σ= -1) (v : KSub n (r+1) → ℝ)
      (unit : ∀ t ∈ B, v t ^ 2 = 1)
      (signed : ∀ t ∈ B, ∀ u ∈ B, t ≠ u → kernel t u = σ*v t*v u) : Target := by
    refine finish B.card (card_le_card sub) (Or.inr five) ?_ ?_
    · simpa [smallContactLimit, show B.card ≠ 0 by omega] using carrier_contacts T B sub cross
    · intro _
      obtain ⟨hsize,hblock⟩ := carrier_block_on F B ι (sub.trans tsub) σ v unit signed
      refine ⟨univ.filter (fun i : I28 => (ι i).val ∈ B), fun i => v (ι i).val, ?_, hsize, ?_⟩
      · exact Finset.disjoint_left.mpr fun _ hc hd =>
          (mem_sdiff.mp (sub (mem_filter.mp hd).2)).2 (mem_filter.mp hc).2
      · rcases sign with rfl | rfl
        · exact Or.inl hblock
        · exact Or.inr hblock
  by_cases bigStar : ∃ V : KSub n r, 5 ≤ (ridgeBlock T V).card
  · obtain ⟨V,five⟩ := bigStar
    exact peel _ (filter_subset ..) five (ridge_carrier_cross T V) 1 (Or.inl rfl) (Bmat n r V)
      (fun t ht => by rw [sq, Bmat_sq_eq_Cmat]; simp [Cmat, (mem_filter.mp ht).2])
      (fun t ht u hu ne => by rw [one_mul]; exact kernel_common ne V (mem_filter.mp ht).2 (mem_filter.mp hu).2)
  by_cases bigCoface : ∃ Q : KSub n (r+2), 5 ≤ (cofaceBlock T Q).card
  · obtain ⟨Q,five⟩ := bigCoface
    refine peel _ (filter_subset ..) five ?_ (-1) (Or.inr rfl) (fun t => Bmat n (r+1) t Q) ?_ ?_
    · intro t ht
      obtain ⟨inside,out⟩ := mem_sdiff.mp ht
      exact coface_exterior_contacts _ Q (fun _ hi => (mem_filter.mp hi).2) t
        (fun h => out (mem_filter.mpr ⟨inside,h⟩))
    · intro t ht; rw [sq,Bmat_sq_eq_Cmat]; simp [Cmat,(mem_filter.mp ht).2]
    · intro t ht u hu ne
      rw [kernel_upper ne Q (mem_filter.mp ht).2 (mem_filter.mp hu).2]
      ring
  push Not at bigStar bigCoface
  apply finish 0 (Nat.zero_le _) (Or.inl rfl) _ (by omega)
  have walk := bounded_clique_walk (c := 3) T (fun V => by have := bigStar V; omega)
    (by decide) (fun Q => by have := bigCoface Q; omega)
  simp only [smallContactLimit, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at walk ⊢
  apply (Nat.le_div_iff_mul_le (by decide)).2
  nlinarith only [walk]

/-- A tangent bound for the square root in the cubic test. The denominator 28
makes the squared-energy term cancel against the two-step walk bound. -/
theorem five_ridge_matrix_m28 {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian) (p : ℝ)
    (dense : 265 ≤ p) (tr₁ : A.trace = 0) (tr₂ : (A^2).trace ≤ p)
    (tr₃ : (A^3).trace + p^2/28 ≤ 3*p + 3024) : topFive hA ≤ 33 := by
  let M := (p - 30492/115 + 196)/28
  apply cubic_matrix_m28 hA p M (3*p + 3024 - p^2/28) (by dsimp [M]; linarith)
  · dsimp [M]
    nlinarith only [sq_nonneg (p - 30492/115 - 196)]
  · dsimp [M]
    nlinarith only [dense]
  · exact tr₁
  · exact tr₂
  · linarith only [tr₃]

open AlanLewEngine

private theorem step_sizes {n r : ℕ} {u v : KSub n (r+1)} (adj : (u.val \ v.val).card = 1) :
    (u.val ∩ v.val).card = r ∧ (u.val ∪ v.val).card = r+2 := by
  have a := card_sdiff_add_card_inter u.val v.val
  have b := card_union_add_card_inter u.val v.val
  rw [u.property] at a b
  rw [v.property] at b
  omega

/-- The third facet of an exchange triangle either contains the pair's
    common ridge or lies inside the pair's common coface. -/
private theorem third_carrier {n r : ℕ} {u v w : KSub n (r+1)}
    (uv : (u.val \ v.val).card = 1) (uw : (u.val \ w.val).card = 1)
    (vw : (v.val \ w.val).card = 1) :
    u.val ∩ v.val ⊆ w.val ∨ w.val ⊆ u.val ∪ v.val := by
  by_cases core : u.val ∩ v.val ⊆ w.val
  · exact Or.inl core
  right
  obtain ⟨z, h, zw⟩ := not_subset.mp core
  obtain ⟨zu,zv⟩ := mem_inter.mp h
  have lost {a : Finset (Fin n)} (za : z ∈ a) (one : (a \ w.val).card = 1) : a.erase z ⊆ w.val := by
    have sz : a \ w.val = {z} := eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨za,zw⟩))
      (by simpa using one.le) |>.symm
    intro v hv
    by_contra miss
    exact (mem_erase.mp hv).1 (mem_singleton.mp (sz ▸ mem_sdiff.mpr ⟨(mem_erase.mp hv).2,miss⟩))
  have incl : (u.val ∪ v.val).erase z ⊆ w.val := by
    intro a ha
    obtain ⟨az, ain⟩ := mem_erase.mp ha
    exact (mem_union.mp ain).elim (fun x => lost zu uw (mem_erase.mpr ⟨az,x⟩))
      (fun x => lost zv vw (mem_erase.mpr ⟨az,x⟩))
  have eq := eq_of_subset_of_card_le incl (by
    rw [card_erase_of_mem (mem_union_left _ zu), (step_sizes uv).2,w.property]
    omega)
  exact eq ▸ erase_subset ..

private def spare {n r : ℕ} (F : Finset (KSub n (r+1))) (P : KSub n (r+1) → Prop)
    [DecidablePred P] (u v : KSub n (r+1)) := (F.filter P) \ {u,v}

private theorem spare_cap {n r : ℕ} (F : Finset (KSub n (r+1))) (P : KSub n (r+1) → Prop)
    [DecidablePred P] (u v : KSub n (r+1)) (hu : u ∈ F) (hv : v ∈ F) (ne : u ≠ v)
    (pu : P u) (pv : P v) {b : ℕ} (size : (F.filter P).card ≤ b+2) : (spare F P u v).card ≤ b := by
  have sub : ({u,v} : Finset _) ⊆ F.filter P :=
    insert_subset (mem_filter.mpr ⟨hu,pu⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,pv⟩))
  rw [spare,card_sdiff_of_subset sub,card_pair ne]
  omega

private theorem adjacency_off {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    {i j : I28} (ne : i ≠ j) :
    facetAdjacency F ι i j = kernel (ι i).val (ι j).val := by
  simp [facetAdjacency,Matrix.scalar_apply,ne,
    show LewScissorsAndBookCovers.gram F (ι i) (ι j) = kernel (ι i).val (ι j).val from rfl]

private def ridge_rows {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j : I28) :=
  spare F (fun w => (ι i).val.val ∩ (ι j).val.val ⊆ w.val) (ι i).val (ι j).val

private theorem ridge_row_cap {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (b : ℕ)
    (star : ∀ R : KSub n r, (F.filter (R.val ⊆ ·.val)).card ≤ b+2)
    (i j : I28) (hj : (ι j).val ∈ neighbors F (ι i).val) : (ridge_rows F ι i j).card ≤ b := by
  have uv := (mem_filter.mp hj).2
  let R : KSub n r := ⟨(ι i).val.val ∩ (ι j).val.val,(step_sizes uv).1⟩
  have ne : (ι i).val ≠ (ι j).val := by rintro eq; simp [eq] at uv
  exact spare_cap F (R.val ⊆ ·.val) _ _ (ι i).property (ι j).property ne inter_subset_left inter_subset_right (star R)

private theorem ridge_triangle {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j k : I28) :
    facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i ≤
      if (ι j).val ∈ neighbors F (ι i).val then
        (if (ι k).val ∈ ridge_rows F ι i j then (1:ℝ) else 0) else 0 := by
  have loose := triangle_indicator F ι i j k
  by_cases ij : (ι j).val ∈ neighbors F (ι i).val
  · simp only [ij,↓reduceIte] at loose ⊢
    by_cases know : (ι k).val ∈ ridge_rows F ι i j
    · rw [ite_eq_left know]
      exact loose.trans (by split_ifs <;> norm_num)
    · rw [ite_eq_right know]
      by_cases hit : (ι k).val ∈ neighbors (neighbors F (ι i).val) (ι j).val
      · obtain ⟨_, uv⟩ := mem_filter.mp ij
        obtain ⟨ki, vw⟩ := mem_filter.mp hit
        obtain ⟨_, uw⟩ := mem_filter.mp ki
        have ab : (ι i).val ≠ (ι j).val := by rintro e; simp [e] at uv
        have ac : (ι i).val ≠ (ι k).val := by rintro e; simp [e] at uw
        have bc : (ι j).val ≠ (ι k).val := by rintro e; simp [e] at vw
        have out : ¬ (ι i).val.val ∩ (ι j).val.val ⊆ (ι k).val.val := by
          intro core
          exact know (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(ι k).property,core⟩,
            by simpa only [mem_insert,mem_singleton,not_or] using And.intro ac.symm bc.symm⟩)
        let Q : KSub n (r+2) := ⟨(ι i).val.val ∪ (ι j).val.val,(step_sizes uv).2⟩
        have hc : (ι k).val.val ⊆ Q.val := (third_carrier uv uw vw).resolve_left out
        rw [adjacency_off F ι (fun h => ac (congrArg (fun z => (ι z).val) h)),
          adjacency_off F ι (fun h => bc.symm (congrArg (fun z => (ι z).val) h)),
          adjacency_off F ι (fun h => ab.symm (congrArg (fun z => (ι z).val) h)),
          kernel_upper ac Q subset_union_left hc,kernel_upper bc.symm Q hc subset_union_right,
          kernel_upper ab.symm Q subset_union_right subset_union_left]
        nlinarith only [sq_nonneg (Bmat n (r+1) (ι i).val Q * Bmat n (r+1) (ι j).val Q *
          Bmat n (r+1) (ι k).val Q)]
      · simpa only [hit,↓reduceIte] using loose
  · simpa only [ij,↓reduceIte] using loose

private theorem facet_abs_triangles {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) :
    (∑ i, ∑ j, ∑ k, |facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i|) =
      (∑ u ∈ F, LewLab11.contacts (neighbors F u) (neighbors F u) : ℕ) := by
  let N (i : I28) := neighbors F (ι i).val
  have pair (i j : I28) : (∑ k, |facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i|) =
      if (ι j).val ∈ N i then ((neighbors (N i) (ι j).val).card : ℝ) else 0 := by
    simp only [triangle_abs]
    by_cases h : (ι j).val ∈ N i
    · simp only [N] at h ⊢
      simp only [h,↓reduceIte]
      exact equiv_indicator F ι _ ((filter_subset ..).trans (filter_subset ..))
    · simp only [N] at h ⊢
      simp [h]
  simp_rw [pair]
  have row (i : I28) : (∑ j : I28, if (ι j).val ∈ N i then ((neighbors (N i) (ι j).val).card : ℝ) else 0) =
      (LewLab11.contacts (N i) (N i) : ℝ) := by
    rw [ι.sum_comp (fun t : F => if t.val ∈ N i then ((neighbors (N i) t.val).card : ℝ) else 0),
      Finset.sum_coe_sort (s := F) (f := fun t => if t ∈ N i then ((neighbors (N i) t).card : ℝ) else 0),
      ← sum_filter]
    simp [LewLab11.contacts,filter_mem_eq_inter,inter_eq_right.mpr (show N i ⊆ F from filter_subset ..)]
  simp_rw [row]
  rw [show (fun i => (LewLab11.contacts (N i) (N i) : ℝ)) =
      (fun i => (LewLab11.contacts (neighbors F (ι i).val) (neighbors F (ι i).val) : ℝ)) from rfl,
    ι.sum_comp (fun t : F => (LewLab11.contacts (neighbors F t.val) (neighbors F t.val) : ℝ)),
    Finset.sum_coe_sort (s := F) (f := fun t => (LewLab11.contacts (neighbors F t) (neighbors F t) : ℝ))]
  norm_cast

/-- A directed signed triangle and its absolute value cancel on a common coface.
    Only facets through the common ridge can contribute twice. -/
theorem signed_triangle_common_bound {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (b : ℕ)
    (star : ∀ R : KSub n r, (F.filter (R.val ⊆ ·.val)).card ≤ b+2) :
    ((facetAdjacency F ι)^3).trace + (∑ u ∈ F, LewLab11.contacts (neighbors F u) (neighbors F u) : ℕ)
      ≤ 2 * (b : ℝ) * twiceRidgePairs F := by
  let w (i j k : I28) := facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i
  have tri (i j k : I28) : (w i j k + |w i j k|)/2 ≤
      if (ι j).val ∈ neighbors F (ι i).val then
        (if (ι k).val ∈ ridge_rows F ι i j then (1:ℝ) else 0) else 0 := by
    have s := ridge_triangle F ι i j k
    change w i j k ≤ _ at s
    by_cases pos : 0 ≤ w i j k
    · rw [abs_of_nonneg pos]
      linarith only [s]
    · rw [abs_of_nonpos (le_of_not_ge pos)]
      split_ifs <;> linarith
  have bound := tally_rows F ι b _ (ridge_rows F ι) (fun _ _ => sdiff_subset.trans (filter_subset ..))
    (ridge_row_cap F ι b star) tri
  have signed : (∑ i, ∑ j, ∑ k, w i j k) = ((facetAdjacency F ι)^3).trace := by
    simp only [w,pow_succ,pow_zero,one_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sum_mul]
  simp only [← sum_div,sum_add_distrib,signed] at bound
  rw [← facet_abs_triangles F ι]
  change _ + (∑ i, ∑ j, ∑ k, |w i j k|) ≤ _
  linarith

/-- Lew's inequality with at most five facets on each ridge, in every
dimension and for arbitrary coface sizes. -/
theorem five_ridge_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (star : ∀ R : KSub n r, (F.filter (R.val ⊆ ·.val)).card ≤ 5) :
    sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 := by
  by_cases sparse : twiceRidgePairs F ≤ 264
  · exact sparse_family_m28 F hm sparse
  classical
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  let p := twiceRidgePairs F
  let C := ∑ u ∈ F, contacts (neighbors F u) (neighbors F u)
  have walks := facet_wedge_moment F
  rw [hm] at walks
  change p^2 + 3*28*p + 4*28^2 ≤ 28*C + 4*28^3 at walks
  have realWalks : (p : ℝ)^2 + 3*28*p + 4*28^2 ≤ 28*(C : ℝ) + 4*28^3 := by
    exact_mod_cast walks
  have signed := signed_triangle_common_bound F ι 3 star
  change ((facetAdjacency F ι)^3).trace + (C : ℝ) ≤ 2*(3 : ℝ)*p at signed
  obtain ⟨tr₁,tr₂⟩ := facet_adjacency_moments F ι
  have bound := five_ridge_matrix_m28 (facetAdjacency_hermitian F ι) p
    (by exact_mod_cast (show 265 ≤ p from Nat.lt_of_not_ge sparse)) tr₁ tr₂.le
    (by linarith only [realWalks, signed])
  calc _ = _ := facet_top_five F ι
       _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left bound _
       _ = _ := by rw [hm]; push_cast; ring

/-- Centering the signed two-step walk count by two makes the trace of its
square large whenever the leading five eigenvalues have sum greater than 33. -/
theorem mixed_quartic_matrix_m28 {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian)
    (bound : (A^4).trace + 4*(A^3).trace + 4*(A^2).trace ≤ 16000) : topFive hA ≤ 33 := by
  let d := orderedSpectrum hA
  let x (i : Fin 5) := d (i.castAdd 23)
  let y (j : Fin 23) := d (j.natAdd 5)
  let g (z : ℝ) := z^2 + 2*z
  have moments :
      (∑ i, (g (x i))^2) + (∑ j, (g (y j))^2) ≤ 16000 := by
    have expand (z : ℝ) : (g z)^2 = z^4 + 4*z^3 + 4*z^2 := by dsimp [g]; ring
    simp only [expand, sum_add_distrib, ← mul_sum]
    rw [split_matrix_moment (k:=5) (l:=23) hA 2, split_matrix_moment (k:=5) (l:=23) hA 3,
      split_matrix_moment (k:=5) (l:=23) hA 4] at bound
    change (∑ i, x i^4) + (∑ j, y j^4) + 4*((∑ i, x i^3) + (∑ j, y j^3)) +
      4*((∑ i, x i^2) + (∑ j, y j^2)) ≤ 16000 at bound
    linarith only [bound]
  have tail := sum_nonneg (s:=univ) (fun (j : Fin 23) _ => sq_nonneg (g (y j)))
  have lead := sum_nonneg (s:=univ) (fun (i : Fin 5) _ => sq_nonneg (x i - 33/5))
  have shifted := sum_nonneg (s:=univ) (fun (i : Fin 5) _ => sq_nonneg (g (x i) - 56))
  rw [sum_deviations] at lead shifted
  simp only [g, sum_add_distrib, ← mul_sum] at shifted
  change (∑ i, x i) ≤ 33
  norm_num only [Nat.cast_ofNat] at lead shifted
  linarith only [lead, shifted, tail, moments]

private def coface_rows {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j : I28) :=
  spare F (fun w => w.val ⊆ (ι i).val.val ∪ (ι j).val.val) (ι i).val (ι j).val

private theorem coface_row_cap {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (b : ℕ)
    (coface : ∀ Q : KSub n (r+2), (F.filter (·.val ⊆ Q.val)).card ≤ b+2)
    (i j : I28) (hj : (ι j).val ∈ neighbors F (ι i).val) : (coface_rows F ι i j).card ≤ b := by
  have uv := (mem_filter.mp hj).2
  let Q : KSub n (r+2) := ⟨(ι i).val.val ∪ (ι j).val.val,(step_sizes uv).2⟩
  have ne : (ι i).val ≠ (ι j).val := by rintro eq; simp [eq] at uv
  exact spare_cap F (·.val ⊆ Q.val) _ _ (ι i).property (ι j).property ne subset_union_left subset_union_right (coface Q)

private theorem coface_triangle {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j k : I28)
    (ij : (ι j).val ∈ neighbors F (ι i).val) :
    -(facetAdjacency F ι i k * facetAdjacency F ι k j * facetAdjacency F ι j i) ≤
      if (ι k).val ∈ coface_rows F ι i j then (1:ℝ) else 0 := by
  have val := triangle_abs F ι i j k
  rw [ite_eq_left ij] at val
  have loose := (neg_le_abs _).trans_eq val
  by_cases know : (ι k).val ∈ coface_rows F ι i j
  · rw [ite_eq_left know]
    exact loose.trans (by split_ifs <;> norm_num)
  · rw [ite_eq_right know]
    by_cases hit : (ι k).val ∈ neighbors (neighbors F (ι i).val) (ι j).val
    · obtain ⟨_, uv⟩ := mem_filter.mp ij
      obtain ⟨ki, vw⟩ := mem_filter.mp hit
      obtain ⟨_, uw⟩ := mem_filter.mp ki
      have ab : (ι i).val ≠ (ι j).val := by rintro e; simp [e] at uv
      have ac : (ι i).val ≠ (ι k).val := by rintro e; simp [e] at uw
      have bc : (ι j).val ≠ (ι k).val := by rintro e; simp [e] at vw
      have out : ¬ (ι k).val.val ⊆ (ι i).val.val ∪ (ι j).val.val := by
        intro inside
        exact know (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(ι k).property,inside⟩,
          by simpa only [mem_insert,mem_singleton,not_or] using And.intro ac.symm bc.symm⟩)
      let R : KSub n r := ⟨(ι i).val.val ∩ (ι j).val.val,(step_sizes uv).1⟩
      have core : R.val ⊆ (ι k).val.val := (third_carrier uv uw vw).resolve_right out
      rw [adjacency_off F ι (fun h => ac (congrArg (fun z => (ι z).val) h)),
        adjacency_off F ι (fun h => bc.symm (congrArg (fun z => (ι z).val) h)),
        adjacency_off F ι (fun h => ab.symm (congrArg (fun z => (ι z).val) h)),
        kernel_common ac R inter_subset_left core,kernel_common bc.symm R core inter_subset_right,
        kernel_common ab.symm R inter_subset_right inter_subset_left]
      nlinarith only [sq_nonneg (Bmat n r R (ι i).val * Bmat n r R (ι j).val * Bmat n r R (ι k).val)]
    · simpa only [hit,↓reduceIte] using loose

private theorem signed_row_bound {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    (w : I28 → ℝ) (S : Finset (KSub n (r+1))) (sub : S ⊆ F) {b : ℕ} (limit : S.card ≤ b)
    (pos : ∀ k, w k ≤ if (ι k).val ∈ S then (1:ℝ) else 0) :
    (∑ k, |w k|) + (∑ k, w k) ≤ 2 * (b : ℝ) := by
  have each (k : I28) : |w k|+w k ≤ 2*(if (ι k).val ∈ S then (1:ℝ) else 0) := by
    have h := pos k
    by_cases sign : 0 ≤ w k
    · rw [abs_of_nonneg sign]
      linarith
    · rw [abs_of_nonpos (le_of_not_ge sign)]
      split_ifs <;> linarith
  have row := sum_le_sum (s := univ) (fun k _ => each k)
  rw [sum_add_distrib,← mul_sum,equiv_indicator F ι S sub] at row
  exact row.trans (by exact_mod_cast Nat.mul_le_mul_left 2 limit)

private theorem mixed_adjacent_scalar {L s : ℝ} (b : ℕ) (cases : b = 4 ∨ b = 5)
    (pos : L+s ≤ 2*(b : ℝ)) (neg : L-s ≤ 14) (small : |s| ≤ L) :
    3*L + (s+2)^2 ≤ 48 + 16*((b : ℝ)-4) := by
  have low : -7 ≤ s := by linarith [neg_le_abs s]
  have up : s ≤ (b : ℝ) := by linarith [le_abs_self s]
  rcases cases with rfl | rfl <;> norm_num only [Nat.cast_ofNat] at * <;> by_cases h : s ≤ -4
  all_goals first
    | nlinarith only [neg, mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by linarith)
        (show 0 ≤ s+7 by linarith)]
    | nlinarith only [pos, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s+5 by linarith)
        (show s-4 ≤ 0 by linarith)]
    | nlinarith only [pos, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s+6 by linarith)
        (show s-5 ≤ 0 by linarith)]

theorem mixed_adjacent_cost {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    (b : ℕ) (cases : b=4 ∨ b=5)
    (coface : ∀ Q : KSub n (r+2), (F.filter (·.val ⊆ Q.val)).card ≤ 9)
    (i j : I28) (ij : (ι j).val ∈ neighbors F (ι i).val) (limit : (ridge_rows F ι i j).card ≤ b) :
    3*((neighbors (neighbors F (ι i).val) (ι j).val).card : ℝ) + (((facetAdjacency F ι)^2) i j + 2 * facetAdjacency F ι i j)^2 ≤ 48 + 16*((b : ℝ)-4) := by
  let A := facetAdjacency F ι
  let w (k : I28) := A i k * A k j * A j i
  let L := (neighbors (neighbors F (ι i).val) (ι j).val).card
  have absSum : (∑ k, |w k|) = (L : ℝ) := by
    simp only [w,A,triangle_abs,ij,↓reduceIte]
    exact equiv_indicator F ι _ ((filter_subset ..).trans (filter_subset ..))
  have pos := signed_row_bound F ι w (ridge_rows F ι i j) (sdiff_subset.trans (filter_subset ..))
    limit (fun k => by simpa only [ij,↓reduceIte] using ridge_triangle F ι i j k)
  have neg := signed_row_bound F ι (fun k => -w k) (coface_rows F ι i j) (sdiff_subset.trans (filter_subset ..))
    (coface_row_cap F ι 7 coface i j ij) (coface_triangle F ι i j · ij)
  rw [absSum] at pos
  simp only [abs_neg,sum_neg_distrib,absSum,← sub_eq_add_neg] at neg
  have small := (Finset.abs_sum_le_sum_abs w univ).trans_eq absSum
  have total := mixed_adjacent_scalar b cases pos (by norm_num at neg; linarith only [neg]) small
  have sji : |A j i| = 1 := by
    rw [show A j i = A i j by simpa using (facetAdjacency_hermitian F ι).apply i j]
    simpa only [ij,↓reduceIte] using adj_abs F ι i j
  have square : (A j i)^2 = 1 := by rw [← sq_abs,sji]; norm_num
  have signed : (∑ k, w k) = (A^2) i j * A j i := by simp [w,pow_two,Matrix.mul_apply,sum_mul]
  have same : A i j = A j i := by simpa using (facetAdjacency_hermitian F ι).apply j i
  have cost : ((A^2) i j * A j i + 2)^2 = ((A^2) i j + 2 * A i j)^2 := by
    rw [same]
    nlinarith only [square, congrArg (fun z : ℝ => ((A^2) i j)^2*z) square]
  simpa only [signed,cost] using total

open Finset LewScissorsAndBookCovers LewLab11 LewLab13 Matrix

private def signedEntry {n r : ℕ} (u v : KSub n (r+1)) : ℝ :=
  if u = v then 0 else kernel u v

private theorem signedEntry_eq {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F) (i j : I28) :
    facetAdjacency F ι i j = signedEntry (ι i).val (ι j).val := by
  by_cases eq : i = j
  · subst j; simp [facetAdjacency, Matrix.scalar_apply, gram_diag, signedEntry]
  · have ne : (ι i).val ≠ (ι j).val := fun h => eq (ι.injective (Subtype.ext h))
    simp [facetAdjacency,Matrix.scalar_apply,eq,signedEntry,ne,
      show (LewScissorsAndBookCovers.gram F) (ι i) (ι j) = kernel (ι i).val (ι j).val from rfl]

private theorem signedEntry_abs {n r : ℕ} (u v : KSub n (r+1)) :
    |signedEntry u v| = if (u.val \ v.val).card = 1 then 1 else 0 := by
  by_cases eq : u=v
  · subst v; simp [signedEntry]
  · simp only [signedEntry,ite_eq_right eq,kernel_abs eq]

private theorem common_abs_sum {n r : ℕ} (S : Finset (KSub n (r+1))) (u v : KSub n (r+1)) :
    ∑ w ∈ S, |signedEntry u w * signedEntry w v| =
      ((neighbors (neighbors S u) v).card : ℝ) := by
  simp only [abs_mul, signedEntry_abs, neighbors, filter_filter, card_filter, Nat.cast_sum]
  apply sum_congr rfl; intro w _
  rw [diff_sym w v]
  by_cases a : (u.val \ w.val).card = 1 <;> by_cases b : (v.val \ w.val).card = 1 <;> simp [a,b]

/-- On the full simplex the boundary Gram squared is n times the Gram. At a
nonadjacent pair the full sum of signed length-two walks therefore vanishes. -/
private theorem full_two_step_zero {n r : ℕ} {u v : KSub n (r+1)} (uv : kernel u v = 0) :
    ∑ w, signedEntry u w * signedEntry w v = 0 := by
  let B := Bmat n r
  let D := Bmat n (r+1)
  let K := Bᵀ * B
  have full : K * K = (n : ℝ) • K := by
    have lap := BBT_add_DTD_eq_nI n r
    change D*Dᵀ + K = _ at lap
    have kill : K*D = 0 := by
      rw [show K = Bᵀ*B from rfl, Matrix.mul_assoc, show B*D = 0 from LewLab.boundary_squared_zero n r,
        Matrix.mul_zero]
    have both := congrArg (K*·) lap
    simpa only [mul_add,← Matrix.mul_assoc K D,kill,Matrix.zero_mul,zero_add,Matrix.mul_smul,mul_one] using both
  have entry :=  congrFun (congrFun full u) v
  change ∑ w, kernel u w * kernel w v = (n : ℝ)*kernel u v at entry
  calc
    _ = ∑ w, kernel u w * kernel w v := by
      apply sum_congr rfl; intro w _
      by_cases a : u=w
      · subst w; simp [signedEntry,uv]
      by_cases b : w=v
      · subst w; simp [signedEntry,uv]
      simp [signedEntry,a,b]
    _ = 0 := by simpa [uv] using entry

/-- A nonadjacent pair has at most four possible intermediate facets.
Completing the family cancels the signed sum, so a selected signed sum has
absolute value at most both the selected and the omitted counts. -/
theorem mixed_far_cost {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    (i j : I28) (ij : i ≠ j) (far : (ι j).val ∉ neighbors F (ι i).val) :
    3*((neighbors (neighbors F (ι i).val) (ι j).val).card : ℝ) +
      (((facetAdjacency F ι)^2) i j)^2 ≤ 12 := by
  classical
  let u := (ι i).val
  let v := (ι j).val
  let N (G : Finset (KSub n (r+1))) := neighbors (neighbors G u) v
  have ne : u ≠ v := fun h => ij (ι.injective (Subtype.ext h))
  have off : (u.val \ v.val).card ≠ 1 :=
    fun h => far (mem_filter.mpr ⟨(ι j).property,h⟩)
  have farDist : 2 ≤ (u.val \ v.val).card := by
    have nz : (u.val \ v.val).card ≠ 0 := by
      intro h
      exact ne (Subtype.ext (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
        (card_eq_zero.mp h)) (by rw [u.property,v.property])))
    omega
  have cap : (N univ).card ≤ 4 := by
    let S := neighbors univ u
    obtain ⟨a,b,ha,hb⟩ := neighbor_coordinates S u (fun t ht => (mem_filter.mp ht).2)
    exact four_common_neighbors u v S a b ha hb farDist
  let f (w : KSub n (r+1)) := signedEntry u w * signedEntry w v
  have cancel : ∑ w, f w = 0 := full_two_step_zero (not_ne_iff.mp (fun nz => off ((kernel_nonzero_iff ne).1 nz)))
  have selection : ∑ w ∈ F, f w = -(∑ w ∈ Fᶜ, f w) := by
    apply eq_neg_of_add_eq_zero_left
    rwa [sum_add_sum_compl]
  have cost (G : Finset (KSub n (r+1))) : |∑ w ∈ G, f w| ≤ (N G).card := by
    exact (Finset.abs_sum_le_sum_abs ..).trans_eq (common_abs_sum G u v)
  have split : (N F).card + (N Fᶜ).card = (N univ).card := by
    have total := sum_add_sum_compl F (fun w => |f w|)
    change (∑ w ∈ F, |signedEntry u w * signedEntry w v|) + _ = _ at total
    exact_mod_cast (by simpa only [f, common_abs_sum] using total :
      ((N F).card : ℝ) + (N Fᶜ).card = (N univ).card)
  have short := cost F
  have complement := cost Fᶜ
  rw [← abs_neg (∑ w ∈ Fᶜ, f w), ← selection] at complement
  have short2 : |∑ w ∈ F, f w| ≤ 4 - ((N F).card : ℝ) := by
    have s : (N F).card+(N Fᶜ).card ≤ 4 := split.le.trans cap
    have rr : ((N F).card : ℝ) + ((N Fᶜ).card : ℝ) ≤ 4 := by exact_mod_cast s
    linarith only [rr,complement]
  have entry : ((facetAdjacency F ι)^2) i j = ∑ w ∈ F, f w := by
    rw [sq, Matrix.mul_apply]
    simp only [signedEntry_eq]
    rw [ι.sum_comp (fun w : F => f w.val), sum_coe_sort]
  rw [entry]
  change 3*((N F).card : ℝ) + (∑ w ∈ F, f w)^2 ≤ 12
  have card : (N F).card ≤ 4 := by omega
  have bound₁ := sq_le_sq' ((neg_le_neg short).trans (neg_abs_le _)) ((le_abs_self _).trans short)
  have bound₂ := sq_le_sq' ((neg_le_neg short2).trans (neg_abs_le _)) ((le_abs_self _).trans short2)
  generalize hz : (N F).card = k at *
  interval_cases k <;> push_cast at bound₁ bound₂ ⊢ <;> nlinarith only [bound₁,bound₂]

/-- Bound the squared norm of the shifted two-step matrix by summing over
ordered endpoint pairs. Cauchy–Schwarz bounds the squared degrees from below. -/
private theorem mixed_quartic_sum (A W E : Matrix I28 I28 ℝ)
    (aSym : A.IsHermitian) (wSym : ∀ i j, W i j = W j i)
    (wDiag : ∀ i, W i i = 0) (aDiag : ∀ i, A i i = 0)
    (diagA : ∀ i, (A^2) i i = ∑ j, W i j) (diagW : ∀ i, (W^2) i i = ∑ j, W i j)
    (nonneg : ∀ i j, 0 ≤ E i j) (budget : (∑ i, ∑ j, E i j) ≤ 98)
    (off : ∀ i j, i ≠ j → 3*(W^2) i j + ((A^2) i j + 2*A i j)^2 ≤ 12 + 36*W i j + 16*E i j) :
    (A^4).trace + 4*(A^3).trace + 4*(A^2).trace ≤ 16000 := by
  let d (i : I28) := ∑ j, W i j
  have allWalks : (∑ i, ∑ j, (W^2) i j) = ∑ i, (d i)^2 := by
    simp only [sq W, Matrix.mul_apply]
    calc ∑ i : I28, ∑ j : I28, ∑ k : I28, W i k * W k j =
         ∑ i : I28, ∑ k : I28, W i k * d k := by
          apply sum_congr rfl; intro i _
          rw [sum_comm]
          simp only [d,mul_sum]
         _ = ∑ k : I28, (d k)^2 := by
          rw [sum_comm]
          apply sum_congr rfl; intro k _
          rw [← sum_mul, show ∑ i, W i k = d k from sum_congr rfl (fun i _ => wSym i k), sq]
  let B := A^2 + 2 • A
  have be (i j) : B i j = (A^2) i j + 2*A i j := by
    change (A^2 + (2 : ℕ) • A) i j = _
    rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have sym (i j) : B i j = B j i := by
    simpa only [be] using
      congrArg₂ (fun (x y : ℝ) => x + 2*y)
        (show (A^2) i j = (A^2) j i by simpa using (aSym.pow 2).apply j i)
        (show A i j = A j i by simpa using aSym.apply j i)
  have square : ∑ i, ∑ j, (B i j)^2 = (B^2).trace := by
    rw [sq B]
    apply sum_congr rfl; intro i _
    change (∑ j, (B i j)^2) = ∑ j, B i j * B j i
    exact sum_congr rfl (fun j _ => by rw [sq (B i j), sym i j])
  have bill (i j : I28) : 3*(W^2) i j + (B i j)^2 ≤
      (if j = i then (d i)^2 + 3*d i - 12 else 0) + 12 + 36*W i j + 16*E i j := by
    by_cases eq : j=i
    · subst j
      have h := nonneg i i
      simp [be,diagW,diagA,wDiag,aDiag,d]
      linarith
    · simpa only [eq,ite_false,zero_add,be] using off i j (Ne.symm eq)
  have total := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => bill i j))
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ, Fintype.card_fin, Nat.cast_ofNat, nsmul_eq_mul,
    allWalks, square] at total
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := d)
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at cs
  have norm : (B^2).trace ≤ 16000 := by
    change 3*(∑ i, (d i)^2) + (B^2).trace ≤ (∑ i, (d i)^2) + 3*(∑ i, d i) - _ + _ +
      36*(∑ i, d i) + 16*(∑ i, ∑ j, E i j) at total
    nlinarith only [cs, total, budget, sq_nonneg ((∑ i, d i)-273)]
  have expand : B^2 = A^4 + 4 • A^3 + 4 • A^2 := by dsimp [B]; noncomm_ring
  rw [expand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul] at norm
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using norm

theorem mixed_quartic_bound {n r : ℕ} (F : Finset (KSub n (r+1))) (ι : I28 ≃ F)
    (S : Finset (KSub n r)) (few : S.card ≤ 2) (star : ∀ R, ridgeDegree F R ≤ 7)
    (small : ∀ R ∉ S, ridgeDegree F R ≤ 6)
    (coface : ∀ Q : KSub n (r+2), (F.filter (·.val ⊆ Q.val)).card ≤ 9) :
    ((facetAdjacency F ι)^4).trace + 4*((facetAdjacency F ι)^3).trace +
      4*((facetAdjacency F ι)^2).trace ≤ 16000 := by
  let A := facetAdjacency F ι
  let W : Matrix I28 I28 ℝ := fun i j => |A i j|
  have sym (i j) : A i j = A j i := by simpa using (facetAdjacency_hermitian F ι).apply j i
  have ws (i j) : W i j = W j i := congrArg abs (sym i j)
  have indicator (i j) : W i j = if (ι j).val ∈ neighbors F (ι i).val then 1 else 0 := by
    simp [W,A,signedEntry_eq,signedEntry_abs,neighbors]
  have idempotent (i j) : (W i j)^2 = W i j := by rw [indicator]; split <;> norm_num
  have dg (i) : W i i = 0 := by simp [indicator,neighbors]
  have ga (i) : (A^2) i i = ∑ j, W i j := by
    rw [sq,Matrix.mul_apply]; apply sum_congr rfl; intro j _
    rw [← sym i j,← sq, ← sq_abs, ← idempotent i j]
  have gw (i) : (W^2) i i = ∑ j, W i j := by
    rw [sq,Matrix.mul_apply]; apply sum_congr rfl; intro j _
    rw [← ws i j,← sq,idempotent]
  have paths (i j) : (W^2) i j = ((neighbors (neighbors F (ι i).val) (ι j).val).card : ℝ) := by
    rw [sq,Matrix.mul_apply]
    simp only [W,A,signedEntry_eq,← abs_mul]
    rw [ι.sum_comp (fun w : F => |signedEntry (ι i).val w.val * signedEntry w.val (ι j).val|),
        sum_coe_sort (s := F) (f := fun w => |signedEntry (ι i).val w * signedEntry w (ι j).val|),common_abs_sum]
  have diagA (i) : A i i = 0 := abs_eq_zero.mp (dg i)
  let inc (R : KSub n r) (i : I28) : ℝ := if R.val ⊆ (ι i).val.val then 1 else 0
  let E (i j : I28) : ℝ := ∑ R ∈ S, inc R i * inc R j
  have pos (R : KSub n r) (i) : 0 ≤ inc R i := by dsimp [inc]; split <;> norm_num
  have nonneg (i j) : 0 ≤ E i j := sum_nonneg (fun R _ => mul_nonneg (pos R i) (pos R j))
  have degree (R : KSub n r) : (∑ i, inc R i) = (ridgeDegree F R : ℝ) := by
    simpa only [inc, mem_filter, (ι _).property, true_and, ridgeDegree] using
      equiv_indicator F ι (F.filter (R.val ⊆ ·.val)) (filter_subset ..)
  have budget : (∑ i, ∑ j, E i j) ≤ 98 := by
    calc (∑ i, ∑ j, E i j) = ∑ R ∈ S, (ridgeDegree F R : ℝ)^2 := by
          simp only [E, sum_comm (s:=univ) (t:=S), ← mul_sum, ← sum_mul, degree, sq]
         _ ≤ ∑ _R ∈ S, (49 : ℝ) := by
          apply sum_le_sum; intro R _
          have bound : (ridgeDegree F R : ℝ) ≤ 7 := by exact_mod_cast star R
          nlinarith only [mul_nonneg (show 0 ≤ 7-(ridgeDegree F R : ℝ) by linarith)
            (show 0 ≤ 7+(ridgeDegree F R : ℝ) by positivity)]
         _ ≤ 98 := by simp; exact_mod_cast (show S.card*49 ≤ 98 by omega)
  apply mixed_quartic_sum A W E (facetAdjacency_hermitian F ι) ws dg diagA ga gw nonneg budget
  intro i j ij
  rw [paths,indicator]
  by_cases touch : (ι j).val ∈ neighbors F (ι i).val
  · simp only [touch,↓reduceIte,mul_one,show (12:ℝ)+36=48 by norm_num]
    let R : KSub n r := ⟨(ι i).val.val ∩ (ι j).val.val,(step_sizes (mem_filter.mp touch).2).1⟩
    by_cases marked : R ∈ S
    · have one : 1 ≤ E i j := by
        have z := single_le_sum (f:=fun V => inc V i * inc V j)
          (fun V (_ : V ∈ S) => mul_nonneg (pos V i) (pos V j)) marked
        simpa only [inc, R, inter_subset_left, inter_subset_right, ite_true, one_mul] using z
      have h := mixed_adjacent_cost F ι 5 (Or.inr rfl) coface i j touch (ridge_row_cap F ι 5 star i j touch)
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, one]
    · have ne : (ι i).val ≠ (ι j).val := fun h => ij (ι.injective (Subtype.ext h))
      have limit : (ridge_rows F ι i j).card ≤ 4 := spare_cap F (R.val ⊆ ·.val) _ _
        (ι i).property (ι j).property ne inter_subset_left inter_subset_right (small R marked)
      have h := mixed_adjacent_cost F ι 4 (Or.inl rfl) coface i j touch limit
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, nonneg i j]
  · have zero : A i j = 0 := abs_eq_zero.mp (show W i j = 0 by simp [indicator,touch])
    simp only [touch,↓reduceIte,mul_zero,add_zero,zero]
    linarith only [mixed_far_cost F ι i j ij touch, nonneg i j]

/-- At most two ridges of size seven can contribute at most 98 exceptional
ordered pairs, counting also their diagonals. -/
theorem two_seven_ridges_of_coface_cap_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card=28)
    (S : Finset (KSub n r)) (few : S.card ≤ 2) (star : ∀ R, ridgeDegree F R ≤ 7)
    (small : ∀ R ∉ S, ridgeDegree F R ≤ 6)
    (coface : ∀ Q : KSub n (r+2), (F.filter (·.val ⊆ Q.val)).card ≤ 9) :
    sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 := by
  classical
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  have bound := mixed_quartic_matrix_m28 (facetAdjacency_hermitian F ι)
    (mixed_quartic_bound F ι S few star small coface)
  calc _ = _ := facet_top_five F ι
       _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left bound _
       _ = _ := by rw [hm]; push_cast; ring

open Finset AlanLewEngine LewLab21 LewLab11 LewLab13 LewScissorsAndBookCovers

/-- A ridge gives a positive clique and a coface gives a negative clique. -/
abbrev Carrier (n r : ℕ) := KSub n r ⊕ KSub n (r+2)

/-- Facets incident with the indicated ridge or coface. -/
def carrierFacets {n r : ℕ} (G : Finset (KSub n (r+1))) : Carrier n r → Finset (KSub n (r+1))
  | .inl R => ridgeBlock G R
  | .inr Q => cofaceBlock G Q

private theorem carrier_subset {n r : ℕ} (G : Finset (KSub n (r+1))) (c : Carrier n r) :
    carrierFacets G c ⊆ G := by cases c <;> exact filter_subset ..

private theorem carrier_mono {n r : ℕ} {F G : Finset (KSub n (r+1))} (sub : G ⊆ F)
    (a : Carrier n r) : carrierFacets G a ⊆ carrierFacets F a := by
  cases a <;> exact filter_subset_filter _ sub

private theorem carrier_signed {n r : ℕ} (F G : Finset (KSub n (r+1))) (sub : G ⊆ F)
    (ι : I28 ≃ F) (c : Carrier n r) :
    let S := carrierFacets G c
    let C := univ.filter fun i : I28 => (ι i).val ∈ S
    C.card = S.card ∧ ∃ s, SignedCliqueBlock (facetAdjacency F ι) C
      (Sum.elim (fun _ => 1) (fun _ => -1) c) s := by
  cases c with
  | inl R =>
    obtain ⟨size, signed⟩ := carrier_block_on F (ridgeBlock G R) ι ((filter_subset ..).trans sub)
      1 (Bmat n r R)
      (fun t ht => by rw [sq, Bmat_sq_eq_Cmat]; simp [Cmat, (mem_filter.mp ht).2])
      (fun t ht u hu ne => by rw [one_mul]; exact kernel_common ne R (mem_filter.mp ht).2 (mem_filter.mp hu).2)
    exact ⟨size, _, signed⟩
  | inr Q =>
    obtain ⟨size, signed⟩ := carrier_block_on F (cofaceBlock G Q) ι ((filter_subset ..).trans sub)
      (-1) (fun t => Bmat n (r+1) t Q)
      (fun t ht => by rw [sq, Bmat_sq_eq_Cmat]; simp [Cmat, (mem_filter.mp ht).2])
      (fun t ht u hu ne => by rw [kernel_upper ne Q (mem_filter.mp ht).2 (mem_filter.mp hu).2]; ring)
    exact ⟨size, _, signed⟩

private theorem attained_positive {α : Type*} [Fintype α] (f : α → ℕ) (pos : 0 < univ.sup f) :
    ∃ a, univ.sup f = f a := by
  obtain ⟨a, ha, _⟩ := Finset.lt_sup_iff.mp pos
  obtain ⟨b, _, hb⟩ := exists_mem_eq_sup univ ⟨a, ha⟩ f
  exact ⟨b, hb⟩

/-- The measured edge count and incident facet sets realize the signed matrix
certificate for either choice of the largest carrier. -/
theorem middle_budget_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (c : Carrier n r) (largest : ∀ a, (carrierFacets F a).card ≤ (carrierFacets F c).card)
    (lo : 8 ≤ (carrierFacets F c).card) (e : ℕ) (edges : twiceRidgePairs F ≤ 2*e)
    (budget : let S := carrierFacets F c
              let q := univ.sup fun Q => (cofaceBlock F Q).card
              let j := max 1 (univ.sup fun a => (carrierFacets (F \ S) a).card)
              signBudget S.card q j e = true) :
    sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 := by
  classical
  let S := carrierFacets F c
  let T := F \ S
  let h := S.card
  let q := univ.sup fun Q => (cofaceBlock F Q).card
  let j := max 1 (univ.sup fun a => (carrierFacets T a).card)
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  let idx (B : Finset (KSub n (r+1))) := univ.filter fun i : I28 => (ι i).val ∈ B
  have hlow : 8 ≤ h := lo
  have hhigh : h ≤ 28 := hm ▸ card_le_card (carrier_subset F c)
  have qhi : q ≤ h := Finset.sup_le (fun Q _ => largest (.inr Q))
  have jhi : j ≤ h := max_le (by omega)
    (Finset.sup_le (fun a _ => (card_le_card (carrier_mono (show T ⊆ F from sdiff_subset) a)).trans (largest a)))
  obtain ⟨tr, sqs⟩ := facet_adjacency_moments F ι
  have energy : ((facetAdjacency F ι)^2).trace ≤ 2*(e : ℝ) := by rw [sqs]; exact_mod_cast edges
  have bound : topFive (facetAdjacency_hermitian F ι) ≤ 33 := by
    apply middle_clique_matrix (facetAdjacency_hermitian F ι) tr (by omega : 8 ≤ h) (by omega)
      qhi jhi energy _ _ budget
    · intro hq
      obtain ⟨Q, size⟩ := attained_positive (fun Q => (cofaceBlock F Q).card) (by omega : 0 < q)
      obtain ⟨card, s, signed⟩ := carrier_signed F F Subset.rfl ι (.inr Q)
      exact ⟨_, s, card.trans size.symm, signed⟩
    · intro lt
      have sign : Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) c = 1 := by
        cases c with
        | inl R => rfl
        | inr Q => exact (lt.not_ge (Finset.le_sup (f := fun Q => (cofaceBlock F Q).card) (mem_univ Q))).elim
      obtain ⟨card, s, signed⟩ := carrier_signed F F Subset.rfl ι c
      refine ⟨idx S, s, card, sign ▸ signed, ?_⟩
      intro three
      have jsup : j = univ.sup (fun a => (carrierFacets T a).card) := by change max 1 _ = _; change 3 ≤ max 1 _ at three; omega
      obtain ⟨a, ha⟩ := attained_positive (fun a => (carrierFacets T a).card) (by omega)
      obtain ⟨size, v, block⟩ := carrier_signed F T sdiff_subset ι a
      have dis : Disjoint (idx S) (idx (carrierFacets T a)) := by
        exact Finset.disjoint_left.mpr fun _ inside outside =>
          (mem_sdiff.mp (carrier_subset T a (mem_filter.mp outside).2)).2 (mem_filter.mp inside).2
      refine ⟨_, v, dis, size.trans (jsup.trans ha).symm, ?_⟩
      cases a with
      | inl R => exact Or.inl block
      | inr Q =>
        have qbound := Finset.le_sup (f := fun Q => (cofaceBlock F Q).card) (mem_univ Q)
        exact Or.inr ⟨(jsup.trans ha).le.trans ((card_le_card (carrier_mono (show T ⊆ F from sdiff_subset) (.inr Q))).trans qbound), block⟩
  calc _ = _ := facet_top_five F ι
       _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left bound _
       _ = _ := by rw [hm]; push_cast; ring

/-- In the middle range, the row's edge bound suffices for the original facet
family. Its three indices are the largest carrier size, the largest coface
size, and the largest carrier left after removing the first one. The signs and
the orthogonality used in the spectral certificate follow from these facets. -/
theorem middle_row_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (c : Carrier n r) (largest : ∀ a, (carrierFacets F a).card ≤ (carrierFacets F c).card)
    (lo : 10 ≤ (carrierFacets F c).card) (hi : (carrierFacets F c).card ≤ 17)
    (edges : let S := carrierFacets F c
             let q := univ.sup fun Q => (cofaceBlock F Q).card
             let j := max 1 (univ.sup fun a => (carrierFacets (F \ S) a).card)
             twiceRidgePairs F ≤ 2 * middleRowCeiling S.card q j) :
    sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 := by
  let S := carrierFacets F c
  let T := F \ S
  let h := S.card
  let q := univ.sup fun Q => (cofaceBlock F Q).card
  let j := max 1 (univ.sup fun a => (carrierFacets T a).card)
  have low : 10 ≤ h := lo
  have high : h ≤ 17 := hi
  have qhi : q ≤ h := Finset.sup_le (fun Q _ => largest (.inr Q))
  have tsize : T.card = 28-h := (card_sdiff_of_subset (carrier_subset F c)).trans (by rw [hm])
  have jhi : j ≤ min h (28-h) := by
    apply max_le (by omega)
    apply Finset.sup_le
    intro a _
    exact le_min ((card_le_card (carrier_mono (show T ⊆ F from sdiff_subset) a)).trans (largest a))
      ((card_le_card (carrier_subset T a)).trans_eq tsize)
  have jpos : 1 ≤ j := le_max_left ..
  have allRows := List.all_eq_true.mp middle_signs_m28 (h-10) (List.mem_range.mpr (by omega))
  rw [show h-10+10 = h by omega] at allRows
  have row := List.all_eq_true.mp (List.all_eq_true.mp allRows q (List.mem_range.mpr (by omega)))
    (j-1) (List.mem_range.mpr (by omega))
  exact middle_budget_family_m28 F hm c largest (by omega) _ edges (by
    simpa only [show j-1+1 = j by omega] using row)

private def cofaceEnergy (h : ℕ) : ℚ :=
  4 + ((h : ℚ) - 1)^2 + (38 - h)^2 / 18

/-- Four of the trailing eigenvalues are at least one by interlacing on
the coface. The final eigenvalue is at most one minus the coface size. -/
private theorem cofaceCenter {A : Matrix I28 I28 ℝ} (hA : A.IsHermitian)
    (tr : A.trace = 0) {C : Finset I28} {s : I28 → ℝ} {h p : ℕ} (hc : C.card = h)
    (block : AlanLewEngine.SignedCliqueBlock A C (-1) s) (lo : 10 ≤ h) (hi : h ≤ 28)
    (energy : (A^2).trace ≤ (p : ℝ))
    (budget : (p : ℚ) ≤ 1089/5 + cofaceEnergy h ∨ ∃ j : ℕ, 8 ≤ j ∧ j ≤ 28 ∧
      (∃ D t, D.card = j ∧ AlanLewEngine.SignedCliqueBlock A D 1 t) ∧
      (p : ℚ) ≤ positiveCost j + cofaceEnergy h) : topFive hA ≤ 33 := by
  let d := orderedSpectrum hA
  obtain ⟨zero, sqs⟩ := ordered_spectral_moments hA tr
  have last := (signed_clique_extremes hA (by omega : 0 < C.card) block).1
  rw [hc, mul_neg_one] at last
  have mid (i : I28) (_ : 5 ≤ i.val) (il : i.val < 5 + 4) : -(-1 : ℝ) ≤ d i := by
    simpa using negative_clique_interlacing hA block i (by omega)
  have solve (x y : ℝ) (total : x+4*y = 33) (pos : 0 ≤ y)
      (first : 0 ≤ (x-y)*(d 0-x))
      (cap : (p : ℝ) ≤ x^2+4*y^2 + 4 + ((h : ℝ)-1)^2 + (38-h)^2/18) : topFive hA ≤ 33 := by
    have hlo : (10 : ℝ) ≤ h := by exact_mod_cast lo
    have hhi : (h : ℝ) ≤ 28 := by exact_mod_cast hi
    apply spectral_center_at 4 (by decide) d x y y (-1) ((38-h)/18) (h-1)
      (by linarith) (by norm_num; ring) (by linarith)
      first (by simp) (mul_nonneg (by linarith) (by linarith only [last]))
      (by linarith) (Or.inr mid) zero
    norm_num
    nlinarith only [sqs.le.trans energy, cap]
  rcases budget with one | ⟨j, jlo, jhi, ⟨D,t,hd,star⟩, cap⟩
  · apply solve (33/5) (33/5) (by norm_num) (by norm_num) (by simp)
    have claim : (p : ℝ) ≤ ((1089/5 + cofaceEnergy h : ℚ) : ℝ) := by exact_mod_cast one
    push_cast [cofaceEnergy] at claim
    linarith only [claim]
  · have lead := (signed_clique_extremes hA (by omega : 0 < D.card) star).2
    rw [hd, mul_one] at lead
    have low : (8 : ℝ) ≤ j := by exact_mod_cast jlo
    have high : (j : ℝ) ≤ 28 := by exact_mod_cast jhi
    apply solve (j-1) ((34-j)/4) (by ring) (by linarith)
      (mul_nonneg (by linarith) (by linarith only [lead]))
    have claim : (p : ℝ) ≤ ((positiveCost j + cofaceEnergy h : ℚ) : ℝ) := by exact_mod_cast cap
    push_cast [positiveCost, cofaceEnergy] at claim
    linarith only [claim]

private theorem carrier_cut {n r : ℕ} (G : Finset (KSub n (r+1))) (v : Carrier n r) :
    ∀ t ∈ G \ carrierFacets G v, (neighbors (carrierFacets G v) t).card ≤ 2 := by
  rcases v with R | Q
  · exact ridge_carrier_cross G R
  · intro t ht
    obtain ⟨gt, outside⟩ := mem_sdiff.mp ht
    exact coface_exterior_contacts _ Q (fun _ h => (mem_filter.mp h).2) t
      (fun h => outside (mem_filter.mpr ⟨gt,h⟩))

/-- Ten facets with carrier size at most eight have at least one missing edge. -/
private theorem ten_contacts {n r : ℕ} (G : Finset (KSub n (r+1))) (size : G.card = 10)
    (small : ∀ v, (carrierFacets G v).card ≤ 8) : twiceRidgePairs G ≤ 88 := by
  by_cases eight : ∃ v, (carrierFacets G v).card = 8
  · obtain ⟨v,hv⟩ := eight
    have peeled := carrier_contacts G _ (carrier_subset G v) (carrier_cut G v)
    rw [size,hv] at peeled
    omega
  · push Not at eight
    have seven (v) : (carrierFacets G v).card ≤ 7 := by have := small v; have := eight v; omega
    have walks := bounded_clique_walk (c := 6) G (fun R => seven (.inl R)) (by decide)
      (fun V => seven (.inr V))
    rw [size] at walks
    omega

private def exteriorEnergy (n j : ℕ) : ℕ :=
  if j = 0 then 4*n*(n+29)/19 else
    j*(j-1)+4*(n-j) + (if n=18 ∧ j=8 then 88 else (n-j)*(n-j-1))

private theorem cofacePeelingBudget (h j : ℕ) (lo : 10 ≤ h) (hi : h ≤ 14) (fit : j ≤ 28-h)
    (large : j = 0 ∨ 8 ≤ j) :
    let p : ℚ := (h*(h-1)+4*(28-h)+exteriorEnergy (28-h) j : ℕ)
    p ≤ 1089/5 + cofaceEnergy h ∨
      (h < j ∧ 8 ≤ j ∧ p ≤ positiveCost j + cofaceEnergy h) := by
  have verified : ∀ (a : Fin 5) (z : Fin 19),
      let h := a.val+10
      let j := z.val
      let p : ℚ := (h*(h-1)+4*(28-h)+exteriorEnergy (28-h) j : ℕ)
      j ≤ 28-h → (j = 0 ∨ 8 ≤ j) → p ≤ 1089/5 + cofaceEnergy h ∨
        (h < j ∧ 8 ≤ j ∧ p ≤ positiveCost j + cofaceEnergy h) := by decide +kernel
  simpa only [show h-10+10 = h by omega] using verified ⟨h-10,by omega⟩ ⟨j,by omega⟩
    (by simpa only [show h-10+10 = h by omega] using fit) large

/-- A coface with ten facets forces the rank-five bound. Its exterior
either has small carriers everywhere, or another carrier can be peeled off.
A positive exterior carrier supplies a second extreme eigenvalue if needed. -/
theorem ten_coface_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (Q₀ : KSub n (r+2)) (large : 10 ≤ (cofaceBlock F Q₀).card) :
    sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 := by
  classical
  obtain ⟨Q, _, maxQ⟩ := univ.exists_max_image (fun Q => (cofaceBlock F Q).card) ⟨Q₀, mem_univ _⟩
  let S := cofaceBlock F Q
  let T := F \ S
  have lo : 10 ≤ S.card := large.trans (maxQ Q₀ (mem_univ _))
  by_cases veryLarge : 15 ≤ S.card
  · exact large_coface_family_m28 F hm Q veryLarge
  have hi : S.card ≤ 14 := by omega
  have sub : S ⊆ F := filter_subset ..
  have tsub : T ⊆ F := sdiff_subset
  have size : T.card = 28-S.card := (card_sdiff_of_subset sub).trans (by rw [hm])
  have cut := contacts_after_removal F S sub (carrier_cut F (.inr Q))
  let ι : I28 ≃ F := Fintype.equivOfCardEq (by simp [hm])
  let A := facetAdjacency F ι
  let ha := facetAdjacency_hermitian F ι
  obtain ⟨card, signs, neg⟩ := carrier_signed F F Subset.rfl ι (.inr Q)
  let Target := sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10
  have finish (j : ℕ) (fit : j ≤ T.card) (kind : j=0 ∨ 8 ≤ j)
      (bound : twiceRidgePairs T ≤ exteriorEnergy T.card j)
      (pos : S.card < j → ∃ D t, D.card = j ∧ AlanLewEngine.SignedCliqueBlock A D 1 t) : Target := by
    let p := S.card*(S.card-1)+4*(28-S.card)+exteriorEnergy (28-S.card) j
    have pq : twiceRidgePairs F ≤ p := by
      change twiceRidgePairs F ≤ S.card*(S.card-1)+4*T.card+twiceRidgePairs T at cut
      dsimp only [p]; rw [← size]
      exact cut.trans (Nat.add_le_add_left bound _)
    obtain ⟨tr,sq⟩ := facet_adjacency_moments F ι
    have cap := cofacePeelingBudget S.card j lo hi (fit.trans_eq size) kind
    have spectral : topFive ha ≤ 33 := by
      apply cofaceCenter ha tr (h := S.card) card neg lo (hi.trans (by decide)) (p := p) (sq.le.trans (by exact_mod_cast pq))
      rcases cap with small | ⟨bigger, eight, energy⟩
      · exact Or.inl small
      · exact Or.inr ⟨j,eight,by omega,pos bigger,energy⟩
    calc sumTopEigs F 5 = _ := facet_top_five F ι
         _ ≤ 33 + 5*((r : ℝ)+1) := add_le_add_left spectral _
         _ = _ := by rw [hm]; push_cast; ring
  obtain ⟨v, _, maximal⟩ := univ.exists_max_image (fun v => (carrierFacets T v).card)
    ⟨Sum.inr Q, mem_univ _⟩
  let B := carrierFacets T v
  have bsub : B ⊆ T := carrier_subset T v
  by_cases eight : 8 ≤ B.card
  · refine finish B.card (card_le_card bsub) (Or.inr eight) ?_ ?_
    · have cutB := contacts_after_removal T B bsub (carrier_cut T v)
      have sz := card_sdiff_of_subset bsub
      by_cases special : T.card=18 ∧ B.card=8
      · have sparse := ten_contacts (T \ B) (by omega) (fun w =>
          (card_le_card (carrier_mono sdiff_subset w)).trans ((maximal w (mem_univ _)).trans_eq special.2))
        simpa only [exteriorEnergy, ite_eq_right (by omega : B.card ≠ 0), ite_eq_left special, ← sz] using
          cutB.trans (Nat.add_le_add_left sparse _)
      · simpa only [exteriorEnergy, ite_eq_right (by omega : B.card ≠ 0), ite_eq_right special] using
          carrier_contacts T B bsub (carrier_cut T v)
    · intro larger
      rcases v with R | V
      · obtain ⟨hd, t, star⟩ := carrier_signed F T tsub ι (.inl R)
        exact ⟨_,t,hd,star⟩
      · have lim : B.card ≤ S.card := (card_le_card (carrier_mono tsub (.inr V))).trans (maxQ V (mem_univ _))
        omega
  · refine finish 0 (Nat.zero_le _) (Or.inl rfl) ?_ (by omega)
    have seven (w) : (carrierFacets T w).card ≤ 7 :=
      (maximal w (mem_univ _)).trans (by change B.card ≤ 7; omega)
    have walk := bounded_clique_walk (c := 6) T (fun R => seven (.inl R)) (by decide)
      (fun V => seven (.inr V))
    simp only [exteriorEnergy, ↓reduceIte]
    apply (Nat.le_div_iff_mul_le (by decide)).2
    nlinarith only [walk]


/-- The two endpoints of an exchange edge occupy two places on both its
ridge and its coface. Every common neighbor occupies another place on one
of these carriers. -/
theorem common_neighbors_carrier_bound {n r a b : ℕ} (F : Finset (KSub n (r+1)))
    (star : ∀ R : KSub n r, (F.filter (R.val ⊆ ·.val)).card ≤ a+2)
    (coface : ∀ Q : KSub n (r+2), (F.filter (·.val ⊆ Q.val)).card ≤ b+2)
    {u v : KSub n (r+1)} (hu : u ∈ F) (hv : v ∈ neighbors F u) :
    (neighbors (neighbors F u) v).card ≤ a+b := by
  obtain ⟨vf, uv⟩ := mem_filter.mp hv
  let R : KSub n r := ⟨u.val ∩ v.val, (step_sizes uv).1⟩
  let Q : KSub n (r+2) := ⟨u.val ∪ v.val, (step_sizes uv).2⟩
  let S := spare F (R.val ⊆ ·.val) u v
  let T := spare F (·.val ⊆ Q.val) u v
  have ne : u ≠ v := by rintro rfl; simp at uv
  have hs : S.card ≤ a := spare_cap _ _ _ _ hu vf ne inter_subset_left inter_subset_right (star R)
  have ht : T.card ≤ b := spare_cap _ _ _ _ hu vf ne subset_union_left subset_union_right (coface Q)
  have sub : neighbors (neighbors F u) v ⊆ S ∪ T := by
    intro w hw
    obtain ⟨h, vw⟩ := mem_filter.mp hw
    obtain ⟨wf, uw⟩ := mem_filter.mp h
    have wu : w ≠ u := by rintro rfl; simp at uw
    have wv : w ≠ v := by rintro rfl; simp at vw
    have outside : w ∉ ({u,v} : Finset _) := by simp [wu,wv]
    exact (third_carrier uv uw vw).elim (fun h => mem_union_left T
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨wf,h⟩,outside⟩)) (fun h => mem_union_right S
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨wf,h⟩,outside⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add hs ht))

/-- The wedge test in the edge-cap recurrence holds for any actual family
whose ridge and coface carriers have size at most `h+2`. -/
theorem facet_wedgeOk {n r h e : ℕ} (F : Finset (KSub n (r+1)))
    (star : ∀ R : KSub n r, (F.filter (R.val ⊆ ·.val)).card ≤ h+2)
    (coface : ∀ Q : KSub n (r+2), (F.filter (·.val ⊆ Q.val)).card ≤ h+2)
    (edges : twiceRidgePairs F = 2*e) : wedgeOk F.card (h+2) e = true := by
  have bound := facet_wedge_bound F (h+h)
    (fun _ hu _ hv => common_neighbors_carrier_bound F star coface hu hv)
  dsimp only at bound
  rw [edges] at bound
  simp only [wedgeOk, decide_eq_true_eq]
  cases size : F.card with
  | zero => rw [size] at bound; simp at bound; simp [bound]
  | succ m => rw [size] at bound; simp only [Nat.add_sub_cancel] ; nlinarith only [bound]

/-- At most two ridges of size seven are allowed, with all remaining ridges
of size at most six. This statement places no condition on cofaces. -/
theorem two_seven_ridges_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card=28)
    (S : Finset (KSub n r)) (few : S.card ≤ 2) (star : ∀ R, ridgeDegree F R ≤ 7)
    (small : ∀ R ∉ S, ridgeDegree F R ≤ 6) :
    sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 := by
  classical
  by_cases big : ∃ Q : KSub n (r+2), 10 ≤ (cofaceBlock F Q).card
  · obtain ⟨Q,hQ⟩ := big
    exact ten_coface_family_m28 F hm Q hQ
  push Not at big
  exact two_seven_ridges_of_coface_cap_m28 F hm S few star small (fun Q => Nat.le_of_lt_succ (big Q))

theorem six_ridge_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card=28)
    (star : ∀ R, ridgeDegree F R ≤ 6) : sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 :=
  two_seven_ridges_family_m28 F hm ∅ (by simp) (fun R => (star R).trans (by decide)) (fun R _ => star R)

/-- If a counterexample has no ridge of size at least eight, it has three
distinct ridges of size seven. -/
theorem counterexample_seven_ridges_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card=28)
    (violates : (F.card : ℝ) + 5*(r : ℝ) + 10 < sumTopEigs F 5) :
    (∃ R, 8 ≤ ridgeDegree F R) ∨ 3 ≤ (univ.filter (fun R => 7 ≤ ridgeDegree F R)).card := by
  classical
  by_contra! h
  let S := univ.filter fun R => 7 ≤ ridgeDegree F R
  exact (not_le.mpr violates) (two_seven_ridges_family_m28 F hm S (Nat.le_of_lt_succ h.2)
    (fun R => Nat.le_of_lt_succ (h.1 R)) (fun R hR => by
      have hr : ¬7 ≤ ridgeDegree F R := fun t => hR (mem_filter.mpr ⟨mem_univ _,t⟩)
      omega))


/-- If no coface contains three facets, an exterior facet can meet at most
one page of a ridge. Two such pages and the exterior facet would form a
triangle on their common coface. -/
theorem thin_coface_ridge_cut {n r : ℕ} (F : Finset (KSub n (r+1))) (R : KSub n r)
    (thin : ∀ Q, (cofaceBlock F Q).card ≤ 2) :
    ∀ t ∈ F \ ridgeBlock F R, (neighbors (ridgeBlock F R) t).card ≤ 1 := by
  intro t ht
  obtain ⟨tf, outside⟩ := mem_sdiff.mp ht
  apply card_le_one.mpr
  intro u hu v hv
  by_contra ne
  obtain ⟨us, tu⟩ := mem_filter.mp hu
  obtain ⟨vs, tv⟩ := mem_filter.mp hv
  obtain ⟨uf, ru⟩ := mem_filter.mp us
  obtain ⟨vf, rv⟩ := mem_filter.mp vs
  have inter := (common_sup_sub_of_inter_card u v ne).2.1 R ru rv
  have diff := card_sdiff_add_card_inter u.val v.val
  rw [← inter, R.property, u.property] at diff
  have uv : (u.val \ v.val).card = 1 := by omega
  let Q : KSub n (r+2) := ⟨u.val ∪ v.val, (step_sizes uv).2⟩
  rw [diff_sym] at tu tv
  have inside : t.val ⊆ Q.val :=
    (third_carrier uv tu tv).resolve_left (fun hit => outside (mem_filter.mpr ⟨tf, inter ▸ hit⟩))
  have bound := spare_cap F (·.val ⊆ Q.val) u v uf vf ne subset_union_left subset_union_right
    (show (cofaceBlock F Q).card ≤ 0+2 from thin Q)
  have present : t ∈ spare F (·.val ⊆ Q.val) u v := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨tf, inside⟩, ?_⟩
    have ntu : t ≠ u := fun eq => outside (eq ▸ us)
    have ntv : t ≠ v := fun eq => outside (eq ▸ vs)
    simp [ntu, ntv]
  have := card_pos.mpr ⟨t, present⟩
  omega

private def cutFactor (thin : Bool) (h : ℕ) := if thin = true ∧ 3 ≤ h then 2 else 4

private theorem geometricCut {n r : ℕ} (F : Finset (KSub n (r+1))) (a : Carrier n r)
    (thin : Bool) (limit : thin = true → ∀ Q, (cofaceBlock F Q).card ≤ 2) :
    let S := carrierFacets F a
    let T := F \ S
    twiceRidgePairs F ≤ S.card*(S.card-1)+cutFactor thin S.card*T.card+twiceRidgePairs T := by
  let S := carrierFacets F a
  let T := F \ S
  have sub := carrier_subset F a
  by_cases tight : thin=true ∧ 3 ≤ S.card
  · have cross : ∀ t ∈ T, (neighbors S t).card ≤ 1 := by
      cases a with
      | inl R => exact thin_coface_ridge_cut F R (limit tight.1)
      | inr Q => have hQ := limit tight.1 Q; exact False.elim ((by omega : ¬ 3 ≤ (cofaceBlock F Q).card) tight.2)
    have bound : contacts T S ≤ T.card := by simpa [contacts] using sum_le_sum cross
    have joined := contacts_self_split (show Disjoint S T from disjoint_sdiff)
    rw [union_sdiff_of_subset sub] at joined
    have cap := contacts_self_le S
    change twiceRidgePairs F ≤ S.card*(S.card-1)+cutFactor thin S.card*T.card+twiceRidgePairs T
    simp only [cutFactor,ite_eq_left tight,← adjacency_sum]
    change contacts F F ≤ S.card*(S.card-1)+2*T.card+contacts T T
    omega
  · change twiceRidgePairs F ≤ S.card*(S.card-1)+cutFactor thin S.card*T.card+twiceRidgePairs T
    simpa only [cutFactor, ite_eq_right tight] using contacts_after_removal F S sub (carrier_cut F a)

/-- Bounds the ordered contact count after successively removing largest
carriers. At each step one may instead use the two-step walk or the complete
graph bound. A facet outside a carrier has at most two neighbors in it. -/
def geometricRow (thin : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m*(m-1)
  | fuel+1, m, h =>
    if h ≤ 1 then 0 else
      let c := h-1
      let walk := 4*m*(c*(c-1)+m-1)/(3*c+1)
      let t := m-h
      let inner := (Icc 1 (max 1 (min h t))).sup (geometricRow thin fuel t)
      let edgeCap := 2 * AlanLewEngine.findWedgeCap m h (m*(m-1)/2)
      min edgeCap (min walk (h*(h-1)+cutFactor thin h*t+inner))

private abbrev maxCarrier {n r : ℕ} (G : Finset (KSub n (r+1))) :=
  max 1 (univ.sup fun a => (carrierFacets G a).card)

private theorem contact_parity {n r : ℕ} (F : Finset (KSub n (r+1))) : 2 ∣ twiceRidgePairs F := by
  apply dvd_sum; intro R _
  rcases Nat.even_or_odd (ridgeDegree F R) with ev|⟨t,eq⟩
  · exact dvd_mul_of_dvd_left ev.two_dvd _
  · exact dvd_mul_of_dvd_right ⟨t,by omega⟩ _

private theorem geometricRow_sound {n r : ℕ} (thin : Bool) (fuel : ℕ) (G : Finset (KSub n (r+1)))
    (limit : thin=true → ∀ Q, (cofaceBlock G Q).card ≤ 2) :
    twiceRidgePairs G ≤ geometricRow thin fuel G.card (maxCarrier G) := by
  have complete : twiceRidgePairs G ≤ G.card*(G.card-1) := by
    rw [← adjacency_sum]; exact contacts_self_le G
  induction fuel generalizing G with
  | zero => exact complete
  | succ k ih =>
    let h := maxCarrier G
    have bound (a : Carrier n r) : (carrierFacets G a).card ≤ h :=
      (le_sup (f := fun a => (carrierFacets G a).card) (mem_univ a)).trans (le_max_right ..)
    rw [geometricRow]
    split_ifs with singleton
    · apply Nat.le_of_eq
      apply sum_eq_zero
      intro R _
      have cap : ridgeDegree G R ≤ 1 := (bound (.inl R)).trans singleton
      rcases (by omega : ridgeDegree G R = 0 ∨ ridgeDegree G R = 1) with h | h <;> simp [h]
    have lo : 2 ≤ h := by unfold h; omega
    obtain ⟨e,edges⟩ := contact_parity G
    have wedge := facet_wedgeOk (h := h-2) G
      (fun R => (bound (.inl R)).trans (by omega)) (fun Q => (bound (.inr Q)).trans (by omega)) edges
    rw [show h-2+2=h by omega] at wedge
    have cap : e ≤ G.card*(G.card-1)/2 := by omega
    have edgeCap := Nat.mul_le_mul_left 2 (AlanLewEngine.le_findWedgeCap cap wedge)
    rw [← edges] at edgeCap
    apply le_min edgeCap
    have hs : h = univ.sup (fun a => (carrierFacets G a).card) := by
      apply max_eq_right
      change ¬ max 1 _ ≤ 1 at singleton
      omega
    obtain ⟨a,ha⟩ := attained_positive (fun a => (carrierFacets G a).card) (by omega)
    let S := carrierFacets G a
    let T := G \ S
    have size : S.card = h := (hs.trans ha).symm
    have sub : S ⊆ G := carrier_subset G a
    have remain : T.card = G.card-h := by rw [show T.card = G.card-S.card from card_sdiff_of_subset sub,size]
    have hwalk := bounded_clique_walk (c := h-1) G (fun R => (bound (.inl R)).trans (by omega))
      (by omega) (fun Q => (bound (.inr Q)).trans (by omega))
    apply le_min
    · apply (Nat.le_div_iff_mul_le (by omega)).2
      have hm : 1 ≤ G.card := by have := card_le_card sub; omega
      have adj : 1 ≤ (h-1)*(h-1-1)+G.card := by omega
      have arith := Nat.sub_add_cancel adj
      change twiceRidgePairs G * (3*(h-1)+1) ≤ 4*G.card*((h-1)*(h-1-1)+G.card-1)
      nlinarith only [hwalk,congrArg (fun k => 4*G.card*k) arith]
    · have peeling := geometricCut G a thin limit
      have fit : maxCarrier T ∈ Icc 1 (max 1 (min h (G.card-h))) := by
        refine mem_Icc.mpr ⟨le_max_left ..,max_le (le_max_left ..) ?_⟩
        apply Finset.sup_le; intro b _
        have larger : carrierFacets T b ⊆ carrierFacets G b := carrier_mono sdiff_subset b
        exact (le_min ((card_le_card larger).trans (bound b)) ((card_le_card (carrier_subset T b)).trans_eq remain)).trans (le_max_right ..)
      have next := ih T (fun h Q => (card_le_card (carrier_mono (show T ⊆ G from sdiff_subset) (.inr Q))).trans (limit h Q)) (by rw [← adjacency_sum]; exact contacts_self_le T)
      rw [remain] at next
      have tail := next.trans (Finset.le_sup (f := geometricRow thin k (G.card-h)) fit)
      change twiceRidgePairs G ≤ S.card*(S.card-1)+cutFactor thin S.card*T.card+twiceRidgePairs T at peeling
      rw [size,remain] at peeling
      exact peeling.trans (Nat.add_le_add_left tail _)

/-- Edge bound for an actual family with a largest carrier of size `h`
and a largest remaining carrier of size `j`. -/
def geometricPeelEdges (thin : Bool) (m h j : ℕ) :=
  min (geometricRow thin 2 m h) (h*(h-1)+cutFactor thin h*(m-h)+geometricRow thin 2 (m-h) j) / 2

theorem geometricPeelEdges_sound {n r : ℕ} (F : Finset (KSub n (r+1))) (a : Carrier n r)
    (largest : ∀ b, (carrierFacets F b).card ≤ (carrierFacets F a).card)
    (nonempty : 1 ≤ (carrierFacets F a).card) (thin : Bool)
    (limit : thin=true → ∀ Q, (cofaceBlock F Q).card ≤ 2) :
    let S := carrierFacets F a
    twiceRidgePairs F ≤ 2 * geometricPeelEdges thin F.card S.card (maxCarrier (F \ S)) := by
  let S := carrierFacets F a
  let T := F \ S
  have sub := carrier_subset F a
  have h : maxCarrier F = S.card := le_antisymm
    (max_le nonempty (Finset.sup_le (fun b _ => largest b))) ((le_sup (f := fun a => (carrierFacets F a).card) (mem_univ a)).trans (le_max_right ..))
  have first := geometricRow_sound thin 2 F limit
  rw [h] at first
  have second := geometricCut F a thin limit
  change twiceRidgePairs F ≤ S.card*(S.card-1)+cutFactor thin S.card*T.card+twiceRidgePairs T at second
  have tail := geometricRow_sound thin 2 T (fun h Q =>
    (card_le_card (carrier_mono (show T ⊆ F from sdiff_subset) (.inr Q))).trans (limit h Q))
  have size : T.card = F.card-S.card := card_sdiff_of_subset sub
  rw [size] at second tail
  have both := le_min first (second.trans (Nat.add_le_add_left tail _))
  obtain ⟨e,he⟩ := contact_parity F
  let k := min (geometricRow thin 2 F.card S.card) (S.card*(S.card-1)+cutFactor thin S.card*(F.card-S.card)+geometricRow thin 2 (F.card-S.card) (maxCarrier T))
  change twiceRidgePairs F ≤ k at both
  change twiceRidgePairs F ≤ 2*(k/2)
  omega

set_option maxRecDepth 100000 in
private theorem geometric_mixed_budgets :
    (List.range 7).all (fun d =>
      let h := 11+d
      (List.range (min h (28-h))).all fun z =>
        let j := z+1
        (List.range 11).all fun q =>
          !(decide (min 10 (23-h) ≤ q ∨ (h=13 ∧ q=9) ∨ (12 ≤ h ∧ q ≤ 2))) ||
            signBudget h q j (geometricPeelEdges (decide (q ≤ 2)) 28 h j)) = true := by
  decide +kernel

theorem geometric_mixed_budget {h q j : ℕ} (lo : 11 ≤ h) (hi : h ≤ 17)
    (small : q ≤ 10) (coverage : min 10 (23-h) ≤ q ∨ (h=13 ∧ q=9) ∨ (12 ≤ h ∧ q ≤ 2))
    (jpos : 1 ≤ j) (jfit : j ≤ min h (28-h)) :
    signBudget h q j (geometricPeelEdges (decide (q ≤ 2)) 28 h j) = true := by
  have a := List.all_eq_true.mp geometric_mixed_budgets (h-11) (List.mem_range.mpr (by omega))
  rw [show 11+(h-11) = h by omega] at a
  have b := List.all_eq_true.mp a (j-1) (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b q (List.mem_range.mpr (by omega))
  simpa only [show j-1+1=j by omega, decide_eq_true coverage, Bool.not_true, Bool.false_or] using c

/-- Repeated carrier removal bounds the energy for every exterior size in
these mixed cases. Here `q` is the largest coface and `h` the largest carrier. -/
theorem mixed_carriers_family_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (c : Carrier n r) (largest : ∀ a, (carrierFacets F a).card ≤ (carrierFacets F c).card)
    (range : let h := (carrierFacets F c).card
             let q := univ.sup fun Q => (cofaceBlock F Q).card
             11 ≤ h ∧ h ≤ 17 ∧ q ≤ 10 ∧ (min 10 (23-h) ≤ q ∨ (h=13 ∧ q=9) ∨ (12 ≤ h ∧ q ≤ 2))) :
    sumTopEigs F 5 ≤ (F.card : ℝ) + 5*(r : ℝ) + 10 := by
  classical
  let S := carrierFacets F c
  let T := F \ S
  let h := S.card
  let j := maxCarrier T
  let q := univ.sup fun Q => (cofaceBlock F Q).card
  obtain ⟨lo,hi,small,condition⟩ := range
  have thin (test : decide (q ≤ 2) = true) (Q : KSub n (r+2)) : (cofaceBlock F Q).card ≤ 2 :=
    (Finset.le_sup (f := fun Q => (cofaceBlock F Q).card) (mem_univ Q)).trans (of_decide_eq_true test)
  have measured := geometricPeelEdges_sound F c largest (by omega) (decide (q ≤ 2)) thin
  rw [hm] at measured
  apply middle_budget_family_m28 F hm c largest (by omega) (geometricPeelEdges (decide (q ≤ 2)) 28 h j) measured
  apply geometric_mixed_budget lo hi small condition (le_max_left ..)
  have tsize : T.card = 28-h := (card_sdiff_of_subset (carrier_subset F c)).trans (by rw [hm])
  change max 1 _ ≤ min h (28-h)
  apply max_le (by dsimp [h,S]; omega)
  apply Finset.sup_le; intro a _
  exact le_min ((card_le_card (carrier_mono (show T ⊆ F from sdiff_subset) a)).trans (largest a))
    ((card_le_card (carrier_subset T a)).trans_eq tsize)

/-- The ambient simplex on the actual support bounds each up-Laplacian
eigenvalue. A violating family must therefore use at least r + 8 vertices. -/
theorem support_of_counterexample_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (violates : (F.card : ℝ) + 5*(r : ℝ) + 10 < sumTopEigs F 5) :
    r + 8 ≤ (F.biUnion (fun t => t.val)).card := by
  let V := F.biUnion fun t => t.val
  have bound := sum_support_cap F V (fun t => subset_biUnion_of_mem _ t.property) 5
  by_contra! small
  have cap : 5*V.card ≤ F.card + 5*r + 10 := by dsimp [V]; omega
  exact (not_le.mpr violates) (bound.trans (by exact_mod_cast cap))

/-- A family violating the 28-facet bound would have to satisfy each of
these measured restrictions on its adjacency graph, ridges and cofaces. -/
theorem counterexample_bounds_m28 {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card = 28)
    (violates : (F.card : ℝ) + 5*(r : ℝ) + 10 < sumTopEigs F 5) :
    264 < twiceRidgePairs F ∧
    (∃ R : KSub n r, 7 ≤ ridgeDegree F R) ∧
    (∀ R : KSub n r, ridgeDegree F R ≤ 17) ∧
    (∀ Q : KSub n (r+2), (F.filter (·.val ⊆ Q.val)).card ≤ 9) := by
  classical
  have impossible := not_le.mpr violates
  refine ⟨lt_of_not_ge (fun h => impossible (sparse_family_m28 F hm h)), ?_, ?_, ?_⟩
  · by_contra! small
    exact impossible (six_ridge_family_m28 F hm (fun R => Nat.le_of_lt_succ (small R)))
  · intro R
    exact Nat.le_of_lt_succ (lt_of_not_ge (fun h => impossible (eighteen_ridge_family_m28 F hm R h)))
  · intro Q
    exact Nat.le_of_lt_succ (lt_of_not_ge (fun h => impossible (ten_coface_family_m28 F hm Q h)))

end AlanLewM28K5

#print axioms AlanLewM28K5.cutoff_branch_coverage_m28
#print axioms AlanLewM28K5.counterexample_bounds_m28
