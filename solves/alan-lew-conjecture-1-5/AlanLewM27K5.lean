import AlanLewEngine

/-!
# Alan Lew Conjecture 1.5 at (m, k) = (27, 5)

The spectral target is 32 for the sum of the five largest eigenvalues
of the signed adjacency matrix on 27 facets.

**Tier A.** The Hermitian matrix inequalities use signed clique blocks and
trace identities. The coordinate widths, the bounds on large ridge stars,
and the successive coordinate cuts for newly omitted vertices are theorems
about connected finite facet families.

**Tier B.** The recurrence, coordinate cuts, row partitions, and projector
estimates certify the numerical branches of the reduction. The passage from
an arbitrary simplicial family to these hypotheses uses the minimal-counterexample
reduction, contact classifications, block estimates, and trace identities of
the companion argument. With those reductions and the preceding cases, the
certified inequalities give the cutoff N(5) ≥ 27.

For h ≤ 2 the sharp edge cap is at most 118, within the global variance cutoff
of 125. At h = 3 the cap is 131, and at h = 4, 5 the coordinate cuts give 127.
The cubic estimate applies through 144 edges. At h = 6, coface sizes six, five,
four and at most three give edge bounds of 141, 134, 131 and 132 respectively.
At h = 7 a largest coface uses the exterior support width. The other coface
sizes use the cubic or variance bounds. For h = 8 the cubic estimate also
covers an exterior of clique number six with a six-facet coface.

The middle row certificates cover 7 ≤ h ≤ 17. At h = 17 the projector estimates
give an additional treatment of exterior sizes four through seven. The high
clique certificates cover 18 ≤ h ≤ 20, and rank-one subtraction covers
21 ≤ h ≤ 27. The coordinate cuts use the reduced range r ≥ 6 and
|V| ≥ (r + 1) + 9.
-/

namespace AlanLewM27K5

open AlanLewEngine (core_card_step support_card_step transpose_filter_cards ridge_union_eq)

open Finset
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Sharp edge recurrence, global variance and rank-one subtraction -/

abbrev wedgeOk := AlanLewEngine.wedgeOk
abbrev findWedgeCap := AlanLewEngine.findWedgeCap
abbrev crossCliqueCap := AlanLewEngine.crossCliqueCap
abbrev nextRow := AlanLewEngine.nextRow
abbrev buildTableU := AlanLewEngine.buildTableU

def tableU27 : List (List ℕ) := buildTableU 27

abbrev U_sharp := AlanLewEngine.U_sharp tableU27
abbrev W_sharp := AlanLewEngine.W_sharp tableU27

set_option maxRecDepth 100000 in
theorem U_sharp_27_values :
    (List.range 28).map (U_sharp 27) =
      [0, 0, 118, 131, 144, 159, 165, 161, 158, 155, 159, 159, 165, 177, 195, 195, 197, 201, 207, 215, 225, 237, 251, 267, 285, 305, 327, 351] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem W_sharp_27_values :
    (List.range 28).map (W_sharp 27) =
      [0, 0, 118, 131, 144, 159, 165, 165, 165, 165, 165, 165, 165, 177, 195, 195, 197, 201, 207, 215, 225, 237, 251, 267, 285, 305, 327, 351] := by
  decide +kernel

theorem W_sharp_critical_values :
    U_sharp 8 8 = 28 ∧ W_sharp 8 7 = 23 ∧ W_sharp 8 6 = 20 ∧
    U_sharp 9 9 = 36 ∧ U_sharp 9 8 = 30 ∧ U_sharp 9 7 = 26 ∧ W_sharp 9 6 = 24 ∧
    U_sharp 10 10 = 45 ∧ U_sharp 10 9 = 38 ∧ U_sharp 10 8 = 33 ∧ U_sharp 10 7 = 30 ∧ W_sharp 10 6 = 30 ∧
    U_sharp 11 11 = 55 ∧ U_sharp 11 10 = 47 ∧ U_sharp 11 9 = 41 ∧
    U_sharp 11 8 = 37 ∧ U_sharp 11 7 = 35 ∧ W_sharp 11 6 = 35 := by
  decide +kernel

/-- The exact integer cutoff for the two-block variance inequality. -/
theorem global_variance_27_5 (e : ℕ) (he : e ≤ 125) :
    2 * 5 * (27 - 5) * e ≤ 27 * 32 ^ 2 := by
  omega

theorem global_variance_cutoff_m27 (e : ℕ) :
    2 * 5 * (27 - 5) * e ≤ 27 * 32 ^ 2 ↔ e ≤ 125 := by omega

abbrev testRankOne := AlanLewEngine.testRankOne

/-- Exhaustive tenth-step rank-one test at the recurrence cap. -/
theorem phase2_closes_h_ge_21 :
    (List.range 7).all (fun idx =>
      let h := idx + 21
      testRankOne 27 5 h (U_sharp 27 h)) = true ∧
    testRankOne 27 5 20 (U_sharp 27 20) = false := by
  decide +kernel

/-! ## Shared AM-GM Helpers -/

lemma am_gm_quad (x y c : ℝ) (hc : 0 < c) :
    2 * x * y ≤ x ^ 2 / c + c * y ^ 2 := by
  have h : 0 ≤ (x - c * y) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have heq : x ^ 2 / c + c * y ^ 2 - 2 * x * y = (x - c * y) ^ 2 / c := by
    field_simp
    ring
  linarith

lemma am_gm_quarter (x y c : ℝ) (hc : 0 < c) :
    x * y ≤ x ^ 2 / (4 * c) + c * y ^ 2 := by
  have h : 0 ≤ (x - 2 * c * y) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by linarith)
  have heq : x ^ 2 / (4 * c) + c * y ^ 2 - x * y = (x - 2 * c * y) ^ 2 / (4 * c) := by
    field_simp
    ring
  linarith

/-! ## 2. Quadratic centers and signed clique blocks -/

abbrev I27 := Fin 27

def topFiveTerm (d : I27 → ℝ) (i : I27) : ℝ := if i.val < 5 then d i else 0
noncomputable def S5 (d : I27 → ℝ) : ℝ := ∑ i, topFiveTerm d i

/-- Supporting quadratic inequality with distinguished first, second and last entries.
The other three top entries have center T and the other twenty-one have center −B. -/
private theorem centered_top_five (d : I27 → ℝ) (P₁ P₂ T L B : ℝ)
    (topSum : P₁ + P₂ + 3 * T = 32) (botSum : L + 21 * B = 32)
    (gap : 0 < T + B)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P₁ ^ 2 + P₂ ^ 2 + 3 * T ^ 2 + L ^ 2 + 21 * B ^ 2)
    (slack₁ : 0 ≤ (P₁ - P₂) * (d 0 - P₁))
    (slack₂ : 0 ≤ (P₂ - T) * (d 0 + d 1 - P₁ - P₂))
    (slack₃ : 0 ≤ (L - B) * (-d 26 - L)) : S5 d ≤ 32 := by
  let c (i : I27) := if i = 0 then P₁ else if i = 1 then P₂ else if i = 26 then -L
    else if i.val < 5 then T else -B
  have point (i : I27) :
      -B * d i + (T + B) * topFiveTerm d i +
        (if i = 0 then (P₁ - P₂) * d i else 0) +
        (if i = 0 then (P₂ - T) * d i else 0) +
        (if i = 1 then (P₂ - T) * d i else 0) -
        (if i = 26 then (L - B) * d i else 0) = c i * d i := by
    by_cases h₀ : i = 0
    · subst i
      norm_num [c, topFiveTerm]
      ring
    by_cases h₁ : i = 1
    · subst i
      norm_num [c, topFiveTerm]
      ring
    by_cases h₂₆ : i = 26
    · subst i
      norm_num [c, topFiveTerm, Fin.val_natCast]
      ring
    by_cases ht : i.val < 5 <;> simp [c, topFiveTerm, h₀, h₁, h₂₆, ht]
    ring
  have bound := Finset.sum_congr (s₁ := univ) rfl (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true] at bound
  have cost : ∑ i, (c i) ^ 2 = P₁ ^ 2 + P₂ ^ 2 + 3 * T ^ 2 + L ^ 2 + 21 * B ^ 2 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have sq := Finset.sum_le_sum (s := univ) (fun (i : I27) _ =>
    show 2 * (c i * d i) - (c i)^2 ≤ (d i)^2 by nlinarith [sq_nonneg (d i - c i)])
  rw [sum_sub_distrib, ← mul_sum, cost, ← bound] at sq
  by_contra! fail
  unfold S5 at fail
  nlinarith only [sq, energy, slack₁, slack₂, slack₃, mul_pos gap (sub_pos.mpr fail),
    congrArg (· * T) topSum, congrArg (· * B) botSum]

theorem single_pos_clique_spectral_m27 (d : I27 → ℝ) (P : ℝ)
    (hP_lo : 32 / 5 ≤ P) (hP_hi : P ≤ 32)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (32 - P) ^ 2 / 4 + 512 / 11)
    (h0 : P ≤ d 0) : S5 d ≤ 32 := by
  apply centered_top_five d P ((32 - P) / 4) ((32 - P) / 4) (16 / 11) (16 / 11) (by ring) (by ring)
    (by linarith) traceZero (by linarith only [energy])
  · exact mul_nonneg (by linarith) (by linarith)
  · simp
  · simp

theorem two_pos_cliques_asymm_spectral_m27 (d : I27 → ℝ) (P1 P2 : ℝ)
    (h12 : P2 ≤ P1) (h2c : 32 - P1 - P2 ≤ 3 * P2) (hsum : P1 + P2 ≤ 32)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P1 ^ 2 + P2 ^ 2 + (32 - P1 - P2) ^ 2 / 3 + 512 / 11)
    (h0 : P1 ≤ d 0) (h01 : P1 + P2 ≤ d 0 + d 1) : S5 d ≤ 32 := by
  apply centered_top_five d P1 P2 ((32 - P1 - P2) / 3) (16 / 11) (16 / 11) (by ring) (by ring)
    (by linarith) traceZero (by linarith only [energy])
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)
  · simp

theorem neg_clique_spectral_closure_m27 (d : I27 → ℝ) (L : ℝ)
    (hL_lo : 16 / 11 ≤ L) (hL_hi : L ≤ 32)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ 1024 / 5 + L ^ 2 + (32 - L) ^ 2 / 21)
    (neg : d 26 ≤ -L) : S5 d ≤ 32 := by
  apply centered_top_five d (32 / 5) (32 / 5) (32 / 5) L ((32 - L) / 21) (by ring) (by ring)
    (by linarith) traceZero (by linarith only [energy])
  · simp
  · simp
  · exact mul_nonneg (by linarith) (by linarith)

theorem mixed_sign_cliques_spectral_m27 (d : I27 → ℝ) (P L : ℝ)
    (hP_lo : 32 / 5 ≤ P) (hP_hi : P < 32)
    (hL_lo : 16 / 11 ≤ L) (hL_hi : L ≤ 32)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (32 - P) ^ 2 / 4 + L ^ 2 + (32 - L) ^ 2 / 21)
    (h0 : P ≤ d 0) (neg : d 26 ≤ -L) : S5 d ≤ 32 := by
  apply centered_top_five d P ((32 - P) / 4) ((32 - P) / 4) L ((32 - L) / 21) (by ring) (by ring)
    (by linarith) traceZero (by linarith only [energy])
  · exact mul_nonneg (by linarith) (by linarith)
  · simp
  · exact mul_nonneg (by linarith) (by linarith)

theorem two_pos_neg_cliques_spectral_m27 (d : I27 → ℝ) (P1 P2 L : ℝ)
    (h12 : P2 ≤ P1) (h2c : 32 - P1 - P2 ≤ 3 * P2) (hsum : P1 + P2 < 32)
    (hL_lo : 16 / 11 ≤ L) (hL_hi : L ≤ 32)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P1 ^ 2 + P2 ^ 2 + (32 - P1 - P2) ^ 2 / 3 + L ^ 2 + (32 - L) ^ 2 / 21)
    (h0 : P1 ≤ d 0) (h01 : P1 + P2 ≤ d 0 + d 1) (neg : d 26 ≤ -L) : S5 d ≤ 32 := by
  apply centered_top_five d P1 P2 ((32 - P1 - P2) / 3) L ((32 - L) / 21) (by ring) (by ring)
    (by linarith) traceZero (by linarith only [energy])
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

abbrev V27 := EuclideanSpace ℝ I27

open AlanLewEngine (unitSignedVec unitSignedVec_norm unitSignedVec_orthogonal unitSignedVec_ray)

/-- Signed clique block in arbitrary facet-orientation gauge `s : I27 → {±1}`:
    `A i j = σ * s i * s j` for distinct `i, j ∈ C` and `0` on the diagonal.
    A star `C` and coface `D` may overlap in two facets when their blocks use
    independent orientations. -/
abbrev SignedCliqueBlock (A : Matrix I27 I27 ℝ) (C : Finset I27) (σ : ℝ) (s : I27 → ℝ) : Prop :=
  AlanLewEngine.SignedCliqueBlock A C σ s

private theorem rayleigh_bounds_from_operator {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (dimV : Module.finrank ℝ V = 27) :
    let d := hA.eigenvalues dimV
    (∀ v : V, ‖v‖ = 1 → d 26 ≤ ⟪v, A v⟫ ∧ ⟪v, A v⟫ ≤ d 0) ∧
    (∀ v : Fin 2 → V, Orthonormal ℝ v → ∑ j, ⟪v j, A (v j)⟫ ≤ d 0 + d 1) :=
  AlanLewEngine.rayleigh_bounds_from_operator (n := 25) hA dimV

/-- Separate positive single-clique Hermitian matrix closure at (m, k) = (27, 5), D = 32. -/
theorem single_pos_clique_matrix_closure_m27 {A : Matrix I27 I27 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I27} {h1 : ℕ} {s : I27 → ℝ} (hc : C.card = h1)
    (hlo : 8 ≤ h1) (hhi : h1 ≤ 27)
    (energy_pos : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (33 - h1 : ℝ) ^ 2 / 4 + 512 / 11)
    (cPosBlock : SignedCliqueBlock A C 1 s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V27 = 27)) ≤ 32 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V27 = 27 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I27) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V27 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V27 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cPosBlock.1)).2
    rw [unitSignedVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  apply single_pos_clique_spectral_m27 d (h1 - 1)
  · have : (8 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 27 := by exact_mod_cast hhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (32 - ((h1 : ℝ) - 1)) = (33 - (h1 : ℝ)) := by ring
    rw [this]
    exact energy_pos
  · exact h0

/-- Separate negative single-clique (coface) Hermitian matrix closure at (m, k) = (27, 5), D = 32. -/
theorem single_neg_clique_matrix_closure_m27 {A : Matrix I27 I27 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I27} {q : ℕ} {s : I27 → ℝ} (hc : C.card = q)
    (qlo : 3 ≤ q) (qhi : q ≤ 27)
    (energy_neg : (A * A).trace ≤ 1024 / 5 + ((q - 1 : ℝ)) ^ 2 + (33 - q : ℝ) ^ 2 / 21)
    (cNegBlock : SignedCliqueBlock A C (-1) s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V27 = 27)) ≤ 32 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V27 = 27 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I27) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V27 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V27 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h26 : d 26 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cNegBlock.1)).1
    rw [unitSignedVec_ray cPos cNegBlock, hc] at hb
    linarith
  apply neg_clique_spectral_closure_m27 d (q - 1)
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 27 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (32 - ((q : ℝ) - 1)) = (33 - (q : ℝ)) := by ring
    rw [this]
    exact energy_neg
  · exact h26

/-- Mixed-sign (H-star + Q-coface) Hermitian matrix closure at (m, k) = (27, 5), D = 32.
    Independent sign gauges `s` and `t` allow `C` and `D` to overlap in two facets. -/
theorem mixed_sign_cliques_matrix_closure_m27 {A : Matrix I27 I27 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I27} {h1 q : ℕ} {s t : I27 → ℝ} (hc : C.card = h1) (hd : D.card = q)
    (hlo : 8 ≤ h1) (hhi : h1 ≤ 27) (qlo : 3 ≤ q) (qhi : q ≤ 27)
    (energy_pm : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (33 - h1 : ℝ) ^ 2 / 4 +
      ((q - 1 : ℝ)) ^ 2 + (33 - q : ℝ) ^ 2 / 21)
    (cPosBlock : SignedCliqueBlock A C 1 s) (dNegBlock : SignedCliqueBlock A D (-1) t) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V27 = 27)) ≤ 32 := by
  classical
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V27 = 27 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I27) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V27 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V27 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cPosBlock.1)).2
    rw [unitSignedVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  have h26 : d 26 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitSignedVec D t) (unitSignedVec_norm dPos dNegBlock.1)).1
    rw [unitSignedVec_ray dPos dNegBlock, hd] at hb
    linarith
  apply mixed_sign_cliques_spectral_m27 d (h1 - 1) (q - 1)
  · have : (8 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 27 := by exact_mod_cast hhi
    linarith
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 27 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have h30a : (32 - ((h1 : ℝ) - 1)) = (33 - (h1 : ℝ)) := by ring
    have h30b : (32 - ((q : ℝ) - 1)) = (33 - (q : ℝ)) := by ring
    rw [h30a, h30b]
    exact energy_pm
  · exact h0
  · exact h26

/-- Two disjoint positive blocks and a negative block in an independent gauge. -/
theorem two_pos_neg_cliques_matrix_closure_m27 {A : Matrix I27 I27 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D Q : Finset I27} (disjoint : Disjoint C D)
    {h1 h2 q : ℕ} (hc : C.card = h1) (hd : D.card = h2) (hq : Q.card = q)
    (hle : h2 ≤ h1) (h1lo : 8 ≤ h1) (h2lo : 3 ≤ h2)
    (hbind : 37 ≤ h1 + 4 * h2) (hsum_hi : h1 + h2 ≤ 27)
    (qlo : 3 ≤ q) (qhi : q ≤ 27)
    (energy : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + ((h2 - 1 : ℝ)) ^ 2 +
      (34 - h1 - h2 : ℝ) ^ 2 / 3 + ((q - 1 : ℝ)) ^ 2 + (33 - q : ℝ) ^ 2 / 21)
    {s t u : I27 → ℝ} (cPosBlock : SignedCliqueBlock A C 1 s)
    (dPosBlock : SignedCliqueBlock A D 1 t) (qNegBlock : SignedCliqueBlock A Q (-1) u) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V27 = 27)) ≤ 32 := by
  classical
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V27 = 27 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I27) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V27 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V27 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, hray2⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cPosBlock.1)).2
    rw [unitSignedVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  have h01 : (h1 - 1 : ℝ) + (h2 - 1 : ℝ) ≤ d 0 + d 1 := by
    have hv : Orthonormal ℝ ![unitSignedVec C s, unitSignedVec D t] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [unitSignedVec_orthogonal disjoint, unitSignedVec_orthogonal disjoint.symm,
          unitSignedVec_norm cPos cPosBlock.1, unitSignedVec_norm dPos dPosBlock.1]
    have hb := hray2 ![unitSignedVec C s, unitSignedVec D t] hv
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      unitSignedVec_ray cPos cPosBlock, unitSignedVec_ray dPos dPosBlock, hc, hd, mul_one] at hb
    linarith
  have qPos : 0 < Q.card := by omega
  have h26 := (hray1 (unitSignedVec Q u) (unitSignedVec_norm qPos qNegBlock.1)).1
  rw [unitSignedVec_ray qPos qNegBlock, hq] at h26
  have hle' : (h2 : ℝ) ≤ h1 := by exact_mod_cast hle
  have hbind' : (37 : ℝ) ≤ (h1 : ℝ) + 4 * h2 := by exact_mod_cast hbind
  have hsum' : (h1 : ℝ) + h2 ≤ 27 := by exact_mod_cast hsum_hi
  have hqlo : (3 : ℝ) ≤ q := by exact_mod_cast qlo
  have hqhi : (q : ℝ) ≤ 27 := by exact_mod_cast qhi
  apply two_pos_neg_cliques_spectral_m27 d (h1 - 1) (h2 - 1) (q - 1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) traceZero
    _ h0 h01 (by linarith)
  rw [traceSq]
  linarith only [energy]

theorem two_cliques_matrix_closure_m27 {A : Matrix I27 I27 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I27} (disjoint : Disjoint C D)
    {h1 h2 : ℕ} (hc : C.card = h1) (hd : D.card = h2)
    (hle : h2 ≤ h1) (h1lo : 8 ≤ h1) (h2lo : 3 ≤ h2)
    (hbind : 37 ≤ h1 + 4 * h2) (hsum_hi : h1 + h2 ≤ 27)
    (energy_pp : (∃ s, SignedCliqueBlock A C 1 s) → (∃ t, SignedCliqueBlock A D 1 t) →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + ((h2 - 1 : ℝ)) ^ 2 +
        (34 - h1 - h2 : ℝ) ^ 2 / 3 + 512 / 11)
    (energy_pm : (∃ s, SignedCliqueBlock A C 1 s) → (∃ t, SignedCliqueBlock A D (-1) t) →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (33 - h1 : ℝ) ^ 2 / 4 +
        ((h2 - 1 : ℝ)) ^ 2 + (33 - h2 : ℝ) ^ 2 / 21)
    (energy_neg : (∃ s, SignedCliqueBlock A C (-1) s) →
      (A * A).trace ≤ 1024 / 5 + ((h1 - 1 : ℝ)) ^ 2 + (33 - h1 : ℝ) ^ 2 / 21)
    (cSign : (∃ s, SignedCliqueBlock A C 1 s) ∨ (∃ s, SignedCliqueBlock A C (-1) s))
    (dSign : (∃ t, SignedCliqueBlock A D 1 t) ∨ (∃ t, SignedCliqueBlock A D (-1) t)) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V27 = 27)) ≤ 32 := by
  classical
  rcases cSign with hc1 | hcNeg
  · rcases dSign with hd1 | hdNeg
    · rcases hc1 with ⟨s, c⟩
      rcases hd1 with ⟨t, dd⟩
      have cPos : 0 < C.card := by omega
      have dPos : 0 < D.card := by omega
      let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
      let dimV : Module.finrank ℝ V27 = 27 := finrank_euclideanSpace_fin
      let b := hA.eigenvectorBasis dimV
      let d := hA.eigenvalues dimV
      have eig (i : I27) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
      have traceZero : ∑ i, d i = 0 := by
        have ht : LinearMap.trace ℝ V27 A.toEuclideanLin = 0 := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
          simp [Matrix.trace, diagonal]
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
        simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
      have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
        have ht : LinearMap.trace ℝ V27 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
        simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
      have ⟨hray1, hray2⟩ := rayleigh_bounds_from_operator hA dimV
      have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
        have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos c.1)).2
        rw [unitSignedVec_ray cPos c, hc, mul_one] at hb
        exact hb
      have h01 : (h1 - 1 : ℝ) + (h2 - 1 : ℝ) ≤ d 0 + d 1 := by
        have hv : Orthonormal ℝ ![unitSignedVec C s, unitSignedVec D t] := by
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [unitSignedVec_orthogonal disjoint, unitSignedVec_orthogonal disjoint.symm,
              unitSignedVec_norm cPos c.1, unitSignedVec_norm dPos dd.1]
        have hb := hray2 ![unitSignedVec C s, unitSignedVec D t] hv
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          unitSignedVec_ray cPos c, unitSignedVec_ray dPos dd, hc, hd, mul_one] at hb
        linarith
      apply two_pos_cliques_asymm_spectral_m27 d (h1 - 1) (h2 - 1)
      · have : (h2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hle
        linarith
      · have : (37 : ℝ) ≤ (h1 : ℝ) + 4 * (h2 : ℝ) := by exact_mod_cast hbind
        linarith
      · have : (h1 : ℝ) + (h2 : ℝ) ≤ 27 := by exact_mod_cast hsum_hi
        linarith
      · exact traceZero
      · rw [traceSq]
        have : (32 - ((h1 : ℝ) - 1) - ((h2 : ℝ) - 1)) = (34 - (h1 : ℝ) - (h2 : ℝ)) := by ring
        rw [this]
        exact energy_pp ⟨s, c⟩ ⟨t, dd⟩
      · exact h0
      · exact h01
    · rcases hc1 with ⟨s, c⟩
      rcases hdNeg with ⟨t, dd⟩
      exact mixed_sign_cliques_matrix_closure_m27 symm diagonal hc hd h1lo (by omega) h2lo (by omega)
        (energy_pm ⟨s, c⟩ ⟨t, dd⟩) c dd
  · rcases hcNeg with ⟨s, c⟩
    exact single_neg_clique_matrix_closure_m27 symm diagonal hc (by omega) (by omega)
      (energy_neg ⟨s, c⟩) c

/-! ### Exact floors of the spectral energy bounds

Each entry is the greatest integer edge count allowed by the corresponding
quadratic-center inequality. The row for two positive blocks is used only
under the order and size hypotheses of the two-clique theorem. -/

def singlePosEdgeCap (h : ℕ) : ℕ :=
  ⌊(((h : ℚ) - 1)^2 + (33 - (h : ℚ))^2 / 4 + 512 / 11) / 2⌋₊

def singleNegEdgeCap (h : ℕ) : ℕ :=
  ⌊(1024 / 5 + ((h : ℚ) - 1)^2 + (33 - (h : ℚ))^2 / 21) / 2⌋₊

def mixedEdgeCap (h j : ℕ) : ℕ :=
  ⌊(((h : ℚ) - 1)^2 + (33 - (h : ℚ))^2 / 4 + ((j : ℚ) - 1)^2 + (33 - (j : ℚ))^2 / 21) / 2⌋₊

def twoPosEdgeCap (h j : ℕ) : ℕ :=
  ⌊(((h : ℚ) - 1)^2 + ((j : ℚ) - 1)^2 + (34 - (h : ℚ) - (j : ℚ))^2 / 3 + 512 / 11) / 2⌋₊

def twoPosNegEdgeCap (h j q : ℕ) : ℕ :=
  ⌊(((h : ℚ) - 1)^2 + ((j : ℚ) - 1)^2 + (34 - (h : ℚ) - (j : ℚ))^2 / 3 + ((q : ℚ) - 1)^2 + (33 - (q : ℚ))^2 / 21) / 2⌋₊

theorem singlePosEdgeCap_iff (h e : ℕ) :
    e ≤ singlePosEdgeCap h ↔ 2 * (e : ℝ) ≤ ((h : ℝ) - 1)^2 + (33 - (h : ℝ))^2 / 4 + 512 / 11 := by
  unfold singlePosEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem singleNegEdgeCap_iff (h e : ℕ) :
    e ≤ singleNegEdgeCap h ↔ 2 * (e : ℝ) ≤ 1024 / 5 + ((h : ℝ) - 1)^2 + (33 - (h : ℝ))^2 / 21 := by
  unfold singleNegEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem mixedEdgeCap_iff (h j e : ℕ) :
    e ≤ mixedEdgeCap h j ↔ 2 * (e : ℝ) ≤ ((h : ℝ) - 1)^2 + (33 - (h : ℝ))^2 / 4 + ((j : ℝ) - 1)^2 + (33 - (j : ℝ))^2 / 21 := by
  unfold mixedEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem twoPosEdgeCap_iff (h j e : ℕ) :
    e ≤ twoPosEdgeCap h j ↔ 2 * (e : ℝ) ≤ ((h : ℝ) - 1)^2 + ((j : ℝ) - 1)^2 + (34 - (h : ℝ) - (j : ℝ))^2 / 3 + 512 / 11 := by
  unfold twoPosEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem twoPosNegEdgeCap_iff (h j q e : ℕ) :
    e ≤ twoPosNegEdgeCap h j q ↔ 2 * (e : ℝ) ≤ ((h : ℝ) - 1)^2 + ((j : ℝ) - 1)^2 + (34 - (h : ℝ) - (j : ℝ))^2 / 3 + ((q : ℝ) - 1)^2 + (33 - (q : ℝ))^2 / 21 := by
  unfold twoPosNegEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem single_clique_energy_thresholds_m27 :
    (List.range 13).map (fun i => singlePosEdgeCap (8 + i)) =
      [125, 127, 129, 133, 138, 145, 152, 161, 171, 183, 195, 209, 224] ∧
    (List.range 14).map (fun i => singleNegEdgeCap (7 + i)) =
      [136, 141, 148, 155, 163, 173, 183, 195, 208, 221, 236, 252, 269, 286] := by decide +kernel

theorem mixed_sign_energy_thresholds_m27 :
    (List.range 11).map (fun i =>
      let h := i + 7
      (List.range (h - 2)).map fun j => mixedEdgeCap h (j + 3)) =
      [[125, 127, 129, 132, 136],
       [126, 127, 129, 132, 136, 142],
       [127, 128, 130, 133, 138, 143, 149],
       [130, 131, 133, 136, 140, 146, 152, 159],
       [133, 135, 137, 140, 144, 149, 156, 163, 172],
       [139, 140, 142, 145, 149, 155, 161, 168, 177, 186],
       [145, 146, 148, 151, 156, 161, 167, 175, 183, 193, 203],
       [153, 154, 156, 159, 163, 169, 175, 182, 191, 200, 211, 222],
       [161, 163, 165, 168, 172, 177, 184, 191, 200, 209, 220, 231, 244],
       [172, 173, 175, 178, 182, 188, 194, 201, 210, 219, 230, 241, 254, 268],
       [183, 184, 186, 189, 194, 199, 205, 213, 221, 231, 241, 253, 265, 279, 294]] := by decide +kernel

theorem two_cliques_energy_thresholds_m27 :
    (List.range 11).map (fun i =>
      let h := i + 7
      (List.range (min h (27 - h) - 2)).map fun j => twoPosEdgeCap h (j + 3)) =
      [[139, 133, 129, 127, 125],
       [137, 132, 129, 126, 125, 126],
       [137, 133, 129, 127, 127, 127, 129],
       [139, 134, 131, 130, 129, 130, 133, 136],
       [141, 137, 135, 133, 133, 135, 137, 141, 147],
       [145, 142, 139, 138, 139, 140, 143, 148, 153, 160],
       [151, 147, 145, 145, 145, 147, 151, 155, 161, 169, 177],
       [157, 154, 153, 152, 153, 156, 159, 164, 171, 178, 187],
       [165, 163, 161, 161, 163, 165, 169, 175, 181, 189],
       [175, 172, 171, 172, 173, 176, 181, 186, 193],
       [185, 183, 183, 183, 185, 189, 193, 199]] := by decide +kernel

/-! ## 3. High-clique certificates -/

def twoBlockTest (h j e : ℕ) : Bool :=
  3 ≤ j && 8 ≤ h && 37 ≤ h + 4 * j && h + j ≤ 27 &&
    e ≤ twoPosEdgeCap h j && e ≤ mixedEdgeCap h j

/-- At sizes eighteen through twenty, one or two signed blocks suffice.
At size seventeen the projector has exterior energy at most sixty for
exterior clique sizes four through seven. -/
theorem high_clique_energy_thresholds_m27 :
    ((List.range 3).all fun idx =>
      let h := idx + 18
      let t := 27 - h
      (List.range t).all fun x =>
        let j := x + 1
        let e := min (U_sharp 27 h) (h * (h - 1) / 2 + 2 * t + U_sharp t j)
        e ≤ singleNegEdgeCap h && (e ≤ singlePosEdgeCap h || twoBlockTest h j e)) = true ∧
    ((List.range 4).all fun x =>
      let u := U_sharp 10 (x + 4)
      u ≤ 30 && 136 + 20 + u ≤ 186) = true ∧
    U_sharp 10 9 = 38 ∧ 136 + 20 + U_sharp 10 9 = 194 ∧
    twoPosEdgeCap 17 9 = 193 ∧ mixedEdgeCap 17 9 = 205 := by
  decide +kernel

theorem h17_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 20) :
    22 + s_off ≤ 32 := by
  nlinarith

lemma h17_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 17) / 3 + (2 * t2 + 16 * t1 / 17) / (11 / 2) + (2 * e_ext) / (4 * 3) ≤ 4748 / 561 := by
  linarith

lemma h17_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 16 - p0 + 4748 / 561 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 32 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (241 / 16 : ℝ) * (1 - p) := by linarith
  have hid :
      32 - (p * 16 - p0 + 4748 / 561 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 +
      (3 / 16) * (1 - p) ^ 2 + (241 / 16) * (1 - p) + 2995 / 35904 := by
    ring
  linarith

lemma h17_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-16) + p0 + 4748 / 561 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 32 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (277 / 16 : ℝ) * p := by linarith
  have hid :
      32 - (p * (-16) + p0 + 4748 / 561 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 +
      (3 / 16) * p ^ 2 + (277 / 16) * p + 438331 / 35904 := by
    ring
  linarith

theorem h17_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 17)
    (hB : B_norm ^ 2 = 2 * t2 + 16 * t1 / 17)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 ≤ (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 16 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 32 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / (11 / 2) + (11 / 2) * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 (11 / 2) (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h17_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h17_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h17_t1_ge1_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- For the positive distinguished eigenvalue, the rank-four remainder
    with parameters 6 and 3 leaves this exact square. -/
theorem h17_t1_eq0_pos_exact_square (p0 : ℝ) :
    32 - (16 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h17_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 ≤ (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    16 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 32 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h17_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Centered second moment after removing the distinguished eigenvalue. -/
theorem h17_eigenvector_centered_energy (d : Fin 26 → ℝ) (mu : ℝ)
    (hmu : mu = 16 ∨ mu = -16) (ht : ∑ i, d i = -mu)
    (he : (∑ i, d i ^ 2) + mu ^ 2 ≤ 2 * 186) :
    ∑ i, (d i + mu / 26) ^ 2 ≤ 1380 / 13 := by
  have hfun (i : Fin 26) :
      (d i + mu / 26) ^ 2 = d i ^ 2 + (2 * mu / 26) * d i + (mu / 26) ^ 2 := by ring
  simp_rw [hfun, sum_add_distrib, ← mul_sum, ht]
  rcases hmu with rfl | rfl <;> norm_num at he ⊢ <;> linarith

/-- The remaining branches select four or five complementary eigenvalues. -/
theorem h17_t1_eq0_other_branches_closed (d : Fin 26 → ℝ) (mu : ℝ)
    (hmu : mu = 16 ∨ mu = -16) (ht : ∑ i, d i = -mu)
    (he : (∑ i, d i ^ 2) + mu ^ 2 ≤ 2 * 186) (S : Finset (Fin 26)) :
    (S.card = 5 → ∑ i ∈ S, d i ≤ 32) ∧
    (mu = -16 → S.card = 4 → mu + ∑ i ∈ S, d i ≤ 32) := by
  have hcent := h17_eigenvector_centered_energy d mu hmu ht he
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => d i + mu / 26)
  simp only [one_mul, one_pow, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hs
  have hsub : ∑ i ∈ S, (d i + mu / 26) ^ 2 ≤ ∑ i, (d i + mu / 26) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)
  have hbudget := hsub.trans hcent
  constructor
  · intro hcard
    rw [hcard] at hs
    rcases hmu with rfl | rfl <;> norm_num at hs <;> nlinarith
  · intro hneg hcard
    rw [hcard, hneg] at hs
    rw [hneg] at hbudget ⊢
    norm_num at hs
    nlinarith

/-- Zero exterior signed row sums make the signed clique indicator an eigenvector. -/
theorem signed_clique_exact_eigenvector_m27 {A : Matrix I27 I27 ℝ}
    {C : Finset I27} {σ : ℝ} {s : I27 → ℝ} (nonempty : C.Nonempty)
    (hb : SignedCliqueBlock A C σ s)
    (exterior : ∀ i ∉ C, ∑ j ∈ C, A i j * s j = 0) :
    let v : I27 → ℝ := fun j => if j ∈ C then s j else 0
    v ≠ 0 ∧ A.mulVec v = ((C.card - 1 : ℝ) * σ) • v := by
  classical
  let v : I27 → ℝ := fun j => if j ∈ C then s j else 0
  change v ≠ 0 ∧ A.mulVec v = ((C.card - 1 : ℝ) * σ) • v
  constructor
  · obtain ⟨i, hi⟩ := nonempty
    intro hz
    have hz' : s i = 0 := by simpa [v, hi] using congrFun hz i
    have := hb.1 i hi
    simp [hz'] at this
  · funext i
    have hsum : A.mulVec v i = ∑ j ∈ C, A i j * s j := by
      change (∑ j, A i j * v j) = _
      calc
        _ = ∑ j ∈ C, A i j * v j :=
          (sum_subset (subset_univ C) (fun j _ hj => by simp [v, hj])).symm
        _ = _ := sum_congr rfl (fun j hj => by simp [v, hj])
    rw [hsum, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ C
    · simp only [v, hi, ite_true]
      calc
        _ = ∑ j ∈ C, (σ * s i - if i = j then σ * s i else 0) := by
          apply sum_congr rfl
          intro j hj
          rw [hb.2 i hi j hj]
          split
          · simp
          · simp only [sub_zero]
            calc
              _ = σ * s i * (s j ^ 2) := by ring
              _ = _ := by rw [hb.1 j hj, mul_one]
        _ = _ := by simp [sum_sub_distrib, hi]; ring
    · simp [exterior i hi, v, hi]

theorem high_clique_edge_floors_m27 :
    (List.range 4).map (fun i =>
      let h := i + 17
      (List.range (21 - h)).map fun t =>
        (twoPosEdgeCap h (t + 7), mixedEdgeCap h (t + 7))) =
      [[(185, 194), (189, 199), (193, 205), (199, 213)],
       [(199, 206), (202, 212), (207, 218)],
       [(213, 220), (217, 225)],
       [(229, 235)]] := by decide +kernel

/-! ## 4. Connected facet families and seven-stars -/

section CoordinateGeometry

variable {α : Type*} [DecidableEq α]

export AlanLewEngine (FacetConnected facetCore)

theorem connected_facet_growth_m27 (V : Finset α) {F G : Finset (Finset α)}
    (hc : FacetConnected F) (hG : G ⊆ F) (hn : G.Nonempty) :
    (facetCore V G).card + G.card ≤ (facetCore V F).card + F.card ∧
    (F.biUnion id).card + G.card ≤ (G.biUnion id).card + F.card :=
  AlanLewEngine.connected_facet_growth V hc hG hn

/-- If the starting family avoids an entire star over a ridge, adding all
    star members together costs at most two common vertices. The first
    reached member costs one and the remaining tips cost at most one. -/
theorem exterior_star_growth_m27 (V R : Finset α) {C F G : Finset (Finset α)}
    (hc : FacetConnected F) (hC : C ⊆ F) (hCn : C.Nonempty)
    (star : ∀ B ∈ C, R ⊆ B ∧ (B \ R).card ≤ 1)
    (hG : G ⊆ F) (hn : G.Nonempty) (hdis : Disjoint G C) :
    (facetCore V G).card + G.card + C.card ≤ (facetCore V F).card + F.card + 2 := by
  have neq : G ≠ F := by
    obtain ⟨B, hB⟩ := hCn
    rintro rfl
    exact disjoint_left.mp hdis (hC hB) hB
  obtain ⟨P, hP, B, hB, hfresh, hcut, _⟩ := hc G hG hn neq
  by_cases hit : B ∈ C
  · have sub : G ∪ C ⊆ F := union_subset hG hC
    have ne : (G ∪ C).Nonempty := hn.mono subset_union_left
    have ih := (connected_facet_growth_m27 V hc sub ne).1
    have one := core_card_step (V := V) hP hcut
    have inc : facetCore V (insert B G) \ facetCore V (G ∪ C) ⊆ B \ R := by
      intro x hx
      obtain ⟨hx', hfail⟩ := mem_sdiff.mp hx
      obtain ⟨hV, hall⟩ := mem_filter.mp hx'
      exact mem_sdiff.mpr ⟨hall B (mem_insert_self ..), fun hR =>
        hfail <| mem_filter.mpr ⟨hV, fun T hT => (mem_union.mp hT).elim
          (fun h => hall T (mem_insert_of_mem h)) (fun h => (star T h).1 hR)⟩⟩
    have bound := card_le_card inc
    have tip := (star B hit).2
    have loss := card_le_card_sdiff_add_card
      (s := facetCore V (insert B G)) (t := facetCore V (G ∪ C))
    rw [card_union_of_disjoint hdis] at ih
    omega
  · have sub : insert B G ⊆ F := insert_subset hB hG
    have hd : Disjoint (insert B G) C := by simpa using And.intro hit hdis
    have ih := exterior_star_growth_m27 V R hc hC hCn star sub (insert_nonempty B G) hd
    have one := core_card_step (V := V) hP hcut
    rw [card_insert_of_notMem hfresh] at ih
    omega
termination_by F.card - G.card
decreasing_by
  have hbound := card_le_card sub
  rw [card_insert_of_notMem hfresh] at hbound ⊢
  omega


/-- For a coface, the first reached member adds at most one support vertex.
    The union of all members introduces at most one further vertex. -/
theorem exterior_coface_growth_m27 (S : Finset α) {C F G : Finset (Finset α)}
    (hc : FacetConnected F) (hC : C ⊆ F) (hCn : C.Nonempty)
    (coface : ∀ B ∈ C, B ⊆ S ∧ (S \ B).card ≤ 1)
    (hG : G ⊆ F) (hn : G.Nonempty) (hdis : Disjoint G C) :
    (F.biUnion id).card + G.card + C.card ≤ (G.biUnion id).card + F.card + 2 := by
  have neq : G ≠ F := by
    obtain ⟨B, hB⟩ := hCn
    rintro rfl
    exact disjoint_left.mp hdis (hC hB) hB
  obtain ⟨P, hP, B, hB, hfresh, _, hjump⟩ := hc G hG hn neq
  by_cases hit : B ∈ C
  · have sub : G ∪ C ⊆ F := union_subset hG hC
    have ne : (G ∪ C).Nonempty := hn.mono subset_union_left
    have ih := (connected_facet_growth_m27 S hc sub ne).2
    have one := support_card_step hP hjump
    have inc : (G ∪ C).biUnion id \ (insert B G).biUnion id ⊆ S \ B := by
      intro x hx
      obtain ⟨hun, hnot⟩ := mem_sdiff.mp hx
      obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hun
      have hTC : T ∈ C := (mem_union.mp hT).resolve_left
        (fun h => hnot (mem_biUnion.mpr ⟨T, mem_insert_of_mem h, hxT⟩))
      exact mem_sdiff.mpr ⟨(coface T hTC).1 hxT, fun h =>
        hnot (mem_biUnion.mpr ⟨B, mem_insert_self .., h⟩)⟩
    have bound := card_le_card inc
    have tip := (coface B hit).2
    have gain := card_le_card_sdiff_add_card
      (s := (G ∪ C).biUnion id) (t := (insert B G).biUnion id)
    rw [card_union_of_disjoint hdis] at ih
    omega
  · have sub : insert B G ⊆ F := insert_subset hB hG
    have hd : Disjoint (insert B G) C := by simpa using And.intro hit hdis
    have ih := exterior_coface_growth_m27 S hc hC hCn coface sub (insert_nonempty B G) hd
    have one := support_card_step hP hjump
    rw [card_insert_of_notMem hfresh] at ih
    omega
termination_by F.card - G.card
decreasing_by
  have hbound := card_le_card sub
  rw [card_insert_of_notMem hfresh] at hbound ⊢
  omega

/-- The full-family coordinate offsets from the facet size, full support
    size, and empty intersection. -/
theorem full_family_cut_widths_m27 (V : Finset α) {K : ℕ} {F G : Finset (Finset α)}
    (hc : FacetConnected F) (hG : G ⊆ F) (hn : G.Nonempty) (hm : F.card = 27)
    (hK : 7 ≤ K) (hc9 : K + 9 ≤ (F.biUnion id).card) (cone : facetCore V F = ∅) :
    G.card - 20 ≤ K - (facetCore V G).card ∧
    G.card - 18 ≤ (G.biUnion id).card - K := by
  obtain ⟨h₁,h₂⟩ := connected_facet_growth_m27 V hc hG hn
  rw [cone, card_empty] at h₁
  omega

/-- The exterior widths, in the exact natural-subtraction convention of
    `allCutsGen`, with a positive star sharing ridge `R`. -/
theorem exterior_cut_widths_m27 (V R : Finset α) {K : ℕ} {C F G : Finset (Finset α)}
    (hc : FacetConnected F) (hC : C ⊆ F) (hCn : C.Nonempty)
    (star : ∀ B ∈ C, R ⊆ B ∧ (B \ R).card ≤ 1)
    (hG : G ⊆ F) (hn : G.Nonempty) (hdis : Disjoint G C) (hm : F.card = 27)
    (hK : 7 ≤ K) (hc9 : K + 9 ≤ (F.biUnion id).card) (cone : facetCore V F = ∅) :
    G.card - (22 - C.card) ≤ K - (facetCore V G).card ∧
    G.card - 18 ≤ (G.biUnion id).card - K := by
  have h₁ := exterior_star_growth_m27 V R hc hC hCn star hG hn hdis
  have h₂ := (connected_facet_growth_m27 V hc hG hn).2
  rw [cone, card_empty] at h₁
  omega


/-- Exterior support width when the omitted clique is a coface. -/
theorem exterior_coface_cut_widths_m27 (V S : Finset α) {K : ℕ} {C F G : Finset (Finset α)}
    (hc : FacetConnected F) (hC : C ⊆ F) (hCn : C.Nonempty)
    (coface : ∀ B ∈ C, B ⊆ S ∧ (S \ B).card ≤ 1)
    (hG : G ⊆ F) (hn : G.Nonempty) (hdis : Disjoint G C) (hm : F.card = 27)
    (hK : 7 ≤ K) (hc9 : K + 9 ≤ (F.biUnion id).card) (cone : facetCore V F = ∅) :
    G.card - 20 ≤ K - (facetCore V G).card ∧
    G.card - (20 - C.card) ≤ (G.biUnion id).card - K := by
  have h₁ := (full_family_cut_widths_m27 V hc hG hn hm hK hc9 cone).1
  have h₂ := exterior_coface_growth_m27 S hc hC hCn coface hG hn hdis
  exact ⟨h₁, by omega⟩

private theorem ridge_degree_sum_bound_m27 {r n bound : ℕ}
    (params : (n = 5 ∧ bound = 36) ∨ (n = 6 ∧ bound = 41))
    (hr : 3 ≤ r) {F : Finset (Finset α)} (hc : FacetConnected F) (hm : F.card = 27)
    (uniform : ∀ f ∈ F, f.card = r + 1) (cone : facetCore (F.biUnion id) F = ∅)
    {T : Finset (Finset α)} (hT : T.card = n) (hridge : ∀ x ∈ T, x.card = r) :
    (∑ x ∈ T, (F.filter (x ⊆ ·)).card) < bound := by
  apply AlanLewEngine.ridge_degree_sum_bound (by simpa [hm] using params) hr uniform _ hT hridge
  intro G hGF hn S hs
  have H := (connected_facet_growth_m27 (F.biUnion id) hc hGF hn).1
  rw [cone, card_empty, zero_add] at H
  obtain ⟨g,hg⟩ := hn
  have sub : S ⊆ facetCore (F.biUnion id) G := fun a ha => mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨g,hGF hg,hs g hg ha⟩,fun f hf => hs f hf ha⟩
  exact (Nat.add_le_add_right (card_le_card sub) _).trans H


/-- Total degree of five distinct ridges in a connected cone-free family. -/
theorem five_ridge_degree_sum_lt_m27 {r : ℕ}
    (hr : 3 ≤ r) {F : Finset (Finset α)} (hc : FacetConnected F) (hm : F.card = 27)
    (uniform : ∀ f ∈ F, f.card = r + 1) (cone : facetCore (F.biUnion id) F = ∅)
    {T : Finset (Finset α)} (hT : T.card = 5) (hridge : ∀ x ∈ T, x.card = r) :
    (∑ x ∈ T, (F.filter (x ⊆ ·)).card) < 36 :=
  ridge_degree_sum_bound_m27 (by decide) hr hc hm uniform cone hT hridge

/-- Total degree of six distinct ridges in a connected cone-free family. -/
theorem six_ridge_degree_sum_lt_m27 {r : ℕ}
    (hr : 3 ≤ r) {F : Finset (Finset α)} (hc : FacetConnected F) (hm : F.card = 27)
    (uniform : ∀ f ∈ F, f.card = r + 1) (cone : facetCore (F.biUnion id) F = ∅)
    {T : Finset (Finset α)} (hT : T.card = 6) (hridge : ∀ x ∈ T, x.card = r) :
    (∑ x ∈ T, (F.filter (x ⊆ ·)).card) < 41 :=
  ridge_degree_sum_bound_m27 (by decide) hr hc hm uniform cone hT hridge

/-- At most five ridges support seven or more facets of a connected,
    cone-free family of twenty-seven uniform facets. -/
theorem cone_free_at_most_five_seven_stars_m27 {r : ℕ}
    (hr : 3 ≤ r) {F : Finset (Finset α)} (hc : FacetConnected F) (hm : F.card = 27)
    (uniform : ∀ f ∈ F, f.card = r + 1) (cone : facetCore (F.biUnion id) F = ∅)
    {R : Finset (Finset α)} (hR : ∀ x ∈ R, x.card = r ∧ 7 ≤ (F.filter (x ⊆ ·)).card) :
    R.card ≤ 5 := by
  by_contra! hlarge
  obtain ⟨T, hTR, hT⟩ := exists_subset_card_eq (show 6 ≤ R.card by omega)
  have hu := six_ridge_degree_sum_lt_m27 hr hc hm uniform cone hT
    (fun x hx => (hR x (hTR hx)).1)
  have hl := sum_le_sum (s := T) (fun x hx => (hR x (hTR hx)).2)
  simp only [sum_const, smul_eq_mul, hT] at hl
  omega

/-- In the presence of five ridges of degree at least seven, each remaining
    ridge has degree at most five. -/
theorem cone_free_five_seven_stars_no_six_star_m27 {r : ℕ}
    (hr : 3 ≤ r) {F : Finset (Finset α)} (hc : FacetConnected F) (hm : F.card = 27)
    (uniform : ∀ f ∈ F, f.card = r + 1) (cone : facetCore (F.biUnion id) F = ∅)
    {R : Finset (Finset α)} (hR : ∀ x ∈ R, x.card = r ∧ 7 ≤ (F.filter (x ⊆ ·)).card)
    (hcard : R.card = 5) {y : Finset α} (hyr : y.card = r) (hy : y ∉ R) :
    (F.filter (y ⊆ ·)).card ≤ 5 := by
  have hT : (insert y R).card = 6 := by rw [card_insert_of_notMem hy, hcard]
  have hu := six_ridge_degree_sum_lt_m27 hr hc hm uniform cone hT
    (fun x hx => (mem_insert.mp hx).elim (fun h => h ▸ hyr) (fun h => (hR _ h).1))
  have hl := sum_le_sum (s := R) (fun x hx => (hR x hx).2)
  simp only [sum_const, smul_eq_mul, hcard] at hl
  rw [sum_insert hy] at hu
  omega

end CoordinateGeometry

theorem coordinate_cut_offsets_m27 (k h K c a b : ℕ)
    (hK : 7 ≤ K) (hc : 9 ≤ c) (hb : c + k ≤ b + 27) :
    (K + k ≤ a + 27 → k ≤ a + 20 ∧ k ≤ b + 18) ∧
    (K + k + h ≤ a + 29 → k + h ≤ a + 22 ∧ k ≤ b + 18) := by
  omega

section OmissionLayers

variable {α : Type*} [DecidableEq α]

/-- A successive decomposition by omitted coordinates. At a nonempty layer
    one removes all facets missing the selected vertex, retaining the
    coordinate-positive side for the remaining cuts. -/
inductive OmissionLayers (S : Finset α) : Finset (Finset α) → ℕ → Prop
  | zero (G) : OmissionLayers S G 0
  | step {G n} (w : α) (hw : w ∈ S) (hit : ∃ B ∈ G, w ∉ B)
      (earlier : OmissionLayers S (G.filter (w ∈ ·)) n) : OmissionLayers S G (n + 1)

private theorem OmissionLayers.mono {S : Finset α} {P F : Finset (Finset α)} {n : ℕ}
    (h : OmissionLayers S P n) (hp : P ⊆ F) : OmissionLayers S F n := by
  induction h generalizing F with
  | zero => exact .zero _
  | step w hw hit _ ih =>
    obtain ⟨B, hB, hwB⟩ := hit
    exact .step w hw ⟨B, hp hB, hwB⟩ (ih (filter_subset_filter _ hp))

private theorem OmissionLayers.truncate {S : Finset α} {P : Finset (Finset α)} {n u : ℕ}
    (h : OmissionLayers S P n) (hu : u ≤ n) : OmissionLayers S P u := by
  induction h generalizing u with
  | zero =>
    have : u = 0 := by omega
    exact this ▸ .zero _
  | step w hw hit _ ih =>
    cases u with
    | zero => exact .zero _
    | succ u => exact .step w hw hit (ih (by omega))

private theorem grow_omission_layers {S : Finset α} {F G : Finset (Finset α)} {n u : ℕ}
    (hc : FacetConnected F) (emptyCore : facetCore S F = ∅)
    (hG : G ⊆ F) (hne : G.Nonempty) (old : OmissionLayers S G n)
    (budget : u ≤ n + (facetCore S G).card) : OmissionLayers S F u := by
  by_cases done : u ≤ n
  · exact (old.truncate done).mono hG
  have neq : G ≠ F := by
    rintro rfl
    rw [emptyCore, card_empty] at budget
    omega
  obtain ⟨P, hP, B, hB, fresh, cut, _⟩ := hc G hG hne neq
  have sub := insert_subset hB hG
  by_cases lost : ∃ w ∈ facetCore S G, w ∉ B
  · obtain ⟨w, hw, hwB⟩ := lost
    obtain ⟨hwS, hall⟩ := mem_filter.mp hw
    have keep : G ⊆ (insert B G).filter (w ∈ ·) :=
      fun D hD => mem_filter.mpr ⟨mem_insert_of_mem hD, hall D hD⟩
    have cert : OmissionLayers S (insert B G) (n + 1) :=
      .step w hwS ⟨B, mem_insert_self .., hwB⟩ (old.mono keep)
    have drop := core_card_step (V := S) hP cut
    exact grow_omission_layers hc emptyCore sub (insert_nonempty ..) cert (by omega)
  · have keep : facetCore S G ⊆ facetCore S (insert B G) := by
      intro w hw
      obtain ⟨hwS, allG⟩ := mem_filter.mp hw
      have hwB : w ∈ B := by by_contra h; exact lost ⟨w, hw, h⟩
      exact mem_filter.mpr ⟨hwS, fun D hD =>
        (mem_insert.mp hD).elim (fun e => e ▸ hwB) (allG D)⟩
    have hb := card_le_card keep
    exact grow_omission_layers hc emptyCore sub (insert_nonempty ..)
      (old.mono (subset_insert ..)) (by omega)
termination_by F.card - G.card
decreasing_by all_goals
  have hbound := card_le_card sub
  rw [card_insert_of_notMem fresh] at hbound ⊢
  omega

/-- Connected single-exchange growth loses common vertices one at a time.
    Choosing the last of the first `u` omissions gives a nonempty layer.
    Its earlier witnesses all lie on the retained side of the cut. -/
theorem connected_omission_layers_m27 (S : Finset α) {F H : Finset (Finset α)}
    (hc : FacetConnected F) (hH : H ⊆ F) (hne : H.Nonempty)
    (held : ∀ w ∈ S, ∀ B ∈ H, w ∈ B) (emptyCore : facetCore S F = ∅)
    (u : ℕ) (hu : u ≤ S.card) : OmissionLayers S F u := by
  have same : facetCore S H = S := filter_true_of_mem (fun w hw => held w hw)
  exact grow_omission_layers hc emptyCore hH hne (.zero H) (by simpa [same] using hu)

/-- Neighbors on the coordinate-positive side of a cut through `D` lie in
    the single coface `insert w D`. The omitted facet itself occupies one
    place in that coface. -/
theorem omission_cut_neighbors_m27 {F G : Finset (Finset α)} {r q : ℕ}
    (uniform : ∀ B ∈ F, B.card = r + 1)
    (cofaces : ∀ C : Finset α, C.card = r + 2 → (F.filter (· ⊆ C)).card ≤ q)
    (hG : G ⊆ F) {D : Finset α} (hD : D ∈ F) {w : α} (hw : w ∉ D)
    (positive : ∀ B ∈ G, w ∈ B) :
    (G.filter (fun B => (B \ D).card ≤ 1)).card ≤ q - 1 := by
  let N := G.filter fun B => (B \ D).card ≤ 1
  have sub : insert D N ⊆ F.filter (· ⊆ insert w D) := by
    intro B hB
    rcases mem_insert.mp hB with rfl | hBN
    · exact mem_filter.mpr ⟨hD, subset_insert ..⟩
    obtain ⟨hBG, diff⟩ := mem_filter.mp hBN
    have sing : {w} ⊆ B \ D := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨positive B hBG, hw⟩)
    have eq := eq_of_subset_of_card_le sing (by simpa using diff)
    exact mem_filter.mpr ⟨hG hBG, fun v hv => by
      by_cases hvD : v ∈ D
      · exact mem_insert_of_mem hvD
      have h : v ∈ ({w} : Finset α) := eq.symm ▸ mem_sdiff.mpr ⟨hv,hvD⟩
      exact mem_insert.mpr (Or.inl (mem_singleton.mp h))⟩
  have fresh : D ∉ N := fun h => hw (positive D (mem_filter.mp h).1)
  have hb := (card_le_card sub).trans (cofaces (insert w D) (by rw [card_insert_of_notMem hw, uniform D hD]))
  rw [card_insert_of_notMem fresh] at hb
  change N.card ≤ q - 1
  omega

/-- Number of ordered adjacent pairs crossing from one facet family into
    another. A family paired with itself counts each internal edge twice. -/
def facetContacts (P Q : Finset (Finset α)) : ℕ :=
  ∑ D ∈ P, (Q.filter (fun B => B ≠ D ∧ (B \ D).card ≤ 1 ∧ (D \ B).card ≤ 1)).card

private theorem facetContacts_symm (P Q : Finset (Finset α)) :
    facetContacts P Q = facetContacts Q P := by
  unfold facetContacts
  rw [transpose_filter_cards P Q _]
  apply sum_congr rfl
  intro B _
  congr 1
  ext D
  simp only [mem_filter]
  grind

private theorem facetContacts_union_left {P R : Finset (Finset α)} (Q : Finset (Finset α))
    (hd : Disjoint P R) :
    facetContacts (P ∪ R) Q = facetContacts P Q + facetContacts R Q :=
  sum_union hd

private theorem facetContacts_union_right (Q : Finset (Finset α)) {P R : Finset (Finset α)}
    (hd : Disjoint P R) :
    facetContacts Q (P ∪ R) = facetContacts Q P + facetContacts Q R := by
  rw [facetContacts_symm, facetContacts_union_left _ hd, facetContacts_symm P,
    facetContacts_symm R]

private theorem facetContacts_omission_cut {F G L : Finset (Finset α)} {r q : ℕ}
    (uniform : ∀ B ∈ F, B.card = r + 1)
    (cofaces : ∀ C : Finset α, C.card = r + 2 → (F.filter (· ⊆ C)).card ≤ q)
    (hG : G ⊆ F) (hL : L ⊆ F) {w : α} (neg : ∀ D ∈ L, w ∉ D)
    (pos : ∀ B ∈ G, w ∈ B) : facetContacts L G ≤ L.card * (q - 1) := by
  unfold facetContacts
  calc
    _ ≤ ∑ _D ∈ L, (q - 1) := by
      apply sum_le_sum
      intro D hD
      apply le_trans _ (omission_cut_neighbors_m27 uniform cofaces hG (hL hD) (neg D hD) pos)
      apply card_le_card
      intro B hB
      obtain ⟨hBG, _, h, _⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hBG, h⟩
    _ = _ := by simp

private theorem omission_budget_aux (S : Finset α) {F H G : Finset (Finset α)}
    {u q p r : ℕ} (W : ℕ → ℕ) (layers : OmissionLayers S G u)
    (hG : G ⊆ F) (hH : H ⊆ G) (held : ∀ w ∈ S, ∀ B ∈ H, w ∈ B)
    (uniform : ∀ B ∈ F, B.card = r + 1)
    (cofaces : ∀ C : Finset α, C.card = r + 2 → (F.filter (· ⊆ C)).card ≤ q)
    (inside : ∀ X ⊆ F \ H, facetContacts X X ≤ 2 * W X.card)
    (contacts : ∀ D ∈ F \ H, facetContacts {D} H ≤ p) :
    ∃ (L : List ℕ) (c : ℕ), L.length = u ∧ (∀ k ∈ L, 0 < k) ∧
      L.sum + c = (G \ H).card ∧
      facetContacts (G \ H) (G \ H) + 2 * facetContacts (G \ H) H ≤
      2 * (c * p + W c + (L.map (fun k => k * (q - 1) + W k)).sum) := by
  induction layers with
  | zero G =>
    refine ⟨[], (G \ H).card, rfl, by simp, by simp, ?_⟩
    have sub : G \ H ⊆ F \ H := fun _ h => mem_sdiff.mpr ⟨hG (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    have ci := inside _ sub
    have cc : facetContacts (G \ H) H ≤ (G \ H).card * p := by
      unfold facetContacts
      calc
        _ ≤ ∑ _D ∈ G \ H, p := sum_le_sum (fun D hD => by
          simpa [facetContacts] using contacts D (sub hD))
        _ = _ := by simp
    simp only [List.map_nil, List.sum_nil, add_zero]
    omega
  | @step G n w hw hit earlier ih =>
    let P := G.filter (w ∈ ·)
    let N := G.filter (w ∉ ·)
    have hPG : P ⊆ G := filter_subset ..
    have hNG : N ⊆ G := filter_subset ..
    have hHP : H ⊆ P := fun B hB => mem_filter.mpr ⟨hH hB, held w hw B hB⟩
    obtain ⟨L, c, len, pos, size, bound⟩ := ih (hPG.trans hG) hHP
    obtain ⟨B, hB, hwB⟩ := hit
    have npos : 0 < N.card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hB,hwB⟩⟩
    have neg : ∀ B ∈ N, w ∉ B := fun _ h => (mem_filter.mp h).2
    have dis : Disjoint N (P \ H) := disjoint_left.mpr fun _ hn hp =>
      neg _ hn (mem_filter.mp (mem_sdiff.mp hp).1).2
    have splitG : G \ H = N ∪ (P \ H) := by
      ext B
      simp [N, P]
      grind
    have sizeG := card_union_of_disjoint dis
    rw [← splitG] at sizeG
    change L.sum + c = (P \ H).card at size
    refine ⟨N.card :: L, c, by simp [len], ?_, ?_, ?_⟩
    · intro k hk
      exact (List.mem_cons.mp hk).elim (fun e => e ▸ npos) (pos k)
    · simp only [List.sum_cons]
      omega
    · have nsub : N ⊆ F \ H := fun B hB => mem_sdiff.mpr
          ⟨hG (hNG hB), fun h => neg B hB (held w hw B h)⟩
      have ci := inside N nsub
      have cc := facetContacts_omission_cut uniform cofaces (hPG.trans hG) (hNG.trans hG)
        neg (fun B (hB : B ∈ P) => (mem_filter.mp hB).2)
      have cp : facetContacts N P = facetContacts N (P \ H) + facetContacts N H := by
        rw [← facetContacts_union_right _ sdiff_disjoint, sdiff_union_of_subset hHP]
      rw [cp] at cc
      rw [splitG, facetContacts_union_left _ dis, facetContacts_union_right _ dis,
        facetContacts_union_right _ dis, facetContacts_symm (P \ H) N, facetContacts_union_left _ dis]
      change facetContacts (P \ H) (P \ H) + 2 * facetContacts (P \ H) H ≤ _ at bound
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Joint bound for the internal edges of the deep family and its contacts
    with the initial family. The initial contact bound applies to each residual
    facet. Each nonempty omission layer pays for its internal edges and at most
    `q - 1` contacts per facet into the retained side. -/
theorem omission_layer_edge_budget_m27 (S : Finset α) {F H : Finset (Finset α)}
    {u q p r : ℕ} (W : ℕ → ℕ) (hc : FacetConnected F) (hH : H ⊆ F) (hne : H.Nonempty)
    (held : ∀ w ∈ S, ∀ B ∈ H, w ∈ B) (emptyCore : facetCore S F = ∅) (hu : u ≤ S.card)
    (uniform : ∀ B ∈ F, B.card = r + 1)
    (cofaces : ∀ C : Finset α, C.card = r + 2 → (F.filter (· ⊆ C)).card ≤ q)
    (inside : ∀ X ⊆ F \ H, facetContacts X X ≤ 2 * W X.card)
    (contacts : ∀ D ∈ F \ H, facetContacts {D} H ≤ p) :
    ∃ (L : List ℕ) (c : ℕ), L.length = u ∧ (∀ k ∈ L, 0 < k) ∧
      L.sum + c = (F \ H).card ∧
      facetContacts (F \ H) (F \ H) + 2 * facetContacts (F \ H) H ≤
      2 * (c * p + W c + (L.map (fun k => k * (q - 1) + W k)).sum) :=
  omission_budget_aux S W (connected_omission_layers_m27 S hc hH hne held emptyCore u hu)
    Subset.rfl hH held uniform cofaces inside contacts

end OmissionLayers

section NumericalChecks

set_option Elab.async false

abbrev exactSurplusCap2 := AlanLewEngine.RowChecks.exactSurplusCap2
alias exactSurplusCap2_eq_formula := AlanLewEngine.RowChecks.exactSurplusCap2_eq_formula
alias repeated_pair_surplus_bounds_m27 := AlanLewEngine.RowChecks.repeated_pair_surplus_bounds

private abbrev uSmall := AlanLewEngine.RowChecks.uSmall
private abbrev wSmall := AlanLewEngine.RowChecks.wSmall

/-- Kernel verification that `uTableSmall` and `wTableSmall` match `U_sharp` / `W_sharp` on n ≤ 21. -/
theorem small_tables_match_U_W :
    (List.range 22).all (fun n => (List.range (n + 1)).all fun j =>
      uSmall n j == U_sharp n j && wSmall n j == W_sharp n j) = true := by
  decide +kernel

private abbrev omissionLayerCap := AlanLewEngine.RowChecks.omissionLayerCap wSmall

set_option maxRecDepth 100000 in
private theorem layer_merge_checked :
    (List.range 21).all (fun i => (List.range (21 - i)).all fun j =>
      (List.range 22).all fun d =>
        decide (wSmall (i + 1) d + wSmall (j + 1) d ≤ wSmall (i + j + 1) d)) = true := by
  decide +kernel

private theorem layer_merge_weight {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (size : a + b - 1 ≤ 21) (hd : d ≤ 21) :
    wSmall a d + wSmall b d ≤ wSmall (a + b - 1) d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have h := layer_merge_checked
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have weight := h i (by omega) j (by omega) d (by omega)
  rw [show i.succ + j.succ - 1 = i + j + 1 by omega]
  exact weight

private theorem layer_sum_weight (q d : ℕ) (hd : d ≤ 21) (sizes : List ℕ)
    (nonempty : sizes ≠ []) (positive : ∀ k ∈ sizes, 0 < k) (limit : sizes.sum ≤ 21) :
    (sizes.map (fun k => k * (q - 1) + wSmall k d)).sum ≤
      sizes.sum * (q - 1) + wSmall (sizes.sum - sizes.length + 1) d := by
  induction sizes with
  | nil => contradiction
  | cons k ks ih =>
    have hk : 0 < k := positive k (by simp)
    have hp : ∀ t ∈ ks, 0 < t := fun t ht => positive t (List.mem_cons_of_mem _ ht)
    have extent := List.length_le_sum_of_one_le ks hp
    simp only [List.sum_cons, List.map_cons, List.length_cons] at limit ⊢
    by_cases empty : ks = []
    · subst ks
      simp only [List.map_nil, List.sum_nil, List.length_nil, add_zero, Nat.zero_add]
      rw [show k - (0 + 1) + 1 = k by omega]
    · have weight := ih empty hp (by omega)
      have len : 0 < ks.length := List.length_pos_iff.mpr empty
      have merge := layer_merge_weight hk (by omega : 0 < ks.sum - ks.length + 1) (by omega) hd
      rw [show k + (ks.sum - ks.length + 1) - 1 = k + ks.sum - (ks.length + 1) + 1 by omega] at merge
      rw [Nat.add_mul]
      omega

private theorem layer_fold_max (f : ℕ → ℕ) (xs : List ℕ) (start : ℕ) :
    start ≤ xs.foldl (fun best c => max best (f c)) start ∧
    ∀ c ∈ xs, f c ≤ xs.foldl (fun best i => max best (f i)) start := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨base, bound⟩ := ih (max start (f a))
    refine ⟨(le_max_left ..).trans base, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | tail
    · exact (le_max_right ..).trans base
    · exact bound c tail

/-- Every list of nonempty omission layers is covered by the residual-size
maximum. Each member of a positive layer contributes at most q − 1 earlier
neighbors, while a residual member has at most p shallow contacts. -/
theorem omission_layer_budget_m27 (q z u d p c : ℕ) (sizes : List ℕ)
    (positive : ∀ k ∈ sizes, 0 < k) (count : sizes.length = u)
    (total : sizes.sum + c = z) (limit : z ≤ 21) (hd : d ≤ 21) :
    c * p + wSmall c d + (sizes.map (fun k => k * (q - 1) + wSmall k d)).sum ≤
      omissionLayerCap q z u d p := by
  cases sizes with
  | nil =>
    simp only [List.length_nil, List.sum_nil, zero_add] at count total
    subst u
    subst z
    simp [omissionLayerCap, AlanLewEngine.RowChecks.omissionLayerCap]
  | cons k ks =>
    have hu : u ≠ 0 := by simp [← count]
    have extent := List.length_le_sum_of_one_le (k :: ks) positive
    have layers := layer_sum_weight q d hd (k :: ks) (List.cons_ne_nil k ks) positive (by omega)
    rw [count, show (k :: ks).sum = z - c by omega] at layers
    have bound := (layer_fold_max (fun r => r * p + wSmall r d + (z - r) * (q - 1) +
      wSmall (z - r - u + 1) d) (List.range (z - u + 1)) 0).2 c (List.mem_range.mpr (by omega))
    simpa only [omissionLayerCap, AlanLewEngine.RowChecks.omissionLayerCap, beq_iff_eq, hu, ↓reduceIte, Nat.add_assoc] using
      (Nat.add_le_add_left layers (c * p + wSmall c d)).trans (by simpa only [Nat.add_assoc] using bound)


/-- The omission-layer cap used by the row certificates bounds the actual
    internal edges of the deep facets together with their shallow contacts.
    The order on internal pairs accounts for the factor of two. -/
theorem facet_omission_layer_cap_m27 {α : Type*} [DecidableEq α]
    (S : Finset α) {F H : Finset (Finset α)} {u q p r d : ℕ}
    (hc : FacetConnected F) (hH : H ⊆ F) (hne : H.Nonempty)
    (held : ∀ w ∈ S, ∀ B ∈ H, w ∈ B) (emptyCore : facetCore S F = ∅) (hu : u ≤ S.card)
    (uniform : ∀ B ∈ F, B.card = r + 1)
    (cofaces : ∀ C : Finset α, C.card = r + 2 → (F.filter (· ⊆ C)).card ≤ q)
    (inside : ∀ X ⊆ F \ H, facetContacts X X ≤ 2 * wSmall X.card d)
    (contacts : ∀ D ∈ F \ H, facetContacts {D} H ≤ p) (limit : (F \ H).card ≤ 21)
    (hd : d ≤ 21) :
    facetContacts (F \ H) (F \ H) + 2 * facetContacts (F \ H) H ≤
      2 * omissionLayerCap q (F \ H).card u d p := by
  obtain ⟨L, c, len, pos, size, bound⟩ := omission_layer_edge_budget_m27 S (wSmall · d)
    hc hH hne held emptyCore hu uniform cofaces inside contacts
  exact bound.trans (Nat.mul_le_mul_left 2 (omission_layer_budget_m27 q _ u d p c L pos len size limit hd))

/-! ### Wedge-Refined Asymmetric Coordinate-Cut Convex-Hull Engine -/

private abbrev allCutsGen := AlanLewEngine.allCutsGen fun m h bound =>
  m ≤ 21 && wSmall m h ≤ bound

private def ext6s3q3 : Array ℕ := #[0, 0, 1, 3, 5, 8, 12, 14, 17, 21, 25, 30, 36, 38, 42, 45, 50, 54, 60, 64, 69, 71]

private def ext6s4q3 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 36, 41, 47, 51, 54, 59, 66, 72, 80, 82]

private def ext6s4q4 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 66, 73, 81, 84, 88]

private def ext6s5q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 68, 72, 74, 80, 84]

private def ext6s5q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 68, 73, 81, 85, 90]

private def ext6s5q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 90, 94]

private def ext6s6q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 80, 83, 87]

private def ext6s6q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 81, 85, 93]

private def ext6s6q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 80, 85, 91, 98]

private def ext7s3q3 : Array ℕ := #[0, 0, 1, 3, 5, 8, 12, 14, 17, 21, 25, 30, 36, 38, 42, 45, 50, 54, 60, 64, 66]

private def ext7s4q3 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 36, 41, 47, 51, 54, 59, 66, 72, 75]

private def ext7s4q4 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 66, 73, 76, 80]

private def ext7s5q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 67, 69, 74, 80]

private def ext7s5q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 67, 73, 78, 85]

private def ext7s5q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 90]

private def ext7s6q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 73, 76, 80]

private def ext7s6q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 74, 79, 85]

private def ext7s6q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 80, 85, 91]

private def ext7s6q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 73, 80, 86, 95]

private def ext7s7q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 65, 72, 75, 77, 83]

private def ext7s7q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 78, 83, 90]

private def ext7s7q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 80, 87, 93]

private def ext7s7q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 81, 88, 95]

private def ext8s3q3 : Array ℕ := #[0, 0, 1, 3, 5, 8, 12, 14, 17, 21, 25, 30, 36, 38, 42, 45, 50, 54, 60, 62]

private def ext8s4q3 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 36, 41, 47, 51, 54, 59, 65, 68]

private def ext8s4q4 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 66, 69, 73]

private def ext8s5q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 62, 65, 69, 74]

private def ext8s5q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 63, 67, 72, 78]

private def ext8s5q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82]

private def ext8s6q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 67, 70, 74]

private def ext8s6q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 68, 74, 79]

private def ext8s6q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 78, 83]

private def ext8s6q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 73, 78, 86]

private def ext8s7q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 65, 69, 71, 76]

private def ext8s7q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 76, 81]

private def ext8s7q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 78, 85]

private def ext8s7q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 80, 86]

private def ext8s7q7 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 74, 80, 86]

private def ext8s8q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 78, 81]

private def ext8s8q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 81, 84]

private def ext8s8q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 81, 86]

private def ext8s8q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 81, 89]

private def ext8s8q7 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 83, 90]

private def ext9s3q3 : Array ℕ := #[0, 0, 1, 3, 5, 8, 12, 14, 17, 21, 25, 30, 36, 38, 42, 45, 50, 54, 60]

private def ext9s4q3 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 36, 41, 47, 51, 54, 59, 62]

private def ext9s4q4 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 63, 67]

private def ext9s5q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 62, 65, 69]

private def ext9s5q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 63, 67, 72]

private def ext9s5q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75]

private def ext9s6q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 62, 65, 69]

private def ext9s6q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 63, 68, 74]

private def ext9s6q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 75]

private def ext9s6q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 71, 78]

private def ext9s7q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 64, 66, 70]

private def ext9s7q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 70, 74]

private def ext9s7q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 71, 78]

private def ext9s7q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 73, 80]

private def ext9s7q7 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 74, 80]

private def ext9s8q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 74, 77]

private def ext9s8q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 78]

private def ext9s8q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 79]

private def ext9s8q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 81]

private def ext9s8q7 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 83]

private def ext9s8q8 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 63, 67, 75, 83]

private def ext9s9q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 38, 41, 45, 50, 56, 63, 71, 80, 84]

private def ext9s9q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 38, 41, 45, 50, 56, 63, 71, 80, 84]

private def ext9s9q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 38, 41, 45, 50, 56, 63, 71, 80, 84]

private def ext9s9q6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 38, 41, 45, 50, 56, 63, 71, 80, 84]

private def ext9s9q7 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 38, 41, 45, 50, 56, 63, 71, 80, 84]

private def ext9s9q8 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 38, 41, 45, 50, 56, 63, 71, 80, 84]

private def ext10s5q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 55, 59, 64]

private def ext10s5q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69]

private def coface7s3 : Array ℕ := #[0, 0, 1, 3, 5, 8, 12, 14, 17, 21, 25, 30, 36, 38, 42, 45, 50, 54, 60, 62, 65]

private def coface7s4 : Array ℕ := #[0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 54, 60, 63, 67, 72, 77]

private def coface7s5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 79, 84]

private def coface7s6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 71, 78, 84, 89]

private def coface7s7 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 67, 74, 80, 86, 93]

private def exteriorCapRow : ℕ → ℕ → ℕ → Array ℕ
  | 6, 3, 3 => ext6s3q3
  | 6, 4, 3 => ext6s4q3
  | 6, 4, 4 => ext6s4q4
  | 6, 5, 3 => ext6s5q3
  | 6, 5, 4 => ext6s5q4
  | 6, 5, 5 => ext6s5q5
  | 6, 6, 3 => ext6s6q3
  | 6, 6, 4 => ext6s6q4
  | 6, 6, 5 => ext6s6q5
  | 7, 3, 3 => ext7s3q3
  | 7, 4, 3 => ext7s4q3
  | 7, 4, 4 => ext7s4q4
  | 7, 5, 3 => ext7s5q3
  | 7, 5, 4 => ext7s5q4
  | 7, 5, 5 => ext7s5q5
  | 7, 6, 3 => ext7s6q3
  | 7, 6, 4 => ext7s6q4
  | 7, 6, 5 => ext7s6q5
  | 7, 6, 6 => ext7s6q6
  | 7, 7, 3 => ext7s7q3
  | 7, 7, 4 => ext7s7q4
  | 7, 7, 5 => ext7s7q5
  | 7, 7, 6 => ext7s7q6
  | 8, 3, 3 => ext8s3q3
  | 8, 4, 3 => ext8s4q3
  | 8, 4, 4 => ext8s4q4
  | 8, 5, 3 => ext8s5q3
  | 8, 5, 4 => ext8s5q4
  | 8, 5, 5 => ext8s5q5
  | 8, 6, 3 => ext8s6q3
  | 8, 6, 4 => ext8s6q4
  | 8, 6, 5 => ext8s6q5
  | 8, 6, 6 => ext8s6q6
  | 8, 7, 3 => ext8s7q3
  | 8, 7, 4 => ext8s7q4
  | 8, 7, 5 => ext8s7q5
  | 8, 7, 6 => ext8s7q6
  | 8, 7, 7 => ext8s7q7
  | 8, 8, 3 => ext8s8q3
  | 8, 8, 4 => ext8s8q4
  | 8, 8, 5 => ext8s8q5
  | 8, 8, 6 => ext8s8q6
  | 8, 8, 7 => ext8s8q7
  | 9, 3, 3 => ext9s3q3
  | 9, 4, 3 => ext9s4q3
  | 9, 4, 4 => ext9s4q4
  | 9, 5, 3 => ext9s5q3
  | 9, 5, 4 => ext9s5q4
  | 9, 5, 5 => ext9s5q5
  | 9, 6, 3 => ext9s6q3
  | 9, 6, 4 => ext9s6q4
  | 9, 6, 5 => ext9s6q5
  | 9, 6, 6 => ext9s6q6
  | 9, 7, 3 => ext9s7q3
  | 9, 7, 4 => ext9s7q4
  | 9, 7, 5 => ext9s7q5
  | 9, 7, 6 => ext9s7q6
  | 9, 7, 7 => ext9s7q7
  | 9, 8, 3 => ext9s8q3
  | 9, 8, 4 => ext9s8q4
  | 9, 8, 5 => ext9s8q5
  | 9, 8, 6 => ext9s8q6
  | 9, 8, 7 => ext9s8q7
  | 9, 8, 8 => ext9s8q8
  | 9, 9, 3 => ext9s9q3
  | 9, 9, 4 => ext9s9q4
  | 9, 9, 5 => ext9s9q5
  | 9, 9, 6 => ext9s9q6
  | 9, 9, 7 => ext9s9q7
  | 9, 9, 8 => ext9s9q8
  | 10, 5, 4 => ext10s5q4
  | 10, 5, 5 => ext10s5q5
  | _, _, _ => #[]

private def cofaceCapRow : ℕ → Array ℕ
  | 3 => coface7s3
  | 4 => coface7s4
  | 5 => coface7s5
  | 6 => coface7s6
  | 7 => coface7s7
  | _ => #[]

/-- Exterior edge bound for a distinguished positive star. -/
def extCapM27 (h q j : ℕ) : ℕ :=
  (exteriorCapRow h (min h j) (min q j))[27 - h]?.getD 999

private def exteriorCutCheck (h s q cap : ℕ) : Bool :=
  let m := 27 - h
  let row := exteriorCapRow h s q
  allCutsGen m s q (22 - h) 18 row && row[m]? == some cap

/-- The distinguished seven-facet coface permits offsets 20 and 13.
    The two exterior clique bounds are equal, so taking complements
    exchanges the two coordinate widths without changing the edge bound. -/
private def cofaceCutCheck (j cap : ℕ) : Bool :=
  let row := cofaceCapRow j
  allCutsGen 20 j j 20 13 row && row[20]? == some cap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem exterior_cuts_h6 :
    ([(3, 3, 71), (4, 3, 82), (4, 4, 88), (5, 3, 84), (5, 4, 90), (5, 5, 94), (6, 3, 87), (6, 4, 93),
      (6, 5, 98)].all fun (s, q, c) => exteriorCutCheck 6 s q c) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem exterior_cuts_h7 :
    ([(3, 3, 66), (4, 3, 75), (4, 4, 80), (5, 3, 80), (5, 4, 85), (5, 5, 90), (6, 3, 80), (6, 4, 85), (6, 5, 91),
      (6, 6, 95), (7, 3, 83), (7, 4, 90), (7, 5, 93),
      (7, 6, 95)].all fun (s, q, c) => exteriorCutCheck 7 s q c) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem exterior_cuts_h8 :
    ([(3, 3, 62), (4, 3, 68), (4, 4, 73), (5, 3, 74), (5, 4, 78), (5, 5, 82), (6, 3, 74), (6, 4, 79), (6, 5, 83),
      (6, 6, 86), (7, 3, 76), (7, 4, 81), (7, 5, 85), (7, 6, 86), (7, 7, 86), (8, 3, 81), (8, 4, 84), (8, 5, 86),
      (8, 6, 89), (8, 7, 90)].all fun (s, q, c) => exteriorCutCheck 8 s q c) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem exterior_cuts_h9 :
    ([(3, 3, 60), (4, 3, 62), (4, 4, 67), (5, 3, 69), (5, 4, 72), (5, 5, 75), (6, 3, 69), (6, 4, 74), (6, 5, 75),
      (6, 6, 78), (7, 3, 70), (7, 4, 74), (7, 5, 78), (7, 6, 80), (7, 7, 80), (8, 3, 77), (8, 4, 78), (8, 5, 79),
      (8, 6, 81), (8, 7, 83), (8, 8, 83), (9, 3, 84), (9, 4, 84), (9, 5, 84), (9, 6, 84), (9, 7, 84),
      (9, 8, 84)].all fun (s, q, c) => exteriorCutCheck 9 s q c) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem exterior_cuts_h10 :
    ([(5, 4, 64), (5, 5, 69)].all fun (s, q, c) => exteriorCutCheck 10 s q c) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem exterior_cut_caps_m27 :
    ([(3, 3, 71), (4, 3, 82), (4, 4, 88), (5, 3, 84), (5, 4, 90), (5, 5, 94), (6, 3, 87), (6, 4, 93),
      (6, 5, 98)].all fun (s,q,c) => exteriorCutCheck 6 s q c) = true ∧
    ([(3, 3, 66), (4, 3, 75), (4, 4, 80), (5, 3, 80), (5, 4, 85), (5, 5, 90), (6, 3, 80), (6, 4, 85), (6, 5, 91),
      (6, 6, 95), (7, 3, 83), (7, 4, 90), (7, 5, 93),
      (7, 6, 95)].all fun (s,q,c) => exteriorCutCheck 7 s q c) = true ∧
    ([(3, 3, 62), (4, 3, 68), (4, 4, 73), (5, 3, 74), (5, 4, 78), (5, 5, 82), (6, 3, 74), (6, 4, 79), (6, 5, 83),
      (6, 6, 86), (7, 3, 76), (7, 4, 81), (7, 5, 85), (7, 6, 86), (7, 7, 86), (8, 3, 81), (8, 4, 84), (8, 5, 86),
      (8, 6, 89), (8, 7, 90)].all fun (s,q,c) => exteriorCutCheck 8 s q c) = true ∧
    ([(3, 3, 60), (4, 3, 62), (4, 4, 67), (5, 3, 69), (5, 4, 72), (5, 5, 75), (6, 3, 69), (6, 4, 74), (6, 5, 75),
      (6, 6, 78), (7, 3, 70), (7, 4, 74), (7, 5, 78), (7, 6, 80), (7, 7, 80), (8, 3, 77), (8, 4, 78), (8, 5, 79),
      (8, 6, 81), (8, 7, 83), (8, 8, 83), (9, 3, 84), (9, 4, 84), (9, 5, 84), (9, 6, 84), (9, 7, 84),
      (9, 8, 84)].all fun (s,q,c) => exteriorCutCheck 9 s q c) = true ∧
    ([(5, 4, 64), (5, 5, 69)].all fun (s,q,c) => exteriorCutCheck 10 s q c) = true ∧
    ([(3,65), (4,77), (5,84), (6,89), (7,93)].all fun (j,c) => cofaceCutCheck j c) = true := by
  refine ⟨exterior_cuts_h6, exterior_cuts_h7, exterior_cuts_h8, exterior_cuts_h9, exterior_cuts_h10, ?_⟩
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-! ### Uniform Row-Partition Engine with Line-Graph Row Options -/

abbrev partitionsFuel := AlanLewEngine.partitionsFuel
abbrev partitions := AlanLewEngine.partitions

abbrev rowBaseValueM27 := AlanLewEngine.RowChecks.rowBaseValue wSmall

private def checkIntervalM27 (core h q first limit extCapOverride cap : ℕ) : Bool :=
  let exterior j := if q < h then min extCapOverride (extCapM27 h q j)
    else if h == 7 && q == h && core == 8 then min extCapOverride ((cofaceCapRow j)[20]?.getD 999)
    else extCapOverride
  AlanLewEngine.RowChecks.checkInterval uSmall wSmall AlanLewEngine.RowChecks.exactSurplusCap2 exterior
    27 core h q first limit cap

def checkStageM27 (core h q limit extCapOverride cap : ℕ) : Bool :=
  checkIntervalM27 core h q 1 limit extCapOverride cap

/-- Each stage specifies the omission bound, coface cap, exterior clique interval,
exterior edge cap and resulting total edge cap. -/
private def middleStages : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 17 => [(6, 8, 1, 10, 999, 183)]
  | 16 => [(6, 9, 1, 11, 999, 173), (6, 3, 1, 11, 999, 171)]
  | 15 => [(6, 7, 1, 12, 999, 161), (6, 10, 1, 12, 999, 177)]
  | 14 => [(6, 11, 1, 13, 999, 163), (6, 6, 1, 7, 999, 152), (6, 6, 1, 13, 999, 156)]
  | 13 => [(6, 10, 1, 13, 999, 157), (6, 5, 1, 7, 999, 145), (6, 7, 1, 8, 999, 148), (6, 5, 1, 13, 999, 151),
      (6, 5, 1, 8, 999, 147)]
  | 12 => [(6, 9, 1, 8, 999, 147), (6, 4, 1, 8, 999, 138), (6, 6, 1, 8, 999, 142), (6, 7, 1, 12, 999, 153),
      (6, 5, 1, 12, 999, 148), (6, 6, 1, 9, 999, 145), (6, 9, 1, 12, 999, 160), (6, 4, 1, 9, 999, 143)]
  | 11 => [(6, 9, 1, 8, 999, 144), (6, 3, 1, 9, 999, 133), (6, 6, 1, 3, 999, 135), (6, 7, 1, 11, 999, 147),
      (6, 5, 6, 8, 999, 135), (6, 6, 1, 8, 999, 140), (6, 4, 1, 10, 999, 139), (6, 9, 1, 11, 999, 154),
      (6, 5, 1, 4, 999, 135), (6, 6, 1, 9, 999, 141), (6, 5, 1, 8, 999, 137), (6, 4, 1, 9, 999, 135),
      (6, 5, 1, 10, 999, 145)]
  | 10 => [(6, 10, 1, 10, 999, 146), (6, 3, 1, 10, 999, 129), (6, 7, 1, 6, 999, 136), (6, 5, 1, 8, 999, 133),
      (6, 4, 1, 8, 999, 131), (6, 7, 1, 10, 999, 140), (6, 6, 7, 8, 999, 134), (6, 5, 1, 9, 999, 134),
      (6, 6, 1, 10, 999, 138)]
  | 9 => [(6, 4, 1, 8, 999, 127), (6, 9, 1, 9, 999, 140), (6, 6, 1, 9, 999, 133), (6, 5, 1, 8, 999, 130),
      (6, 7, 1, 9, 999, 138), (6, 4, 1, 9, 999, 130), (6, 3, 1, 9, 999, 129)]
  | 8 => [(6, 4, 1, 7, 999, 125), (6, 7, 1, 3, 999, 129), (6, 8, 1, 8, 999, 141), (6, 7, 1, 8, 999, 136),
      (6, 5, 1, 8, 999, 129), (6, 4, 1, 8, 999, 126), (6, 6, 7, 8, 999, 132), (6, 6, 1, 5, 999, 132),
      (6, 6, 1, 8, 999, 134)]
  | 7 => [(6, 5, 1, 4, 999, 125), (6, 6, 1, 7, 999, 136), (8, 7, 1, 7, 999, 134), (6, 3, 1, 7, 999, 125),
      (6, 5, 6, 7, 999, 130), (6, 5, 1, 7, 999, 132), (6, 4, 1, 7, 999, 130)]
  | _ => []

private def verifyMiddleStages (h : ℕ) : Bool :=
  (middleStages h).all fun (core, q, lo, hi, ext, e) => checkIntervalM27 core h q lo hi ext e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h17 : verifyMiddleStages 17 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h16 : verifyMiddleStages 16 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h15 : verifyMiddleStages 15 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h14 : verifyMiddleStages 14 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h13 : verifyMiddleStages 13 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h12 : verifyMiddleStages 12 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h11 : verifyMiddleStages 11 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h10 : verifyMiddleStages 10 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h9 : verifyMiddleStages 9 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h8 : verifyMiddleStages 8 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h7 : verifyMiddleStages 7 = true := by
  simp only [verifyMiddleStages, middleStages, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals unfold checkIntervalM27
  all_goals rw [AlanLewEngine.RowChecks.surplus_eq_fast]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem bootstrap_closure_h6 :
    checkStageM27 6 6 5 6 999 134 = true ∧
    checkStageM27 6 6 4 6 999 131 = true := by
  constructor <;> unfold checkStageM27 checkIntervalM27 <;> rw [AlanLewEngine.RowChecks.surplus_eq_fast] <;> decide +kernel

/-! ## Exhaustion of the middle sign branches -/

private def middleEdgeBound (h q j : ℕ) : ℕ :=
  (middleStages h).foldl (fun bound (core, qMax, jMin, jMax, _, cap) =>
    if (core ≤ 6 ∨ q = h) ∧ q ≤ qMax ∧ jMin ≤ j ∧ j ≤ jMax then min bound cap else bound) (U_sharp 27 h)

private def middleSignsAt (h : ℕ) : Bool :=
  let jMax := min h (27 - h)
  ((List.range jMax).all (fun t => middleEdgeBound h h (t + 1) ≤ singleNegEdgeCap h)) &&
  (List.range (h + 1)).all fun q =>
    (List.range jMax).all fun t =>
      let j := t + 1
      let e := middleEdgeBound h q j
      (q == h && e ≤ singleNegEdgeCap h) ||
      e ≤ 125 || (8 ≤ h && e ≤ singlePosEdgeCap h) ||
      (3 ≤ q && (e ≤ singleNegEdgeCap q || (8 ≤ h && e ≤ mixedEdgeCap h q))) ||
      (h == 7 && ((q == 6 && e ≤ 136) || (q == 5 && e ≤ 132) || (q == 4 && e ≤ 130))) ||
      (h == 8 && q == 6 && j ≤ 6 && e ≤ 134) ||
      (8 ≤ h && 3 ≤ j && 37 ≤ h + 4 * j && h + j ≤ 27 &&
        (e ≤ twoPosEdgeCap h j || (3 ≤ q && e ≤ twoPosNegEdgeCap h j q)) &&
        (q < j || e ≤ mixedEdgeCap h j))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- A positive exterior block uses the two positive blocks, optionally together with
the negative coface. A negative exterior block can occur only when its size is at
most the maximum coface size. -/
theorem middle_sign_branches_m27 :
    (List.range 11).all (fun i => middleSignsAt (i + 7)) = true := by
  decide +kernel

/-- Edge ceilings supplied by the checked stages at the ten tight triples
    (largest clique, coface size, exterior clique number). The six-coface
    entry at exterior size six is within the eight-star cubic bound. -/
theorem tight_pair_edge_caps_m27 :
    ([(8,4,5), (8,4,6), (8,4,7), (8,4,8), (8,5,5),
      (8,5,7), (8,6,5), (8,6,6), (9,3,8), (9,4,8)].map fun (h,q,j) =>
        middleEdgeBound h q j) = [125,125,125,126,129,129,132,134,127,127] := by
  decide +kernel

private def highEnergyAt (h : ℕ) : Bool :=
  let t := 27 - h
  (List.range t).all fun x =>
    let j := x + 1
    let u := U_sharp t j
    let e := min (U_sharp 27 h) (h * (h - 1) / 2 + 2 * t + u)
    e ≤ singleNegEdgeCap h &&
      (e ≤ singlePosEdgeCap h || twoBlockTest h j e ||
       (h == 17 && (j == 10 || (j == 9 && middleSignsAt h) || (4 ≤ j && j ≤ 7 && u ≤ 30 && e ≤ 186))))

/-- The four exterior sizes of the three-block estimate and the spanning
pair of cliques use the projector inequalities above. The exterior
size-nine branch at size seventeen uses the certified middle sign test. -/
theorem high_sign_branches_m27 :
    (List.range 4).all (fun i => highEnergyAt (i + 17)) = true := by
  decide +kernel

/-! ## 6. Full-family coordinate cuts and cubic trace bounds -/

private def c6H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 73, 80, 87, 95, 105, 111, 116, 123, 130, 135, 141]

private def c5H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 80, 86, 95, 105, 109, 114, 120, 127, 133, 138]

private def c4H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 86, 95, 105, 108, 112, 117, 123, 130, 137]

private def c3H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 86, 95, 105, 108, 110, 114, 119, 125, 132]

private def c5H5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 90, 96, 100, 105, 112, 118, 122, 127]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Wedge-refined strong induction uses the bounds on the active ranks
    `a ≥ n - 20` and `b ≥ n - 18` at every subfamily size. -/
theorem h6_coord_cut_caps_m27 :
    allCutsGen 27 6 6 20 18 c6H6 = true ∧ c6H6[27]! = 141 ∧
    allCutsGen 27 6 5 20 18 c5H6 = true ∧ c5H6[27]! = 138 ∧
    allCutsGen 27 6 4 20 18 c4H6 = true ∧ c4H6[27]! = 137 ∧
    allCutsGen 27 6 3 20 18 c3H6 = true ∧ c3H6[27]! = 132 := by
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The symmetric clique cap five gives 127 edges by the same strong induction. -/
theorem coord_cut_bounds_m27 :
    allCutsGen 27 5 5 20 18 c5H5 = true ∧ c5H5[27]! = 127 := by
  repeat' apply And.intro
  all_goals decide +kernel

end NumericalChecks

theorem h6_coface_r6_bound_m27 (e r₆ : ℕ) (he : e ≤ 142) (edges : 15 * r₆ ≤ e) :
    r₆ ≤ 9 := by
  apply Classical.byContradiction
  omega

/-- Two marked ridges of an ambient coface cannot both lie in one exterior facet. -/
theorem coface_exterior_ridge_unique {α : Type*} [DecidableEq α] {r : ℕ}
    {C f x y : Finset α} (hf : f.card = r + 1) (hout : ¬ f ⊆ C)
    (hx : x.card = r) (hy : y.card = r)
    (hxC : x ⊆ C) (hyC : y ⊆ C) (hxf : x ⊆ f) (hyf : y ⊆ f) : x = y := by
  have hproper : f ∩ C ⊂ f := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun h => hout (h ▸ Finset.inter_subset_right)⟩
  have hlt := Finset.card_lt_card hproper
  have hxI : x = f ∩ C :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hxf hxC) (by omega)
  have hyI : y = f ∩ C :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hyf hyC) (by omega)
  exact hxI.trans hyI.symm

private theorem coface_weighted_budget {α : Type*} [DecidableEq α] (r : ℕ)
    (C : Finset α) (marked outside : Finset (Finset α))
    (ridge : ∀ x ∈ marked, x.card = r ∧ x ⊆ C)
    (exterior : ∀ f ∈ outside, f.card = r + 1 ∧ ¬ f ⊆ C)
    (weight : Finset α → ℕ) (degree : ∀ x ∈ marked, weight x ≤ (outside.filter (x ⊆ ·)).card) :
    ∑ x ∈ marked, weight x ≤ outside.card := by
  classical
  let hits (x : Finset α) := outside.filter (x ⊆ ·)
  have hd : (marked : Set (Finset α)).PairwiseDisjoint hits := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro f hfx hfy
    have ⟨hf, hxf⟩ := Finset.mem_filter.mp hfx
    have ⟨_, hyf⟩ := Finset.mem_filter.mp hfy
    exact hxy (coface_exterior_ridge_unique (exterior f hf).1 (exterior f hf).2
      (ridge x hx).1 (ridge y hy).1 (ridge x hx).2 (ridge y hy).2 hxf hyf)
  calc
    (∑ x ∈ marked, weight x) ≤ ∑ x ∈ marked, (hits x).card := sum_le_sum degree
    _ = (marked.biUnion hits).card := (card_biUnion hd).symm
    _ ≤ outside.card := card_le_card (by
      intro f hf
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp hf
      exact (mem_filter.mp hx).1)

/-- Count the exterior facets containing a marked six-star ridge. The four
    additional facets per ridge are disjoint across different coface edges. -/
theorem coface_marked_six_budget {α : Type*} [DecidableEq α] (r : ℕ)
    (C : Finset α) (marked outside : Finset (Finset α))
    (ridge : ∀ x ∈ marked, x.card = r ∧ x ⊆ C)
    (exterior : ∀ f ∈ outside, f.card = r + 1 ∧ ¬ f ⊆ C)
    (degree : ∀ x ∈ marked, 4 ≤ (outside.filter (x ⊆ ·)).card) :
    4 * marked.card ≤ outside.card := by
  simpa [Nat.mul_comm] using coface_weighted_budget r C marked outside ridge exterior
    (fun _ => 4) degree

/-- A coface indexed by its omitted vertices marks one distinct ridge per
    pair of facets: the ridge omits precisely that pair of vertices. -/
theorem coface_pair_ridges_card {α : Type*} [DecidableEq α] (C labels : Finset α)
    (hl : labels ⊆ C) :
    ((labels.powersetCard 2).image (C \ ·)).card = labels.card.choose 2 := by
  rw [card_image_of_injOn, card_powersetCard]
  intro x hx y hy hxy
  have hxC := (mem_powersetCard.mp hx).1.trans hl
  have hyC := (mem_powersetCard.mp hy).1.trans hl
  simpa only [Finset.sdiff_sdiff_eq_self hxC, Finset.sdiff_sdiff_eq_self hyC] using congrArg (C \ ·) hxy

/-- Distinct marked ridges use disjoint exterior facets. Each ridge uses at least
    its prescribed degree minus two exterior facets. -/
theorem coface_marked_degree_family_budget {α : Type*} [DecidableEq α] (r : ℕ)
    (C : Finset α) (marked F : Finset (Finset α)) (hc : C.card = r + 2)
    (uniform : ∀ f ∈ F, f.card = r + 1)
    (ridge : ∀ x ∈ marked, x.card = r ∧ x ⊆ C)
    (degreeBound : Finset α → ℕ) (degree : ∀ x ∈ marked, degreeBound x ≤ (F.filter (x ⊆ ·)).card) :
    ∑ x ∈ marked, (degreeBound x - 2) ≤ F.card - (F.filter (· ⊆ C)).card := by
  classical
  let outside := F.filter (fun f => ¬ f ⊆ C)
  have ho : outside.card + (F.filter (· ⊆ C)).card = F.card := by
    simpa [outside, Nat.add_comm] using Finset.card_filter_add_card_filter_not (s := F) (· ⊆ C)
  have h := coface_weighted_budget r C marked outside ridge (by
    intro f hf
    have ⟨hm, hn⟩ := mem_filter.mp hf
    exact ⟨uniform f hm, hn⟩) (fun x => degreeBound x - 2) (by
    intro x hx
    have ⟨hr, hC⟩ := ridge x hx
    let containing := F.filter (x ⊆ ·)
    have hpart := Finset.card_filter_add_card_filter_not (s := containing) (· ⊆ C)
    have hext : (containing.filter (fun f => ¬ f ⊆ C)) = outside.filter (x ⊆ ·) := by
      ext f
      simp [containing, outside, and_left_comm, and_comm]
    have hs : containing.filter (· ⊆ C) ⊆ (C.powersetCard (r+1)).filter (x ⊆ ·) := by
      intro f hf
      obtain ⟨hf, hfC⟩ := mem_filter.mp hf
      obtain ⟨hf, hxf⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hfC, uniform f hf⟩, hxf⟩
    have hb := card_le_card hs
    rw [card_filter_powersetCard_subset x C _ hC (by omega), hc, hr] at hb
    simp at hb
    rw [hext] at hpart
    have hd : degreeBound x ≤ containing.card := degree x hx
    omega)
  omega

/-- Full exterior incidence count for a uniform facet family. For each marked
    ridge of degree at least six, at most two of its facets belong to the
    coface. At least four lie outside and determine their ridge uniquely. -/
theorem coface_marked_six_family_budget {α : Type*} [DecidableEq α] (r : ℕ)
    (C : Finset α) (marked F : Finset (Finset α)) (hc : C.card = r + 2)
    (uniform : ∀ f ∈ F, f.card = r + 1)
    (ridge : ∀ x ∈ marked, x.card = r ∧ x ⊆ C)
    (degree : ∀ x ∈ marked, 6 ≤ (F.filter (x ⊆ ·)).card) :
    4 * marked.card ≤ F.card - (F.filter (· ⊆ C)).card := by
  simpa [Nat.mul_comm] using coface_marked_degree_family_budget r C marked F hc uniform
    ridge (fun _ => 6) degree

/-- Of the fifteen ridges marked by a six-facet coface, at least ten have degree below six. -/
theorem h6_six_coface_ridge_count_m27 (other markedSix : ℕ)
    (ridgeCount : 15 ≤ other + markedSix) (exterior : 4 * markedSix ≤ 27 - 6) :
    10 ≤ other := by omega

/-- Each pair of facets in a maximal coface determines a different positive
    ridge. A facet outside its defining vertex set contains at most one such
    ridge: two different ridges of size `r` have union of size at least `r+1`.
    Each marked ridge supporting a six-star uses four exterior facets. -/
theorem h6_five_coface_ridge_count_m27 (other markedSix : ℕ)
    (ridgeCount : 10 ≤ other + markedSix) (exterior : 4 * markedSix ≤ 27 - 5) :
    5 ≤ other := by
  apply Classical.byContradiction
  omega

/-- Of the six ridges marked by a four-facet coface, at least one has star size below six. -/
theorem h6_four_coface_ridge_count_m27 (other markedSix : ℕ)
    (ridgeCount : 6 ≤ other + markedSix) (exterior : 4 * markedSix ≤ 27 - 4) :
    1 ≤ other := by omega

/-- Positive triangle bounds from the edge count and the ridges marked by a coface. -/
theorem h6_positive_triangle_caps_m27 (e r₂ r₃ r₄ r₅ r₆ : ℕ)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) :
    (e ≤ 142 → 10 ≤ r₂ + r₃ + r₄ + r₅ → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 171) ∧
    (e ≤ 139 → 5 ≤ r₂ + r₃ + r₄ + r₅ → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 174) ∧
    (e ≤ 136 → 1 ≤ r₂ + r₃ + r₄ + r₅ → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 180) ∧
    (e ≤ 135 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 180) := by
  refine ⟨fun he hc => ?_, fun he hc => ?_, fun he hc => ?_, fun he => ?_⟩ <;>
    have hr₆ := h6_coface_r6_bound_m27 e r₆ (by omega) (by omega)
  all_goals interval_cases r₆ <;> try omega
  all_goals have hr₅ : r₅ ≤ 14 := by omega
  all_goals interval_cases r₅ <;> omega

set_option maxHeartbeats 2000000 in
/-- A coface marks distinct ridges. Five seven-stars preclude any six-star,
    and the exterior facet budget bounds marked stars of both sizes. -/
theorem h7_positive_triangle_caps_m27 (e r₂ r₃ r₄ r₅ r₆ r₇ markedSix markedSeven : ℕ)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ + 21 * r₇ = e)
    (hr7 : r₇ ≤ 5) (five : r₇ = 5 → r₆ = 0) :
    (e ≤ 136 → 15 ≤ r₂ + r₃ + r₄ + r₅ + markedSix + markedSeven →
      4 * markedSix + 5 * markedSeven ≤ 27 - 6 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ ≤ 196) ∧
    (e ≤ 132 → 10 ≤ r₂ + r₃ + r₄ + r₅ + markedSix + markedSeven →
      4 * markedSix + 5 * markedSeven ≤ 27 - 5 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ ≤ 197) ∧
    (e ≤ 130 → 6 ≤ r₂ + r₃ + r₄ + r₅ + markedSix + markedSeven →
      4 * markedSix + 5 * markedSeven ≤ 27 - 4 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ ≤ 200) := by
  refine ⟨fun he hc hx => ?_, fun he hc hx => ?_, fun he hc hx => ?_⟩ <;>
    have hr₆ : r₆ ≤ 9 := by omega
  all_goals interval_cases r₇ <;> interval_cases r₆ <;> try omega
  all_goals have h₅ : r₅ ≤ 13 := by omega
  all_goals interval_cases r₅ <;> omega

private theorem expand2 {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (∑ i, (f i - a) ^ 2) = (∑ i, (f i) ^ 2) - 2 * a * (∑ i, f i) + n * a ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem dev_near_bound_gen {n : ℕ} (f : Fin n → ℝ) (a M : ℝ) (i : Fin n)
    (hM : 0 ≤ M) (small : (∑ j, (f j - a) ^ 2) < M ^ 2) : -M ≤ f i - a := by
  have h := Finset.single_le_sum (f := fun j => (f j - a) ^ 2)
    (fun j _ => sq_nonneg (f j - a)) (Finset.mem_univ i)
  nlinarith [sq_nonneg (f i - a + M)]

private theorem cube_lower_bound_top_gen {n : ℕ} (f : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hM_hi : M ≤ 96 / 5)
    (small : (∑ i, (f i - (32 / 5)) ^ 2) < M ^ 2) :
    n * (32 / 5 : ℝ) ^ 3 + 3 * (32 / 5 : ℝ) ^ 2 * ((∑ i, f i) - n * (32 / 5)) ≤
      ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (32 / 5 : ℝ) ^ 3 + 3 * (32 / 5 : ℝ) ^ 2 * (f i - (32 / 5)) ≤ (f i) ^ 3 by
      have hi := dev_near_bound_gen f (32 / 5) M i hM small
      nlinarith only [mul_nonneg (sq_nonneg (f i - (32 / 5)))
        (show 0 ≤ (f i - (32 / 5)) + 96 / 5 by linarith)])
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem cube_lower_bound_bot_gen {n : ℕ} (f : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (small : (∑ i, (f i - (-(16 / 11))) ^ 2) < M ^ 2) :
    n * (-(16 / 11) : ℝ) ^ 3 + 3 * (-(16 / 11) : ℝ) ^ 2 * ((∑ i, f i) - n * (-(16 / 11))) -
      (48 / 11 + M) * (∑ i, (f i - (-(16 / 11))) ^ 2) ≤ ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (-(16 / 11) : ℝ) ^ 3 + 3 * (-(16 / 11) : ℝ) ^ 2 * (f i - (-(16 / 11))) -
        (48 / 11 + M) * (f i - (-(16 / 11))) ^ 2 ≤ (f i) ^ 3 by
      have hi := dev_near_bound_gen f (-(16 / 11)) M i hM small
      nlinarith only [mul_nonneg (sq_nonneg (f i - (-(16 / 11))))
        (show 0 ≤ (f i - (-(16 / 11))) + 3 * (-(16 / 11)) + (48 / 11 + M) by linarith)])
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem split_matrix_moment {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
    (A ^ k).trace = (∑ i : Fin 5, (f (i.castAdd 22)) ^ k) + ∑ i : Fin 22, (f (i.natAdd 5)) ^ k :=
  AlanLewEngine.split_matrix_moment (k := 5) (l := 22) hA k

/-- With stars of size at most five, 144 edges support at most 141 positive triangles. -/
theorem h345_positive_triangle_cap_m27 (e r₂ r₃ r₄ r₅ : ℕ)
    (he : e ≤ 144) (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e) :
    r₃ + 4 * r₄ + 10 * r₅ ≤ 141 := by
  apply Classical.byContradiction
  intro counterexample
  have hr₅ : r₅ ≤ 14 := by omega
  interval_cases r₅ <;> omega

theorem third_moment_core_m27 (top : Fin 5 → ℝ) (bot : Fin 22 → ℝ)
    (e : ℕ) (M tr3Cap : ℝ) (hM : 0 ≤ M) (hM_hi : M ≤ 96 / 5)
    (hV : (2 * (e : ℝ) - 13824 / 55) < M ^ 2)
    (hgap : tr3Cap ≤ 3760128 / 3025 - (48 / 11 + M) * (2 * (e : ℝ) - 13824 / 55))
    (trace₁ : (∑ i, top i) + (∑ i, bot i) = 0)
    (trace₂ : (∑ i, (top i) ^ 2) + (∑ i, (bot i) ^ 2) = 2 * e)
    (trace₃ : (∑ i, (top i) ^ 3) + (∑ i, (bot i) ^ 3) ≤ tr3Cap) :
    (∑ i, top i) ≤ 32 := by
  by_contra! hi
  have ea := expand2 top (32 / 5)
  have eb := expand2 bot (-(16 / 11))
  have qa : 0 ≤ ∑ i, (top i - (32 / 5)) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have qb : 0 ≤ ∑ i, (bot i - (-(16 / 11))) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have budget : (∑ i, (top i - (32 / 5)) ^ 2) + (∑ i, (bot i - (-(16 / 11))) ^ 2) <
      2 * (e : ℝ) - 13824 / 55 := by
    norm_num at ea eb ⊢
    linarith
  have ca := cube_lower_bound_top_gen top M hM hM_hi (by linarith)
  have cb := cube_lower_bound_bot_gen bot M hM (by linarith)
  have h14 : (0 : ℝ) ≤ 48 / 11 + M := by linarith
  have hmul : (48 / 11 + M) * (∑ i, (bot i - (-(16 / 11))) ^ 2) ≤
      (48 / 11 + M) * (2 * (e : ℝ) - 13824 / 55) :=
    mul_le_mul_of_nonneg_left (by linarith) h14
  norm_num at ca cb hmul ⊢
  linarith

/-- Third-moment bound for the 27-dimensional matrix with star size at most five. -/
theorem h345_third_moment_matrix_le144 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (cap : e ≤ 144)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 144 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) : ℝ) ≤ 141 := by
    exact_mod_cast h345_positive_triangle_cap_m27 e r₂ r₃ r₄ r₅ cap edges
  have hn : (0 : ℝ) ≤ negTri := Nat.cast_nonneg _
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e (19 / 3) 846 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]; linarith

/-- The 6-coface supplies at least 20 negative triangles. -/
theorem h6_third_moment_matrix_q6_le142 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 142)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) (hcof_tri : 20 ≤ negTri)
    (markedSix : ℕ) (cofaceRidges : 15 ≤ r₂ + r₃ + r₄ + r₅ + markedSix)
    (exterior : 4 * markedSix ≤ 27 - 6)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 142 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 171 := by
    exact_mod_cast (h6_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ edges).1 cap
      (h6_six_coface_ridge_count_m27 _ markedSix cofaceRidges exterior)
  have hn : (20 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e (23 / 4) 906 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- The 5-coface supplies at least 10 negative triangles. -/
theorem h6_third_moment_matrix_q5_le139 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 139)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) (hcof_tri : 10 ≤ negTri)
    (markedSix : ℕ) (cofaceRidges : 10 ≤ r₂ + r₃ + r₄ + r₅ + markedSix)
    (exterior : 4 * markedSix ≤ 27 - 5)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 139 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 174 := by
    exact_mod_cast (h6_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ edges).2.1 cap
      (h6_five_coface_ridge_count_m27 _ markedSix cofaceRidges exterior)
  have hn : (10 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e (16 / 3) 984 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- The 4-coface supplies at least 4 negative triangles. -/
theorem h6_third_moment_matrix_q4_le136 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 136)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) (hcof_tri : 4 ≤ negTri)
    (markedSix : ℕ) (cofaceRidges : 6 ≤ r₂ + r₃ + r₄ + r₅ + markedSix)
    (exterior : 4 * markedSix ≤ 27 - 4)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 136 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 180 := by
    exact_mod_cast (h6_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ edges).2.2.1 cap
      (h6_four_coface_ridge_count_m27 _ markedSix cofaceRidges exterior)
  have hn : (4 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e (14 / 3) 1056 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- For cofaces of size at most three, the edge budget alone bounds the third trace. -/
theorem h6_third_moment_matrix_q3_le135 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 135)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 135 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 180 := by
    exact_mod_cast (h6_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ edges).2.2.2 cap
  have hn : (0 : ℝ) ≤ negTri := Nat.cast_nonneg _
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e (13 / 3) 1080 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]; linarith

/-- Cubic trace bound for a seven-star with a coface of size 6. -/
theorem h7_third_moment_matrix_q6_le136 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ r₇ negTri : ℕ) (cap : e ≤ 136) (hr7 : r₇ ≤ 5) (five : r₇ = 5 → r₆ = 0)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ + 21 * r₇ = e)
    (hcof_tri : 20 ≤ negTri) (markedSix markedSeven : ℕ)
    (cofaceRidges : 15 ≤ r₂ + r₃ + r₄ + r₅ + markedSix + markedSeven)
    (exterior : 4 * markedSix + 5 * markedSeven ≤ 27 - 6)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 136 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ : ℕ) : ℝ) ≤ 196 := by
    exact_mod_cast (h7_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ r₇ markedSix markedSeven
      edges hr7 five).1 cap cofaceRidges exterior
  have hn : (20 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e (14 / 3) 1056 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- Cubic trace bound for a seven-star with a coface of size 5. -/
theorem h7_third_moment_matrix_q5_le132 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ r₇ negTri : ℕ) (cap : e ≤ 132) (hr7 : r₇ ≤ 5) (five : r₇ = 5 → r₆ = 0)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ + 21 * r₇ = e)
    (hcof_tri : 10 ≤ negTri) (markedSix markedSeven : ℕ)
    (cofaceRidges : 10 ≤ r₂ + r₃ + r₄ + r₅ + markedSix + markedSeven)
    (exterior : 4 * markedSix + 5 * markedSeven ≤ 27 - 5)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 132 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ : ℕ) : ℝ) ≤ 197 := by
    exact_mod_cast (h7_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ r₇ markedSix markedSeven
      edges hr7 five).2.1 cap cofaceRidges exterior
  have hn : (10 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e 4 1122 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- Cubic trace bound for a seven-star with a coface of size 4. -/
theorem h7_third_moment_matrix_q4_le130 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ r₇ negTri : ℕ) (cap : e ≤ 130) (hr7 : r₇ ≤ 5) (five : r₇ = 5 → r₆ = 0)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ + 21 * r₇ = e)
    (hcof_tri : 4 ≤ negTri) (markedSix markedSeven : ℕ)
    (cofaceRidges : 6 ≤ r₂ + r₃ + r₄ + r₅ + markedSix + markedSeven)
    (exterior : 4 * markedSix + 5 * markedSeven ≤ 27 - 4)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have he' : (e : ℝ) ≤ 130 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ : ℕ) : ℝ) ≤ 200 := by
    exact_mod_cast (h7_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ r₇ markedSix markedSeven
      edges hr7 five).2.2 cap cofaceRidges exterior
  have hn : (4 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m27 (fun i => f (i.castAdd 22)) (fun i => f (i.natAdd 5))
    e 3 1176 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- The padded top-five sum used in the clique estimates agrees with the
    five eigenvalues used in the trace-moment estimates. -/
theorem matrix_top_five_eq_m27 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian) :
    S5 ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V27 = 27)) =
      ∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22)) := by
  simp only [S5, topFiveTerm, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.val_succ]
  rfl

/-- Global variance on the full matrix spectrum, including the integer endpoint 125. -/
theorem global_variance_matrix_m27 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e : ℕ) (he : e ≤ 125) (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  apply AlanLewEngine.global_variance_matrix (k := 5) (l := 22) hA (by decide) (by norm_num) tr₁ tr₂.le
  have he' : (e : ℝ) ≤ 125 := by exact_mod_cast he
  norm_num
  linarith

/-- A ridge distinct from the main ridge occurs with it in at most one facet.
    Removing all facets of the main star can therefore lower its degree by at most one. -/
theorem exterior_ridge_degree_loss_m27 {α : Type*} [DecidableEq α] {r : ℕ}
    {F : Finset (Finset α)} {x S : Finset α} (hx : x.card = r) (hS : S.card = r)
    (hne : x ≠ S) (uniform : ∀ f ∈ F, f.card = r + 1) :
    (F.filter (x ⊆ ·)).card ≤ ((F.filter (fun f => ¬ S ⊆ f)).filter (x ⊆ ·)).card + 1 := by
  let C := F.filter (x ⊆ ·)
  have hu : (C.filter (S ⊆ ·)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro f g hf hg
    obtain ⟨hf, hSf⟩ := mem_filter.mp hf
    obtain ⟨hg, hSg⟩ := mem_filter.mp hg
    obtain ⟨hf', hxf⟩ := mem_filter.mp hf
    obtain ⟨hg', hxg⟩ := mem_filter.mp hg
    exact (ridge_union_eq hx hS hne (uniform f hf') hxf hSf).symm.trans
      (ridge_union_eq hx hS hne (uniform g hg') hxg hSg)
  have heq : C.filter (fun f => ¬ S ⊆ f) = (F.filter (fun f => ¬ S ⊆ f)).filter (x ⊆ ·) := by
    ext f
    simp [C, and_left_comm, and_comm]
  have := card_filter_add_card_filter_not (s := C) (S ⊆ ·)
  rw [heq] at this
  change C.card ≤ _
  omega

/-- In the presence of an eight-star, the degree sums on five and six ridges
    bound the other seven-stars and the accompanying six-stars. -/
theorem eight_star_ridge_multiplicities_m27 {α : Type*} [DecidableEq α] {r : ℕ}
    (hr : 3 ≤ r) {F : Finset (Finset α)} (hc : FacetConnected F) (hm : F.card = 27)
    (uniform : ∀ f ∈ F, f.card = r + 1) (cone : facetCore (F.biUnion id) F = ∅)
    {S : Finset α} (hSr : S.card = r) (hS : (F.filter (S ⊆ ·)).card = 8)
    {R₇ R₆ : Finset (Finset α)}
    (h₇ : ∀ x ∈ R₇, x.card = r ∧ (F.filter (x ⊆ ·)).card = 7)
    (h₆ : ∀ x ∈ R₆, x.card = r ∧ (F.filter (x ⊆ ·)).card = 6) :
    R₇.card ≤ 3 ∧ (R₇.card = 3 → R₆.card ≤ 1) := by
  classical
  have hs₇ : S ∉ R₇ := fun hs => by have := (h₇ S hs).2; omega
  have hs₆ : S ∉ R₆ := fun hs => by have := (h₆ S hs).2; omega
  have dis : Disjoint R₇ R₆ := disjoint_left.mpr fun x hx hy => by
    have := (h₇ x hx).2
    have := (h₆ x hy).2
    omega
  constructor
  · by_contra! h
    obtain ⟨T, hsub, hT⟩ := exists_subset_card_eq (show 4 ≤ R₇.card by omega)
    have hn : S ∉ T := fun hs => hs₇ (hsub hs)
    have hcard : (insert S T).card = 5 := by rw [card_insert_of_notMem hn, hT]
    have hu := five_ridge_degree_sum_lt_m27 hr hc hm uniform cone hcard
      (fun x hx => (mem_insert.mp hx).elim (fun h => h ▸ hSr) (fun h => (h₇ _ (hsub h)).1))
    rw [sum_insert hn, hS] at hu
    have ht := sum_congr (s₁ := T) (s₂ := T) rfl (fun x hx => (h₇ x (hsub hx)).2)
    simp only [sum_const, smul_eq_mul, hT] at ht
    omega
  · intro hr₇
    by_contra! h
    obtain ⟨T, hsub, hT⟩ := exists_subset_card_eq (show 2 ≤ R₆.card by omega)
    have hd : Disjoint R₇ T := dis.mono_right hsub
    have hn : S ∉ R₇ ∪ T := by simp [hs₇, show S ∉ T from fun h => hs₆ (hsub h)]
    have hcard : (insert S (R₇ ∪ T)).card = 6 := by
      rw [card_insert_of_notMem hn, card_union_of_disjoint hd, hr₇, hT]
    have hu := six_ridge_degree_sum_lt_m27 hr hc hm uniform cone hcard
      (fun x hx => (mem_insert.mp hx).elim (fun h => h ▸ hSr) (fun h =>
        (mem_union.mp h).elim (fun h => (h₇ _ h).1) (fun h => (h₆ _ (hsub h)).1)))
    rw [sum_insert hn, hS, sum_union hd] at hu
    have ht := sum_congr (s₁ := T) (s₂ := T) rfl (fun x hx => (h₆ x (hsub hx)).2)
    have ht' := sum_congr (s₁ := R₇) (s₂ := R₇) rfl (fun x hx => (h₇ x hx).2)
    simp only [sum_const, smul_eq_mul, hr₇, hT] at ht ht'
    omega

set_option maxHeartbeats 2000000 in
/-- With exterior clique number at most six, only the main ridge can have
    degree eight. The marked coface ridges of degree at least six each use
    four exterior facets. -/
theorem h8_positive_triangle_caps_m27 (e r₂ r₃ r₄ r₅ r₆ r₇ : ℕ)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ + 21 * r₇ + 28 = e)
    (hr₇ : r₇ ≤ 3) (three : r₇ = 3 → r₆ ≤ 1) :
    (e ≤ 129 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ + 56 ≤ 202) ∧
    (e ≤ 131 → 5 ≤ r₂ + r₃ + r₄ + r₅ → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ + 56 ≤ 202) ∧
    (e ≤ 134 → 10 ≤ r₂ + r₃ + r₄ + r₅ → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ + 56 ≤ 201) := by
  refine ⟨fun he => ?_, fun he hc => ?_, fun he hc => ?_⟩ <;> have hr₆ : r₆ ≤ 7 := by omega
  all_goals interval_cases r₇ <;> interval_cases r₆ <;> try omega

/-- Cubic trace estimates for an eight-star and exterior clique number at most
    six. The three alternatives specify the edge and negative-triangle bounds
    for cofaces of sizes four, five and six, respectively. -/
theorem h8_third_moment_matrix_m27 {A : Matrix I27 I27 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ r₇ negTri : ℕ)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ + 21 * r₇ + 28 = e)
    (hr₇ : r₇ ≤ 3) (three : r₇ = 3 → r₆ ≤ 1)
    (branch : (e ≤ 129 ∧ 4 ≤ negTri) ∨
      (e ≤ 131 ∧ 10 ≤ negTri ∧ 5 ≤ r₂ + r₃ + r₄ + r₅) ∨
      (e ≤ 134 ∧ 20 ≤ negTri ∧ 10 ≤ r₂ + r₃ + r₄ + r₅))
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ + 56 : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm (i.castAdd 22))) ≤ 32 := by
  let f (i : I27) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 27).symm i)
  have tr1 : (∑ i : Fin 5, f (i.castAdd 22)) + (∑ i : Fin 22, f (i.natAdd 5)) = 0 := by
    simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  have tr2 := (split_matrix_moment hA 2).symm.trans tr₂
  have tr3 := (split_matrix_moment hA 3).symm.trans tr₃
  have caps := h8_positive_triangle_caps_m27 e r₂ r₃ r₄ r₅ r₆ r₇ edges hr₇ three
  rcases branch with ⟨he, hn⟩ | ⟨he, hn, hc⟩ | ⟨he, hn, hc⟩
  · have ht := caps.1 he
    have he' : (e : ℝ) ≤ 129 := by exact_mod_cast he
    have hn' : (4 : ℝ) ≤ negTri := by exact_mod_cast hn
    have ht' : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ + 56 : ℕ) : ℝ) ≤ 202 := by exact_mod_cast ht
    apply third_moment_core_m27 _ _ e 3 1188 (by norm_num) (by norm_num) _ _ tr1 tr2
    all_goals linarith
  · have ht := caps.2.1 he hc
    have he' : (e : ℝ) ≤ 131 := by exact_mod_cast he
    have hn' : (10 : ℝ) ≤ negTri := by exact_mod_cast hn
    have ht' : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ + 56 : ℕ) : ℝ) ≤ 202 := by exact_mod_cast ht
    apply third_moment_core_m27 _ _ e 4 1152 (by norm_num) (by norm_num) _ _ tr1 tr2
    all_goals linarith
  · have ht := caps.2.2 he hc
    have he' : (e : ℝ) ≤ 134 := by exact_mod_cast he
    have hn' : (20 : ℝ) ≤ negTri := by exact_mod_cast hn
    have ht' : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ + 35 * r₇ + 56 : ℕ) : ℝ) ≤ 201 := by exact_mod_cast ht
    apply third_moment_core_m27 _ _ e 5 1086 (by norm_num) (by norm_num) _ _ tr1 tr2
    all_goals linarith

/-- In a six-facet coface, at least ten of its fifteen pair intersections
    have degree between two and five in the full family. -/
theorem six_coface_low_degree_ridges_m27 {α : Type*} [DecidableEq α] {r : ℕ}
    (C labels : Finset α) (F : Finset (Finset α)) (hc : C.card = r + 2)
    (hl : labels ⊆ C) (hq : labels.card = 6) (hm : F.card = 27)
    (uniform : ∀ f ∈ F, f.card = r + 1) (coface : ∀ a ∈ labels, C.erase a ∈ F) :
    let U := (labels.powersetCard 2).image (C \ ·)
    10 ≤ (U.filter fun x => 2 ≤ (F.filter (x ⊆ ·)).card ∧ (F.filter (x ⊆ ·)).card ≤ 5).card := by
  classical
  let U := (labels.powersetCard 2).image (C \ ·)
  let deg (x : Finset α) := (F.filter (x ⊆ ·)).card
  let high := U.filter (fun x => 6 ≤ deg x)
  have inj {a b} (hb : b ∈ labels) (he : C.erase a = C.erase b) : a = b := by
    by_contra hab
    have hba : b ∈ C.erase a := mem_erase.mpr ⟨Ne.symm hab, hl hb⟩
    rw [he] at hba
    exact notMem_erase b C hba
  have hs : labels.image C.erase ⊆ F.filter (· ⊆ C) := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨coface a ha, erase_subset ..⟩
  have hov := card_le_card hs
  rw [card_image_of_injOn (fun _ _ _ hb he => inj hb he), hq] at hov
  have ridge (x) (hx : x ∈ U) : x.card = r ∧ x ⊆ C ∧ 2 ≤ deg x := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hpl, hp2⟩ := mem_powersetCard.mp hp
    have hpC := hpl.trans hl
    refine ⟨by rw [card_sdiff_of_subset hpC, hc, hp2]; omega, sdiff_subset, ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < p.card by omega)
    have hf (v) (hv : v ∈ p) : C.erase v ∈ F.filter (C \ p ⊆ ·) := by
      refine mem_filter.mpr ⟨coface v (hpl hv), fun w hw => ?_⟩
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ hv), (mem_sdiff.mp hw).1⟩
    apply one_lt_card.mpr
    exact ⟨C.erase a, hf _ ha, C.erase b, hf _ hb, fun he => hab (inj (hpl hb) he)⟩
  have budget := coface_marked_six_family_budget r C high F hc uniform
    (fun x hx => ⟨(ridge x (mem_filter.mp hx).1).1, (ridge x (mem_filter.mp hx).1).2.1⟩)
    (fun _ hx => (mem_filter.mp hx).2)
  have total : U.card = 15 := by rw [show U = _ from rfl, coface_pair_ridges_card C labels hl, hq]; decide
  have part := card_filter_add_card_filter_not (s := U) (fun x => 6 ≤ deg x)
  have lo : U.filter (fun x => ¬ 6 ≤ deg x) =
      U.filter (fun x => 2 ≤ deg x ∧ deg x ≤ 5) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hh⟩
      exact ⟨hx, (ridge x hx).2.2, by omega⟩
    · rintro ⟨hx, _, hh⟩
      exact ⟨hx, by omega⟩
  rw [lo] at part
  change 10 ≤ (U.filter fun x => 2 ≤ deg x ∧ deg x ≤ 5).card
  change 4 * (U.filter fun x => 6 ≤ deg x).card ≤ _ at budget
  omega

/-- The numerical conclusion attached to a given largest clique size. For
    sizes seven through seventeen both the row checks and the exhaustion of
    their sign branches enter the certificate. -/
def cutoffBranchM27 (h : ℕ) : Prop :=
  if h ≤ 2 then 2 * 5 * (27 - 5) * U_sharp 27 h ≤ 27 * 32 ^ 2
  else if h = 3 then U_sharp 27 h ≤ 144
  else if h ≤ 5 then allCutsGen 27 5 5 20 18 c5H5 = true ∧ c5H5[27]! ≤ 144
  else if h = 6 then
    (allCutsGen 27 6 6 20 18 c6H6 = true ∧ c6H6[27]! ≤ 142) ∧
    (checkStageM27 6 6 5 6 999 134 = true ∧ 134 ≤ (139 : ℕ)) ∧
    (checkStageM27 6 6 4 6 999 131 = true ∧ 131 ≤ (136 : ℕ)) ∧
    (allCutsGen 27 6 3 20 18 c3H6 = true ∧ c3H6[27]! ≤ 135)
  else if h ≤ 17 then verifyMiddleStages h = true ∧ middleSignsAt h = true
  else if h ≤ 20 then highEnergyAt h = true
  else testRankOne 27 5 h (U_sharp 27 h) = true

/-- Every admissible clique size has a checked numerical branch at
    `(m, k) = (27, 5)`, under the reduction described above. -/
theorem cutoff_branch_coverage_m27 (h : ℕ) (hl : 1 ≤ h) (hh : h ≤ 27) :
    cutoffBranchM27 h := by
  unfold cutoffBranchM27
  split_ifs with h2 h3 h5 h6 h17 h20
  · apply global_variance_27_5
    interval_cases h <;> decide +kernel
  · subst h
    decide +kernel
  · obtain ⟨cut, value⟩ := coord_cut_bounds_m27
    exact ⟨cut, value.trans_le (by decide)⟩
  · obtain ⟨cut6, v6, _, _, _, _, cut3, v3⟩ := h6_coord_cut_caps_m27
    exact ⟨⟨cut6, v6.trans_le (by decide)⟩, ⟨bootstrap_closure_h6.1, by decide⟩,
      ⟨bootstrap_closure_h6.2, by decide⟩, ⟨cut3, v3.trans_le (by decide)⟩⟩
  · constructor
    · have fromSeven : 7 ≤ h := by omega
      interval_cases h
      · exact bootstrap_closure_h7
      · exact bootstrap_closure_h8
      · exact bootstrap_closure_h9
      · exact bootstrap_closure_h10
      · exact bootstrap_closure_h11
      · exact bootstrap_closure_h12
      · exact bootstrap_closure_h13
      · exact bootstrap_closure_h14
      · exact bootstrap_closure_h15
      · exact bootstrap_closure_h16
      · exact bootstrap_closure_h17
    · have ok := List.all_eq_true.mp middle_sign_branches_m27 (h - 7) (List.mem_range.mpr (by omega))
      simpa only [show h - 7 + 7 = h by omega] using ok
  · have ok := List.all_eq_true.mp high_sign_branches_m27 (h - 17) (List.mem_range.mpr (by omega))
    simpa only [show h - 17 + 17 = h by omega] using ok
  · have ok := List.all_eq_true.mp phase2_closes_h_ge_21.1 (h - 21) (List.mem_range.mpr (by omega))
    simpa only [show h - 21 + 21 = h by omega] using ok

end AlanLewM27K5

#print axioms AlanLewM27K5.U_sharp_27_values
#print axioms AlanLewM27K5.W_sharp_27_values
#print axioms AlanLewM27K5.W_sharp_critical_values
#print axioms AlanLewM27K5.global_variance_27_5
#print axioms AlanLewM27K5.global_variance_cutoff_m27
#print axioms AlanLewM27K5.phase2_closes_h_ge_21
#print axioms AlanLewM27K5.am_gm_quad
#print axioms AlanLewM27K5.am_gm_quarter
#print axioms AlanLewM27K5.single_pos_clique_spectral_m27
#print axioms AlanLewM27K5.two_pos_cliques_asymm_spectral_m27
#print axioms AlanLewM27K5.neg_clique_spectral_closure_m27
#print axioms AlanLewM27K5.mixed_sign_cliques_spectral_m27
#print axioms AlanLewM27K5.two_pos_neg_cliques_spectral_m27
#print axioms AlanLewM27K5.single_pos_clique_matrix_closure_m27
#print axioms AlanLewM27K5.single_neg_clique_matrix_closure_m27
#print axioms AlanLewM27K5.mixed_sign_cliques_matrix_closure_m27
#print axioms AlanLewM27K5.two_pos_neg_cliques_matrix_closure_m27
#print axioms AlanLewM27K5.two_cliques_matrix_closure_m27
#print axioms AlanLewM27K5.singlePosEdgeCap_iff
#print axioms AlanLewM27K5.singleNegEdgeCap_iff
#print axioms AlanLewM27K5.mixedEdgeCap_iff
#print axioms AlanLewM27K5.twoPosEdgeCap_iff
#print axioms AlanLewM27K5.twoPosNegEdgeCap_iff
#print axioms AlanLewM27K5.single_clique_energy_thresholds_m27
#print axioms AlanLewM27K5.mixed_sign_energy_thresholds_m27
#print axioms AlanLewM27K5.two_cliques_energy_thresholds_m27
#print axioms AlanLewM27K5.high_clique_energy_thresholds_m27
#print axioms AlanLewM27K5.h17_two_cliques_kyfan
#print axioms AlanLewM27K5.h17_t1_ge1_const_bound
#print axioms AlanLewM27K5.h17_t1_ge1_quad_cert_pos
#print axioms AlanLewM27K5.h17_t1_ge1_quad_cert_neg
#print axioms AlanLewM27K5.h17_t1_ge1_3block_closed
#print axioms AlanLewM27K5.h17_t1_eq0_pos_exact_square
#print axioms AlanLewM27K5.h17_t1_eq0_pos_p1_closed
#print axioms AlanLewM27K5.h17_eigenvector_centered_energy
#print axioms AlanLewM27K5.h17_t1_eq0_other_branches_closed
#print axioms AlanLewM27K5.signed_clique_exact_eigenvector_m27
#print axioms AlanLewM27K5.high_clique_edge_floors_m27
#print axioms AlanLewM27K5.connected_facet_growth_m27
#print axioms AlanLewM27K5.exterior_star_growth_m27
#print axioms AlanLewM27K5.exterior_coface_growth_m27
#print axioms AlanLewM27K5.full_family_cut_widths_m27
#print axioms AlanLewM27K5.exterior_cut_widths_m27
#print axioms AlanLewM27K5.exterior_coface_cut_widths_m27
#print axioms AlanLewM27K5.five_ridge_degree_sum_lt_m27
#print axioms AlanLewM27K5.six_ridge_degree_sum_lt_m27
#print axioms AlanLewM27K5.cone_free_at_most_five_seven_stars_m27
#print axioms AlanLewM27K5.cone_free_five_seven_stars_no_six_star_m27
#print axioms AlanLewM27K5.coordinate_cut_offsets_m27
#print axioms AlanLewM27K5.connected_omission_layers_m27
#print axioms AlanLewM27K5.omission_cut_neighbors_m27
#print axioms AlanLewM27K5.omission_layer_edge_budget_m27
#print axioms AlanLewM27K5.exactSurplusCap2_eq_formula
#print axioms AlanLewM27K5.repeated_pair_surplus_bounds_m27
#print axioms AlanLewM27K5.small_tables_match_U_W
#print axioms AlanLewM27K5.omission_layer_budget_m27
#print axioms AlanLewM27K5.facet_omission_layer_cap_m27
#print axioms AlanLewM27K5.exterior_cut_caps_m27
#print axioms AlanLewM27K5.bootstrap_closure_h17
#print axioms AlanLewM27K5.bootstrap_closure_h16
#print axioms AlanLewM27K5.bootstrap_closure_h15
#print axioms AlanLewM27K5.bootstrap_closure_h14
#print axioms AlanLewM27K5.bootstrap_closure_h13
#print axioms AlanLewM27K5.bootstrap_closure_h12
#print axioms AlanLewM27K5.bootstrap_closure_h11
#print axioms AlanLewM27K5.bootstrap_closure_h10
#print axioms AlanLewM27K5.bootstrap_closure_h9
#print axioms AlanLewM27K5.bootstrap_closure_h8
#print axioms AlanLewM27K5.bootstrap_closure_h7
#print axioms AlanLewM27K5.bootstrap_closure_h6
#print axioms AlanLewM27K5.middle_sign_branches_m27
#print axioms AlanLewM27K5.tight_pair_edge_caps_m27
#print axioms AlanLewM27K5.high_sign_branches_m27
#print axioms AlanLewM27K5.h6_coord_cut_caps_m27
#print axioms AlanLewM27K5.coord_cut_bounds_m27
#print axioms AlanLewM27K5.h6_coface_r6_bound_m27
#print axioms AlanLewM27K5.coface_exterior_ridge_unique
#print axioms AlanLewM27K5.coface_marked_six_budget
#print axioms AlanLewM27K5.coface_pair_ridges_card
#print axioms AlanLewM27K5.coface_marked_degree_family_budget
#print axioms AlanLewM27K5.coface_marked_six_family_budget
#print axioms AlanLewM27K5.h6_six_coface_ridge_count_m27
#print axioms AlanLewM27K5.h6_five_coface_ridge_count_m27
#print axioms AlanLewM27K5.h6_four_coface_ridge_count_m27
#print axioms AlanLewM27K5.h6_positive_triangle_caps_m27
#print axioms AlanLewM27K5.h7_positive_triangle_caps_m27
#print axioms AlanLewM27K5.h345_positive_triangle_cap_m27
#print axioms AlanLewM27K5.third_moment_core_m27
#print axioms AlanLewM27K5.h345_third_moment_matrix_le144
#print axioms AlanLewM27K5.h6_third_moment_matrix_q6_le142
#print axioms AlanLewM27K5.h6_third_moment_matrix_q5_le139
#print axioms AlanLewM27K5.h6_third_moment_matrix_q4_le136
#print axioms AlanLewM27K5.h6_third_moment_matrix_q3_le135
#print axioms AlanLewM27K5.h7_third_moment_matrix_q6_le136
#print axioms AlanLewM27K5.h7_third_moment_matrix_q5_le132
#print axioms AlanLewM27K5.h7_third_moment_matrix_q4_le130
#print axioms AlanLewM27K5.matrix_top_five_eq_m27
#print axioms AlanLewM27K5.global_variance_matrix_m27
#print axioms AlanLewM27K5.exterior_ridge_degree_loss_m27
#print axioms AlanLewM27K5.eight_star_ridge_multiplicities_m27
#print axioms AlanLewM27K5.h8_positive_triangle_caps_m27
#print axioms AlanLewM27K5.h8_third_moment_matrix_m27
#print axioms AlanLewM27K5.six_coface_low_degree_ridges_m27
#print axioms AlanLewM27K5.cutoff_branch_coverage_m27
