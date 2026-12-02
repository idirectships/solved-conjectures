import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Singular values and best low-rank approximations

For real rectangular `m × n` matrices, a chosen ordered orthonormal eigenbasis of the Gram matrix
`Mᵀ M` gives right singular vectors; no left singular basis `U` or full factorization `M = U Σ Vᵀ`
is constructed. Singular values are indexed by `Fin n` starting at zero in decreasing order,
including zeros (so at least `n - m` vanish when `m < n`).

`truncatedSVD M k` composes `M` with the orthogonal projection onto the first `k` right singular
vectors; it depends on the chosen eigenbasis when singular values repeat, whereas its spectral and
Frobenius approximation errors do not. Norms are the local entrywise Frobenius norm and the `ℓ²`
operator norm of `toEuclideanLin M`. A dimension estimate for three subspaces yields a one-sided
Weyl / singular-value interlacing bound under rank-`≤ k` perturbations, from which
Eckart–Young–Mirsky optimality follows in both operator and Frobenius norms.
-/

noncomputable section

open Matrix Module

namespace EckartYoungSVD

local notation "Space" d:arg => EuclideanSpace ℝ (Fin d)

variable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)

/-- The Gram matrix of the columns of `M`. -/
def gram : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M

/-- The Gram matrix is real symmetric. -/
theorem gram_isHermitian : (gram M).IsHermitian := by
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self M

private theorem inner_gram (x y : Space n) :
    inner ℝ x (toEuclideanLin (gram M) y) = inner ℝ (toEuclideanLin M x) (toEuclideanLin M y) := by
  rw [gram, ← conjTranspose_eq_transpose_of_trivial M, toLpLin_mul_same]
  change inner ℝ x (toEuclideanLin Mᴴ (toEuclideanLin M y)) = _
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- The Gram quadratic form is the squared Euclidean norm of the image. -/
theorem inner_gram_eq_norm_sq (x : Space n) :
    inner ℝ x (toEuclideanLin (gram M) x) = ‖toEuclideanLin M x‖ ^ 2 := by
  rw [inner_gram, real_inner_self_eq_norm_sq]

/-- Eigenvalues of the Gram matrix in decreasing order, with multiplicities. -/
def gram_eigVal (i : Fin n) : ℝ :=
  (gram_isHermitian M).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

/-- Gram eigenvalues decrease with the index. -/
theorem gram_eigVal_antitone : Antitone (gram_eigVal M) :=
  fun _ _ h => (gram_isHermitian M).eigenvalues₀_antitone h

/-- A chosen orthonormal basis of right singular vectors, indexed in decreasing singular-value order. -/
def rightSingularBasis : OrthonormalBasis (Fin n) ℝ (Space n) :=
  (gram_isHermitian M).eigenvectorBasis.reindex
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n)))

private theorem gram_apply_basis (i : Fin n) :
    toEuclideanLin (gram M) (rightSingularBasis M i) = gram_eigVal M i • rightSingularBasis M i := by
  simp only [rightSingularBasis, IsHermitian.eigenvectorBasis, OrthonormalBasis.reindex_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  exact (isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian M)).apply_eigenvectorBasis _ _

private theorem norm_sq_basis (i : Fin n) :
    ‖toEuclideanLin M (rightSingularBasis M i)‖ ^ 2 = gram_eigVal M i := by
  rw [← inner_gram_eq_norm_sq, gram_apply_basis, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  simp

/-- Every eigenvalue of a Gram matrix is nonnegative. -/
theorem gram_eigVal_nonneg (i : Fin n) : 0 ≤ gram_eigVal M i := by
  rw [← norm_sq_basis]
  exact sq_nonneg _

/-- The singular value at zero-based index `i`. -/
def singularValue (i : Fin n) : ℝ := Real.sqrt (gram_eigVal M i)

/-- Singular values are nonnegative. -/
theorem singularValue_nonneg (i : Fin n) : 0 ≤ singularValue M i := Real.sqrt_nonneg _

/-- Singular values decrease with the index. -/
theorem singularValue_antitone : Antitone (singularValue M) :=
  fun _ _ h => Real.sqrt_le_sqrt (gram_eigVal_antitone M h)

/-- The square of each singular value is its Gram eigenvalue. -/
theorem singularValue_sq (i : Fin n) : singularValue M i ^ 2 = gram_eigVal M i :=
  Real.sq_sqrt (gram_eigVal_nonneg M i)

/-- The squared image norm is diagonal in right singular coordinates. -/
theorem norm_sq_apply_eq_sum (x : Space n) :
    ‖toEuclideanLin M x‖ ^ 2 =
      ∑ i, singularValue M i ^ 2 * inner ℝ (rightSingularBasis M i) x ^ 2 := by
  rw [← inner_gram_eq_norm_sq, ← (rightSingularBasis M).sum_inner_mul_inner x]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian M)) (rightSingularBasis M i) x,
    gram_apply_basis, real_inner_smul_left, real_inner_comm x, singularValue_sq]
  ring

/-- Images of right singular vectors are orthogonal, with squared norms `singularValue M i ^ 2`. -/
theorem inner_apply_rightSingularBasis (i j : Fin n) :
    inner ℝ (toEuclideanLin M (rightSingularBasis M i)) (toEuclideanLin M (rightSingularBasis M j)) =
      if i = j then singularValue M i ^ 2 else 0 := by
  rw [← inner_gram, gram_apply_basis, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
  split_ifs with h <;> simp_all [singularValue_sq]

/-- A right singular vector has image norm equal to its singular value. -/
theorem norm_apply_rightSingularBasis (i : Fin n) :
    ‖toEuclideanLin M (rightSingularBasis M i)‖ = singularValue M i := by
  rw [singularValue, ← norm_sq_basis, Real.sqrt_sq (norm_nonneg _)]

/-! ## Frobenius norm, operator norm, and rank -/

/-- The sum of the squares of the matrix entries. -/
def frobeniusNormSq : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- The Frobenius norm. -/
def frobeniusNorm : ℝ := Real.sqrt (frobeniusNormSq M)

/-- The squared Frobenius norm is the trace of the Gram matrix. -/
theorem frobeniusNormSq_eq_trace_gram : frobeniusNormSq M = (Mᵀ * M).trace := by
  simp only [frobeniusNormSq, trace, diag_apply, mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- Image norms squared sum to the same trace in every orthonormal basis. -/
theorem frobeniusNormSq_eq_sum_norm_sq_orthonormalBasis (u : OrthonormalBasis (Fin n) ℝ (Space n)) :
    frobeniusNormSq M = ∑ i, ‖toEuclideanLin M (u i)‖ ^ 2 := by
  simp_rw [← inner_gram_eq_norm_sq, ← LinearMap.trace_eq_sum_inner]
  rw [toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
  exact frobeniusNormSq_eq_trace_gram M

/-- The squared Frobenius norm is the sum of all squared singular values. -/
theorem frobeniusNormSq_eq_sum_singularValue_sq :
    frobeniusNormSq M = ∑ i, singularValue M i ^ 2 := by
  simp only [frobeniusNormSq_eq_sum_norm_sq_orthonormalBasis M (rightSingularBasis M),
    norm_apply_rightSingularBasis]

private theorem sum_coordinates_sq (x : Space n) :
    ∑ i, inner ℝ (rightSingularBasis M i) x ^ 2 = ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs] using (rightSingularBasis M).sum_sq_norm_inner_right x

/-- The leading singular value bounds the norm on every vector. -/
theorem norm_apply_le_singularValue_zero (hn : 0 < n) (x : Space n) :
    ‖toEuclideanLin M x‖ ≤ singularValue M ⟨0, hn⟩ * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (singularValue_nonneg M _) (norm_nonneg _))
  rw [norm_sq_apply_eq_sum, mul_pow, ← sum_coordinates_sq M, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (singularValue_nonneg M i) (singularValue_antitone M (Nat.zero_le i.val)) 2)
    (sq_nonneg _)

/-- The operator norm is attained at the first right singular vector. -/
theorem opNorm_eq_singularValue_zero (hn : 0 < n) :
    ‖(toEuclideanLin M).toContinuousLinearMap‖ = singularValue M ⟨0, hn⟩ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (singularValue_nonneg M _)
    (norm_apply_le_singularValue_zero M hn)) ?_
  simpa only [LinearMap.coe_toContinuousLinearMap', norm_apply_rightSingularBasis,
    OrthonormalBasis.norm_eq_one, mul_one] using
    (toEuclideanLin M).toContinuousLinearMap.le_opNorm (rightSingularBasis M ⟨0, hn⟩)

/-- The supremum over the unit sphere equals the leading singular value. -/
theorem iSup_unit_norm_apply_eq_singularValue_zero (hn : 0 < n) :
    (⨆ x : {x : Space n // ‖x‖ = 1}, ‖toEuclideanLin M x.1‖) = singularValue M ⟨0, hn⟩ := by
  let v : {x : Space n // ‖x‖ = 1} :=
    ⟨rightSingularBasis M ⟨0, hn⟩, (rightSingularBasis M).norm_eq_one _⟩
  have h (x : {x : Space n // ‖x‖ = 1}) : ‖toEuclideanLin M x.1‖ ≤ singularValue M ⟨0, hn⟩ := by
    simpa only [x.property, mul_one] using norm_apply_le_singularValue_zero M hn x.1
  have : Nonempty {x : Space n // ‖x‖ = 1} := ⟨v⟩
  refine le_antisymm (ciSup_le h) ?_
  rw [← norm_apply_rightSingularBasis M ⟨0, hn⟩]
  exact le_ciSup (f := fun x : {x : Space n // ‖x‖ = 1} => ‖toEuclideanLin M x.1‖)
    ⟨_, Set.forall_mem_range.mpr h⟩ v

/-- The rank counts strictly positive singular values, with multiplicity. -/
theorem rank_eq_card_pos_singularValue :
    M.rank = (Finset.univ.filter fun i : Fin n => 0 < singularValue M i).card := by
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  have he (i : Fin n) : (gram_isHermitian M).eigenvalues (e i) = gram_eigVal M i := by
    simp [e, IsHermitian.eigenvalues, gram_eigVal]
  calc
    M.rank = (gram M).rank := M.rank_transpose_mul_self.symm
    _ = Fintype.card {i // (gram_isHermitian M).eigenvalues i ≠ 0} :=
      (gram_isHermitian M).rank_eq_card_non_zero_eigs
    _ = Fintype.card {i // 0 < singularValue M i} := by
      symm
      apply Fintype.card_congr (e.subtypeEquiv _)
      intro i
      rw [he, singularValue, Real.sqrt_pos, ne_comm]
      exact ⟨ne_of_lt, fun h => lt_of_le_of_ne (gram_eigVal_nonneg M i) h⟩
    _ = _ := Fintype.card_subtype _

private theorem rank_eq_finrank_range :
    M.rank = finrank ℝ (LinearMap.range (toEuclideanLin M)) :=
  M.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℝ).toBasis
    (EuclideanSpace.basisFun _ ℝ).toBasis

private def singularSpan (s : Finset (Fin n)) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (rightSingularBasis M '' (s : Set (Fin n)))

private theorem finrank_singularSpan (s : Finset (Fin n)) :
    finrank ℝ (singularSpan M s) = s.card := by
  rw [singularSpan, Set.image_eq_range, finrank_span_eq_card]
  · simp
  · exact (rightSingularBasis M).orthonormal.linearIndependent.comp _ Subtype.val_injective

/-! ## Truncation in right singular coordinates -/

/-- The orthogonal projection retaining the first `k` right singular coordinates. -/
private def headProjection (k : ℕ) : Space n →ₗ[ℝ] Space n :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
    (InnerProductSpace.rankOne ℝ (rightSingularBasis M i) (rightSingularBasis M i)).toLinearMap

private theorem headProjection_apply (k : ℕ) (x : Space n) :
    headProjection M k x = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
      inner ℝ (rightSingularBasis M i) x • rightSingularBasis M i := by
  simp [headProjection, LinearMap.sum_apply]

/-- The matrix obtained by retaining the first `k` right singular components (basis-dependent when
singular values repeat, with basis-independent approximation errors). -/
def truncatedSVD (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  toEuclideanLin.symm ((toEuclideanLin M).comp (headProjection M k))

/-- The truncated matrix acts by summing the retained components. -/
theorem toEuclideanLin_truncatedSVD_apply (k : ℕ) (x : Space n) :
    toEuclideanLin (truncatedSVD M k) x = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
      inner ℝ (rightSingularBasis M i) x • toEuclideanLin M (rightSingularBasis M i) := by
  simp [truncatedSVD, headProjection_apply]

/-- On a right singular vector the residual vanishes below the cutoff and agrees with `M` at or above it. -/
theorem toEuclideanLin_sub_truncatedSVD_rightSingularBasis (k : ℕ) (i : Fin n) :
    toEuclideanLin (M - truncatedSVD M k) (rightSingularBasis M i) =
      if i.val < k then 0 else toEuclideanLin M (rightSingularBasis M i) := by
  by_cases hi : i.val < k <;>
    simp [toEuclideanLin_truncatedSVD_apply, OrthonormalBasis.inner_eq_ite, ite_smul, hi]

/-- At most `k` independent image directions survive truncation. -/
theorem rank_truncatedSVD_le (k : ℕ) : (truncatedSVD M k).rank ≤ k := by
  let s := Finset.univ.filter (fun i : Fin n => i.val < k)
  have h : LinearMap.range (toEuclideanLin (truncatedSVD M k)) ≤
      (singularSpan M s).map (toEuclideanLin M) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨headProjection M k x, ?_, by simp [truncatedSVD]⟩
    rw [headProjection_apply]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)
  calc
    (truncatedSVD M k).rank = finrank ℝ (LinearMap.range (toEuclideanLin (truncatedSVD M k))) :=
      rank_eq_finrank_range _
    _ ≤ finrank ℝ ((singularSpan M s).map (toEuclideanLin M)) := Submodule.finrank_mono h
    _ ≤ finrank ℝ (singularSpan M s) := Submodule.finrank_map_le _ _
    _ = s.card := finrank_singularSpan M s
    _ = min n k := Fin.card_filter_val_lt
    _ ≤ k := min_le_right _ _

private theorem inner_headProjection (k : ℕ) (x : Space n) (i : Fin n) :
    inner ℝ (rightSingularBasis M i) (headProjection M k x) =
      if i.val < k then inner ℝ (rightSingularBasis M i) x else 0 := by
  simp [headProjection_apply, inner_sum, real_inner_smul_right, OrthonormalBasis.inner_eq_ite,
    mul_ite]

/-- The residual operator norm is the first omitted singular value. -/
theorem opNorm_sub_truncatedSVD {k : ℕ} (hk : k < n) :
    ‖(toEuclideanLin (M - truncatedSVD M k)).toContinuousLinearMap‖ = singularValue M ⟨k, hk⟩ := by
  let j : Fin n := ⟨k, hk⟩
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (singularValue_nonneg M j)
    intro x
    change ‖toEuclideanLin (M - truncatedSVD M k) x‖ ≤ _
    have h : toEuclideanLin (M - truncatedSVD M k) x = toEuclideanLin M (x - headProjection M k x) := by
      simp [truncatedSVD]
    rw [h]
    apply le_of_sq_le_sq _ (mul_nonneg (singularValue_nonneg M j) (norm_nonneg _))
    rw [norm_sq_apply_eq_sum, mul_pow, ← sum_coordinates_sq M, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [inner_sub_right, inner_headProjection]
    by_cases hi : i.val < k
    · simpa [hi] using mul_nonneg (sq_nonneg (singularValue M j))
        (sq_nonneg (inner ℝ (rightSingularBasis M i) x))
    · simp only [hi, ↓reduceIte, sub_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (singularValue_nonneg M i)
        (singularValue_antitone M (show j ≤ i from Nat.le_of_not_gt hi)) 2) (sq_nonneg _)
  · have h := (toEuclideanLin (M - truncatedSVD M k)).toContinuousLinearMap.le_opNorm
      (rightSingularBasis M j)
    simpa only [LinearMap.coe_toContinuousLinearMap',
      toEuclideanLin_sub_truncatedSVD_rightSingularBasis, j, lt_irrefl, ↓reduceIte,
      norm_apply_rightSingularBasis, OrthonormalBasis.norm_eq_one, mul_one] using h

/-- Once every right singular vector is retained, the residual is zero. -/
theorem sub_truncatedSVD_eq_zero_of_le {k : ℕ} (hk : n ≤ k) : M - truncatedSVD M k = 0 := by
  apply toEuclideanLin.injective
  apply (rightSingularBasis M).toBasis.ext
  intro i
  simpa only [OrthonormalBasis.coe_toBasis, map_zero, LinearMap.zero_apply] using
    (toEuclideanLin_sub_truncatedSVD_rightSingularBasis M k i).trans (by simp [i.isLt.trans_le hk])

/-- The squared Frobenius error is exactly the sum of the discarded squared singular values. -/
theorem frobeniusNormSq_sub_truncatedSVD (k : ℕ) :
    frobeniusNormSq (M - truncatedSVD M k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), singularValue M i ^ 2 := by
  rw [frobeniusNormSq_eq_sum_norm_sq_orthonormalBasis _ (rightSingularBasis M), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [toEuclideanLin_sub_truncatedSVD_rightSingularBasis]
  by_cases hi : i.val < k <;> simp [hi, show k ≤ i.val ↔ ¬ i.val < k from not_lt.symm,
    norm_apply_rightSingularBasis]

/-! ## One-sided interlacing and the Eckart–Young–Mirsky bounds -/

private theorem coordinate_zero_of_notMem {s : Finset (Fin n)} {x : Space n}
    (hx : x ∈ singularSpan M s) {i : Fin n} (hi : i ∉ s) :
    inner ℝ (rightSingularBasis M i) x = 0 := by
  let u := rightSingularBasis M
  have hs := (u.toBasis.mem_span_image (s := (s : Set (Fin n)))).mp hx
  rw [← u.repr_apply_apply, ← u.coe_toBasis_repr_apply]
  exact not_ne_iff.mp fun h => hi (hs (Finsupp.mem_support_iff.mpr h))

private theorem head_bound (j : Fin n) {x : Space n} (hx : x ∈ singularSpan M (Finset.Iic j)) :
    singularValue M j ^ 2 * ‖x‖ ^ 2 ≤ ‖toEuclideanLin M x‖ ^ 2 := by
  rw [norm_sq_apply_eq_sum, ← sum_coordinates_sq M, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Finset.Iic j
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (singularValue_nonneg M j)
      (singularValue_antitone M (Finset.mem_Iic.mp hi)) 2) (sq_nonneg _)
  · simp [coordinate_zero_of_notMem M hx hi]

private theorem tail_bound (j : Fin n) {x : Space n} (hx : x ∈ singularSpan M (Finset.Ici j)) :
    ‖toEuclideanLin M x‖ ^ 2 ≤ singularValue M j ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sq_apply_eq_sum, ← sum_coordinates_sq M, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Finset.Ici j
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (singularValue_nonneg M i)
      (singularValue_antitone M (Finset.mem_Ici.mp hi)) 2) (sq_nonneg _)
  · simp [coordinate_zero_of_notMem M hx hi]

private theorem intersection_dimension (U V : Submodule ℝ (Space n)) :
    finrank ℝ U + finrank ℝ V ≤ n + finrank ℝ (U ⊓ V : Submodule ℝ (Space n)) := by
  rw [← U.finrank_sup_add_finrank_inf_eq V]
  exact Nat.add_le_add_right ((U ⊔ V).finrank_le.trans_eq finrank_euclideanSpace_fin) _

variable (B : Matrix (Fin m) (Fin n) ℝ)

/-- One-sided Weyl / singular-value interlacing bound: a perturbation of rank at most `k` shifts
singular-value indices downward by at most `k`. -/
theorem singularValue_le_singularValue_sub_of_rank_le {k : ℕ} (hB : B.rank ≤ k)
    (j : Fin n) (hkj : k + j.val < n) :
    singularValue M ⟨k + j.val, hkj⟩ ≤ singularValue (M - B) j := by
  let t : Fin n := ⟨k + j.val, hkj⟩
  let U := singularSpan M (Finset.Iic t)
  let V := singularSpan (M - B) (Finset.Ici j)
  let W := LinearMap.ker (toEuclideanLin B)
  have hu : finrank ℝ U = k + j.val + 1 := (finrank_singularSpan M _).trans (Fin.card_Iic t)
  have hv : finrank ℝ V = n - j.val := (finrank_singularSpan (M - B) _).trans (Fin.card_Ici j)
  have hw : B.rank + finrank ℝ W = n := by
    rw [rank_eq_finrank_range, LinearMap.finrank_range_add_finrank_ker, finrank_euclideanSpace_fin]
  -- The three codimensions sum to at most n - 1.
  have hne : (W ⊓ V) ⊓ U ≠ ⊥ := by
    intro h
    have h₁ := intersection_dimension W V
    have h₂ := intersection_dimension (W ⊓ V) U
    rw [h, finrank_bot] at h₂
    omega
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hBx : toEuclideanLin B x = 0 := hx.1.1
  have hMx : toEuclideanLin (M - B) x = toEuclideanLin M x := by simp [hBx]
  have hl := head_bound M t hx.2
  have hr := tail_bound (M - B) j hx.1.2
  rw [hMx] at hr
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (hl.trans hr) (sq_pos_of_pos (norm_pos_iff.mpr hx₀)))
    (singularValue_nonneg (M - B) j)

/-- A unit vector witnesses the spectral lower bound for any rank-`≤ k` approximant. -/
theorem eckart_young_spectral_unit_witness {k : ℕ} (hB : B.rank ≤ k) (hk : k < n) :
    ∃ x : Space n, ‖x‖ = 1 ∧ singularValue M ⟨k, hk⟩ ≤ ‖toEuclideanLin (M - B) x‖ := by
  let j : Fin n := ⟨0, Nat.zero_lt_of_lt hk⟩
  refine ⟨rightSingularBasis (M - B) j, (rightSingularBasis (M - B)).norm_eq_one _, ?_⟩
  rw [norm_apply_rightSingularBasis]
  exact singularValue_le_singularValue_sub_of_rank_le M B hB j hk

/-- Every rank-`≤ k` approximation has spectral error at least the first omitted singular value. -/
theorem eckart_young_spectral {k : ℕ} (hB : B.rank ≤ k) (hk : k < n) :
    singularValue M ⟨k, hk⟩ ≤ ‖(toEuclideanLin (M - B)).toContinuousLinearMap‖ := by
  rw [opNorm_eq_singularValue_zero _ (Nat.zero_lt_of_lt hk)]
  exact singularValue_le_singularValue_sub_of_rank_le M B hB ⟨0, Nat.zero_lt_of_lt hk⟩ hk

/-- Truncated SVD minimizes the spectral approximation error. -/
theorem eckart_young_spectral_optimal (k : ℕ) (hB : B.rank ≤ k) :
    ‖(toEuclideanLin (M - truncatedSVD M k)).toContinuousLinearMap‖ ≤
      ‖(toEuclideanLin (M - B)).toContinuousLinearMap‖ := by
  by_cases hk : k < n
  · rw [opNorm_sub_truncatedSVD M hk]
    exact eckart_young_spectral M B hB hk
  · rw [sub_truncatedSVD_eq_zero_of_le M (Nat.le_of_not_gt hk)]
    simp

/-- The discarded squared singular values bound every rank-`≤ k` squared Frobenius error. -/
theorem eckart_young_frobenius_sq (k : ℕ) (hB : B.rank ≤ k) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), singularValue M i ^ 2 ≤
      frobeniusNormSq (M - B) := by
  rw [frobeniusNormSq_eq_sum_singularValue_sq]
  let shift (i : Fin n) : Fin n := ⟨i.val - k, (Nat.sub_le _ _).trans_lt i.isLt⟩
  apply Finset.sum_le_sum_of_injOn shift _ (Finset.subset_univ _) _ (fun i _ _ => sq_nonneg _)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have he : a.val - k = b.val - k := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro i hi
    have hik := (Finset.mem_filter.mp hi).2
    have he : k + (shift i).val = i.val := by
      dsimp [shift]
      omega
    have h := singularValue_le_singularValue_sub_of_rank_le M B hB (shift i) (he ▸ i.isLt)
    rw [show (⟨k + (shift i).val, _⟩ : Fin n) = i from Fin.ext he] at h
    exact pow_le_pow_left₀ (singularValue_nonneg M i) h 2

/-- The Euclidean norm of the discarded singular values bounds the Frobenius error. -/
theorem eckart_young_frobenius (k : ℕ) (hB : B.rank ≤ k) :
    Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), singularValue M i ^ 2) ≤
      frobeniusNorm (M - B) :=
  Real.sqrt_le_sqrt (eckart_young_frobenius_sq M B k hB)

/-- Truncated SVD minimizes squared Frobenius error. -/
theorem eckart_young_frobenius_sq_optimal (k : ℕ) (hB : B.rank ≤ k) :
    frobeniusNormSq (M - truncatedSVD M k) ≤ frobeniusNormSq (M - B) := by
  rw [frobeniusNormSq_sub_truncatedSVD]
  exact eckart_young_frobenius_sq M B k hB

/-- Truncated SVD minimizes Frobenius error. -/
theorem eckart_young_frobenius_optimal (k : ℕ) (hB : B.rank ≤ k) :
    frobeniusNorm (M - truncatedSVD M k) ≤ frobeniusNorm (M - B) :=
  Real.sqrt_le_sqrt (eckart_young_frobenius_sq_optimal M B k hB)

end EckartYoungSVD
