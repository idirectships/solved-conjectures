import LewComplement

open LewScissorsAndBookCovers
open Matrix hiding gram

namespace LewLab9
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Projector centered by its average diagonal entry. -/
noncomputable def centerProjector (P : Matrix ι ι ℝ) :=
  P - (P.trace / (Fintype.card ι : ℝ)) • 1

theorem centered_projector_trace (P : Matrix ι ι ℝ) : (centerProjector P).trace = 0 := by
  by_cases hm : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp hm
    simp [Matrix.trace]
  · simp [centerProjector, hm]

theorem centered_projector_norm (P : Matrix ι ι ℝ) (symm : Pᵀ = P) (idem : P * P = P) :
    ((centerProjector P)ᵀ * centerProjector P).trace =
      P.trace * (1 - P.trace / (Fintype.card ι : ℝ)) := by
  simp only [centerProjector, transpose_sub, transpose_smul, transpose_one, symm, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, idem,
    trace_sub, trace_smul, trace_one, smul_eq_mul]
  by_cases h : (Fintype.card ι : ℝ) = 0
  · simp [h]
  · simp [h]
    field_simp

/-- The trace pairing with the centered Gram is independent of the scalar part of the test. -/
theorem centered_projector_pairing {n r : ℕ} (F : Finset (KSub n (r+1))) (P : Matrix F F ℝ) :
    (centerProjector P * (gram F - ((r+1 : ℕ) : ℝ) • 1)).trace =
      (P * gram F).trace - ((r+1 : ℕ) : ℝ) * P.trace := by
  have traceless : (gram F - ((r+1 : ℕ) : ℝ) • 1).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [Matrix.diag,gram_diag]
  rw [centerProjector, Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      traceless, smul_zero, sub_zero, Matrix.mul_sub, trace_sub, Matrix.mul_smul,
      Matrix.mul_one, trace_smul, smul_eq_mul]

theorem complement_projector_trace {n r s : ℕ} (h : (r+1)+(s+1) = n)
    (F : Finset (KSub n (r+1))) (P : Matrix F F ℝ) :
    (P * gram F).trace = (n : ℝ)*P.trace - (F.card : ℝ)*(s+1) +
      ((1-P)*signedDualGram h F).trace := by
  have gs : (gram F).trace = (F.card : ℝ)*(r+1) := by
    simp [Matrix.trace, Matrix.diag, gram_diag, mul_add]
  have dual := congrArg Matrix.trace (facet_complementation h F)
  simp only [trace_add, gs, trace_smul, trace_one, Fintype.card_coe, smul_eq_mul] at dual
  have paired := congrArg (fun A => (P*A).trace) (facet_complementation h F)
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, smul_eq_mul] at paired
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
  have dim : (r : ℝ)+1+(s+1) = n := by exact_mod_cast h
  nlinarith only [dual, paired, congrArg (fun t : ℝ => t * F.card) dim]

end LewLab9
