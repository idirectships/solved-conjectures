import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-! # Determinant inequalities for real matrices

Classical determinant inequalities for finite real matrices (`Matrix (Fin n) (Fin n) ℝ`):

- **Determinant–trace AM-GM** (`psd_det_le_trace_div_pow`):
  `det A ≤ (trace A / n) ^ n` for positive semidefinite `A`.
- **Hadamard's inequality** (`psd_hadamard_det_le_prod_diag`,
  `hadamard_det_sq_le_prod_row_norm_sq`, `hadamard_det_sq_le_prod_col_norm_sq`):
  `det A ≤ ∏ i, A i i` for PSD `A`, and `(det M)^2 ≤ ∏ i, ∑ j, (M i j)^2`
  (and column analogue) for arbitrary real matrices `M`.
- **Hadamard's maximal determinant bound** (`hadamard_maximal_det_sq`,
  `hadamard_maximal_det_abs`): for real matrices with entries satisfying `|M i j| ≤ 1`
  (in particular `±1` matrices), `(det M)^2 ≤ n^n` and `|det M| ≤ n^(n / 2)`.
- **Determinant monotonicity** (`det_le_det_add_of_posSemidef`):
  `det X ≤ det (X + Z)` for PSD `X` and `Z`.
- **Schur complement & Fischer's inequality** (`schurComplement_posSemidef`,
  `det_fromBlocks_eq_det_mul_schur`, `fischer_inequality_posDef`, `fischer_inequality`):
  for a PSD symmetric block matrix `fromBlocks A B Bᵀ C`, `det (fromBlocks A B Bᵀ C) ≤ det A * det C`.

### Scope
- Formalized for finite real matrices (`ℝ`) indexed by `Fin n` (complex Hermitian matrices are not
  covered here).
- Fischer's inequality is proved for the leading `fromBlocks A B Bᵀ C` partition; arbitrary
  principal-submatrix partitions follow by permutation (not formalized here).
- Equality cases (such as constructing Hadamard matrices attaining the maximal determinant bound)
  are not formalized.
-/

noncomputable section

open Matrix

namespace HadamardFischer

variable {n : ℕ}

/-- The determinant of a real positive semidefinite matrix is nonnegative. -/
theorem psd_det_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    0 ≤ A.det :=
  hA.det_nonneg

/-- Determinant–trace AM-GM inequality: for a real PSD `n × n` matrix `A`,
`det A ≤ (trace A / n) ^ n`. -/
theorem psd_det_le_trace_div_pow (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    A.det ≤ (A.trace / (n : ℝ)) ^ n := by
  rw [hA.1.det_eq_prod_eigenvalues, hA.1.trace_eq_sum_eigenvalues]
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmean := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n => (n : ℝ)⁻¹) hA.1.eigenvalues
    (fun _ _ => by positivity) (by simp [hn']) (fun i _ => hA.eigenvalues_nonneg i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hA.eigenvalues_nonneg i),
    ← Finset.mul_sum] at hmean
  have hprod := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hA.eigenvalues_nonneg i)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hmean n
  rw [Real.rpow_inv_natCast_pow hprod hn] at h
  simpa [div_eq_inv_mul] using h

/-- If a diagonal entry of a real PSD matrix vanishes, then its entire row vanishes. -/
theorem psd_row_eq_zero_of_diag_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) {i : Fin n} (hi : A i i = 0) : ∀ j, A i j = 0 := by
  intro j
  have hsym : A j i = A i j := by simpa using hA.1.apply i j
  -- The quadratic coefficient vanishes, so positivity for every t forces zero slope.
  have hlin (t : ℝ) : 0 ≤ 2 * t * A i j + A j j := by
    have h := hA.dotProduct_mulVec_nonneg (t • Pi.single i 1 + Pi.single j 1)
    simp [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, single_dotProduct, hi, hsym] at h
    linarith
  by_contra hij
  have h := hlin (-(A j j + 1) / (2 * A i j))
  field_simp [hij] at h
  linarith

private lemma inv_sqrt_mul_self_mul_inv_sqrt {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ * a * (Real.sqrt a)⁻¹ = 1 := by
  field_simp [(Real.sqrt_pos.2 ha).ne']
  nlinarith [Real.sq_sqrt ha.le]

/-- Hadamard's inequality for real PSD matrices: `det A ≤ ∏ i, A i i`. -/
theorem psd_hadamard_det_le_prod_diag (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    A.det ≤ ∏ i, A i i := by
  by_cases hz : ∃ i, A i i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [det_eq_zero_of_row_eq_zero i (psd_row_eq_zero_of_diag_eq_zero A hA hi)]
    exact Finset.prod_nonneg fun _ _ => hA.diag_nonneg
  have hp (i : Fin n) : 0 < A i i :=
    lt_of_le_of_ne' hA.diag_nonneg (fun h => hz ⟨i, h⟩)
  let D := diagonal fun i => (Real.sqrt (A i i))⁻¹
  let B := D * A * D
  have hB : B.PosSemidef := by
    simpa [B, D] using hA.conjTranspose_mul_mul_same D
  have hdiag (i : Fin n) : B i i = 1 := by
    simpa [B, D, mul_diagonal, diagonal_mul] using inv_sqrt_mul_self_mul_inv_sqrt (hp i)
  have htrace : B.trace = n := by simp [Matrix.trace, hdiag, Matrix.diag]
  have hdet : B.det ≤ 1 := by
    have h := psd_det_le_trace_div_pow B hB
    rw [htrace] at h
    by_cases hn : n = 0
    · simp [hn, B, D]
    · simpa [Nat.cast_ne_zero.mpr hn] using h
  have hscale : D.det * (∏ i, A i i) * D.det = 1 := by
    simp only [D, det_diagonal, ← Finset.prod_mul_distrib]
    simp [fun i => inv_sqrt_mul_self_mul_inv_sqrt (hp i)]
  have hD : 0 < D.det := by
    simp only [D, det_diagonal]
    exact Finset.prod_pos fun i _ => inv_pos.mpr (Real.sqrt_pos.mpr (hp i))
  change (D * A * D).det ≤ 1 at hdet
  rw [det_mul, det_mul, ← hscale] at hdet
  exact (mul_le_mul_iff_right₀ hD).mp ((mul_le_mul_iff_left₀ hD).mp hdet)

/-- Hadamard's inequality (row form) for an arbitrary real `n × n` matrix `M`:
`(det M)^2 ≤ ∏ i, ∑ j, (M i j)^2`. -/
theorem hadamard_det_sq_le_prod_row_norm_sq (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ^ 2 ≤ ∏ i, ∑ j, (M i j) ^ 2 := by
  simpa [det_mul, mul_apply, pow_two] using
    psd_hadamard_det_le_prod_diag (M * Mᴴ) (posSemidef_self_mul_conjTranspose M)

/-- Hadamard's inequality (column form) for an arbitrary real `n × n` matrix `M`:
`(det M)^2 ≤ ∏ j, ∑ i, (M i j)^2`. -/
theorem hadamard_det_sq_le_prod_col_norm_sq (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ^ 2 ≤ ∏ j, ∑ i, (M i j) ^ 2 := by
  simpa using hadamard_det_sq_le_prod_row_norm_sq Mᵀ

/-- Hadamard's maximal determinant bound (squared form): if every entry of a real `n × n`
matrix `M` satisfies `|M i j| ≤ 1` (in particular, `±1` matrices), then `(det M)^2 ≤ n^n`. -/
theorem hadamard_maximal_det_sq (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, |M i j| ≤ 1) :
    M.det ^ 2 ≤ (n : ℝ) ^ n := by
  refine (hadamard_det_sq_le_prod_row_norm_sq M).trans ?_
  calc
    ∏ i, ∑ j, (M i j) ^ 2 ≤ ∏ _ : Fin n, (n : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      intro i _
      calc
        ∑ j, (M i j) ^ 2 ≤ ∑ _ : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          simpa using pow_le_pow_left₀ (abs_nonneg (M i j)) (hM i j) 2
        _ = n := by simp
    _ = _ := by simp

/-- Hadamard's maximal determinant bound (absolute-value form): if every entry of a real `n × n`
matrix `M` satisfies `|M i j| ≤ 1`, then `|det M| ≤ n^(n / 2)`. -/
theorem hadamard_maximal_det_abs (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  calc
    |M.det| ≤ Real.sqrt ((n : ℝ) ^ n) := Real.abs_le_sqrt (hadamard_maximal_det_sq M hM)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
      congr 1
      ring

private lemma one_le_det_one_add (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.PosSemidef) :
    1 ≤ (1 + E).det := by
  let U := hE.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  have hdiag : E = φ (diagonal hE.1.eigenvalues) := hE.1.spectral_theorem
  have hconj (T : Matrix (Fin n) (Fin n) ℝ) : (φ T).det = T.det := by
    change ((U : Matrix (Fin n) (Fin n) ℝ) * T * (star U : Matrix _ _ ℝ)).det = T.det
    rw [det_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]
  have hadd : 1 + E = φ (diagonal (fun i => 1 + hE.1.eigenvalues i)) := by
    rw [← diagonal_add, diagonal_one, map_add, map_one, ← hdiag]
  rw [hadd, hconj, det_diagonal]
  exact Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hE.eigenvalues_nonneg i)

/-- Determinant monotonicity under PSD addition: `det X ≤ det (X + Z)` for real PSD `X` and `Z`. -/
theorem det_le_det_add_of_posSemidef (X Z : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.PosSemidef) (hZ : Z.PosSemidef) : X.det ≤ (X + Z).det := by
  by_cases hx : X.det = 0
  · rw [hx]
    exact (hX.add hZ).det_nonneg
  have hp := (hX.posDef_iff_det_ne_zero.mpr hx).eigenvalues_pos
  let U : Matrix (Fin n) (Fin n) ℝ := hX.1.eigenvectorUnitary
  let D := diagonal fun i => (Real.sqrt (hX.1.eigenvalues i))⁻¹
  let W := U * D
  have heig : Uᴴ * X * U = diagonal hX.1.eigenvalues :=
    hX.1.conjStarAlgAut_star_eigenvectorUnitary
  have hnorm : Wᴴ * X * W = 1 := by
    calc
      Wᴴ * X * W = D * (Uᴴ * X * U) * D := by
        simp [W, D, Matrix.mul_assoc]
      _ = 1 := by
        rw [heig]
        simp [D, diagonal_mul_diagonal, fun i => inv_sqrt_mul_self_mul_inv_sqrt (hp i)]
  have hle : (Wᴴ * X * W).det ≤ (Wᴴ * (X + Z) * W).det := by
    rw [Matrix.mul_add, Matrix.add_mul, hnorm, det_one]
    exact one_le_det_one_add _ (hZ.conjTranspose_mul_mul_same W)
  have hdet := congrArg Matrix.det hnorm
  simp only [det_mul, det_conjTranspose, star_trivial, det_one] at hdet hle
  have hW : 0 < W.det ^ 2 := sq_pos_of_ne_zero fun h => by simp [h] at hdet
  apply (mul_le_mul_iff_right₀ hW).mp
  simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using hle

section Blocks

variable {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
  (C : Matrix (Fin k) (Fin k) ℝ)

/-- The Schur complement `C - Bᵀ A⁻¹ B` of a PSD block matrix `fromBlocks A B Bᵀ C` with
positive definite leading block `A` is positive semidefinite. -/
theorem schurComplement_posSemidef (h : (fromBlocks A B Bᵀ C).PosSemidef) (hA : A.PosDef) :
    (C - Bᵀ * A⁻¹ * B).PosSemidef := by
  let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  exact (PosDef.fromBlocks₁₁ B C hA).mp h

/-- Schur determinant factorization for a symmetric block matrix with positive definite leading
block `A`: `det (fromBlocks A B Bᵀ C) = det A * det (C - Bᵀ A⁻¹ B)`. -/
theorem det_fromBlocks_eq_det_mul_schur (hA : A.PosDef) :
    (fromBlocks A B Bᵀ C).det = A.det * (C - Bᵀ * A⁻¹ * B).det := by
  let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  simpa only [invOf_eq_nonsing_inv] using det_fromBlocks₁₁ A B Bᵀ C

/-- Fischer's inequality for a real PSD block matrix `fromBlocks A B Bᵀ C` with positive definite
leading block `A`: `det (fromBlocks A B Bᵀ C) ≤ det A * det C`. -/
theorem fischer_inequality_posDef (h : (fromBlocks A B Bᵀ C).PosSemidef) (hA : A.PosDef) :
    (fromBlocks A B Bᵀ C).det ≤ A.det * C.det := by
  rw [det_fromBlocks_eq_det_mul_schur A B C hA]
  apply mul_le_mul_of_nonneg_left _ hA.det_pos.le
  have hS := schurComplement_posSemidef A B C h hA
  have hQ : (Bᵀ * A⁻¹ * B).PosSemidef := hA.posSemidef.inv.conjTranspose_mul_mul_same B
  simpa only [sub_add_cancel] using det_le_det_add_of_posSemidef _ _ hS hQ

/-- Fischer's inequality for a general real PSD block matrix `fromBlocks A B Bᵀ C` (allowing
singular `A`): `det (fromBlocks A B Bᵀ C) ≤ det A * det C`. -/
theorem fischer_inequality (h : (fromBlocks A B Bᵀ C).PosSemidef) :
    (fromBlocks A B Bᵀ C).det ≤ A.det * C.det := by
  have hA : A.PosSemidef := h.submatrix Sum.inl
  by_cases ha : A.det = 0
  · obtain ⟨x, hx, hAx⟩ := exists_mulVec_eq_zero_iff.mpr ha
    let y := Sum.elim x (0 : Fin k → ℝ)
    have hy : y ≠ 0 := fun heq => hx (funext fun i => congrFun heq (Sum.inl i))
    -- The extended vector has zero quadratic form, hence lies in the block matrix kernel.
    have hzero : (fromBlocks A B Bᵀ C).det = 0 := by
      apply exists_mulVec_eq_zero_iff.mp
      refine ⟨y, hy, h.dotProduct_mulVec_zero_iff.mp ?_⟩
      simp [y, fromBlocks_mulVec, sumElim_dotProduct_sumElim, hAx]
    rw [hzero, ha, zero_mul]
  · exact fischer_inequality_posDef A B C h (hA.posDef_iff_det_ne_zero.mpr ha)

end Blocks

end HadamardFischer
