import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Spectral localization by rows, columns, and pairs of rows

Classical eigenvalue localization and matrix-norm bounds for finite-dimensional matrices:
1. Gershgorin's disc theorem (row and column forms over `ℂ`, plus real and real-symmetric forms).
2. Levy–Desplanques nonsingularity for strictly diagonally dominant matrices and positive
   definiteness for real symmetric strictly diagonally dominant matrices with positive diagonal.
3. Brauer's Ovals of Cassini (row and column forms) and inclusion in the union of Gershgorin discs.
4. Per-eigenvalue modulus bounds by the matrix `∞`-norm, `1`-norm, and Frobenius norm.

## Scope notes
- Column-form eigenvector theorems take a left eigenvector (`Aᵀ.mulVec v = lam • v`); determinant
  forms reduce to `Aᵀ` via `Matrix.det_transpose`.
- Brauer's Ovals of Cassini require `2 ≤ Fintype.card n` so that a distinct index pair `i ≠ j`
  exists.
- Real symmetric results are stated using `A.IsHermitian` over `ℝ` (equivalent to `Aᵀ = A`).
- For empty `n`, the eigenvector (`v ≠ 0`) and determinant (`(A - lam • 1).det = 0`) hypotheses
  are uninhabited, so those theorems hold vacuously; `infNorm` and `oneNorm` require `[Nonempty n]`.
- The `spectral_radius_*` theorems bound `‖lam‖` (or `‖lam‖ ^ 2`) for every eigenvalue `lam`
  directly and do not reference Mathlib's `spectralRadius`.
-/

noncomputable section

namespace GershgorinSpectralCore

open Matrix
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Off-diagonal `ℓ¹` radius of row `i` of a complex matrix `A`. -/
def rowRadius (A : Matrix n n ℂ) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- Off-diagonal `ℓ¹` radius of column `j` of a complex matrix `A`. -/
def colRadius (A : Matrix n n ℂ) (j : n) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, ‖A i j‖

/-- Off-diagonal `ℓ¹` radius of row `i` of a real matrix `A`. -/
def realRowRadius (A : Matrix n n ℝ) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |A i j|

private theorem rowRadius_nonneg (A : Matrix n n ℂ) (i : n) : 0 ≤ rowRadius A i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem eigenvector_of_det (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) :
    ∃ v : n → ℂ, v ≠ 0 ∧ A.mulVec v = lam • v := by
  obtain ⟨v, hv, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at heq
  exact ⟨v, hv, heq⟩

private theorem transpose_det (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) :
    (Aᵀ - lam • (1 : Matrix n n ℂ)).det = 0 := by
  simpa only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] using
    ((A - lam • (1 : Matrix n n ℂ)).det_transpose.trans h)

private theorem row_bound {K : Type*} [NormedField K]
    (A : Matrix n n K) (lam : K) (v : n → K) (hv : v ≠ 0)
    (hAv : A.mulVec v = lam • v) :
    ∃ i, ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  have hvec : Module.End.HasEigenvector (Matrix.toLin' A) lam v :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by rwa [Matrix.toLin'_apply]), hv⟩
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_of_hasEigenvector hvec)
  exact ⟨i, mem_closedBall_iff_norm.mp hi⟩

/-- Gershgorin's row disc theorem for a complex eigenpair `(lam, v)` (`A v = lam v`, `v ≠ 0`). -/
theorem gershgorin_row_eigenvector (A : Matrix n n ℂ) (lam : ℂ) (v : n → ℂ)
    (hv : v ≠ 0) (hAv : A.mulVec v = lam • v) :
    ∃ i, ‖lam - A i i‖ ≤ rowRadius A i :=
  row_bound A lam v hv hAv

/-- Gershgorin's column disc theorem for a complex left eigenpair (`Aᵀ v = lam v`, `v ≠ 0`). -/
theorem gershgorin_col_eigenvector (A : Matrix n n ℂ) (lam : ℂ) (v : n → ℂ)
    (hv : v ≠ 0) (hAv : Aᵀ.mulVec v = lam • v) :
    ∃ j, ‖lam - A j j‖ ≤ colRadius A j :=
  gershgorin_row_eigenvector Aᵀ lam v hv hAv

/-- Gershgorin's row disc theorem from the characteristic equation `det (A - lam I) = 0`. -/
theorem gershgorin_row_det (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) :
    ∃ i, ‖lam - A i i‖ ≤ rowRadius A i := by
  obtain ⟨v, hv, hAv⟩ := eigenvector_of_det A lam h
  exact gershgorin_row_eigenvector A lam v hv hAv

/-- Gershgorin's column disc theorem from the characteristic equation `det (A - lam I) = 0`. -/
theorem gershgorin_col_det (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) :
    ∃ j, ‖lam - A j j‖ ≤ colRadius A j :=
  gershgorin_row_det Aᵀ lam (transpose_det A lam h)

/-- Gershgorin's row interval bound for a real eigenpair `(lam, v)` (`A v = lam v`, `v ≠ 0`). -/
theorem gershgorin_real_eigenvector (A : Matrix n n ℝ) (lam : ℝ) (v : n → ℝ)
    (hv : v ≠ 0) (hAv : A.mulVec v = lam • v) :
    ∃ i, lam ∈ Set.Icc (A i i - realRowRadius A i) (A i i + realRowRadius A i) := by
  obtain ⟨i, hi⟩ := row_bound A lam v hv hAv
  have hb : |lam - A i i| ≤ realRowRadius A i := by
    simpa only [realRowRadius, Real.norm_eq_abs] using hi
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  exact ⟨i, by constructor <;> linarith⟩

/-- Every spectral-theorem eigenvalue of a real symmetric (`IsHermitian`) matrix lies in a real
Gershgorin row interval. -/
theorem gershgorin_real_symmetric_eigenvalues (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (k : n) :
    ∃ i, hA.eigenvalues k ∈ Set.Icc (A i i - realRowRadius A i) (A i i + realRowRadius A i) :=
  gershgorin_real_eigenvector A (hA.eigenvalues k) (hA.eigenvectorBasis k)
    ((WithLp.ofLp_eq_zero 2).ne.mpr (hA.eigenvectorBasis.orthonormal.ne_zero k))
    (hA.mulVec_eigenvectorBasis k)

/-! ## Strict diagonal dominance -/

/-- `A` is strictly row diagonally dominant if every row's off-diagonal sum is strictly less than
`‖A i i‖`. -/
def StrictlyRowDiagDominant (A : Matrix n n ℂ) : Prop :=
  ∀ i, rowRadius A i < ‖A i i‖

/-- `A` is strictly column diagonally dominant if every column's off-diagonal sum is strictly less
than `‖A j j‖`. -/
def StrictlyColDiagDominant (A : Matrix n n ℂ) : Prop :=
  ∀ j, colRadius A j < ‖A j j‖

/-- Levy–Desplanques (kernel form): a strictly row diagonally dominant matrix has trivial kernel
(`A v ≠ 0` for all `v ≠ 0`). -/
theorem levy_desplanques_no_zero_eigenvalue (A : Matrix n n ℂ) (hdom : StrictlyRowDiagDominant A)
    (v : n → ℂ) (hv : v ≠ 0) : A.mulVec v ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := gershgorin_row_eigenvector A 0 v hv (h.trans (zero_smul ℂ v).symm)
  exact (hdom i).not_ge (by simpa only [zero_sub, norm_neg] using hi)

/-- Levy–Desplanques (determinant form): a strictly row diagonally dominant matrix has nonzero
determinant. -/
theorem levy_desplanques_det_ne_zero (A : Matrix n n ℂ) (hdom : StrictlyRowDiagDominant A) :
    A.det ≠ 0 :=
  det_ne_zero_of_sum_row_lt_diag hdom

/-- Levy–Desplanques (invertibility): a strictly row diagonally dominant matrix is a unit. -/
theorem levy_desplanques_isUnit (A : Matrix n n ℂ) (hdom : StrictlyRowDiagDominant A) :
    IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (levy_desplanques_det_ne_zero A hdom))

/-- Levy–Desplanques (column form): a strictly column diagonally dominant matrix has nonzero
determinant and is a unit. -/
theorem levy_desplanques_col_isUnit (A : Matrix n n ℂ) (hdom : StrictlyColDiagDominant A) :
    A.det ≠ 0 ∧ IsUnit A := by
  have hd : A.det ≠ 0 := det_ne_zero_of_sum_col_lt_diag hdom
  exact ⟨hd, A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)⟩

/-- Every eigenvalue of a real symmetric (`IsHermitian`) matrix with `realRowRadius A i < A i i`
is strictly positive. -/
theorem real_symm_sdd_eigenvalues_pos (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hdom : ∀ i, realRowRadius A i < A i i) (k : n) : 0 < hA.eigenvalues k := by
  obtain ⟨i, hi⟩ := gershgorin_real_symmetric_eigenvalues A hA k
  exact (sub_pos.mpr (hdom i)).trans_le hi.1

/-- A real symmetric (`IsHermitian`) matrix with `realRowRadius A i < A i i` is positive
definite. -/
theorem real_symm_sdd_posDef (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hdom : ∀ i, realRowRadius A i < A i i) : A.PosDef :=
  hA.posDef_iff_eigenvalues_pos.mpr (real_symm_sdd_eigenvalues_pos A hA hdom)

/-- The quadratic form `v ⬝ᵥ A v` of a real symmetric (`IsHermitian`) matrix with
`realRowRadius A i < A i i` is strictly positive for all `v ≠ 0`. -/
theorem real_symm_sdd_quadForm_pos (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hdom : ∀ i, realRowRadius A i < A i i) (v : n → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v (A.mulVec v) := by
  simpa only [star_trivial] using (real_symm_sdd_posDef A hA hdom).dotProduct_mulVec_pos hv

/-! ## Brauer's ovals of Cassini -/

/-- Bound the off-diagonal sum in row `i` by a common bound on the other coordinates. -/
private theorem offDiag_bound (A : Matrix n n ℂ) (lam : ℂ) (v : n → ℂ)
    (hAv : A.mulVec v = lam • v) (i : n) (m : ℝ)
    (hm : ∀ j ∈ Finset.univ.erase i, ‖v j‖ ≤ m) :
    ‖lam - A i i‖ * ‖v i‖ ≤ rowRadius A i * m := by
  have heq : ∑ j, A i j * v j = lam * v i := congrFun hAv i
  have hoff : (lam - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), heq, sub_mul]
  calc
    ‖lam - A i i‖ * ‖v i‖ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by
      rw [← norm_mul, hoff]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * m := by
      exact Finset.sum_le_sum fun j hj =>
        (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hm j hj) (norm_nonneg _))
    _ = rowRadius A i * m := (Finset.sum_mul ..).symm

/-- Brauer's Ovals of Cassini (row eigenvector form, requiring `2 ≤ Fintype.card n`): every
eigenvalue lies in at least one row Cassini oval `‖lam - A i i‖ * ‖lam - A j j‖ ≤ R_i R_j`
with `i ≠ j`. -/
theorem brauer_cassini_row_eigenvector (hcard : 2 ≤ Fintype.card n)
    (A : Matrix n n ℂ) (lam : ℂ) (v : n → ℂ) (hv : v ≠ 0) (hAv : A.mulVec v = lam • v) :
    ∃ i j, i ≠ j ∧ ‖lam - A i i‖ * ‖lam - A j j‖ ≤ rowRadius A i * rowRadius A j := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hu : (Finset.univ : Finset n).Nonempty := ⟨k, Finset.mem_univ k⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun t => ‖v t‖) hu
  have hip : 0 < ‖v i‖ := (norm_pos_iff.mpr hk).trans_le (hi k (Finset.mem_univ k))
  obtain ⟨t, ht⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  have he : (Finset.univ.erase i).Nonempty := ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩⟩
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.erase i).exists_max_image (fun t => ‖v t‖) he
  have h₁ := offDiag_bound A lam v hAv i ‖v j‖ hmax
  have h₂ := offDiag_bound A lam v hAv j ‖v i‖ (fun u _ => hi u (Finset.mem_univ u))
  refine ⟨i, j, (Finset.ne_of_mem_erase hj).symm, (mul_le_mul_iff_left₀ hip).mp ?_⟩
  -- Cancel only the largest coordinate, so the second largest may be zero.
  calc
    ‖lam - A i i‖ * ‖lam - A j j‖ * ‖v i‖ =
        (‖lam - A i i‖ * ‖v i‖) * ‖lam - A j j‖ := by ac_rfl
    _ ≤ (rowRadius A i * ‖v j‖) * ‖lam - A j j‖ :=
      mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    _ = rowRadius A i * (‖lam - A j j‖ * ‖v j‖) := by ac_rfl
    _ ≤ rowRadius A i * (rowRadius A j * ‖v i‖) :=
      mul_le_mul_of_nonneg_left h₂ (rowRadius_nonneg A i)
    _ = rowRadius A i * rowRadius A j * ‖v i‖ := (mul_assoc ..).symm

/-- Brauer's Ovals of Cassini (row determinant form, requiring `2 ≤ Fintype.card n`). -/
theorem brauer_cassini_row_det (hcard : 2 ≤ Fintype.card n) (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) :
    ∃ i j, i ≠ j ∧ ‖lam - A i i‖ * ‖lam - A j j‖ ≤ rowRadius A i * rowRadius A j := by
  obtain ⟨v, hv, hAv⟩ := eigenvector_of_det A lam h
  exact brauer_cassini_row_eigenvector hcard A lam v hv hAv

/-- Brauer's Ovals of Cassini (column determinant form via `Aᵀ`, requiring `2 ≤ Fintype.card n`). -/
theorem brauer_cassini_col_det (hcard : 2 ≤ Fintype.card n) (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) :
    ∃ i j, i ≠ j ∧ ‖lam - A i i‖ * ‖lam - A j j‖ ≤ colRadius A i * colRadius A j :=
  brauer_cassini_row_det hcard Aᵀ lam (transpose_det A lam h)

/-- Real-arithmetic core behind Brauer oval inclusion: if `a * b ≤ r * s` with `0 ≤ r, s`, then
`a ≤ r ∨ b ≤ s`. -/
theorem brauer_oval_subset_gershgorin_union (a b r s : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : a * b ≤ r * s) : a ≤ r ∨ b ≤ s := by
  by_cases ha : a ≤ r
  · exact Or.inl ha
  · refine Or.inr (le_of_not_gt fun hb => ?_)
    exact h.not_gt ((mul_le_mul_of_nonneg_left hb.le hr).trans_lt
      (mul_lt_mul_of_pos_right (lt_of_not_ge ha) (hs.trans_lt hb)))

/-- A Cassini oval with arbitrary centers and nonnegative radii lies in the union of the discs. -/
theorem cassini_oval_subset_closedBalls (z w : ℂ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    {lam : ℂ | ‖lam - z‖ * ‖lam - w‖ ≤ r * s} ⊆
      Metric.closedBall z r ∪ Metric.closedBall w s := by
  intro lam h
  exact (brauer_oval_subset_gershgorin_union _ _ _ _ (norm_nonneg _) (norm_nonneg _) hr hs h).imp
    mem_closedBall_iff_norm.mpr mem_closedBall_iff_norm.mpr

/-! ## Row-sum, column-sum, and Frobenius norm bounds -/

/-- Induced `∞`-norm (maximum full absolute row sum, including the diagonal) of a complex matrix
on a nonempty index type. -/
def infNorm (A : Matrix n n ℂ) [Nonempty n] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j, ‖A i j‖)

/-- Induced `1`-norm (maximum full absolute column sum, including the diagonal), defined as
`infNorm Aᵀ`. -/
def oneNorm (A : Matrix n n ℂ) [Nonempty n] : ℝ := infNorm Aᵀ

/-- Squared Frobenius norm `∑ i, ∑ j, ‖A i j‖ ^ 2` of a complex matrix. -/
def frobeniusNormSq (A : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Frobenius norm `√(∑ i, ∑ j, ‖A i j‖ ^ 2)` of a complex matrix. -/
def frobeniusNorm (A : Matrix n n ℂ) : ℝ := Real.sqrt (frobeniusNormSq A)

/-- Per-eigenvalue `∞`-norm bound (eigenvector form; does not reference Mathlib's
`spectralRadius`): every eigenvalue satisfies `‖lam‖ ≤ infNorm A`. -/
theorem spectral_radius_le_infNorm [Nonempty n] (A : Matrix n n ℂ) (lam : ℂ)
    (v : n → ℂ) (hv : v ≠ 0) (hAv : A.mulVec v = lam • v) : ‖lam‖ ≤ infNorm A := by
  obtain ⟨i, hi⟩ := gershgorin_row_eigenvector A lam v hv hAv
  calc
    ‖lam‖ ≤ ‖lam - A i i‖ + ‖A i i‖ := norm_le_norm_sub_add _ _
    _ ≤ rowRadius A i + ‖A i i‖ := add_le_add_left hi _
    _ = ∑ j, ‖A i j‖ := Finset.univ.sum_erase_add (fun j => ‖A i j‖) (Finset.mem_univ i)
    _ ≤ infNorm A := Finset.le_sup' (fun t => ∑ j, ‖A t j‖) (Finset.mem_univ i)

/-- Per-eigenvalue `∞`-norm bound (determinant form; does not reference Mathlib's
`spectralRadius`): every root of `det (A - lam I) = 0` satisfies `‖lam‖ ≤ infNorm A`. -/
theorem spectral_radius_le_infNorm_det [Nonempty n] (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) : ‖lam‖ ≤ infNorm A := by
  obtain ⟨v, hv, hAv⟩ := eigenvector_of_det A lam h
  exact spectral_radius_le_infNorm A lam v hv hAv

/-- Per-eigenvalue `1`-norm bound (determinant form; does not reference Mathlib's
`spectralRadius`): every root of `det (A - lam I) = 0` satisfies `‖lam‖ ≤ oneNorm A`. -/
theorem spectral_radius_le_oneNorm [Nonempty n] (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) : ‖lam‖ ≤ oneNorm A :=
  spectral_radius_le_infNorm_det Aᵀ lam (transpose_det A lam h)

omit [DecidableEq n] in
/-- Per-eigenvalue squared Frobenius bound (eigenvector form; does not reference Mathlib's
`spectralRadius`): every eigenvalue satisfies `‖lam‖ ^ 2 ≤ frobeniusNormSq A`. -/
theorem spectral_radius_sq_le_frobeniusNormSq (A : Matrix n n ℂ) (lam : ℂ)
    (v : n → ℂ) (hv : v ≠ 0) (hAv : A.mulVec v = lam • v) : ‖lam‖ ^ 2 ≤ frobeniusNormSq A := by
  let energy := ∑ j, ‖v j‖ ^ 2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hpos : 0 < energy :=
    Finset.sum_pos' (fun j _ => sq_nonneg ‖v j‖)
      ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.mpr hk) 2⟩
  have hrow (i : n) : ‖lam‖ ^ 2 * ‖v i‖ ^ 2 ≤ (∑ j, ‖A i j‖ ^ 2) * energy := by
    have heq : ∑ j, A i j * v j = lam * v i := congrFun hAv i
    have hnorm : ‖lam * v i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      simpa only [← heq, norm_mul] using (norm_sum_le Finset.univ (fun j => A i j * v j))
    calc
      ‖lam‖ ^ 2 * ‖v i‖ ^ 2 = ‖lam * v i‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ j, ‖A i j‖ ^ 2) * energy :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    ‖lam‖ ^ 2 * energy = ∑ i, ‖lam‖ ^ 2 * ‖v i‖ ^ 2 := Finset.mul_sum ..
    _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * energy := Finset.sum_le_sum fun i _ => hrow i
    _ = frobeniusNormSq A * energy := (Finset.sum_mul ..).symm

omit [DecidableEq n] in
/-- Per-eigenvalue Frobenius bound (eigenvector form; does not reference Mathlib's
`spectralRadius`): every eigenvalue satisfies `‖lam‖ ≤ frobeniusNorm A`. -/
theorem spectral_radius_le_frobeniusNorm (A : Matrix n n ℂ) (lam : ℂ)
    (v : n → ℂ) (hv : v ≠ 0) (hAv : A.mulVec v = lam • v) : ‖lam‖ ≤ frobeniusNorm A :=
  Real.le_sqrt_of_sq_le (spectral_radius_sq_le_frobeniusNormSq A lam v hv hAv)

/-- Per-eigenvalue Frobenius bound (determinant form; does not reference Mathlib's
`spectralRadius`): every root of `det (A - lam I) = 0` satisfies `‖lam‖ ≤ frobeniusNorm A`. -/
theorem spectral_radius_le_frobeniusNorm_det (A : Matrix n n ℂ) (lam : ℂ)
    (h : (A - lam • (1 : Matrix n n ℂ)).det = 0) : ‖lam‖ ≤ frobeniusNorm A := by
  obtain ⟨v, hv, hAv⟩ := eigenvector_of_det A lam h
  exact spectral_radius_le_frobeniusNorm A lam v hv hAv

end GershgorinSpectralCore

end
