import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cauchy and Hilbert Determinants and Positive Definiteness

This file formalizes, using 0-based `Fin n` indexing:
* the Cauchy determinant formula `det_cauchyMatrix` and its invertibility characterization;
* positive definiteness of symmetric Cauchy matrices `cauchyMatrix_self_posDef` for positive
  injective nodes;
* the Hilbert matrix `hilbertMatrix` as a Cauchy matrix, its determinant `det_hilbertMatrix`,
  positive definiteness `hilbertMatrix_posDef`, and Gram integral representation
  `hilbertMatrix_quadForm_eq_integral`.
-/

namespace CauchyHilbertDet

noncomputable section

open Matrix
open scoped BigOperators

/-- The Cauchy matrix with entries `C i j = 1 / (x i + y j)`. -/
def cauchyMatrix {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => 1 / (x i + y j)

section Elimination

variable {F : Type*} [Field F] {n : ℕ}

/-- The identity with weights inserted below its first diagonal entry. -/
private def elimination (w : Fin n → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => Fin.cases (if j = 0 then 1 else 0)
    (fun k => Fin.cases (w k) (fun l => if k = l then 1 else 0) j) i

private theorem det_expand_pivot (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (ha : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [ha]

private theorem det_elimination (w : Fin n → F) : (elimination w).det = 1 := by
  rw [det_expand_pivot _ (by simp [elimination])]
  have h : (elimination w).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [elimination, Matrix.one_apply]
  rw [h, Matrix.det_one]
  simp [elimination]

private theorem elimination_mul (w : Fin n → F) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (i j : Fin (n + 1)) :
    (elimination w * A) i j =
      Fin.cases (A 0 j) (fun k => w k * A 0 j + A k.succ j) i := by
  cases i using Fin.cases <;> simp [elimination, Matrix.mul_apply, Fin.sum_univ_succ, ite_mul]

private theorem mul_elimination_transpose (w : Fin n → F)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (i j : Fin (n + 1)) :
    (A * (elimination w)ᵀ) i j =
      Fin.cases (A i 0) (fun k => w k * A i 0 + A i k.succ) j := by
  cases j using Fin.cases <;>
    simp [elimination, Matrix.mul_apply, Fin.sum_univ_succ, mul_ite, mul_comm]

private theorem det_cauchy_step (x y : Fin (n + 1) → F) (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      1 / (x 0 + y 0) * ((∏ i : Fin n, (x i.succ - x 0) / (x i.succ + y 0)) *
        (cauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ)).det *
        ∏ j : Fin n, (y j.succ - y 0) / (x 0 + y j.succ)) := by
  let L := elimination (fun _ : Fin n => (-1 : F))
  let U := (elimination (fun j : Fin n => -((x 0 + y 0) / (x 0 + y j.succ))))ᵀ
  let A := L * cauchyMatrix x y * U
  have hl : L.det = 1 := det_elimination _
  have hu : U.det = 1 := (Matrix.det_transpose _).trans (det_elimination _)
  have hpivot : A 0 0 = 1 / (x 0 + y 0) := by
    simp [A, L, U, mul_elimination_transpose, elimination_mul, cauchyMatrix]
  have hrow (j : Fin n) : A 0 j.succ = 0 := by
    simp only [A, L, U, mul_elimination_transpose, elimination_mul, Fin.cases_succ,
      Fin.cases_zero, cauchyMatrix, Matrix.of_apply]
    field_simp [hxy]
    ring
  have hblock : A.submatrix Fin.succ Fin.succ =
      diagonal (fun i : Fin n => (x i.succ - x 0) / (x i.succ + y 0)) *
        cauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) *
        diagonal (fun j : Fin n => (y j.succ - y 0) / (x 0 + y j.succ)) := by
    ext i j
    simp only [A, L, U, Matrix.submatrix_apply, mul_elimination_transpose, elimination_mul,
      Fin.cases_succ, Matrix.mul_diagonal, Matrix.diagonal_mul, cauchyMatrix, Matrix.of_apply,
      Function.comp_apply]
    field_simp [hxy]
    ring
  calc
    _ = A.det := by simp [A, Matrix.det_mul, hl, hu]
    _ = _ := by rw [det_expand_pivot _ hrow, hpivot, hblock]; simp [Matrix.det_mul]

end Elimination

/-- Cauchy determinant formula:
`det (1 / (x i + y j)) = (∏_{i < j} (x j - x i) * (y j - y i)) / (∏_{i, j} (x i + y j))`,
where `hxy` rules out division by zero. -/
theorem det_cauchyMatrix {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F)
    (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) /
        (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_cauchy_step x y hxy, ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i j => hxy i.succ j.succ)]
    conv_rhs =>
      rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_univ_succ (f := fun i =>
        ∏ j : Fin (n + 1), (x i + y j))]
    simp only [Fin.prod_Ioi_succ, Fin.prod_univ_succ (f := fun j => x _ + y j),
      Function.comp_apply, Finset.prod_mul_distrib, div_eq_mul_inv,
      _root_.mul_inv_rev, Finset.prod_inv_distrib, one_mul]
    ring

theorem det_cauchyMatrix_ne_zero_iff {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F)
    (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det ≠ 0 ↔ Function.Injective x ∧ Function.Injective y := by
  constructor
  · intro hdet
    constructor
    · intro i j hij
      by_contra h
      exact hdet (Matrix.det_zero_of_row_eq h (by ext k; simp [cauchyMatrix, hij]))
    · intro i j hij
      by_contra h
      exact hdet (Matrix.det_zero_of_column_eq h (fun k => by simp [cauchyMatrix, hij]))
  · rintro ⟨hx, hy⟩
    rw [det_cauchyMatrix x y hxy]
    apply div_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hji := (Finset.mem_Ioi.mp hj).ne'
      exact mul_ne_zero (sub_ne_zero.mpr (hx.ne hji)) (sub_ne_zero.mpr (hy.ne hji))
    · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => hxy i j

theorem isUnit_cauchyMatrix_iff {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F)
    (hxy : ∀ i j, x i + y j ≠ 0) :
    IsUnit (cauchyMatrix x y) ↔ Function.Injective x ∧ Function.Injective y := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_cauchyMatrix_ne_zero_iff x y hxy]

theorem cauchyMatrix_isHermitian_self {n : ℕ} (x : Fin n → ℝ) :
    (cauchyMatrix x x).IsHermitian := by
  ext i j
  simp [cauchyMatrix, Matrix.conjTranspose_apply, add_comm]

theorem det_cauchyMatrix_self_pos {n : ℕ} (x : Fin n → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) :
    0 < (cauchyMatrix x x).det := by
  rw [det_cauchyMatrix x x fun i j => (add_pos (hx_pos i) (hx_pos j)).ne']
  apply div_pos
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      mul_self_pos.mpr (sub_ne_zero.mpr (hx_inj.ne (Finset.mem_Ioi.mp hj).ne'))
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => add_pos (hx_pos i) (hx_pos j)

theorem det_cauchyMatrix_self_pos_of_strictMono {n : ℕ} (x : Fin n → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hx_mono : StrictMono x) : 0 < (cauchyMatrix x x).det :=
  det_cauchyMatrix_self_pos x hx_pos hx_mono.injective

private theorem real_quadratic_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Completing the square at the first coordinate leaves a diagonally rescaled
Cauchy quadratic form on the remaining coordinates. -/
private theorem cauchy_quadratic_step {n : ℕ} (x v : Fin (n + 1) → ℝ)
    (hx : ∀ i, 0 < x i) :
    star v ⬝ᵥ (cauchyMatrix x x *ᵥ v) =
      1 / (2 * x 0) * (v 0 + ∑ i : Fin n, (2 * x 0 / (x i.succ + x 0)) * v i.succ) ^ 2 +
        let u := fun i : Fin n => ((x i.succ - x 0) / (x i.succ + x 0)) * v i.succ
        star u ⬝ᵥ (cauchyMatrix (x ∘ Fin.succ) (x ∘ Fin.succ) *ᵥ u) := by
  let a := 1 / (2 * x 0)
  let w := fun i => (2 * x 0 / (x i + x 0)) * v i
  let u := fun i => ((x i - x 0) / (x i + x 0)) * v i
  have hn (i j) := (add_pos (hx i) (hx j)).ne'
  have hentry (i j) : v i * cauchyMatrix x x i j * v j =
      a * w i * w j + u i * cauchyMatrix x x i j * u j := by
    dsimp [a, w, u, cauchyMatrix]
    field_simp [hn, (hx 0).ne']
    ring
  have hw : w 0 = v 0 := by simp [w, ← two_mul, (hx 0).ne']
  have hu : u 0 = 0 := by simp [u]
  rw [real_quadratic_sum]
  simp_rw [hentry, Finset.sum_add_distrib]
  congr 1
  · calc
      _ = a * (∑ i, w i) ^ 2 := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by rw [Fin.sum_univ_succ, hw]
  · rw [real_quadratic_sum, Fin.sum_univ_succ]
    simp only [hu, zero_mul, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp only [hu, mul_zero, zero_add]
    rfl

/-- A real symmetric Cauchy matrix `1 / (x i + x j)` is positive definite when `x` is positive
and injective (repeated nodes yield only positive semidefiniteness). -/
theorem cauchyMatrix_self_posDef {n : ℕ} (x : Fin n → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) :
    (cauchyMatrix x x).PosDef := by
  induction n with
  | zero =>
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (cauchyMatrix_isHermitian_self x)
    intro v hv
    exact (hv (Subsingleton.elim _ _)).elim
  | succ n ih =>
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (cauchyMatrix_isHermitian_self x)
    intro v hv
    let u := fun i : Fin n => ((x i.succ - x 0) / (x i.succ + x 0)) * v i.succ
    have htail := ih (x ∘ Fin.succ) (fun i => hx_pos i.succ) (hx_inj.comp (Fin.succ_injective n))
    rw [cauchy_quadratic_step x v hx_pos]
    change 0 < _ + star u ⬝ᵥ (cauchyMatrix (x ∘ Fin.succ) (x ∘ Fin.succ) *ᵥ u)
    have ha : 0 < 1 / (2 * x 0) := by have := hx_pos 0; positivity
    by_cases hu : u = 0
    · have hvs (i : Fin n) : v i.succ = 0 := by
        have hr := div_ne_zero (sub_ne_zero.mpr (hx_inj.ne (Fin.succ_ne_zero i)))
          (add_pos (hx_pos i.succ) (hx_pos 0)).ne'
        exact (mul_eq_zero.mp (congrFun hu i)).resolve_left hr
      have hv0 : v 0 ≠ 0 := by
        intro h
        exact hv (funext fun i => Fin.cases h hvs i)
      simpa [hu, hvs] using mul_pos ha (sq_pos_of_ne_zero hv0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _)) (htail.dotProduct_mulVec_pos hu)

theorem cauchyMatrix_self_posDef_of_strictMono {n : ℕ} (x : Fin n → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hx_mono : StrictMono x) : (cauchyMatrix x x).PosDef :=
  cauchyMatrix_self_posDef x hx_pos hx_mono.injective

/-- The 0-indexed `n × n` Hilbert matrix with entries `H i j = 1 / (i + j + 1)`. -/
def hilbertMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 / ((i : ℝ) + (j : ℝ) + 1)

private theorem half_shift_add {n : ℕ} (i j : Fin n) :
    ((i : ℝ) + 1 / 2) + ((j : ℝ) + 1 / 2) = (i : ℝ) + (j : ℝ) + 1 := by ring

theorem hilbertMatrix_eq_cauchyMatrix (n : ℕ) :
    hilbertMatrix n = cauchyMatrix (fun i : Fin n => (i : ℝ) + 1 / 2)
      (fun i : Fin n => (i : ℝ) + 1 / 2) := by
  ext i j
  simp only [hilbertMatrix, cauchyMatrix, Matrix.of_apply, half_shift_add]

/-- Cauchy product form of the `n × n` Hilbert determinant. -/
theorem det_hilbertMatrix (n : ℕ) :
    (hilbertMatrix n).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ)) ^ 2) /
        (∏ i : Fin n, ∏ j : Fin n, ((i : ℝ) + (j : ℝ) + 1)) := by
  rw [hilbertMatrix_eq_cauchyMatrix, det_cauchyMatrix _ _ (fun i j => by positivity)]
  simp only [half_shift_add, add_sub_add_right_eq_sub, pow_two]

private theorem half_shift_strictMono (n : ℕ) :
    StrictMono (fun i : Fin n => (i : ℝ) + 1 / 2) := by
  intro i j h
  apply add_lt_add_left
  exact_mod_cast h

theorem det_hilbertMatrix_pos (n : ℕ) : 0 < (hilbertMatrix n).det := by
  rw [hilbertMatrix_eq_cauchyMatrix]
  exact det_cauchyMatrix_self_pos_of_strictMono _ (fun i => by positivity) (half_shift_strictMono n)

theorem hilbertMatrix_posDef (n : ℕ) : (hilbertMatrix n).PosDef := by
  rw [hilbertMatrix_eq_cauchyMatrix]
  exact cauchyMatrix_self_posDef_of_strictMono _ (fun i => by positivity) (half_shift_strictMono n)

theorem isUnit_hilbertMatrix (n : ℕ) : IsUnit (hilbertMatrix n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_hilbertMatrix_pos n).ne')

theorem hilbertMatrix_entry_eq_integral (n : ℕ) (i j : Fin n) :
    hilbertMatrix n i j = ∫ t in (0 : ℝ)..1, t ^ ((i : ℕ) + (j : ℕ)) := by
  simp [hilbertMatrix, integral_pow]

/-- Gram integral representation of the Hilbert quadratic form:
`vᵀ H v = ∫ t in 0..1, (∑ i, v i * t ^ i) ^ 2`. -/
theorem hilbertMatrix_quadForm_eq_integral (n : ℕ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (hilbertMatrix n *ᵥ v) =
      ∫ t in (0 : ℝ)..1, (∑ i : Fin n, v i * t ^ (i : ℕ)) ^ 2 := by
  let f := fun (i j : Fin n) (t : ℝ) => (v i * v j) * t ^ ((i : ℕ) + (j : ℕ))
  have hf (i j : Fin n) : Continuous (f i j) := continuous_const.mul (continuous_id.pow _)
  have hs (t : ℝ) : (∑ i : Fin n, v i * t ^ (i : ℕ)) ^ 2 = ∑ i, ∑ j, f i j t := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    rw [pow_add]
    ring
  rw [real_quadratic_sum]
  simp_rw [hs]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hf i j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf i j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [hilbertMatrix_entry_eq_integral, show (∫ t in (0 : ℝ)..1, f i j t) =
    (v i * v j) * ∫ t in (0 : ℝ)..1, t ^ ((i : ℕ) + (j : ℕ)) from
      intervalIntegral.integral_const_mul _ _]
  ring

theorem det_hilbertMatrix_one : (hilbertMatrix 1).det = 1 := by
  norm_num [Matrix.det_unique, hilbertMatrix, Fin.default_eq_zero]

theorem det_hilbertMatrix_two : (hilbertMatrix 2).det = 1 / 12 := by
  norm_num [Matrix.det_fin_two, hilbertMatrix]

theorem det_hilbertMatrix_three : (hilbertMatrix 3).det = 1 / 2160 := by
  norm_num [Matrix.det_fin_three, hilbertMatrix]

end

end CauchyHilbertDet
