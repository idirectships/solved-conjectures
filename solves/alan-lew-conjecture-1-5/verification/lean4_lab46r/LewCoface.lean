import LewShifted

open LewScissorsAndBookCovers
open Matrix hiding gram

namespace LewLab9

theorem coface_cancellation {n r : ℕ} (f : KSub n r) (t : KSub n (r+2)) :
    ∑ e, Bmat n r f e * Bmat n (r+1) e t = 0 :=
  congrFun (congrFun (LewLab.boundary_squared_zero n r) f) t

theorem coface_partition {n r : ℕ} (S : Finset (KSub n (r+1))) (f : KSub n r) (t : KSub n (r+2)) :
    ∑ e ∈ S, Bmat n r f e * Bmat n (r+1) e t =
    -(∑ e ∈ Sᶜ, Bmat n r f e * Bmat n (r+1) e t) := by
  apply eq_neg_of_add_eq_zero_left
  rw [Finset.sum_add_sum_compl, coface_cancellation]

theorem family_boundary_squared {n r : ℕ} (F : Finset (KSub n (r+2))) :
    Bmat n r * boundary F = 0 := by
  ext i j
  exact coface_cancellation i j.val

/-- Full simplex cycle-space projector on faces of size r+1. -/
noncomputable def cycleProjector (n r : ℕ) := (n : ℝ)⁻¹ • (Bmat n (r+1) * (Bmat n (r+1))ᵀ)

theorem full_laplacian_square (n r : ℕ) :
    let U := Bmat n (r+1)
    (U * Uᵀ) * (U * Uᵀ) = (n : ℝ) • (U * Uᵀ) := by
  dsimp only
  have lap := BBT_add_DTD_eq_nI n r
  have h := congrArg (fun A => A * Bmat n (r+1)) lap
  simp only [Matrix.add_mul, Matrix.mul_assoc, LewLab.boundary_squared_zero,
    Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul] at h
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (Bmat n (r+1)) _ (Bmat n (r+1)), h, Matrix.smul_mul]

theorem cycle_projector_idempotent (n r : ℕ) :
    cycleProjector n r * cycleProjector n r = cycleProjector n r := by
  simp only [cycleProjector, Matrix.smul_mul, Matrix.mul_smul, full_laplacian_square, smul_smul]
  congr 1
  by_cases hn : (n : ℝ) = 0 <;> simp [hn]

theorem cycle_projector_symmetric (n r : ℕ) : (cycleProjector n r)ᵀ = cycleProjector n r := by
  simp [cycleProjector, transpose_mul]

theorem missing_facets {n r : ℕ} (F : Finset (KSub n (r+2))) (hn : n ≠ 0) :
    lapSimp F + lapSimp Fᶜ = (n : ℝ) • cycleProjector n r := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [cycleProjector, smul_smul, mul_inv_cancel₀ hn', one_smul]
  ext i j
  exact Finset.sum_add_sum_compl F (fun t => Bmat n (r+1) i t * Bmat n (r+1) j t)

/-- Cancellation survives an arbitrary linear measurement of the ridge coordinates. -/
theorem measured_coface_cancellation {n r : ℕ} {κ : Type*} (X : Matrix (KSub n r) κ ℝ) :
    (Xᵀ * Bmat n r) * Bmat n (r+1) = 0 := by
  rw [Matrix.mul_assoc, LewLab.boundary_squared_zero, Matrix.mul_zero]

theorem cycle_projector_on_cycles {n r : ℕ} {κ : Type*} (X : Matrix (KSub n (r+1)) κ ℝ)
    (hn : n ≠ 0) (cycles : Bmat n r * X = 0) : cycleProjector n r * X = X := by
  have hh := congrArg (fun A => A*X) (BBT_add_DTD_eq_nI n r)
  simp only [Matrix.add_mul, Matrix.mul_assoc, cycles, Matrix.mul_zero, add_zero,
    Matrix.smul_mul, Matrix.one_mul] at hh
  rw [cycleProjector, Matrix.smul_mul, Matrix.mul_assoc, hh, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

/-- Each coface contributes its signed measurement to the reconstruction of a cycle row. -/
theorem coface_cycle_sum {n r : ℕ} {κ : Type*} (X : Matrix (KSub n (r+1)) κ ℝ)
    (cycles : Bmat n r * X = 0) (i : KSub n (r+1)) (j : κ) :
    ∑ t, Bmat n (r+1) i t * ((Bmat n (r+1))ᵀ * X) t j = (n : ℝ)*X i j := by
  have hh := congrArg (fun A => A*X) (BBT_add_DTD_eq_nI n r)
  simp only [Matrix.add_mul, Matrix.mul_assoc, cycles, Matrix.mul_zero, add_zero,
    Matrix.smul_mul, Matrix.one_mul] at hh
  exact congrFun (congrFun hh i) j

end LewLab9
