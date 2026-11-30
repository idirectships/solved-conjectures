import LewCoface

open scoped NNReal
open LewScissorsAndBookCovers Matrix
namespace LewLab13

/-- A coface weight scales its entire oriented boundary column. -/
theorem weighted_boundary_squared {n r : ℕ} (T : Finset (KSub n (r+2))) (w : T → ℝ) :
    Bmat n r * (boundary T * diagonal w) = 0 := by
  rw [← Matrix.mul_assoc, LewLab9.family_boundary_squared, Matrix.zero_mul]

/-- The boundary of the weighted sum of coface boundaries vanishes at each ridge. -/
theorem fractional_coface_cancellation {n r : ℕ} (T : Finset (KSub n (r+2)))
    (w : T → ℝ≥0) (a : KSub n r) :
    ∑ e, Bmat n r a e * (∑ t : T, Bmat n (r+1) e t.val * (w t : ℝ)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  simp_rw [← mul_assoc, ← Finset.sum_mul, LewLab9.coface_cancellation, zero_mul]

/-- Splitting the intermediate faces fractionally gives opposite signed residuals.
The identity holds even before restricting the splitting coefficients to the unit interval. -/
theorem fractional_coface_partition {n r : ℕ} (T : Finset (KSub n (r+2)))
    (q : KSub n (r+1) → ℝ) (w : T → ℝ≥0) :
    Bmat n r * diagonal q * (boundary T * diagonal (fun t => (w t : ℝ))) =
      -(Bmat n r * (1 - diagonal q) * (boundary T * diagonal (fun t => (w t : ℝ)))) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, weighted_boundary_squared, zero_sub, neg_neg]

/-- The selected and complementary residuals have the same quadratic energy,
with each coface counted once at its prescribed weight. -/
theorem fractional_coface_energy {n r : ℕ} (T : Finset (KSub n (r+2)))
    (q : KSub n (r+1) → ℝ) (w : T → ℝ≥0) :
    let A := Bmat n r * diagonal q * boundary T
    let C := Bmat n r * (1 - diagonal q) * boundary T
    let W := diagonal fun t => (w t : ℝ)
    A * W * Aᵀ = C * W * Cᵀ := by
  dsimp only
  have opp : Bmat n r * (1 - diagonal q) * boundary T =
      -(Bmat n r * diagonal q * boundary T) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, LewLab9.family_boundary_squared, zero_sub]
  rw [opp, transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The coface-weighted up-Laplacian has image in the cycle space. -/
theorem weighted_laplacian_cycles {n r : ℕ} (T : Finset (KSub n (r+2))) (w : T → ℝ≥0) :
    Bmat n r * ((boundary T * diagonal (fun t => (w t : ℝ))) * (boundary T)ᵀ) = 0 := by
  rw [← Matrix.mul_assoc, weighted_boundary_squared, Matrix.zero_mul]

end LewLab13
