import LewBounds

open LewScissorsAndBookCovers LewLab9

namespace LewLab11

/-- The support cap pays the complete budget as soon as the density reaches
the maximum of the integer quadratic in the rank. -/
theorem density_arithmetic (n r k : ℕ) :
    k*n ≤ (n-r+1).choose 2 + r*k + k.choose 2 := by
  let d := n-r
  have hn : n ≤ r+d := by dsimp [d]; omega
  have a := choose_two (d+1)
  have b := choose_two k
  push_cast at a
  have slope : (0 : ℝ) ≤ ((d : ℝ)-k)*((d : ℝ)+1-k) := by
    rcases le_or_gt k d with h | h
    · have h' : (k : ℝ) ≤ d := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have h' : (d : ℝ)+1 ≤ k := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have cost : k*d ≤ (d+1).choose 2 + k.choose 2 := by
    exact_mod_cast (show (k : ℝ)*d ≤ ((d+1).choose 2 : ℕ) + (k.choose 2 : ℝ) by
      nlinarith only [a,b,slope])
  calc k*n ≤ k*(r+d) := Nat.mul_le_mul_left _ hn
       _ ≤ _ := by change k*(r+d) ≤ (d+1).choose 2 + r*k + k.choose 2; rw [Nat.mul_add, Nat.mul_comm k r]; omega

/-- Density on a supporting set suffices at every rank and in every dimension. -/
theorem density_on_support {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V) (dense : (V.card-r+1).choose 2 ≤ F.card)
    (k : ℕ) : WithinBudget F k :=
  support_base F V covers ((density_arithmetic V.card r k).trans (by omega))

theorem all_dimension_density {n r : ℕ} (F : Finset (KSub n (r+1)))
    (dense : (n-r+1).choose 2 ≤ F.card) (k : ℕ) : WithinBudget F k :=
  density_on_support F Finset.univ (fun _ => Finset.subset_univ _) (by simpa using dense) k

end LewLab11
