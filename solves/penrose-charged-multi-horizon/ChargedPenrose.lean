import Mathlib

/-! Algebra of the fixed-data mass profile. Its geometric realization is
proved in the accompanying paper. The interval includes the limiting endpoint. -/
namespace ChargedPenrose

noncomputable def profile (x : ℝ) : ℝ := if x ≤ 1 then 1 + x ^ 2 else 2 * x

def Admissible (s a b : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ s → a + b * x ^ 2 ≤ profile x

theorem classification {s a b : ℝ} (hs : 1 ≤ s) :
    Admissible s a b ↔ a ≤ 1 ∧ a + b * s ^ 2 ≤ 2 * s := by
  constructor
  · intro h
    have hz := h 0 (by norm_num) (by linarith)
    have he := h s (by linarith) le_rfl
    have endpoint : profile s = 2 * s := by
      rcases eq_or_lt_of_le hs with h1 | h1
      · rw [← h1]
        norm_num [profile]
      · simp [profile, not_le.mpr h1]
    exact ⟨by simpa [profile] using hz, by simpa only [endpoint] using he⟩
  · rintro ⟨ha, hb⟩ x hx hxs
    have hs2 : 0 < s ^ 2 := pow_pos (by linarith : 0 < s) 2
    have hdiff : 0 ≤ s ^ 2 - x ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxs) (by linarith : 0 ≤ s + x)]
    have chord : s ^ 2 * (a + b * x ^ 2) ≤ s ^ 2 + (2 * s - 1) * x ^ 2 := by
      nlinarith only [mul_nonneg hdiff (sub_nonneg.mpr ha),
        mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hb)]
    apply (mul_le_mul_iff_right₀ hs2).mp
    apply chord.trans
    by_cases hlow : x ≤ 1
    · rw [profile, if_pos hlow]
      nlinarith only [mul_nonneg (sq_nonneg (s - 1)) (sq_nonneg x)]
    · rw [profile, if_neg hlow]
      have bracket : 0 ≤ (s - 1) + (2 * s - 1) * (x - 1) := by
        exact add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxs) bracket]

noncomputable def bN (N : ℕ) : ℝ := (2 * Real.sqrt (N : ℝ) - 1) / (N : ℝ)

theorem coefficient_iff {N : ℕ} (hN : 1 ≤ N) (b : ℝ) :
    Admissible (Real.sqrt (N : ℝ)) 1 b ↔ b ≤ bN N := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hs : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt h1
  rw [classification hs, Real.sq_sqrt hpos.le, bN, le_div_iff₀ hpos]
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    exact ⟨le_rfl, by linarith⟩

theorem optimal_coefficient {N : ℕ} (hN : 1 ≤ N) :
    IsGreatest {b : ℝ | Admissible (Real.sqrt (N : ℝ)) 1 b} (bN N) := by
  constructor
  · exact (coefficient_iff hN _).2 le_rfl
  · intro b hb
    exact (coefficient_iff hN b).1 hb

/-- Limiting squared ratios at weights 1/4 and 1 bracket the prescribed ratio. -/
theorem witness_bracket :
    (9/10 : ℚ)^2 * (1 + 1/4)^2 / (1 + (1/4)^2) < (5/4 : ℚ)^2 ∧
      (5/4 : ℚ)^2 < 2 * (9/10 : ℚ)^2 := by norm_num

theorem witness_mass :
    (5/4 : ℚ) * (9/10 + 10/9) / 2 = 181/144 ∧
    (1 + (5/4 : ℚ)^2) / 2 - 181/144 = 7/288 ∧
    (5/4 : ℚ) < 181/144 ∧ (181/144 : ℚ) < (1 + (5/4 : ℚ)^2) / 2 := by
  norm_num

end ChargedPenrose

#print axioms ChargedPenrose.classification
#print axioms ChargedPenrose.coefficient_iff
#print axioms ChargedPenrose.optimal_coefficient
#print axioms ChargedPenrose.witness_bracket
#print axioms ChargedPenrose.witness_mass
