import LewSpectrum

open LewScissorsAndBookCovers
open Matrix hiding gram
namespace LewLab9

/-- Lew's budget in the native, zero-padded ridge spectrum. -/
def WithinBudget {n r : ℕ} (F : Finset (KSub n (r+1))) (k : ℕ) :=
  sumTopEigs F k ≤ F.card + (r : ℝ)*k + (k.choose 2 : ℕ)

theorem base_indices {n r : ℕ} (F : Finset (KSub n (r+1))) (k : ℕ) (hk : k ≤ 2) :
    WithinBudget F k := by
  interval_cases k
  · simp [WithinBudget, sumTopEigs]
  · simpa [WithinBudget] using first_index_all F
  · simpa [WithinBudget, mul_comm] using second_index_all F

theorem saturated_bound {n r k : ℕ} (F : Finset (KSub n (r+1))) (hm : F.card ≤ k) :
    sumTopEigs F k = F.card * ((r : ℝ)+1) ∧ WithinBudget F k := by
  refine ⟨saturated F hm, ?_⟩
  unfold WithinBudget
  rw [saturated F hm]
  have le : (F.card : ℝ) ≤ k := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) r),
    Nat.cast_nonneg (α := ℝ) (k.choose 2)]

theorem support_base {n r k : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V)
    (cap : k * V.card ≤ F.card + r*k + k.choose 2) : WithinBudget F k := by
  exact (sum_support_cap F V covers k).trans (by exact_mod_cast cap)

/-- Dimension-free test using only the number of facets and the requested rank. -/
theorem count_base {n r k : ℕ} (F : Finset (KSub n (r+1))) (hk : k ≤ F.card)
    (test : k*(F.card-k)*(F.card-1) ≤ (F.card-k+k.choose 2)^2) : WithinBudget F k := by
  by_cases empty : F.card = 0
  · exact (saturated_bound F (by omega)).2
  have one : 1 ≤ F.card := by omega
  have cm : (k : ℝ) ≤ F.card := by exact_mod_cast hk
  have hm : 0 ≤ (F.card : ℝ) := Nat.cast_nonneg _
  have htest : (k : ℝ)*(F.card-k)*(F.card-1) ≤ (F.card-k+(k.choose 2 : ℝ))^2 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hk, Nat.cast_sub one,
      Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr test
  have pairs := mul_le_mul_of_nonneg_right (pairs_le_complete F)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr cm))
  have crit := lew_ridge_moment_criterion F k (by nlinarith [mul_le_mul_of_nonneg_left htest hm])
  simpa [WithinBudget, add_assoc, add_comm, add_left_comm] using crit

private theorem double_choose_two {k : ℕ} (hk : 1 ≤ k) : 2*k.choose 2 = k*(k-1) := by
  have h := choose_two k
  exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk,
    Nat.cast_one] using h : ((2*k.choose 2 : ℕ) : ℝ) = ((k*(k-1) : ℕ) : ℝ))

/-- All ranks when each facet omits at most two supporting vertices. -/
theorem two_missing_vertices {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V) (small : V.card ≤ r+3) (k : ℕ) : WithinBudget F k := by
  by_cases low : k ≤ 2
  · exact base_indices F k low
  by_cases sat : F.card ≤ k
  · exact (saturated_bound F sat).2
  by_cases cap : k*V.card ≤ F.card + r*k + k.choose 2
  · exact support_base F V covers cap
  have kn : 3 ≤ k := by omega
  have pair := double_choose_two (k := k) (by omega)
  have bad : F.card + k.choose 2 < 3*k := by nlinarith [Nat.mul_le_mul_left k small]
  have kb : k ≤ 4 := by
    by_contra! large
    have eq : k-1 = (k-5)+4 := by omega
    rw [eq, Nat.mul_add] at pair
    omega
  interval_cases k <;> norm_num [Nat.choose] at bad
  all_goals apply count_base F (by omega)
  all_goals have upper : F.card ≤ 5 := by omega
  all_goals interval_cases F.card <;> decide

theorem trace_bound {n r : ℕ} (F : Finset (KSub n (r+1))) (k : ℕ) :
    sumTopEigs F k ≤ (F.card : ℝ)*(r+1) := by
  rw [← (saturated F (k := F.card) le_rfl), sum_gram, sum_gram]
  have all := Finset.filter_true_of_mem (s := Finset.univ)
    (p := fun i : Fin (Fintype.card F) => i.val < F.card)
    (fun i _ => (Fintype.card_coe F) ▸ i.isLt)
  rw [all]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro i _ _
  simpa [Matrix.IsHermitian.eigenvalues] using (gram_psd F).eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)

/-- Closed rank threshold from the ambient and trace caps, without a density premise. -/
theorem chord_base {n r k : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V)
    (threshold : r*k*V.card ≤ (r+1)*(r*k+k.choose 2)) : WithinBudget F k := by
  have cap := sum_support_cap F V covers k
  have tr := trace_bound F k
  have cost : (r : ℝ)*k*V.card ≤ (r+1)*(r*k+(k.choose 2 : ℝ)) := by exact_mod_cast threshold
  unfold WithinBudget
  by_contra! fail
  have mulFail := mul_lt_mul_of_pos_left fail (show (0 : ℝ) < r+1 by positivity)
  nlinarith only [mulFail, cost, tr, mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α := ℝ) r)]

/-- Finite cardinality reduction for facets missing at most three supporting vertices. -/
theorem three_missing_base {n r k : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V) (small : V.card ≤ r+4) :
    WithinBudget F k ∨
      (k = 3 ∧ 6 ≤ F.card ∧ F.card ≤ 8) ∨ (k = 4 ∧ 8 ≤ F.card ∧ F.card ≤ 9) := by
  by_cases low : k ≤ 2
  · exact Or.inl (base_indices F k low)
  by_cases sat : F.card ≤ k
  · exact Or.inl (saturated_bound F sat).2
  by_cases cap : k*V.card ≤ F.card + r*k + k.choose 2
  · exact Or.inl (support_base F V covers cap)
  by_cases gate : k*(F.card-k)*(F.card-1) ≤ (F.card-k+k.choose 2)^2
  · exact Or.inl (count_base F (by omega) gate)
  have pair := double_choose_two (k := k) (by omega)
  have bad : F.card + k.choose 2 < 4*k := by nlinarith [Nat.mul_le_mul_left k small]
  have kb : k ≤ 6 := by
    by_contra! large
    have eq : k-1 = (k-7)+6 := by omega
    rw [eq, Nat.mul_add] at pair
    omega
  right
  have lower : 3 ≤ k := by omega
  interval_cases k <;> norm_num [Nat.choose] at bad gate
  all_goals have upper : F.card ≤ 9 := by omega
  all_goals interval_cases F.card <;> norm_num at *

/-- A bound for the complementary family at rank m-k is exactly the required base estimate. -/
theorem dual_budget_iff {n r s k : ℕ} (h : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))
    (hk : k ≤ F.card) :
    WithinBudget F k ↔ sumTopEigs (dualFamily h F) (F.card-k) ≤
      ((s+2 : ℕ) : ℝ)*(F.card-k : ℕ) + (k.choose 2 : ℕ) := by
  rw [WithinBudget, dual_top_sum h F hk, Nat.cast_sub hk]
  have dim : (r : ℝ)+1+(s+1) = n := by exact_mod_cast h
  push_cast
  constructor <;> intro bound <;> nlinarith only [bound, congrArg (fun x : ℝ => x*k) dim]

/-- The five complementary triangle thresholds are exact, with k and m in that order. -/
theorem triangle_base_thresholds {r k m : ℕ} (F : Finset (KSub (r+4) (r+1)))
    (hm : F.card = m) {l t : ℕ}
    (test : (k,m,l,t) ∈ ([(3,6,3,15), (3,7,4,19), (3,8,5,23),
                            (4,8,4,22), (4,9,5,26)] : List (ℕ × ℕ × ℕ × ℕ))) :
    WithinBudget F k ↔ sumTopEigs (dualFamily (s := 2) (by omega) F) l ≤ t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at test
  rcases test with h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;>
    rw [dual_budget_iff (s := 2) (by omega) F (by omega), hm] <;> norm_num [Nat.choose]

end LewLab9
