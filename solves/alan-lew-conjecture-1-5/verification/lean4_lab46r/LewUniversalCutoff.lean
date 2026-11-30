import LewCofaceTrimming
import LewCodimensionFour

open LewScissorsAndBookCovers LewLab9 LewLab11 LewLab13
namespace LewLab21

/-- A rank-specific consequence of the quantitative bound for the trimmed Gram. -/
theorem rank_of_trimmed_size {n r c k} (F : Finset (KSub n (r+1)))
    (codim : n=r+1+c) (hc : 5 ≤ c) (small : 2*F.card ≤ (c+1)*(c+2))
    (price : 2*(c*(c-1)+F.card) ≤ (3*c+1)*(k-1)+2) : WithinBudget F k := by
  by_cases low : k ≤ 2
  · exact base_indices F k low
  by_cases sat : F.card ≤ k
  · exact (saturated_bound F sat).2
  obtain ⟨B,pos,_,cost⟩ := trimmed_cost_bound F codim hc small
  have spec := trimmed_spectral_bound F B pos (by omega : 0 < k) (by omega)
  have h := (Nat.cast_le (α := ℝ)).mpr price
  push_cast [Nat.cast_sub (show 1 ≤ c by omega),Nat.cast_sub (show 1 ≤ k by omega)] at h
  have per : trimCost F B ≤ 2*F.card*((k:ℝ)-1) := by
    apply le_of_mul_le_mul_left (a := 3*(c:ℝ)+1) _ (by positivity)
    nlinarith only [cost,mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(F.card:ℝ) by positivity)]
  unfold WithinBudget
  have hm : (0:ℝ) < F.card := by exact_mod_cast (show 0 < F.card by omega)
  apply le_of_mul_le_mul_left (a := 4*(F.card:ℝ)) _ (by positivity)
  nlinarith only [spec,mul_le_mul_of_nonneg_left per (Nat.cast_nonneg (α := ℝ) k),
    congrArg (fun z : ℝ => (2*F.card)*z) (choose_two k)]

/-- Lew's inequality at every rank at least one above the codimension. -/
theorem universal_cutoff {n r k} (F : Finset (KSub n (r+1))) (start : n-r ≤ k) :
    WithinBudget F k := by
  by_cases small : n ≤ r+5
  · exact codimension_four_cutoff F small start
  let c := n-r-1
  have codim : n=r+1+c := by dsimp [c]; omega
  have hc : 5 ≤ c := by omega
  by_cases dense : (n-r+1).choose 2 ≤ F.card
  · exact all_dimension_density F dense k
  have hN := choose_two (c+2)
  push_cast at hN
  have hcard : F.card ≤ (c+2).choose 2 := by rw [show c+2=n-r+1 by omega]; omega
  have bound : 2*F.card ≤ (c+1)*(c+2) := by
    exact_mod_cast (show 2*(F.card:ℝ) ≤ (c+1)*(c+2) by
      nlinarith only [hN,show (F.card:ℝ) ≤ ((c+2).choose 2 : ℕ) by exact_mod_cast hcard])
  apply propagate_on_support F Finset.univ (fun _ => Finset.subset_univ _) (j := c+1)
    (by simp; omega) (by omega)
  apply rank_of_trimmed_size F codim hc bound
  rw [Nat.add_sub_cancel]
  have back := Nat.sub_add_cancel (show 1 ≤ c by omega)
  nlinarith only [bound,congrArg (c*·) back]

theorem universal_cutoff_on_support {n r k} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ f : F, f.val.val ⊆ V) (start : V.card-r ≤ k) : WithinBudget F k := by
  obtain ⟨H,size,sums⟩ := on_support F V covers
  have b := universal_cutoff H start
  unfold WithinBudget at b ⊢
  rwa [sums,← size]

/-- The sparse and dense parts of the diagonal k=c, including both equality endpoints. -/
theorem diagonal_size_ranges {n r c} (F : Finset (KSub n (r+1))) (codim : n=r+1+c)
    (hc : 5 ≤ c) (sizes : 2*F.card ≤ c^2+1 ∨ c*(c+3) ≤ 2*F.card) : WithinBudget F c := by
  rcases sizes with lo|hi
  · apply rank_of_trimmed_size F codim hc (by nlinarith only [lo])
    have back := Nat.sub_add_cancel (show 1 ≤ c by omega)
    nlinarith only [lo,back,congrArg (c*·) back]
  · apply support_base F Finset.univ (fun _ => Finset.subset_univ _)
    simp only [Finset.card_univ,Fintype.card_fin]
    have h := choose_two c
    have bound : (c:ℝ)*(c+3) ≤ 2*F.card := by exact_mod_cast hi
    conv_lhs => rw [codim]
    exact_mod_cast (show (c:ℝ)*(r+1+c) ≤ F.card+r*c+(c.choose 2 : ℝ) by nlinarith only [h,bound])

end LewLab21
