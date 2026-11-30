import LewTetraContacts
import LewRankCutoff

open LewScissorsAndBookCovers LewLab9 LewLab11
namespace LewLab13

/-- The four residual complementary inequalities at rank five. -/
theorem tetra_endpoint {p : ℕ} (H : Finset (KSub p 4)) (lo : 11 ≤ H.card) (hi : H.card ≤ 14) :
    sumTopEigs H (H.card-5) ≤ (5:ℝ)*(H.card-5 : ℕ) + 10 := by
  by_cases hub : ∃ v, 10 ≤ (through H v).card
  · obtain ⟨v,hv⟩ := hub
    have bound := star_trace_bound H v (H.card-5)
    have deg : (10:ℝ) ≤ (through H v).card := by exact_mod_cast hv
    rw [Nat.cast_sub (by omega : 5 ≤ H.card)] at bound ⊢
    norm_num at bound ⊢
    linarith
  have contacts := tetra_contacts H lo hi (fun v => by have := not_exists.mp hub v; omega)
  let l := H.card-5
  have pay : sumTopEigs H l ≤ ((5*l+10 : ℕ):ℝ) := by
    apply facet_moment_bound H (Nat.sub_le ..) (by omega : 4*l ≤ 5*l+10)
    calc twiceRidgePairs H*l*(H.card-l) ≤ (8*H.card)*l*(H.card-l) := by gcongr
         _ ≤ _ := by dsimp only [l]; interval_cases H.card <;> decide
  simpa [l] using pay

/-- For every family missing at most four supporting vertices, rank five and
all later ranks satisfy Lew's inequality. -/
theorem codimension_four_cutoff {n r k : ℕ} (F : Finset (KSub n (r+1)))
    (small : n ≤ r+5) (start : n-r ≤ k) : WithinBudget F k := by
  by_cases low : n ≤ r+4
  · exact codimension_le_three F low k
  have h : (r+1)+(3+1)=n := by omega
  apply propagate_on_support F Finset.univ (fun _ => Finset.subset_univ _) (j := 5)
    (by simp; omega) (by omega)
  by_cases sat : F.card ≤ 5
  · exact (saturated_bound F sat).2
  by_cases dense : 15 ≤ F.card
  · exact all_dimension_density F (by rwa [show n-r+1=6 by omega]) _
  by_cases few : F.card ≤ 10
  · apply count_base F (by omega)
    have atLeast : 6 ≤ F.card := by omega
    interval_cases F.card <;> decide
  apply (dual_budget_iff h F (by omega : 5 ≤ F.card)).mpr
  let H := dualFamily h F
  have size : H.card=F.card := Finset.card_map ..
  have est := tetra_endpoint H (by omega) (by omega)
  rw [size] at est
  change sumTopEigs H _ ≤ _
  norm_num [Nat.choose]
  exact est

theorem codimension_four_cutoff_on_support {n r k : ℕ} (F : Finset (KSub n (r+1)))
    (V : Finset (Fin n)) (covers : ∀ t : F, t.val.val ⊆ V)
    (small : V.card ≤ r+5) (start : V.card-r ≤ k) : WithinBudget F k := by
  obtain ⟨H,size,sums⟩ := on_support F V covers
  have b := codimension_four_cutoff H small start
  unfold WithinBudget at b ⊢
  rwa [sums,← size]

end LewLab13
