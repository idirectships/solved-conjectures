import LewFanCount
import LewSmallSupport
import LewTriangleBounds
import LewRelabel
import LewDensity

open LewScissorsAndBookCovers LewLab9
namespace LewLab11

def triangleCases : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6,3,15,24),(7,4,19,28),(8,5,23,34),(8,4,22,50),(9,5,26,54)]

private theorem five_ground (H : Finset (Tri 5)) {m l t p : ℕ}
    (hm : H.card=m) (test : (m,l,t,p) ∈ triangleCases) : sumTopEigs H l ≤ t := by
  have cap := sum_support_cap H Finset.univ (fun _ => Finset.subset_univ _) l
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at cap
  have size : H.card+Hᶜ.card=10 := by rw [Finset.card_add_card_compl]; decide +kernel
  simp only [triangleCases,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at test
  rcases test with h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩
  · norm_num at cap ⊢; linarith
  · have tr := five_vertex_transfer H 4 2 (by decide) (by decide)
    have low := second_index_all Hᶜ
    rw [show Hᶜ.card=3 by omega] at tr low
    norm_num at tr low ⊢
    linarith
  · have tr := five_vertex_transfer H 5 1 (by decide) (by decide)
    have low := first_index_all Hᶜ
    rw [show Hᶜ.card=2 by omega] at tr low
    norm_num at tr low ⊢
    linarith
  · norm_num at cap ⊢; linarith
  · norm_num at cap ⊢; linarith

/-- All five complementary inequalities in LAB-9, on any ambient vertex set. -/
theorem triangle_threshold {n m l t p} (F : Finset (Tri n)) (hm : F.card=m)
    (test : (m,l,t,p) ∈ triangleCases) : sumTopEigs F l ≤ t := by
  have data : (m,p) ∈ contactLimits ∧ l ≤ m ∧ 3*l ≤ t ∧
      p*l*(m-l) ≤ m*(t-3*l)^2 ∧ 3*m+l ≤ t+6 ∧ 4*l ≤ t := by
    simp only [triangleCases,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at test
    rcases test with h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> decide
  obtain ⟨limits,fits,base,gate,pay,small⟩ := data
  by_cases high : ∃ v, 6 ≤ (through F v).card
  · obtain ⟨v,hv⟩ := high
    have cost : 3*(m:ℝ)+l ≤ t+6 := by exact_mod_cast pay
    have degree : (6:ℝ) ≤ (through F v).card := by exact_mod_cast hv
    have b := triangle_star_bound F v l
    rw [hm] at b
    linarith
  let V := F.biUnion Subtype.val
  have covers (i : F) : i.val.val ⊆ V := fun _ hx => Finset.mem_biUnion.mpr ⟨i,i.property,hx⟩
  by_cases wide : 5 < V.card
  · have bd := sparse_contacts F (hm ▸ limits) (fun v => by
      have := not_exists.mp high v; omega) wide
    apply triangle_moment_bound F (hm ▸ fits) base
    calc twiceRidgePairs F*l*(F.card-l) ≤ p*l*(F.card-l) := by gcongr
         _ ≤ _ := hm ▸ gate
  by_cases four : V.card ≤ 4
  · have b := sum_support_cap F V covers l
    exact b.trans (by exact_mod_cast (show l*V.card ≤ t by
      have := Nat.mul_le_mul_left l four; omega))
  have cmp {q : ℕ} (eq : V.card=q) : ∃ H : Finset (Tri q),
      H.card=m ∧ sumTopEigs F l = sumTopEigs H l := by
    subst q
    obtain ⟨H,card,all⟩ := on_support F V covers
    exact ⟨H,card.trans hm,all l⟩
  obtain ⟨H,card,eq⟩ := cmp (show V.card=5 by omega)
  exact eq.trans_le (five_ground H card test)

theorem triangle_six_rank_three {n} (F : Finset (Tri n)) (h : F.card=6) :
    sumTopEigs F 3 ≤ 15 := triangle_threshold (p := 24) F h (by decide)

theorem triangle_seven_rank_four {n} (F : Finset (Tri n)) (h : F.card=7) :
    sumTopEigs F 4 ≤ 19 := triangle_threshold (p := 28) F h (by decide)

theorem triangle_eight_rank_five {n} (F : Finset (Tri n)) (h : F.card=8) :
    sumTopEigs F 5 ≤ 23 := triangle_threshold (p := 34) F h (by decide)

theorem triangle_eight_rank_four {n} (F : Finset (Tri n)) (h : F.card=8) :
    sumTopEigs F 4 ≤ 22 := triangle_threshold (p := 50) F h (by decide)

theorem triangle_nine_rank_five {n} (F : Finset (Tri n)) (h : F.card=9) :
    sumTopEigs F 5 ≤ 26 := triangle_threshold (p := 54) F h (by decide)

private theorem exact_three_missing {r} (F : Finset (KSub (r+4) (r+1))) (k : ℕ) :
    WithinBudget F k := by
  rcases three_missing_base (k := k) F Finset.univ (fun _ => Finset.subset_univ _) (by simp)
    with done | ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩
  · exact done
  · let H := dualFamily (s := 2) (by omega) F
    have h : H.card = F.card := Finset.card_map ..
    interval_cases eq : F.card
    · exact (triangle_base_thresholds F eq (l := 3) (t := 15) (by decide)).mpr
        (triangle_six_rank_three H h)
    · exact (triangle_base_thresholds F eq (l := 4) (t := 19) (by decide)).mpr
        (triangle_seven_rank_four H h)
    · exact (triangle_base_thresholds F eq (l := 5) (t := 23) (by decide)).mpr
        (triangle_eight_rank_five H h)
  · let H := dualFamily (s := 2) (by omega) F
    have h : H.card = F.card := Finset.card_map ..
    interval_cases eq : F.card
    · exact (triangle_base_thresholds F eq (l := 4) (t := 22) (by decide)).mpr
        (triangle_eight_rank_four H h)
    · exact (triangle_base_thresholds F eq (l := 5) (t := 26) (by decide)).mpr
        (triangle_nine_rank_five H h)

/-- Lew's inequality at every rank for facets omitting at most three vertices. -/
theorem codimension_le_three {n r : ℕ} (F : Finset (KSub n (r+1)))
    (small : n ≤ r+4) (k : ℕ) : WithinBudget F k := by
  by_cases low : n ≤ r+3
  · exact two_missing_vertices F Finset.univ (fun _ => Finset.subset_univ _) (by simpa using low) k
  obtain rfl : n = r+4 := by omega
  exact exact_three_missing F k

theorem codimension_le_three_on_support {n r : ℕ} (F : Finset (KSub n (r+1)))
    (V : Finset (Fin n)) (covers : ∀ i : F, i.val.val ⊆ V) (small : V.card ≤ r+4)
    (k : ℕ) : WithinBudget F k := by
  obtain ⟨H,card,sums⟩ := on_support F V covers
  have b := codimension_le_three H small k
  unfold WithinBudget at b ⊢
  rwa [sums,← card]

end LewLab11
