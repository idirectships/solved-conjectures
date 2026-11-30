import LewRemainingEndpoints
import LewWeightedDiagonal

open LewScissorsAndBookCovers LewLab9 LewLab11 LewLab21 LewLab
namespace LewLab30

private theorem clique_payment {d s t : ℝ} (hd : 23 ≤ d) (hs : d+2 ≤ s) (ht : 0 ≤ t)
    (size : 2*(s+t) ≤ (d+4)*(d+7)) :
    (3*d+1)*(5*s+4*t) + 4*t*(d*(d-1)+t-1) ≤ 4*(s+t)*(d*(d-1)+(s+t)-1) := by
  let x := d-23
  let y := s-(d+2)
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have cap : 0 ≤ (d+4)*(d+7)-2*(d+2)-2*t := by linarith
  have credit := mul_nonneg (show 0 ≤ 2*(d-3) by linarith) cap
  suffices h : 0 ≤ 4*(s+t)*(d*(d-1)+(s+t)-1) -
      ((3*d+1)*(5*s+4*t) + 4*t*(d*(d-1)+t-1)) -
      2*(d-3)*((d+4)*(d+7)-2*(d+2)-2*t) by linarith only [h,credit]
  rw [show s=d+2+y by dsimp [y]; ring,show d=23+x by dsimp [x]; ring]
  ring_nf
  positivity

/-- The walk parameter measures the largest ridge book. Trimming large
cofaces lets this parameter be smaller than the ambient codimension. -/
private theorem ridge_trim {n r d} (F : Finset (KSub n (r+1)))
    (cap : ∀ R, (ridgeBlock F R).card ≤ d+1) (hd : 23 ≤ d)
    (small : 2*F.card ≤ (d+4)*(d+7)) :
    ∃ B : Matrix (KSub n (r+1)) (KSub n (r+1)) ℝ, B.PosSemidef ∧
      (∀ i j, i ∉ F → B i j=0) ∧
      (3*(d:ℝ)+1)*trimCost F B ≤ 4*F.card*(d*(d-1 : ℝ)+F.card-1) := by
  classical
  by_cases heavy : ∃ Q, d+2 ≤ (cofaceBlock F Q).card
  · obtain ⟨Q,big⟩ := heavy
    let S := cofaceBlock F Q
    let T := F \ S
    have sub : S ⊆ F := Finset.filter_subset ..
    have tsub : T ⊆ F := Finset.sdiff_subset
    have size : T.card+S.card=F.card := by
      change (F \ S).card+S.card=F.card
      rw [Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]
    change d+2 ≤ S.card at big
    have dec : T.card < F.card := by omega
    have tcap (R) : (ridgeBlock T R).card ≤ d+1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ tsub)).trans (cap R)
    obtain ⟨B,pos,out,pay⟩ := ridge_trim T tcap hd (by omega)
    obtain ⟨D,p,supp,bd⟩ := add_coface F Q B pos out
    refine ⟨D,p,supp,?_⟩
    have mass : (S.card:ℝ)+T.card=F.card := by exact_mod_cast (show S.card+T.card=F.card by omega)
    have bound := clique_payment (d := (d:ℝ)) (s := (S.card:ℝ)) (t := (T.card:ℝ))
      (by exact_mod_cast hd) (by exact_mod_cast big) (Nat.cast_nonneg _)
      (by rw [mass]; exact_mod_cast small)
    change trimCost F D ≤ trimCost T B + 5*S.card+4*T.card at bd
    rw [mass] at bound
    nlinarith only [bound,pay,mul_le_mul_of_nonneg_left bd (show 0 ≤ 3*(d:ℝ)+1 by positivity)]
  · refine ⟨0,Matrix.PosSemidef.zero,fun _ _ _ => rfl,?_⟩
    rw [untrimmed_cost]
    have walk := bounded_clique_walk F cap (by omega) (fun Q => by have := not_exists.mp heavy Q; omega)
    have b := (Nat.cast_le (α := ℝ)).mpr walk
    push_cast [Nat.cast_sub (show 1 ≤ d by omega)] at b
    linarith
termination_by F.card

theorem ridge_diagonal {n r c} (F : Finset (KSub n (r+1))) (dim : n=r+1+c)
    (hc : 27 ≤ c) (cap : ∀ R, (ridgeBlock F R).card ≤ c-3) : WithinBudget F c := by
  by_cases dense : c*(c+3) ≤ 2*F.card
  · exact diagonal_size_ranges F dim (by omega) (Or.inr dense)
  by_cases sat : F.card ≤ c
  · exact (saturated_bound F sat).2
  let d := c-4
  have cd : c=d+4 := by dsimp [d]; omega
  obtain ⟨B,pos,_,pay⟩ := ridge_trim F (d := d) (fun R => (cap R).trans (by omega))
    (by omega) (by rw [← cd,show d+7=c+3 by omega]; omega)
  have h := trimmed_spectral_bound F B pos (by omega : 0<c) (by omega)
  have cr : (c:ℝ)=d+4 := by exact_mod_cast cd
  have low : (27:ℝ) ≤ c := by exact_mod_cast hc
  have size : 2*(F.card:ℝ) ≤ c*(c+3) := by exact_mod_cast (le_of_not_ge dense)
  have price : 2*((d:ℝ)*(d-1)+F.card-1) ≤ (3*d+1)*((c:ℝ)-1) := by
    rw [cr] at size low ⊢
    nlinarith only [size,low]
  have hm : (0:ℝ)<F.card := by exact_mod_cast (show 0<F.card by omega)
  have bound : trimCost F B ≤ 2*F.card*((c:ℝ)-1) := by
    apply le_of_mul_le_mul_left (a := 3*(d:ℝ)+1) _ (by positivity)
    nlinarith only [pay,mul_le_mul_of_nonneg_left price (show 0 ≤ 2*(F.card:ℝ) by linarith only [hm])]
  unfold WithinBudget
  apply le_of_mul_le_mul_left (a := 4*(F.card:ℝ)) _ (by linarith only [hm])
  nlinarith only [h,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) c),
    congrArg (fun z : ℝ => (2*F.card)*z) (choose_two c)]

/-- The exact diagonal and its entire tail for ridge books missing at least four pages. -/
theorem weighted_ridge_tail {n r c k} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) (dim : n=r+1+c)
    (hc : 27 ≤ c) (cap : ∀ R, (ridgeBlock F R).card ≤ c-3) (rank : c ≤ k) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + r*k + (k.choose 2 : ℕ) := by
  have lifted := weighted_affine_bound F w lo hi (k := k) (a := 1) (b := (r:ℝ)*k+(k.choose 2 : ℕ))
    (fun H sub => by
      have diag := ridge_diagonal H dim hc (fun R =>
        (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (cap R))
      simpa [WithinBudget,add_assoc] using (diagonal_iff_tail H dim).mp diag k rank)
  simpa [add_assoc] using lifted

end LewLab30
