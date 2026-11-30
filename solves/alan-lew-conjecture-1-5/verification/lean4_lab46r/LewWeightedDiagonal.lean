import LewWeightedCutoff
import LewGraphDiagonal

open LewScissorsAndBookCovers LewLab9 LewLab11 LewLab
namespace LewLab21

private theorem unit_diagonal_estimate {n r c} (F : Finset (KSub n (r+1)))
    (dim : n=r+1+c) (hc : 5 ≤ c) :
    (3*(c:ℝ)+1)*(sumTopEigs F c - F.card - r*c) ≤
      c*((c:ℝ)*(c-1)+F.card-1) := by
  have cp : (5:ℝ) ≤ c := by exact_mod_cast hc
  have mp : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
  by_cases sat : F.card ≤ c
  · have h := saturated F sat
    rw [h]
    have le : (F.card:ℝ) ≤ c := by exact_mod_cast sat
    have t := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) r) (sub_nonpos.mpr le)
    have u := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*(c:ℝ)+1 by positivity) t
    have v := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (show 0 ≤ (c:ℝ)*(c-1)+F.card-1 by nlinarith)
    nlinarith only [u,v]
  by_cases small : 2*F.card ≤ (c+1)*(c+2)
  · obtain ⟨B,pos,_,pay⟩ := trimmed_cost_bound F dim hc small
    have h := trimmed_spectral_bound F B pos (by omega : 0<c) (by omega)
    have hm : (0:ℝ)<F.card := by exact_mod_cast (show 0<F.card by omega)
    apply le_of_mul_le_mul_left (a := 4*(F.card:ℝ)) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 3*(c:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (α := ℝ) c)]
  · have h := sum_support_cap F Finset.univ (fun _ => Finset.subset_univ _) c
    simp only [Finset.card_univ,Fintype.card_fin] at h
    have d : (n:ℝ)=r+1+c := by exact_mod_cast dim
    have big : ((c:ℝ)+1)*(c+2) ≤ 2*F.card := by exact_mod_cast (le_of_not_ge small)
    rw [d] at h
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 3*(c:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left big (show 0 ≤ (4*(c:ℝ)+1)/2 by positivity),cp,
      sq_nonneg (c:ℝ)]

/-- An affine diagonal estimate in the total weight, valid on every support. -/
theorem weighted_diagonal_estimate {n r c} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) (dim : n=r+1+c) (hc : 5 ≤ c) :
    (3*(c:ℝ)+1)*(topSum (weightedLap_psd F w lo).1 c - (∑ f ∈ F, w f) - r*c) ≤
      c*((c:ℝ)*(c-1)+(∑ f ∈ F, w f)-1) := by
  let P : ℝ := 3*c+1
  have pos : 0<P := by dsimp [P]; positivity
  let a := (P+c)/P
  let b := (P*r*c+c*(c*(c-1)-1))/P
  have ae : a*P=P+c := div_mul_cancel₀ _ pos.ne'
  have be : b*P=P*r*c+c*(c*(c-1)-1) := div_mul_cancel₀ _ pos.ne'
  have est := weighted_affine_bound F w lo hi (a := a) (b := b) (k := c) (fun H _ => by
    apply (mul_le_mul_iff_left₀ pos).mp
    have u := unit_diagonal_estimate H dim hc
    change P*(_ - _ - _) ≤ _ at u
    nlinarith only [u,congrArg (fun z : ℝ => z*(H.card:ℝ)) ae,be])
  change P*(_ - _ - _) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right est pos.le,
    congrArg (fun z : ℝ => z*(∑ f ∈ F, w f)) ae,be]

theorem weighted_diagonal_size_ranges {n r c} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) (dim : n=r+1+c) (hc : 5 ≤ c)
    (size : 2*(∑ f ∈ F, w f) ≤ (c:ℝ)^2+1 ∨ (c:ℝ)*(c+3) ≤ 2*(∑ f ∈ F, w f)) :
    topSum (weightedLap_psd F w lo).1 c ≤ (∑ f ∈ F, w f) + r*c + (c.choose 2 : ℕ) := by
  rcases size with small|large
  · have h := weighted_diagonal_estimate F w lo hi dim hc
    apply le_of_mul_le_mul_left (a := 3*(c:ℝ)+1) _ (by positivity)
    nlinarith only [h,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) c),
      congrArg (fun z : ℝ => (3*c+1)*z) (choose_two c)]
  · have h := weighted_affine_bound F w lo hi (a := 0) (b := (c:ℝ)*n) (k := c) (fun H _ => by
      simpa using sum_support_cap H Finset.univ (fun _ => Finset.subset_univ _) c)
    have d : (n:ℝ)=r+1+c := by exact_mod_cast dim
    simp only [zero_mul,zero_add,d] at h
    nlinarith only [h,large,choose_two c]

/-- On a graph block both diagonal ranks lift to arbitrary facet weights. -/
theorem weighted_graph_block {n r s k} (h : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))
    (w : KSub n (r+1) → ℝ) (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1)
    (V : Finset (Fin n)) (size : V.card=s+3) (sub : ∀ t : dualFamily h F, t.val.val ⊆ V)
    (ranks : k=s+1 ∨ k=s) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + r*k + (k.choose 2 : ℕ) := by
  have b := weighted_affine_bound F w lo hi (a := 1) (b := (r:ℝ)*k+(k.choose 2 : ℕ))
    (k := k) (fun H incl => by
      have dsub : dualFamily h H ⊆ dualFamily h F := Finset.map_subset_map.mpr incl
      simpa [WithinBudget,add_assoc] using graph_block_budget h H V size
        (fun t => sub ⟨t.val,dsub t.property⟩) ranks)
  simpa [add_assoc] using b

end LewLab21
