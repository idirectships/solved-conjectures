import LewWeightedDiagonal

open LewScissorsAndBookCovers LewLab LewLab9 LewLab11 LewLab21
namespace LewLab30

/-- In the complementary family the vertex star consists exactly of the
original facets avoiding the chosen vertex. -/
private theorem dual_star_card {n r s} (h : (r+1)+(s+1)=n)
    (F : Finset (KSub n (r+1))) (v : Fin n) :
    (through (dualFamily h F) v).card = (F.filter fun f => v ∉ f.val).card := by
  let e := (faceComplement h).toEmbedding
  have eq : through (dualFamily h F) v = (F.filter fun f => v ∉ f.val).map e := by
    ext t
    simp only [through,dualFamily,Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨f,hf,rfl⟩,hv⟩
      exact ⟨f,⟨hf,Finset.mem_compl.mp hv⟩,rfl⟩
    · rintro ⟨f,⟨hf,hv⟩,rfl⟩
      exact ⟨⟨f,hf,rfl⟩,Finset.mem_compl.mpr hv⟩
  rw [eq,Finset.card_map]

/-- Removing one ambient label from the simplex eigenvalue cap costs at
most one unit per facet incident to that label, at every rank. -/
theorem vertex_cap {n r s} (dim : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))
    (v : Fin n) (k : ℕ) :
    sumTopEigs F k ≤ ((n:ℝ)-1)*k + (through F v).card := by
  have dimR : (r:ℝ)+1+(s+1)=n := by exact_mod_cast dim
  by_cases fit : k ≤ F.card
  · have bd := star_trace_bound (dualFamily dim F) v (F.card-k)
    rw [dual_star_card,show (dualFamily dim F).card = F.card from Finset.card_map ..] at bd
    have split := Finset.card_filter_add_card_filter_not (s := F) (p := fun f => v ∈ f.val)
    change (through F v).card + _ = F.card at split
    have cnt : ((through F v).card:ℝ) + (F.filter fun f => v ∉ f.val).card = F.card := by
      exact_mod_cast split
    rw [dual_top_sum dim F fit]
    rw [Nat.cast_sub fit] at bd
    linarith only [bd,cnt]
  · rw [saturated F (by omega)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (F.card:ℝ) ≤ k by exact_mod_cast (le_of_not_ge fit))
      (show (0:ℝ) ≤ r+1 by positivity),dimR,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) k),
      congrArg (fun z : ℝ => z*k) dimR, Nat.cast_nonneg (α := ℝ) (through F v).card]

/-- The affine lift permits a different price at each facet. -/
private theorem weighted_prices {n r k} (F : Finset (KSub n (r+1)))
    (w a : KSub n (r+1) → ℝ) (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1)
    (b : ℝ) (unit : ∀ H ⊆ F, sumTopEigs H k ≤ (∑ f ∈ H, a f)+b) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f*a f)+b := by
  classical
  obtain ⟨P,hp,hc,tr,_,att⟩ := topSum_attained (weightedLap_psd F w lo).1 k
  let energy (f : KSub n (r+1)) := (lapSimp {f} * P).trace
  let H := F.filter fun f => a f < energy f
  have lap : lapSimp H = ∑ f ∈ H, lapSimp {f} := by ext i j; simp [lapSimp,Matrix.sum_apply]
  have projected := contraction_topSum (lapSimp_posSemidef H) k hp hc tr
  rw [native_topSum,lap,Matrix.sum_mul,Matrix.trace_sum] at projected
  have bound := projected.trans (unit H (Finset.filter_subset ..))
  change ∑ f ∈ H, energy f ≤ _ at bound
  have scalar (f) (hf : f ∈ F) : w f*(energy f-a f) ≤ if a f < energy f then energy f-a f else 0 := by
    split_ifs with pos
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hi f hf)) (sub_nonneg.mpr pos.le)]
    · exact mul_nonpos_of_nonneg_of_nonpos (lo f hf) (by linarith)
  have price := Finset.sum_le_sum scalar
  rw [← Finset.sum_filter] at price
  change (∑ f ∈ F, w f*(energy f-a f)) ≤ ∑ f ∈ H, (energy f-a f) at price
  simp only [mul_sub,Finset.sum_sub_distrib] at price
  rw [← att,weightedLap,Matrix.sum_mul,Matrix.trace_sum]
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  change (∑ f ∈ F, w f*energy f) ≤ _
  linarith

theorem weighted_vertex_cap {n r s} (dim : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))
    (v : Fin n) (w : KSub n (r+1) → ℝ) (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1)
    (k : ℕ) : topSum (weightedLap_psd F w lo).1 k ≤ ((n:ℝ)-1)*k + ∑ f ∈ through F v, w f := by
  classical
  have lift := weighted_prices F w (fun f => if v ∈ f.val then 1 else 0) lo hi (((n:ℝ)-1)*k)
    (fun H _ => by simpa [through,Finset.sum_boole,add_comm] using vertex_cap dim H v k)
  simpa [through,mul_ite,Finset.sum_filter,add_comm] using lift

/-- At the exact diagonal a vertex avoided by weight at least c(c+1)/2
suffices, including in the interior of the former weight window. -/
theorem weighted_vertex_tail {n r c k : ℕ} (dim : n=r+1+c) (hc : 1 ≤ c)
    (F : Finset (KSub n (r+1))) (v : Fin n) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) (rank : c ≤ k)
    (mass : (c:ℝ)*(c+1) ≤ 2*(∑ f ∈ F with v ∉ f.val, w f)) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + r*k + (k.choose 2 : ℕ) := by
  rcases rank.eq_or_lt with rfl|lt
  · have h := weighted_vertex_cap (s := c-1) (by omega) F v w lo hi c
    have split := Finset.sum_filter_add_sum_filter_not F (fun f => v ∈ f.val) w
    change (∑ f ∈ through F v, w f) + _ = _ at split
    rw [show (n:ℝ)=r+1+c by exact_mod_cast dim] at h
    nlinarith only [h,split,mass,choose_two c]
  · exact weighted_universal_cutoff F w lo hi Finset.univ (fun _ _ => Finset.subset_univ _)
      (by simp; omega)

end LewLab30
