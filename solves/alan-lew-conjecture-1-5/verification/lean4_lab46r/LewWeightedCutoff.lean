import LewUniversalCutoff

open LewScissorsAndBookCovers LewLab9 LewLab11 LewLab
open Matrix hiding gram
namespace LewLab21

/-- The signed ridge Laplacian with one real weight per selected facet. -/
noncomputable def weightedLap {n r} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ) :=
  ∑ f ∈ F, w f • lapSimp {f}

theorem weightedLap_entry {n r} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (i j : KSub n r) :
    weightedLap F w i j = ∑ f ∈ F, w f * Bmat n r i f * Bmat n r j f := by
  simp [weightedLap,Matrix.sum_apply,lapSimp,mul_assoc]

theorem weightedLap_psd {n r} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) : (weightedLap F w).PosSemidef := by
  exact Matrix.posSemidef_sum F fun f hf => (lapSimp_posSemidef {f}).smul (lo f hf)

/-- Test the maximizing spectral projection against the subfamily of facets
whose projected energy exceeds the price a. This lifts any affine bound. -/
theorem weighted_affine_bound {n r k} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) {a b : ℝ}
    (unit : ∀ H ⊆ F, sumTopEigs H k ≤ a*H.card+b) :
    topSum (weightedLap_psd F w lo).1 k ≤ a*(∑ f ∈ F, w f)+b := by
  classical
  obtain ⟨P,hp,hc,tr,_,att⟩ := topSum_attained (weightedLap_psd F w lo).1 k
  let energy (f : KSub n (r+1)) := (lapSimp {f} * P).trace
  let H := F.filter (fun f => a < energy f)
  have lap : lapSimp H = ∑ f ∈ H, lapSimp {f} := by ext i j; simp [lapSimp,Matrix.sum_apply]
  have projected := contraction_topSum (lapSimp_posSemidef H) k hp hc tr
  rw [native_topSum,lap,Matrix.sum_mul,Matrix.trace_sum] at projected
  have bound := projected.trans (unit H (Finset.filter_subset ..))
  change ∑ f ∈ H, energy f ≤ _ at bound
  have scalar (f) (hf : f ∈ F) : w f*(energy f-a) ≤ if a < energy f then energy f-a else 0 := by
    split_ifs with pos
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (hi f hf)) (sub_nonneg.mpr pos.le)]
    · exact mul_nonpos_of_nonneg_of_nonpos (lo f hf) (by linarith)
  have price := Finset.sum_le_sum scalar
  rw [← Finset.sum_filter] at price
  change (∑ f ∈ F, w f*(energy f-a)) ≤ ∑ f ∈ H, (energy f-a) at price
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at price
  rw [← att,weightedLap,Matrix.sum_mul,Matrix.trace_sum]
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  change (∑ f ∈ F, w f*energy f) ≤ _
  linarith

/-- The universal cutoff for arbitrary real weights in the closed unit interval. -/
theorem weighted_universal_cutoff {n r k} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) (V : Finset (Fin n))
    (covers : ∀ f ∈ F, f.val ⊆ V) (start : V.card-r ≤ k) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + r*k + (k.choose 2 : ℕ) := by
  have b := weighted_affine_bound F w lo hi (k := k) (a := 1) (b := (r:ℝ)*k+(k.choose 2 : ℕ))
    (fun H sub => by simpa [WithinBudget,add_assoc] using
      universal_cutoff_on_support H V (fun f => covers _ (sub f.property)) start)
  simpa [add_assoc] using b

end LewLab21
