import LewWeightedCutoff

open LewScissorsAndBookCovers LewLab LewLab21
namespace LewLab30

theorem weighted_first_index {n r} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) :
    topSum (weightedLap_psd F w lo).1 1 ≤ (∑ f ∈ F, w f) + r := by
  simpa using weighted_affine_bound F w lo hi (k := 1) (a := 1) (b := r)
    (fun H _ => by simpa using first_index_all H)

theorem weighted_second_index {n r} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) :
    topSum (weightedLap_psd F w lo).1 2 ≤ (∑ f ∈ F, w f) + 2*r+1 := by
  simpa [add_assoc] using weighted_affine_bound F w lo hi (k := 2) (a := 1) (b := 2*r+1)
    (fun H _ => by simpa [add_assoc] using second_index_all H)

end LewLab30
