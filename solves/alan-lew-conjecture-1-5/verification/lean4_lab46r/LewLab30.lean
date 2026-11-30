import LewGraphExtension
import LewLowRanks
import LewRidgeDiagonal
import LewSignedContact
import LewVertexDiagonal
import LewWeightCap

open LewScissorsAndBookCovers LewLab LewLab9 LewLab21
namespace LewLab30

/-- A weighted counterexample above the LAB-30 thresholds would require a
single unit-weight subfamily satisfying all three structural tests at once. -/
theorem diagonal_witness {n r c k : ℕ} (F : Finset (KSub n (r+2))) (dim : n=r+2+c)
    (hc : 27 ≤ c) (w : KSub n (r+2) → ℝ) (lo : ∀ f ∈ F, 0 ≤ w f)
    (hi : ∀ f ∈ F, w f ≤ 1) (rank : c ≤ k)
    (fail : (∑ f ∈ F, w f) + ((r:ℝ)+1)*k + (k.choose 2 : ℕ) < topSum (weightedLap_psd F w lo).1 k) :
    k=c ∧ ∃ H ⊆ F, ¬ WithinBudget H c ∧ c^2+1 < 2*H.card ∧ 2*H.card < c*(c+3) ∧
      (∃ R, c-2 ≤ (ridgeBlock H R).card) ∧
      (∀ R, c < 6*(H \ graphBlock H R).card+2) ∧
      (∀ v : Fin n, 2*(H.filter fun f => v ∉ f.val).card < c*(c+1)) := by
  have eq : k=c := by
    by_contra ne
    have high := weighted_universal_cutoff F w lo hi Finset.univ (fun _ _ => Finset.subset_univ _)
      (k := k) (by simp; omega)
    exact fail.not_ge (by simpa using high)
  subst k
  refine ⟨rfl,?_⟩
  have ex : ∃ H ⊆ F, ¬ WithinBudget H c := by
    by_contra! no
    have good := weighted_affine_bound F w lo hi (k := c) (a := 1)
      (b := ((r:ℝ)+1)*c+(c.choose 2 : ℕ))
      (fun H sub => by simpa [WithinBudget,add_assoc] using no H sub)
    exact fail.not_ge (by simpa [add_assoc] using good)
  obtain ⟨H,sub,no⟩ := ex
  have sizes := mt (diagonal_size_ranges H dim (by omega : 5 ≤ c)) no
  refine ⟨H,sub,no,by omega,by omega,?_,?_,?_⟩
  · by_contra! thin
    exact no (ridge_diagonal H dim hc (fun R => by have := thin R; omega))
  · intro R
    exact lt_of_not_ge (fun few => no (diagonal_near_graph H R dim (by omega) few))
  · intro v
    by_contra! enough
    have h := weighted_vertex_tail (r := r+1) dim (by omega) H v (fun _ => 1) (by simp) (by simp)
      (le_refl c) (by simpa using (Nat.cast_le (α := ℝ)).mpr enough)
    have lap : weightedLap H (fun _ => 1) = lapSimp H := by ext i j; simp [weightedLap_entry,lapSimp]
    rw [topSum_congr lap _ (lapSimp_posSemidef H).1,native_topSum] at h
    exact no (by simpa [WithinBudget] using h)

end LewLab30
