import LewDenseCliques

open LewScissorsAndBookCovers LewLab9 LewLab11
namespace LewLab21

/-- Once the diagonal of a given family is known, all larger ranks are covered. -/
theorem diagonal_iff_tail {n r c} (F : Finset (KSub n (r+1))) (dim : n=r+1+c) :
    WithinBudget F c ↔ ∀ k, c ≤ k → WithinBudget F k := by
  refine ⟨fun base k hk => ?_,fun all => all c le_rfl⟩
  rcases hk.eq_or_lt with rfl|lt
  · exact base
  · exact universal_cutoff F (by omega)

/-- Transport a failing unit family to its complementary facets on their
active labels. Both the rank and the amount owed are preserved exactly. -/
private theorem dual_obstruction {n r s k} (dim : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))
    (no : ¬ WithinBudget F k) :
    ∃ p, ∃ H : Finset (KSub p (s+1)), H.card=F.card ∧ p ≤ (s+1)*H.card ∧
      ((s+2 : ℕ):ℝ)*(H.card-k : ℕ)+(k.choose 2 : ℕ) < sumTopEigs H (H.card-k) := by
  have fit : k ≤ F.card := by by_contra! h; exact no (saturated_bound F h.le).2
  let D := dualFamily dim F
  let V := D.biUnion Subtype.val
  obtain ⟨H,size,sums⟩ := on_support D V (fun i _ hv => Finset.mem_biUnion.mpr ⟨i.val,i.property,hv⟩)
  have count : H.card=F.card := size.trans (Finset.card_map ..)
  refine ⟨V.card,H,count,?_,?_⟩
  · calc V.card ≤ ∑ t ∈ D, t.val.card := Finset.card_biUnion_le
         _ = ∑ _ ∈ D, (s+1) := Finset.sum_congr rfl fun t _ => t.property
         _ = _ := by simp [size,Nat.mul_comm]
  · have strict := lt_of_not_ge fun h => no ((dual_budget_iff dim F fit).mpr h)
    change _ < sumTopEigs D (F.card-k) at strict
    rw [sums] at strict
    simpa only [count] using strict

/-- An unrestricted diagonal proof for c ≥ 5 needs only the open size
interval and at most c*m labels in the complementary family. -/
theorem diagonal_obstruction {n r s} (dim : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))
    (hc : 5 ≤ s+1) (no : ¬ WithinBudget F (s+1)) :
    ∃ p, ∃ H : Finset (KSub p (s+1)), H.card=F.card ∧ p ≤ (s+1)*H.card ∧
      (s+1)^2+1 < 2*H.card ∧ 2*H.card < (s+1)*(s+1+3) ∧
      ((s+2 : ℕ):ℝ)*(H.card-(s+1) : ℕ)+((s+1).choose 2 : ℕ) <
        sumTopEigs H (H.card-(s+1)) := by
  have sizes := mt (diagonal_size_ranges F dim.symm hc) no
  obtain ⟨p,H,size,bound,fail⟩ := dual_obstruction dim F no
  exact ⟨p,H,size,bound,by omega,by omega,fail⟩

/-- A single finite check on tetrahedra would close all ranks in codimension
four. The ambient dimension of the original family is unrestricted. -/
theorem four_obstruction_on_active_labels {n r k} (F : Finset (KSub n (r+1))) (dim : n=r+5)
    (no : ¬ WithinBudget F k) :
    ∃ (j p : ℕ) (H : Finset (KSub p 4)), p ≤ 4*H.card ∧ p ≤ 52 ∧
      ((j=3 ∧ 7 ≤ H.card ∧ H.card ≤ 11) ∨ (j=4 ∧ 11 ≤ H.card ∧ H.card ≤ 13)) ∧
      5*(H.card-j : ℕ)+(j.choose 2 : ℝ) < sumTopEigs H (H.card-j) := by
  obtain ⟨C,_,j,fail,pair,_⟩ := four_remaining_pairs F dim no
  obtain ⟨p,H,size,bound,bad⟩ := dual_obstruction (s := 3) (by omega) C fail
  refine ⟨j,p,H,bound,by omega,by rwa [size],?_⟩
  simpa using bad

end LewLab21
