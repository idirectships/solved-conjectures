import LewFacetDeletion
import LewDiagonalBlocks

open LewScissorsAndBookCovers LewLab9 LewLab11 LewLab13 LewLab
namespace LewLab21

/-- With a common core of size p-2, the complementary family is supported
on its c+2 remaining labels. -/
theorem common_core_budget {n r c k} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+2+(c+1)) (core : ∀ i ∈ F, R.val ⊆ i.val) (ranks : k=c+1 ∨ k=c) :
    WithinBudget F k := by
  let h : ((r+1)+1)+(c+1)=n := by omega
  apply graph_block_budget h F R.valᶜ (by rw [Finset.card_compl,Fintype.card_fin,R.property]; omega) _ ranks
  intro t
  obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp t.property
  change faceComplement h u = t.val at eq
  rw [← eq]
  exact compl_le_compl (core u hu)

/-- One exterior facet can always be added to a graph block on the diagonal
when the omitted vertex count is at least four. -/
theorem diagonal_one_outsider {n r c} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+2+(c+1)) (hc : 3 ≤ c) (few : (F \ graphBlock F R).card ≤ 1) :
    WithinBudget F (c+1) := by
  let S := graphBlock F R
  let T := F \ S
  have sub : S ⊆ F := Finset.filter_subset ..
  have core : ∀ i ∈ S, R.val ⊆ i.val := fun _ hi => (Finset.mem_filter.mp hi).2
  by_cases empty : T=∅
  · have eq : F=S := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp empty) sub
    exact eq ▸ common_core_budget S R dim core (Or.inl rfl)
  have one : T.card=1 := by change T.card ≤ 1 at few; have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty); omega
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp one
  have member : t ∈ T := ht ▸ Finset.mem_singleton_self _
  have f := Finset.mem_sdiff.mp member
  have eq : F.erase t = S := by
    ext u
    constructor
    · intro hu
      by_contra no
      have h : u ∈ T := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hu).2,no⟩
      exact (Finset.mem_erase.mp hu).1 (Finset.mem_singleton.mp (ht ▸ h))
    · exact fun hu => Finset.mem_erase.mpr ⟨fun eq => f.2 (eq ▸ hu),sub hu⟩
  apply add_low_degree F ⟨t,f.1⟩
  · change (neighbors (F.erase t) t).card ≤ c
    rw [eq]
    exact (graph_block_cross F R t (fun h => f.2 (Finset.mem_filter.mpr ⟨f.1,h⟩))).trans hc
  · change WithinBudget (F.erase t) c
    rw [eq]
    exact common_core_budget S R dim core (Or.inr rfl)
  · change WithinBudget (F.erase t) (c+1)
    rw [eq]
    exact common_core_budget S R dim core (Or.inl rfl)

/-- The twelve unresolved rank/size pairs after the elementary tests in
codimension four, before exploiting specific facet structure. -/
def fourResidual (k m : ℕ) : Prop :=
  (k=3 ∧ 6 ≤ m ∧ m ≤ 11) ∨ (k=4 ∧ 8 ≤ m ∧ m ≤ 13)

theorem four_rank_or_size {n r k} (F : Finset (KSub n (r+1))) (dim : n=r+5) :
    WithinBudget F k ∨ fourResidual k F.card := by
  by_cases large : 5 ≤ k
  · exact Or.inl (universal_cutoff F (by omega))
  by_cases low : k ≤ 2
  · exact Or.inl (base_indices F k low)
  by_cases sat : F.card ≤ k
  · exact Or.inl (saturated_bound F sat).2
  by_cases cap : k*n ≤ F.card+r*k+k.choose 2
  · exact Or.inl (support_base F Finset.univ (fun _ => Finset.subset_univ _) (by simpa using cap))
  by_cases count : k*(F.card-k)*(F.card-1) ≤ (F.card-k+k.choose 2)^2
  · exact Or.inl (count_base F (by omega) count)
  right
  interval_cases k <;> norm_num [Nat.choose,dim,fourResidual] at cap count ⊢
  all_goals have hn : F.card ≤ 13 := by omega
  all_goals interval_cases h : F.card <;> norm_num at * <;> omega

/-- A minimum-size failing subfamily must have minimum degree at least its
failing rank. All smaller ranks are tested on the same finite universe. -/
theorem four_minimal_obstruction {n r k} (F : Finset (KSub n (r+1))) (dim : n=r+5)
    (fail : ¬ WithinBudget F k) :
    ∃ H ⊆ F, ∃ j, ¬ WithinBudget H j ∧ fourResidual j H.card ∧
      (∀ p : H, j ≤ (neighbors (H.erase p.val) p.val).card) := by
  classical
  let bad (m : ℕ) := ∃ H ⊆ F, H.card=m ∧ ∃ j, ¬ WithinBudget H j
  have ex : ∃ m, bad m := ⟨F.card,F,Finset.Subset.rfl,rfl,k,fail⟩
  obtain ⟨H,sub,size,j,wrong⟩ := Nat.find_spec ex
  have pair := (four_rank_or_size H dim (k := j)).resolve_left wrong
  refine ⟨H,sub,j,wrong,pair,fun p => ?_⟩
  have smaller : (H.erase p.val).card < Nat.find ex := by rw [← size]; exact Finset.card_erase_lt_of_mem p.property
  have valid (i : ℕ) : WithinBudget (H.erase p.val) i := by
    by_contra no
    exact Nat.find_min ex smaller ⟨H.erase p.val,(Finset.erase_subset ..).trans sub,rfl,i,no⟩
  by_contra! deg
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by rcases pair with h|h <;> omega)
  exact wrong (add_low_degree H p (by omega) (valid _) (valid _))

theorem four_graph_block_all_ranks {n r k} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+6) (core : ∀ i ∈ F, R.val ⊆ i.val) : WithinBudget F k := by
  by_cases low : k ≤ 2
  · exact base_indices F k low
  by_cases high : 5 ≤ k
  · exact universal_cutoff F (by omega)
  exact common_core_budget (c := 3) F R dim core (by omega)

theorem weighted_four_graph_block_all_ranks {n r k} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+6) (core : ∀ i ∈ F, R.val ⊆ i.val) (w : KSub n (r+2) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + ((r:ℝ)+1)*k + (k.choose 2 : ℕ) := by
  have h := weighted_affine_bound F w lo hi (k := k) (a := 1) (b := ((r:ℝ)+1)*k+(k.choose 2 : ℕ))
    (fun H sub => by simpa [WithinBudget,add_assoc] using
      four_graph_block_all_ranks H R dim (fun i hi => core i (sub hi)) (k := k))
  simpa [add_assoc] using h

end LewLab21
