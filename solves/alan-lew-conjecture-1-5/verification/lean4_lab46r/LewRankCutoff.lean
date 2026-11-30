import LewClosure

open LewScissorsAndBookCovers LewLab9
namespace LewLab13

/-- Each further rank adds at most the size of the support, including in the padded tail. -/
theorem sum_succ_le_on_support {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V) (j : ℕ) :
    sumTopEigs F (j+1) ≤ sumTopEigs F j + V.card := by
  unfold sumTopEigs
  simp_rw [← entry_eq, gram_entry]
  rw [Fin.sum_univ_castSucc]
  apply add_le_add_right
  rw [entry_eq]
  split
  · exact eig_le_cap _ _ (upper_cap F V covers) _
  · positivity

/-- Starting at any verified index, charge subsequent eigenvalues to the support cap. -/
theorem sum_le_from_index {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V) {j k : ℕ} (hj : j ≤ k) :
    sumTopEigs F k ≤ sumTopEigs F j + ((k-j : ℕ) : ℝ) * V.card := by
  induction k, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have step := sum_succ_le_on_support F V covers k
    rw [show k+1-j = (k-j)+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- The budget slack is nondecreasing from the codimension endpoint onward. -/
theorem propagate_on_support {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V) {j k : ℕ} (start : V.card-r ≤ j)
    (hj : j ≤ k) (base : WithinBudget F j) : WithinBudget F k := by
  induction k, hj using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
    have cap : (V.card : ℝ) ≤ r+k := by exact_mod_cast (show V.card ≤ r+k by omega)
    have step := sum_succ_le_on_support F V covers k
    unfold WithinBudget at ih ⊢
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

/-- One boundary-rank inequality is equivalent to the whole proposed tail for this family. -/
theorem cutoff_iff_endpoint {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ t : F, t.val.val ⊆ V) :
    (∀ k, V.card-r ≤ k → WithinBudget F k) ↔ WithinBudget F (V.card-r) := by
  exact ⟨fun h => h _ le_rfl, fun h _ hk => propagate_on_support F V covers le_rfl hk h⟩

/-- A subfamily with m-k+j facets can pay rank j while the other k-j
ranks are charged at the ambient cap. Both dual ranks are exactly m-k. -/
theorem thin_to_rank {n r s j k : ℕ} (h : (r+1)+(s+1)=n)
    (F : Finset (KSub n (r+1))) (hj : j ≤ k) (hk : k ≤ F.card) :
    ∃ C ⊆ F, C.card = F.card-k+j ∧
      sumTopEigs F k ≤ (n : ℝ)*(k-j : ℕ) + sumTopEigs C j := by
  classical
  obtain ⟨C, sub, size⟩ := Finset.exists_subset_card_eq (s := F)
    (show F.card-k+j ≤ F.card by omega)
  refine ⟨C,sub,size,?_⟩
  let H := dualFamily h F
  let T := dualFamily h C
  have incl : T ⊆ H := Finset.map_subset_map.mpr sub
  have rem := trace_bound (H \ T) (F.card-k)
  have split := LewLab.subfamily_sum_bound H T incl (F.card-k)
  have cardH : H.card = F.card := Finset.card_map ..
  have cardT : T.card = C.card := Finset.card_map ..
  rw [Finset.card_sdiff_of_subset incl, cardH, cardT, show F.card-C.card=k-j by omega] at rem
  rw [dual_top_sum h F hk,dual_top_sum h C (by omega),show C.card-j=F.card-k by omega]
  change (n:ℝ)*k - F.card*(s+1) + sumTopEigs H (F.card-k) ≤
    n*(k-j : ℕ) + (n*j - C.card*(s+1) + sumTopEigs T (F.card-k))
  have count : (F.card:ℝ) = C.card + ((k-j : ℕ):ℝ) := by
    exact_mod_cast (show F.card=C.card+(k-j) by omega)
  push_cast [Nat.cast_sub hj] at rem count ⊢
  nlinarith only [rem,split,congrArg (fun x : ℝ => x*(s+1)) count]

/-- The rank-two estimate on the thinned family gives a dimension-free tail at k ≥ 2c-1. -/
theorem rank_two_tail {n r k : ℕ} (F : Finset (KSub n (r+1)))
    (start : 2*(n-r) ≤ k+3) : WithinBudget F k := by
  by_cases small : n ≤ r+4
  · exact LewLab11.codimension_le_three F small k
  by_cases low : k ≤ 2
  · exact base_indices F k low
  by_cases sat : F.card ≤ k
  · exact (saturated_bound F sat).2
  obtain ⟨C,_,size,bd⟩ := thin_to_rank (s := n-r-2) (by omega) F
    (by omega : 2 ≤ k) (by omega)
  have base := base_indices C 2 le_rfl
  have card : (C.card : ℝ) + k = F.card + 2 := by
    exact_mod_cast (show C.card+k=F.card+2 by omega)
  have dim : 2*(n:ℝ) ≤ 2*r+k+3 := by
    exact_mod_cast (show 2*n ≤ 2*r+k+3 by omega)
  have two : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  unfold WithinBudget at base ⊢
  rw [Nat.cast_sub (by omega : 2 ≤ k)] at bd
  norm_num at base bd
  nlinarith only [bd,base,card,choose_two k,mul_le_mul_of_nonneg_right dim (sub_nonneg.mpr two)]

theorem rank_two_tail_on_support {n r k : ℕ} (F : Finset (KSub n (r+1)))
    (V : Finset (Fin n)) (covers : ∀ t : F, t.val.val ⊆ V)
    (start : 2*(V.card-r) ≤ k+3) : WithinBudget F k := by
  obtain ⟨H,size,sums⟩ := LewLab11.on_support F V covers
  have base := rank_two_tail H start
  unfold WithinBudget at base ⊢
  rwa [sums,← size]

/-- Average facet adjacency at most twice the preceding rank pays the spectral budget. -/
theorem rank_from_contacts {n r k : ℕ} (F : Finset (KSub n (r+1)))
    (sparse : twiceRidgePairs F ≤ 2*(k-1)*F.card) : WithinBudget F k := by
  by_cases low : k ≤ 2
  · exact base_indices F k low
  by_cases sat : F.card ≤ k
  · exact (saturated_bound F sat).2
  have cap := (Nat.cast_le (α := ℝ)).mpr sparse
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at cap
  have hk : (k:ℝ) ≤ F.card := by exact_mod_cast (show k ≤ F.card by omega)
  have paid := lew_ridge_moment_criterion F k (by
    calc (twiceRidgePairs F:ℝ)*k*(F.card-k) ≤ 2*(k-1)*F.card*k*(F.card-k) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
             (sub_nonneg.mpr hk)
         _ = 4*(k.choose 2:ℝ)*F.card*(F.card-k) := by
           linear_combination -(2*(F.card:ℝ)*(F.card-k)) * choose_two k
         _ ≤ F.card*(F.card-k+(k.choose 2:ℝ))^2 := by
           nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card)
             (sq_nonneg ((F.card:ℝ)-k-(k.choose 2:ℝ)))])
  simpa [WithinBudget,add_right_comm] using paid

/-- The requested endpoint and its entire tail for families with at most
2c ordered ridge contacts per facet on average. -/
theorem cutoff_of_sparse_contacts {n r k : ℕ} (F : Finset (KSub n (r+1)))
    (V : Finset (Fin n)) (covers : ∀ t : F, t.val.val ⊆ V) (start : V.card-r ≤ k)
    (sparse : twiceRidgePairs F ≤ 2*(V.card-r-1)*F.card) : WithinBudget F k := by
  apply propagate_on_support F V covers le_rfl start
  exact rank_from_contacts F sparse

/-- At each fixed positive codimension s+1 the endpoint reduces to finitely
many complementary families, independently of the original dimension. -/
theorem cutoff_of_finite_dual_bounds {n r s k : ℕ} (h : (r+1)+(s+1)=n)
    (F : Finset (KSub n (r+1))) (start : s+2 ≤ k)
    (test : ∀ (p : ℕ) (H : Finset (KSub p (s+1))),
      s+2 < H.card → H.card < (s+3).choose 2 → p ≤ (s+1)*H.card →
      sumTopEigs H (H.card-(s+2)) ≤
        ((s+2 : ℕ):ℝ)*(H.card-(s+2) : ℕ) + ((s+2).choose 2 : ℕ)) :
    WithinBudget F k := by
  apply propagate_on_support F Finset.univ (fun _ => Finset.subset_univ _)
    (j := s+2) (by simp; omega) start
  by_cases sat : F.card ≤ s+2
  · exact (saturated_bound F sat).2
  by_cases dense : (s+3).choose 2 ≤ F.card
  · exact LewLab11.all_dimension_density F (by rwa [show n-r+1=s+3 by omega]) _
  apply (dual_budget_iff h F (by omega : s+2 ≤ F.card)).mpr
  let D := dualFamily h F
  let V := D.biUnion Subtype.val
  have sizeD : D.card = F.card := Finset.card_map ..
  obtain ⟨H,sizeH,sums⟩ := LewLab11.on_support D V
    (fun f x hx => Finset.mem_biUnion.mpr ⟨f.val,f.property,hx⟩)
  have bound : V.card ≤ (s+1)*H.card := by
    calc V.card ≤ ∑ t ∈ D, t.val.card := Finset.card_biUnion_le
         _ = ∑ _t ∈ D, (s+1) := Finset.sum_congr rfl (fun t _ => t.property)
         _ = _ := by simp [sizeH, Nat.mul_comm]
  have est := test _ H (by omega) (by omega) bound
  change sumTopEigs D _ ≤ _
  rw [sums]
  simpa only [sizeH,sizeD] using est

end LewLab13
