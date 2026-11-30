import LewRemainingEndpoints

open LewScissorsAndBookCovers LewLab LewLab9 LewLab11 LewLab21
namespace LewLab30

/-- Restore exterior facets one by one. A price of r+D per rank absorbs
the cross terms when every inserted facet has at most D old neighbors. -/
private theorem extend_affine {n r c D : ℕ} (S T : Finset (KSub n (r+1)))
    (dis : Disjoint S T) (fit : c ≤ S.card) (b : ℝ) (u : ℕ) (limit : u ≤ c-1)
    (hits : ∀ p ∈ T, (neighbors S p).card + u ≤ D+1)
    (base : ∀ i ≤ u, sumTopEigs S (c-i) ≤ b - ((r:ℝ)+D)*i)
    (i : ℕ) (room : T.card+i ≤ u) :
    sumTopEigs (S ∪ T) (c-i) ≤ b + T.card - ((r:ℝ)+D)*i := by
  classical
  induction T using Finset.induction_on generalizing i with
  | empty => simpa using base i (by simpa using room)
  | @insert p T hp ih =>
    have ds := Finset.disjoint_insert_right.mp dis
    let H := S ∪ T
    have off : p ∉ H := by simpa [H] using And.intro ds.1 hp
    have eq : S ∪ insert p T = insert p H := by ext; simp [H]
    have member : p ∈ insert p H := Finset.mem_insert_self ..
    have er : (insert p H).erase p=H := Finset.erase_insert off
    have deg : (neighbors H p).card ≤ D := by
      have card := Finset.card_union_le (neighbors S p) (neighbors T p)
      have ex : neighbors H p = neighbors S p ∪ neighbors T p := Finset.filter_union ..
      rw [← ex] at card
      have inside : (neighbors T p).card ≤ T.card := Finset.card_le_card (Finset.filter_subset ..)
      have bd := hits p (Finset.mem_insert_self ..)
      rw [Finset.card_insert_of_notMem hp] at room
      omega
    have subhits (q) (hq : q ∈ T) := hits q (Finset.mem_insert_of_mem hq)
    rw [Finset.card_insert_of_notMem hp] at room ⊢
    have old := ih ds.2 subhits i (by omega)
    have lower := ih ds.2 subhits (i+1) (by omega)
    have rank : c-(i+1)+1=c-i := by omega
    have greater : c-(i+1)+1 < (insert p H).card := by
      rw [Finset.card_insert_of_notMem off]
      have grow : S.card ≤ H.card := Finset.card_le_card Finset.subset_union_left
      omega
    have h := reinsert_affine (insert p H) ⟨p,member⟩ greater (D := D) (by simpa [er] using deg)
      (b + T.card - ((r:ℝ)+D)*i) (by
        rw [er]
        push_cast at lower
        linarith only [lower]) (by rwa [er,rank])
    rw [eq,← rank]
    push_cast
    linarith only [h]

/-- In a graph block the diagonal and the preceding rank follow from
missing-graph ranks one and two. Farther down, the ambient cap pays the
affine price whenever the displayed size condition holds. -/
theorem diagonal_few_exterior {n r c : ℕ} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+2+c) (hc : 4 ≤ c)
    (small : (F \ graphBlock F R).card + 3 ≤ c)
    (size : (c+1)*(c+2) ≤ 2*(graphBlock F R).card + 4*(c-((F \ graphBlock F R).card+1))+2)
    (fit : c ≤ (graphBlock F R).card) : WithinBudget F c := by
  let S := graphBlock F R
  let T := F \ S
  let u := T.card
  let D := u+2
  have sub : S ⊆ F := Finset.filter_subset ..
  have union : S ∪ T=F := Finset.union_sdiff_of_subset sub
  have dis : Disjoint S T := Finset.disjoint_sdiff
  let b := (S.card:ℝ)+((r:ℝ)+1)*c+(c.choose 2 : ℕ)
  have few : u+3 ≤ c := small
  have price : (c:ℝ)+1-D ≥ 0 := by
    apply sub_nonneg.mpr
    exact_mod_cast (show D ≤ c+1 by dsimp [D]; omega)
  have base (i) (hi : i ≤ u) : sumTopEigs S (c-i) ≤ b - (((r+1:ℕ):ℝ)+D)*i := by
    have dim' : n=r+2+((c-1)+1) := by omega
    have core (f) (hf : f ∈ S) : R.val ⊆ f.val := (Finset.mem_filter.mp hf).2
    by_cases low : i ≤ 1
    · have ok := common_core_budget S R dim' core (k := c-i) (by omega)
      unfold WithinBudget at ok
      interval_cases i
      · simpa [b] using ok
      · have ch := Nat.choose_succ_succ (c-1) 1
        rw [Nat.choose_one_right,show (c-1).succ=c by omega] at ch
        change c.choose 2 = c-1+(c-1).choose 2 at ch
        have binom : (c.choose 2:ℝ)=(c-1).choose 2 + ((c:ℝ)-1) := by
          rw [ch,Nat.cast_add,Nat.cast_sub (show 1 ≤ c by omega),Nat.cast_one,add_comm]
        have slope : (D:ℝ) ≤ c-1 := by
          have h : (D:ℝ)+1 ≤ c := by exact_mod_cast (show D+1 ≤ c by dsimp [D]; omega)
          linarith
        dsimp only [b]
        push_cast [Nat.cast_sub (show 1 ≤ c by omega)] at ok ⊢
        nlinarith only [ok,binom,slope]
    · have cap := sum_support_cap S Finset.univ (fun _ => Finset.subset_univ _) (c-i)
      simp only [Finset.card_univ,Fintype.card_fin] at cap
      have bound : ((c:ℝ)+1)*(c+2) ≤ 2*S.card+4*((c:ℝ)-(u+1))+2 := by
        have h : (c+1)*(c+2) ≤ 2*S.card+4*(c-(u+1))+2 := size
        have hn := (Nat.cast_le (α := ℝ)).mpr h
        push_cast [Nat.cast_sub (show u+1 ≤ c by omega)] at hn
        exact hn
      rw [Nat.cast_sub (by omega : i ≤ c),show (n:ℝ)=r+2+c by exact_mod_cast dim] at cap
      have two : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      dsimp only [b]
      have dr : (D:ℝ)=u+2 := by simp [D]
      push_cast
      nlinarith only [cap,bound,choose_two c,mul_nonneg (sub_nonneg.mpr two) price,
        dr,congrArg (fun x : ℝ => x*i) dr]
  have restored := extend_affine (c := c) (D := D) S T dis fit b u (by omega)
    (fun p hp => by
      have out : ¬ R.val ⊆ p.val := fun h => (Finset.mem_sdiff.mp hp).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)
      have bd := graph_block_cross F R p out
      dsimp only [S,D]; omega) base 0 (by simp [u])
  rw [union] at restored
  have cnt := Finset.card_union_of_disjoint dis
  rw [union] at cnt
  have cntR : (F.card:ℝ)=S.card+T.card := by exact_mod_cast cnt
  simpa [WithinBudget,b,cntR,add_assoc,add_left_comm,add_comm] using restored

/-- The sparse/dense alternatives remove the block-size condition when at
most (c-2)/6 facets lie outside a common core of size two below facet size. -/
theorem diagonal_near_graph {n r c : ℕ} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+2+c) (hc : 5 ≤ c) (few : 6*(F \ graphBlock F R).card+2 ≤ c) : WithinBudget F c := by
  by_cases sparse : 2*F.card ≤ c^2+1
  · exact diagonal_size_ranges F dim hc (Or.inl sparse)
  let S := graphBlock F R
  let t := (F \ S).card
  have count : t+S.card=F.card := by
    have sub : S ⊆ F := Finset.filter_subset ..
    dsimp only [t]
    rw [Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]
  change 6*t+2 ≤ c at few
  have cp : 3*c ≤ c^2 := by nlinarith only [Nat.mul_le_mul_right c (show 3 ≤ c by omega)]
  have back := Nat.sub_add_cancel (show t+1 ≤ c by omega)
  apply diagonal_few_exterior F R dim (by omega) (by change t+3 ≤ c; omega)
  · change (c+1)*(c+2) ≤ 2*S.card+4*(c-(t+1))+2
    nlinarith only [back,count,few,show c^2+2 ≤ 2*F.card by omega]
  · change c ≤ S.card
    omega

theorem weighted_near_graph_tail {n r c k : ℕ} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+2+c) (hc : 5 ≤ c) (few : 6*(F \ graphBlock F R).card+2 ≤ c)
    (w : KSub n (r+2) → ℝ) (lo : ∀ f ∈ F, 0 ≤ w f) (hi : ∀ f ∈ F, w f ≤ 1) (rank : c ≤ k) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + ((r:ℝ)+1)*k + (k.choose 2 : ℕ) := by
  have b := weighted_affine_bound F w lo hi (k := k) (a := 1) (b := ((r:ℝ)+1)*k+(k.choose 2 : ℕ))
    (fun H sub => by
      have inc : H \ graphBlock H R ⊆ F \ graphBlock F R := by
        intro p hp
        obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨sub mem,fun h => out (Finset.mem_filter.mpr ⟨mem,(Finset.mem_filter.mp h).2⟩)⟩
      have card := Finset.card_le_card inc
      have diag := diagonal_near_graph H R dim hc (by omega)
      simpa [WithinBudget,add_assoc] using (diagonal_iff_tail H dim).mp diag k rank)
  simpa [add_assoc] using b

end LewLab30
