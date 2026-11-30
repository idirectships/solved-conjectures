import LewFourResidual

open LewScissorsAndBookCovers LewLab9 LewLab11 LewLab13 LewLab
namespace LewLab21

def exchangeClique {n r} (F : Finset (KSub n (r+1))) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, i ≠ j → (i.val \ j.val).card=1

/-- Removing one endpoint of each missing adjacency produces a clique. -/
theorem clique_from_contacts {n r} (F : Finset (KSub n (r+1))) :
    ∃ C ⊆ F, exchangeClique C ∧ contacts F F + 2*(F.card-C.card) ≤ F.card*(F.card-1) := by
  classical
  by_cases full : exchangeClique F
  · exact ⟨F,Finset.Subset.rfl,full,by simpa using contacts_self_le F⟩
  unfold exchangeClique at full
  push Not at full
  obtain ⟨u,hu,v,hv,ne,off⟩ := full
  let H := F.erase u
  have dec : H.card < F.card := Finset.card_erase_lt_of_mem hu
  have size : H.card+1=F.card := by rw [show H.card=F.card-1 from Finset.card_erase_of_mem hu]; omega
  have union : {u} ∪ H = F := by simp [H,hu]
  have dis : Disjoint {u} H := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
  have cost := contacts_self_split dis
  rw [union,contacts_sym H {u}] at cost
  simp only [contacts,Finset.sum_singleton,neighbors,Finset.sdiff_self,
    Finset.filter_singleton,Finset.card_empty,zero_ne_one,if_false,zero_add] at cost
  have vv : v ∈ H := Finset.mem_erase.mpr ⟨ne.symm,hv⟩
  have bound : (neighbors H u).card ≤ (H.erase v).card := by
    exact Finset.card_le_card fun i hi => Finset.mem_erase.mpr
      ⟨fun eq => off (eq ▸ (Finset.mem_filter.mp hi).2),(Finset.mem_filter.mp hi).1⟩
  rw [Finset.card_erase_of_mem vv] at bound
  obtain ⟨C,sub,clique,price⟩ := clique_from_contacts H
  refine ⟨C,sub.trans (Finset.erase_subset ..),clique,?_⟩
  have positive := Finset.card_pos.mpr ⟨v,vv⟩
  have subCard := Finset.card_le_card sub
  have deg : (H.filter (fun i => (u.val \ i.val).card=1)).card+1 ≤ H.card := by
    change (neighbors H u).card+1 ≤ H.card; omega
  change contacts F F = _ at cost
  change _ = 2*(H.filter (fun i => (u.val \ i.val).card=1)).card+contacts H H at cost
  rw [← size, Nat.add_sub_cancel, show H.card+1-C.card = (H.card-C.card)+1 by omega]
  have pred := Nat.sub_add_cancel positive
  nlinarith only [cost,price,deg,congrArg (H.card*·) pred]
termination_by F.card

/-- A clique of at least three faces is contained in a single coface or
contains the same ridge in every facet. -/
theorem clique_carrier {n r} {C : Finset (KSub n (r+1))} (clique : exchangeClique C)
    (large : 3 ≤ C.card) :
    (∃ Q : KSub n (r+2), ∀ i ∈ C, i.val ⊆ Q.val) ∨
    (∃ R : KSub n r, ∀ i ∈ C, R.val ⊆ i.val) := by
  classical
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<C.card by omega)
  let N := C.erase u
  obtain ⟨a,b,ha,hb⟩ := neighbor_coordinates N u (fun i hi =>
    clique u hu i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1.symm)
  have coord (i j : N) : a i=a j ∨ b i=b j := by
    by_contra! h
    obtain ⟨ra,ai⟩ := Finset.mem_sdiff.mp ((ha i) ▸ Finset.mem_singleton_self _)
    obtain ⟨bj,nb⟩ := Finset.mem_sdiff.mp ((hb j) ▸ Finset.mem_singleton_self _)
    have aj : a i ∈ j.val.val := by
      by_contra h'
      exact h.1 (Finset.mem_singleton.mp ((ha j) ▸ Finset.mem_sdiff.mpr ⟨ra,h'⟩))
    have bi : b j ∉ i.val.val := fun hh => h.2
      (Finset.mem_singleton.mp ((hb i) ▸ Finset.mem_sdiff.mpr ⟨hh,nb⟩)).symm
    have big := Finset.one_lt_card.mpr ⟨a i,Finset.mem_sdiff.mpr ⟨aj,ai⟩,
      b j,Finset.mem_sdiff.mpr ⟨bj,bi⟩,fun eq => nb (eq ▸ ra)⟩
    have neq : j.val ≠ i.val := fun eq => h.1 (congrArg a (Subtype.ext eq.symm))
    have adj := clique j.val (Finset.mem_erase.mp j.property).2 i.val (Finset.mem_erase.mp i.property).2 neq
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<N.card by
    rw [show N.card=C.card-1 from Finset.card_erase_of_mem hu]; omega)
  let z : N := ⟨v,hv⟩
  by_cases row : ∀ i, a i=a z
  · right
    have ar := (Finset.mem_sdiff.mp ((ha z) ▸ Finset.mem_singleton_self _)).1
    refine ⟨⟨u.val.erase (a z),by rw [Finset.card_erase_of_mem ar,u.property]; omega⟩,?_⟩
    intro i hi x hx
    by_cases eq : i=u
    · exact eq ▸ (Finset.mem_erase.mp hx).2
    let j : N := ⟨i,Finset.mem_erase.mpr ⟨eq,hi⟩⟩
    by_contra miss
    have e := Finset.mem_singleton.mp ((ha j) ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx).2,miss⟩)
    exact (Finset.mem_erase.mp hx).1 (e.trans (row j))
  · obtain ⟨v,hv⟩ := not_forall.mp row
    have fixed := (coord v z).resolve_left hv
    have col (i) : b i=b z := by
      rcases coord i z with eq|done
      · exact ((coord i v).resolve_left (fun e => hv (e.symm.trans eq))).trans fixed
      · exact done
    left
    have bx := (Finset.mem_sdiff.mp ((hb z) ▸ Finset.mem_singleton_self _)).2
    refine ⟨⟨insert (b z) u.val,by rw [Finset.card_insert_of_notMem bx,u.property]⟩,?_⟩
    intro i hi x hx
    by_cases mem : x ∈ u.val
    · exact Finset.mem_insert_of_mem mem
    let j : N := ⟨i,Finset.mem_erase.mpr ⟨fun eq => mem (eq ▸ hx),hi⟩⟩
    exact Finset.mem_insert.mpr (Or.inl
      ((Finset.mem_singleton.mp ((hb j) ▸ Finset.mem_sdiff.mpr ⟨hx,mem⟩)).trans (col j)))

private theorem ridge_block_cross {n r} (F : Finset (KSub n (r+1))) (R : KSub n r)
    (t : KSub n (r+1)) (out : ¬ R.val ⊆ t.val) :
    (neighbors (F.filter (fun i => R.val ⊆ i.val)) t).card ≤ 2 := by
  classical
  let N := neighbors (F.filter (fun i => R.val ⊆ i.val)) t
  have core (i : N) : R.val ⊆ i.val.val := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
  choose v exterior rep using fun i : N => page_tip R i.val (core i)
  have hits (i : N) := page_hits (rep i) (exterior i) out
    ((kernel_nonzero_iff (show i.val≠t from fun eq => out (eq ▸ core i))).mpr
      ((diff_sym i.val t).trans (Finset.mem_filter.mp i.property).2))
  change N.card ≤ 2
  by_cases zero : N.card=0
  · omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
  rw [← (hits ⟨i,hi⟩).2,← Fintype.card_coe N,← Finset.card_univ]
  apply Finset.card_le_card_of_injOn v (fun u _ => (hits u).1)
  intro i _ j _ eq
  exact Subtype.ext (Subtype.ext ((rep i).trans (eq ▸ (rep j).symm)))

private theorem nearly_full_carrier {n r} (F : Finset (KSub n (r+1)))
    (size : 6≤F.card) (dense : F.card*(F.card-1) ≤ contacts F F+4) :
    (∃ Q : KSub n (r+2), ∀ i ∈ F, i.val ⊆ Q.val) ∨
    (∃ R : KSub n r, ∀ i ∈ F, R.val ⊆ i.val) := by
  classical
  obtain ⟨C,sub,clique,price⟩ := clique_from_contacts F
  have csize : F.card ≤ C.card+2 := by omega
  have whole (S : Finset (KSub n (r+1))) (inc : S ⊆ F) (large : C ⊆ S)
      (cross : ∀ t ∈ F \ S, (neighbors S t).card ≤ 2) : F ⊆ S := by
    let T := F \ S
    have eq : S ∪ T=F := Finset.union_sdiff_of_subset inc
    have dis : Disjoint S T := Finset.disjoint_sdiff
    have split := contacts_self_split dis
    rw [eq] at split
    have b : contacts T S ≤ T.card*2 := by simpa [contacts] using Finset.sum_le_sum cross
    have ss := contacts_self_le S
    have tt := contacts_self_le T
    have m := Finset.card_union_of_disjoint dis
    rw [eq] at m
    have card := Finset.card_le_card large
    suffices h : T.card=0 from Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
    have lim : T.card ≤ 2 := by omega
    have p : 1 ≤ S.card := by omega
    have pred := Nat.sub_add_cancel p
    have full := Nat.sub_add_cancel (show 1≤F.card by omega)
    interval_cases h : T.card
    · rfl
    · norm_num at b tt
      rw [m] at dense
      have eq' : S.card+1-1=S.card := by omega
      rw [eq'] at dense
      nlinarith only [split,b,ss,tt,dense,congrArg (S.card*·) pred,show 5≤S.card by omega]
    · norm_num at b tt
      rw [m] at dense
      have eq' : S.card+2-1=S.card+1 := by omega
      rw [eq'] at dense
      nlinarith only [split,b,ss,tt,dense,congrArg (S.card*·) pred,show 4≤S.card by omega]
  rcases clique_carrier clique (by omega) with ⟨Q,hQ⟩|⟨R,hR⟩
  · have all := whole (cofaceBlock F Q) (Finset.filter_subset ..)
      (fun i hi => Finset.mem_filter.mpr ⟨sub hi,hQ i hi⟩)
      (fun t ht => coface_block_cross F Q t (fun h => (Finset.mem_sdiff.mp ht).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,h⟩)))
    exact Or.inl ⟨Q,fun _ hi => (Finset.mem_filter.mp (all hi)).2⟩
  · have all := whole (F.filter (fun i => R.val ⊆ i.val)) (Finset.filter_subset ..)
      (fun i hi => Finset.mem_filter.mpr ⟨sub hi,hR i hi⟩)
      (fun t ht => ridge_block_cross F R t (fun h => (Finset.mem_sdiff.mp ht).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,h⟩)))
    exact Or.inr ⟨R,fun _ hi => (Finset.mem_filter.mp (all hi)).2⟩

/-- A common ridge contributes a single rank-one matrix above r times the identity. -/
theorem ridge_clique_budget {n r} (F : Finset (KSub n (r+1))) (R : KSub n r)
    (core : ∀ i ∈ F, R.val ⊆ i.val) (k : ℕ) : WithinBudget F k := by
  let v (i : F) := Bmat n r R i.val
  let B := Matrix.vecMulVec v v
  have pos : B.PosSemidef := by simpa [B] using Matrix.posSemidef_vecMulVec_self_star v
  have unit (i : F) : v i*v i=1 := by simpa [v,sq,Cmat,core i.val i.property] using Bmat_sq_eq_Cmat R i.val
  have gramSplit : gram F = (r:ℝ) • 1 + B := by
    ext i j
    by_cases eq : i=j
    · subst j; simp [B,Matrix.vecMulVec,gram_diag,unit]
    · have ne : i.val≠j.val := fun h => eq (Subtype.ext h)
      change kernel i.val j.val = _
      simp [B,v,Matrix.vecMulVec,eq,kernel_common ne R (core _ i.property) (core _ j.property)]
  obtain ⟨P,hp,hc,mass,_,att⟩ := topSum_attained (gram_psd F).1 k
  rw [gram_kyfan,gramSplit,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul] at att
  have nn := psd_trace_product pos hc
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub] at nn
  have tr : B.trace = (F.card:ℝ) := by simp [B,Matrix.trace,Matrix.vecMulVec,unit]
  unfold WithinBudget
  nlinarith only [nn,tr,att,mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) r),
    Nat.cast_nonneg (α := ℝ) (k.choose 2)]

/-- At most two missing exchange edges force an entire family of at least
six facets into a ridge or coface. Every rank is then within budget. -/
theorem nearly_full_budget {n r} (F : Finset (KSub n (r+1))) (size : 6≤F.card)
    (dense : F.card*(F.card-1) ≤ twiceRidgePairs F+4) (k : ℕ) : WithinBudget F k := by
  rw [← adjacency_sum] at dense
  rcases nearly_full_carrier F size dense with ⟨Q,sub⟩|⟨R,sub⟩
  · exact two_missing_vertices F Q.val (fun f => sub _ f.property) (by rw [Q.property]; omega) k
  · exact ridge_clique_budget F R sub k

theorem even_contacts {n r} (F : Finset (KSub n (r+1))) : 2 ∣ twiceRidgePairs F := by
  apply Finset.dvd_sum
  intro e _
  rcases Nat.even_or_odd (ridgeDegree F e) with h|h
  · exact dvd_mul_of_dvd_left h.two_dvd _
  · obtain ⟨z,eq⟩ := h
    apply dvd_mul_of_dvd_right
    exact ⟨z,by omega⟩

/-- Two previously residual rank/size pairs close in every dimension. -/
theorem small_dense_ranks {n r k} (F : Finset (KSub n (r+1)))
    (pair : (k=3 ∧ F.card=6) ∨ (k=4 ∧ F.card=8)) : WithinBudget F k := by
  by_cases dense : F.card*(F.card-1) ≤ twiceRidgePairs F+4
  · exact nearly_full_budget F (by rcases pair with h|h <;> omega) dense k
  obtain ⟨z,eq⟩ := even_contacts F
  have h := lew_ridge_moment_criterion F k (by
    rcases pair with ⟨rfl,sz⟩|⟨rfl,sz⟩ <;> rw [sz] at dense ⊢ <;> norm_num [Nat.choose] at dense ⊢
    all_goals exact_mod_cast (by omega : _))
  simpa [WithinBudget,add_right_comm] using h

private theorem four_large_coface {n r} (F : Finset (KSub n (r+1))) (size : F.card ≤ 10)
    (Q : KSub n (r+2)) (big : 6 ≤ (cofaceBlock F Q).card) : WithinBudget F 4 := by
  let S := cofaceBlock F Q
  let T := F \ S
  have sub : S ⊆ F := Finset.filter_subset ..
  have cnt : T.card+S.card=F.card := by
    change (F \ S).card+S.card=F.card
    rw [Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]
  change 6 ≤ S.card at big
  have small : T.card ≤ 4 := by omega
  obtain ⟨B,pos,_,cost⟩ := add_coface F Q 0 Matrix.PosSemidef.zero (fun _ _ _ => rfl)
  change trimCost F B ≤ trimCost T 0 + 5*S.card + 4*T.card at cost
  rw [untrimmed_cost] at cost
  have cap : twiceRidgePairs T ≤ T.card*(T.card-1) := by rw [← adjacency_sum]; exact contacts_self_le T
  have bound : twiceRidgePairs T + 5*S.card + 4*T.card ≤ 6*F.card := by
    interval_cases T.card <;> omega
  have bd : trimCost F B ≤ 6*F.card := cost.trans (by exact_mod_cast bound)
  have h := trimmed_spectral_bound F B pos (by decide : 0<4) (by omega)
  unfold WithinBudget
  norm_num [Nat.choose] at h ⊢
  apply le_of_mul_le_mul_left (a := 4*(F.card:ℝ)) _ (by
    have hm : (0:ℝ)<F.card := by exact_mod_cast (show 0<F.card by omega)
    positivity)
  nlinarith only [bd,h]

/-- A clique of five at size ten leaves two groups of five, with at most
two cross contacts per exterior facet. -/
private theorem five_of_ten {n r} (F S : Finset (KSub n (r+1)))
    (sub : S ⊆ F) (five : S.card=5) (ten : F.card=10)
    (outside : ∀ t ∈ F \ S, (neighbors S t).card ≤ 2) : WithinBudget F 4 := by
  let T := F \ S
  have eq : S ∪ T=F := Finset.union_sdiff_of_subset sub
  have dis : Disjoint S T := Finset.disjoint_sdiff
  have tsize : T.card=5 := by rw [show T.card=F.card-S.card from Finset.card_sdiff_of_subset sub,ten,five]
  have split := contacts_self_split dis
  rw [eq] at split
  have b : contacts T S ≤ T.card*2 := by simpa [contacts] using Finset.sum_le_sum outside
  have ss := contacts_self_le S
  have tt := contacts_self_le T
  rw [five] at ss
  rw [tsize] at tt b
  apply rank_from_contacts
  rw [ten,← adjacency_sum]
  change contacts F F ≤ _
  omega

/-- The remaining sizes nine and ten at rank four are closed by the
bounded-clique walk estimate, parity, or a large ridge or coface. -/
theorem four_nine_ten_rank_four {n r} (F : Finset (KSub n (r+1))) (dim : n=r+5)
    (size : F.card=9 ∨ F.card=10) : WithinBudget F 4 := by
  by_cases heavy : ∃ Q, 6 ≤ (cofaceBlock F Q).card
  · obtain ⟨Q,big⟩ := heavy
    exact four_large_coface F (by omega) Q big
  have cap : ∀ Q, (cofaceBlock F Q).card ≤ 5 := fun Q => by have := not_exists.mp heavy Q; omega
  rcases size with nine|ten
  · have bd := bounded_coface_walk F (c := 4) (by omega) (by decide) cap
    obtain ⟨z,eq⟩ := even_contacts F
    rw [nine] at bd
    have cnt : twiceRidgePairs F ≤ 54 := by omega
    apply rank_from_contacts
    rwa [nine]
  by_cases top : ∃ Q, (cofaceBlock F Q).card=5
  · obtain ⟨Q,five⟩ := top
    exact five_of_ten F _ (Finset.filter_subset ..) five ten (fun t ht =>
      coface_block_cross F Q t (fun h => (Finset.mem_sdiff.mp ht).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,h⟩)))
  by_cases star : ∃ R, (ridgeBlock F R).card=5
  · obtain ⟨R,five⟩ := star
    exact five_of_ten F _ (Finset.filter_subset ..) five ten (fun t ht =>
      ridge_block_cross F R t (fun h => (Finset.mem_sdiff.mp ht).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,h⟩)))
  have walk := bounded_clique_walk F (c := 3) (fun R => by
    have := not_exists.mp star R
    have := ridge_block_card F R
    omega) (by decide) (fun Q => by have := cap Q; have := not_exists.mp top Q; omega)
  apply rank_from_contacts
  rw [ten] at walk ⊢
  omega

/-- After the clique and walk exclusions, any failure in codimension four has
a subfamily of minimum degree at least j in one of eight rank/size pairs. -/
theorem four_remaining_pairs {n r k} (F : Finset (KSub n (r+1))) (dim : n=r+5)
    (fail : ¬ WithinBudget F k) :
    ∃ H ⊆ F, ∃ j, ¬ WithinBudget H j ∧
      ((j=3 ∧ 7≤H.card ∧ H.card≤11) ∨ (j=4 ∧ 11≤H.card ∧ H.card≤13)) ∧
      ∀ p : H, j ≤ (neighbors (H.erase p.val) p.val).card := by
  obtain ⟨H,sub,j,no,pair,deg⟩ := four_minimal_obstruction F dim fail
  have ex : ¬ ((j=3 ∧ H.card=6) ∨ (j=4 ∧ H.card=8)) := fun h => no (small_dense_ranks H h)
  have nine : ¬(j=4 ∧ (H.card=9 ∨ H.card=10)) := fun h => no (h.1 ▸ four_nine_ten_rank_four H dim h.2)
  exact ⟨H,sub,j,no,by unfold fourResidual at pair; omega,deg⟩

theorem weighted_four_small_families {n r k} (F : Finset (KSub n (r+1))) (dim : n=r+5)
    (few : F.card ≤ 6) (w : KSub n (r+1) → ℝ) (lo : ∀ f ∈ F, 0≤w f) (hi : ∀ f ∈ F, w f≤1) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + r*k + (k.choose 2 : ℕ) := by
  have h := weighted_affine_bound F w lo hi (k := k) (a := 1) (b := (r:ℝ)*k+(k.choose 2 : ℕ))
    (fun H sub => by
      have ok : WithinBudget H k := by
        by_contra no
        obtain ⟨C,inc,_,_,pair,_⟩ := four_remaining_pairs H dim no
        have := Finset.card_le_card (inc.trans sub)
        omega
      simpa [WithinBudget,add_assoc] using ok)
  simpa [add_assoc] using h

end LewLab21
