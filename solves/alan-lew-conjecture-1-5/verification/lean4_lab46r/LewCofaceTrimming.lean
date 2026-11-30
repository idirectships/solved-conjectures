import LewRookWalks
import LewTrimmedSpectrum

open LewScissorsAndBookCovers LewLab9 LewLab11
open Matrix hiding gram
namespace LewLab21

/-- An exterior facet has at most two neighbors in a coface clique. -/
theorem coface_block_cross {n r} (F : Finset (KSub n (r+1))) (Q : KSub n (r+2))
    (t : KSub n (r+1)) (out : ¬ t.val ⊆ Q.val) :
    (neighbors (cofaceBlock F Q) t).card ≤ 2 := by
  classical
  let N := neighbors (cofaceBlock F Q) t
  by_cases empty : N.card=0
  · change N.card ≤ 2
    omega
  obtain ⟨x,hx,off⟩ := Finset.not_subset.mp out
  have sub (i : N) : i.val.val ⊆ Q.val := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
  choose a ha er using fun i : N => exists_erase_of_subset i.val Q (sub i)
  have miss (i : N) : t.val \ i.val.val = {x} := by
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp i.property).2
    have e := Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨hx,fun h => off (sub i h)⟩)
    rwa [← e] at hy
  have code (i : N) : a i ∈ Q.val \ t.val := by
    refine Finset.mem_sdiff.mpr ⟨ha i,fun h => ?_⟩
    have abs : a i ∉ i.val.val := by rw [← er i]; exact Finset.notMem_erase _ _
    have eq := Finset.mem_singleton.mp ((miss i) ▸ Finset.mem_sdiff.mpr ⟨h,abs⟩)
    exact off (eq ▸ ha i)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  have sz := Finset.card_le_card (show t.val \ Q.val ⊆ t.val \ u.val from
    fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,fun h => (Finset.mem_sdiff.mp hz).2 (sub ⟨u,hu⟩ h)⟩)
  rw [miss ⟨u,hu⟩,Finset.card_singleton] at sz
  have bd : N.card ≤ (Q.val \ t.val).card := by
    rw [← Fintype.card_coe N,← Finset.card_univ]
    apply Finset.card_le_card_of_injOn a (fun i _ => code i)
    intro i _ j _ eq
    exact Subtype.ext (Subtype.ext ((er i).symm.trans (eq ▸ er j)))
  change N.card ≤ 2
  have h1 := Finset.card_sdiff_add_card_inter Q.val t.val
  have h2 := Finset.card_sdiff_add_card_inter t.val Q.val
  rw [Finset.inter_comm] at h2
  rw [Q.property] at h1
  rw [t.property] at h2
  omega

private theorem clique_arithmetic {c s t : ℝ} (hc : 5 ≤ c) (hs : c+2 ≤ s) (ht : 0 ≤ t)
    (bound : 2*(s+t) ≤ (c+1)*(c+2)) :
    (3*c+1)*(5*s+4*t) + 4*t*(c*(c-1)+t-1) ≤ 4*(s+t)*(c*(c-1)+(s+t)-1) := by
  let x := c-5
  let y := s-(c+2)
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have ce : c=5+x := by dsimp [x]; ring
  have se : s=c+2+y := by dsimp [y]; ring
  have top : 0 ≤ (c+2)*(c-1)-2*t := by nlinarith only [bound,hs]
  have credit := mul_nonneg (show 0 ≤ 2*(c-3) by linarith) top
  suffices h : 0 ≤ 4*(s+t)*(c*(c-1)+(s+t)-1) -
      ((3*c+1)*(5*s+4*t) + 4*t*(c*(c-1)+t-1)) - 2*(c-3)*((c+2)*(c-1)-2*t) by
    linarith only [h,credit]
  rw [se,ce]
  ring_nf
  positivity

theorem add_coface {n r} (F : Finset (KSub n (r+1))) (Q : KSub n (r+2))
    (B : Matrix (KSub n (r+1)) (KSub n (r+1)) ℝ) (pos : B.PosSemidef)
    (supported : ∀ i j, i ∉ F \ cofaceBlock F Q → B i j=0) :
    ∃ D : Matrix (KSub n (r+1)) (KSub n (r+1)) ℝ, D.PosSemidef ∧
      (∀ i j, i ∉ F → D i j=0) ∧
      trimCost F D ≤ trimCost (F \ cofaceBlock F Q) B +
        5*((cofaceBlock F Q).card:ℝ) + 4*((F \ cofaceBlock F Q).card:ℝ) := by
  classical
  let S := cofaceBlock F Q
  let T := F \ S
  let v (i : KSub n (r+1)) := if i ∈ S then Bmat n (r+1) i Q else 0
  let D := B + vecMulVec v v
  have dp : D.PosSemidef := pos.add (by simpa using posSemidef_vecMulVec_self_star v)
  have sub : S ⊆ F := Finset.filter_subset ..
  have union : S ∪ T = F := Finset.union_sdiff_of_subset sub
  have dis : Disjoint S T := Finset.disjoint_sdiff
  have outside (i) (hi : i ∈ T) : i ∉ S := (Finset.mem_sdiff.mp hi).2
  have inS (i) (hi : i ∈ S) : i ∉ T := fun h => outside i h hi
  have diagS (i) (hi : i ∈ S) : D i i=1 := by
    have sqv := Bmat_sq_eq_Cmat i Q
    rw [Cmat,if_pos (Finset.mem_filter.mp hi).2] at sqv
    simpa [D,v,hi,supported i i (inS i hi),vecMulVec,sq] using sqv
  have SS (i j) (hi : i ∈ S) (hj : j ∈ S) :
      centeredKernel i j + D i j = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · simp [eq,centeredKernel,diagS j hj]
    · simp [D,v,hi,hj,supported i j (inS i hi),vecMulVec,centeredKernel,eq,
        kernel_upper eq Q (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2]
  have ST (i j) (hi : i ∈ S) (hj : j ∈ T) : D i j=0 := by
    simp [D,v,outside j hj,supported i j (inS i hi),vecMulVec]
  have TS (i j) (hi : i ∈ T) (hj : j ∈ S) : D i j=0 := by
    rw [show D i j=D j i from congrFun (congrFun (dp.1 : Dᵀ=D) j) i]
    exact ST j i hj hi
  have TT (i j) (hi : i ∈ T) : D i j=B i j := by simp [D,v,outside i hi,vecMulVec]
  refine ⟨D,dp,fun i j hi => ?_,?_⟩
  · have ns : i ∉ S := fun h => hi (sub h)
    have nt : i ∉ T := fun h => hi (Finset.mem_sdiff.mp h).1
    simp [D,v,ns,supported i j nt,vecMulVec]
  have cross : contacts T S ≤ T.card*2 := by
    apply le_trans (Finset.sum_le_sum (fun i hi => coface_block_cross F Q i
      (show ¬ i.val ⊆ Q.val from fun h => outside i hi
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)))) (by simp)
  have dsplit : (∑ i ∈ F, D i i) = S.card + ∑ i ∈ T, B i i := by
    rw [← union,Finset.sum_union dis]
    simp only [Finset.sum_congr rfl diagS, Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.sum_congr rfl (fun i hi => TT i i hi)]
  let e i j := (centeredKernel i j + D i j)^2
  have within (i) (hi : i ∈ S) : ∑ j ∈ S, e i j = 1 := by
    simp [e,Finset.sum_congr rfl (fun j hj => congrArg (·^2) (SS i j hi hj)),hi,ite_pow]
  have price (i) (hi : i ∈ S) : ∑ j ∈ F, e i j = 1 + ∑ j ∈ T, (centeredKernel i j)^2 := by
    rw [← union,Finset.sum_union dis,within i hi]
    exact congrArg (1+·) (Finset.sum_congr rfl (fun j hj => by simp [e,ST i j hi hj]))
  have remain (i) (hi : i ∈ T) : ∑ j ∈ F, e i j =
      (∑ j ∈ S, (centeredKernel i j)^2) + ∑ j ∈ T, (centeredKernel i j+B i j)^2 := by
    rw [← union,Finset.sum_union dis]
    congr 1
    · exact Finset.sum_congr rfl (fun j hj => by simp [e,TS i j hi hj])
    · exact Finset.sum_congr rfl (fun j _ => by simp [e,TT i j hi])
  change (∑ i ∈ F, ∑ j ∈ F, e i j)+4*(∑ i ∈ F, D i i) ≤ trimCost T B + 5*S.card+4*T.card
  rw [dsplit,← union,Finset.sum_union dis]
  rw [union,Finset.sum_congr rfl price,Finset.sum_congr rfl remain]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,cross_energy,
    contacts_sym S T,trimCost]
  linarith only [show (contacts T S : ℝ) ≤ T.card*2 by exact_mod_cast cross]

/-- Greedily remove a whole large coface, paying for its two possible
contacts per exterior facet. The remaining bounded cliques use the walk count. -/
theorem trimmed_cost_bound {n r c} (F : Finset (KSub n (r+1)))
    (codim : n=r+1+c) (hc : 5 ≤ c) (small : 2*F.card ≤ (c+1)*(c+2)) :
    ∃ B : Matrix (KSub n (r+1)) (KSub n (r+1)) ℝ, B.PosSemidef ∧
      (∀ i j, i ∉ F → B i j=0) ∧
      (3*(c:ℝ)+1)*trimCost F B ≤ 4*F.card*(c*(c-1 : ℝ)+F.card-1) := by
  classical
  by_cases heavy : ∃ Q, c+2 ≤ (cofaceBlock F Q).card
  · obtain ⟨Q,big⟩ := heavy
    let S := cofaceBlock F Q
    let T := F \ S
    have sub : S ⊆ F := Finset.filter_subset ..
    have sz : T.card+S.card=F.card := by rw [show T.card = F.card-S.card from Finset.card_sdiff_of_subset sub]; exact Nat.sub_add_cancel (Finset.card_le_card sub)
    have dec : T.card < F.card := by change c+2 ≤ S.card at big; omega
    obtain ⟨B,pos,out,pay⟩ := trimmed_cost_bound T codim hc (by omega)
    obtain ⟨D,p,supp,bd⟩ := add_coface F Q B pos out
    refine ⟨D,p,supp,?_⟩
    have mass : (S.card:ℝ)+T.card=F.card := by exact_mod_cast (show S.card+T.card=F.card by omega)
    have bound := clique_arithmetic (c := (c:ℝ)) (s := (S.card:ℝ)) (t := (T.card:ℝ))
      (by exact_mod_cast hc) (by exact_mod_cast big) (Nat.cast_nonneg _)
      (by rw [mass]; exact_mod_cast small)
    change trimCost F D ≤ trimCost T B + 5*S.card+4*T.card at bd
    rw [mass] at bound
    nlinarith only [bound,pay,mul_le_mul_of_nonneg_left bd (show 0 ≤ 3*(c:ℝ)+1 by positivity)]
  · refine ⟨0,PosSemidef.zero,fun _ _ _ => rfl,?_⟩
    rw [untrimmed_cost]
    have w := bounded_coface_walk F codim (by omega) (fun Q => by have := not_exists.mp heavy Q; omega)
    have b := (Nat.cast_le (α := ℝ)).mpr w
    push_cast [Nat.cast_sub (show 1 ≤ c by omega)] at b
    linarith
termination_by F.card

end LewLab21
