import LewWeightedDiagonal

open LewScissorsAndBookCovers LewLab9 LewLab11
open Matrix hiding gram
namespace LewLab21

/-- A graph block consists of all selected facets containing the same core
of size two below the facet size. -/
def graphBlock {n r} (F : Finset (KSub n (r+2))) (R : KSub n r) :=
  F.filter fun f => R.val ⊆ f.val

theorem graph_block_cross {n r} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (t : KSub n (r+2)) (out : ¬ R.val ⊆ t.val) :
    (neighbors (graphBlock F R) t).card ≤ 3 := by
  classical
  let N := neighbors (graphBlock F R) t
  by_cases empty : N.card=0
  · change N.card ≤ 3; omega
  have rs (u : N) : R.val ⊆ u.val.val := (Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).2
  obtain ⟨x,hx,off⟩ := Finset.not_subset.mp out
  have miss (u : N) : u.val.val \ t.val = {x} := by
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp ((diff_sym u.val t).trans (Finset.mem_filter.mp u.property).2)
    have eq := Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨rs u hx,off⟩)
    rwa [← eq] at hy
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  have small := Finset.card_le_card (show R.val \ t.val ⊆ u.val \ t.val from fun z hz =>
    Finset.mem_sdiff.mpr ⟨rs ⟨u,hu⟩ (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩)
  rw [miss ⟨u,hu⟩,Finset.card_singleton] at small
  have a := Finset.card_sdiff_add_card_inter R.val t.val
  have b := Finset.card_sdiff_add_card_inter t.val R.val
  rw [Finset.inter_comm] at b
  rw [R.property] at a
  rw [t.property] at b
  have three : (t.val \ R.val).card ≤ 3 := by omega
  have encode (i : N) : i.val.val \ R.val ∈ (t.val \ R.val).powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro y hy
      obtain ⟨yi,nr⟩ := Finset.mem_sdiff.mp hy
      refine Finset.mem_sdiff.mpr ⟨?_,nr⟩
      by_contra nt
      exact nr ((Finset.mem_singleton.mp ((miss i) ▸ Finset.mem_sdiff.mpr ⟨yi,nt⟩)).symm ▸ hx)
    · rw [Finset.card_sdiff_of_subset (rs i),i.val.property,R.property]; omega
  have bd : N.card ≤ ((t.val \ R.val).powersetCard 2).card := by
    rw [← Fintype.card_coe N,← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun i : N => i.val.val \ R.val) (fun i _ => encode i)
    intro i _ j _ eq
    exact Subtype.ext (Subtype.ext ((Finset.union_sdiff_of_subset (rs i)).symm.trans
      ((congrArg (R.val ∪ ·) eq).trans (Finset.union_sdiff_of_subset (rs j)))))
  rw [Finset.card_powersetCard] at bd
  exact bd.trans ((Nat.choose_le_choose 2 three).trans (by decide : Nat.choose 3 2 ≤ 3))

private theorem split_cost {n r} (S T : Finset (KSub n (r+1))) (dis : Disjoint S T)
    (A B : Matrix (KSub n (r+1)) (KSub n (r+1)) ℝ) (pa : A.PosSemidef) (pb : B.PosSemidef)
    (sa : ∀ i j, i ∉ S → A i j=0) (sb : ∀ i j, i ∉ T → B i j=0) :
    trimCost (S ∪ T) (A+B) = trimCost S A + trimCost T B + 2*contacts T S := by
  have st (i) (hi : i ∈ S) : i ∉ T := Finset.disjoint_left.mp dis hi
  have ts (i) (hi : i ∈ T) : i ∉ S := Finset.disjoint_left.mp dis.symm hi
  let e (i j : KSub n (r+1)) := (centeredKernel i j+(A+B) i j)^2
  have a (i) (hi : i ∈ S) (j) : (A+B) i j=A i j := by simp [sb i j (st i hi)]
  have b (i) (hi : i ∈ T) (j) : (A+B) i j=B i j := by simp [sa i j (ts i hi)]
  have rowS (i) (hi : i ∈ S) : (∑ j ∈ S ∪ T, e i j) =
      (∑ j ∈ S, (centeredKernel i j+A i j)^2) + ∑ j ∈ T, (centeredKernel i j)^2 := by
    rw [Finset.sum_union dis]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by simp only [e,a i hi]
    · exact Finset.sum_congr rfl fun j hj => by
        simp only [e,a i hi,show A i j=A j i from congrFun (congrFun (pa.1 : Aᵀ=A) j) i,sa j i (ts j hj),add_zero]
  have rowT (i) (hi : i ∈ T) : (∑ j ∈ S ∪ T, e i j) =
      (∑ j ∈ S, (centeredKernel i j)^2) + ∑ j ∈ T, (centeredKernel i j+B i j)^2 := by
    rw [Finset.sum_union dis]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        simp only [e,b i hi,show B i j=B j i from congrFun (congrFun (pb.1 : Bᵀ=B) j) i,sb j i (st j hj),add_zero]
    · exact Finset.sum_congr rfl fun j _ => by simp only [e,b i hi]
  unfold trimCost
  change (∑ i ∈ S ∪ T, ∑ j ∈ S ∪ T, e i j) + _ = _
  rw [Finset.sum_union dis,Finset.sum_congr rfl rowS,Finset.sum_congr rfl rowT,
    Finset.sum_union dis,Finset.sum_congr rfl (fun i hi => a i hi i),
    Finset.sum_congr rfl (fun i hi => b i hi i)]
  simp only [Finset.sum_add_distrib,cross_energy,contacts_sym S T]
  ring

private theorem concave_quadratic {a b d l x h : ℝ} (ha : a ≤ 0) (lx : l ≤ x) (xh : x ≤ h)
    (left : 0 ≤ a*l^2+b*l+d) (right : 0 ≤ a*h^2+b*h+d) :
    0 ≤ a*x^2+b*x+d := by
  rcases eq_or_lt_of_le (lx.trans xh) with eql|less
  · rwa [show x=l by linarith]
  apply nonneg_of_mul_nonneg_left (b := h-l) _ (by linarith)
  nlinarith only [mul_nonneg (sub_nonneg.mpr lx) right,mul_nonneg (sub_nonneg.mpr xh) left,
    mul_nonneg (neg_nonneg.mpr ha) (mul_nonneg (sub_nonneg.mpr lx) (sub_nonneg.mpr xh)),
    mul_nonneg (neg_nonneg.mpr ha) (mul_nonneg (sub_nonneg.mpr lx) (mul_nonneg (sub_nonneg.mpr xh)
      (sub_nonneg.mpr (lx.trans xh))))]

/-- The four endpoint checks for splitting a large graph block on the diagonal. -/
theorem graph_split_arithmetic {c m s : ℝ} (hc : 27 ≤ c)
    (lo : (c^2+1)/2 ≤ m) (hi : m ≤ (c+1)*(c+2)/2-2)
    (big : 3*c+6 ≤ s) (outsiders : s ≤ m-c+2) :
    4*s*(c*(c-1)+s-1) + 4*(m-s)*(c*(c-1)+(m-s)-1) + (3*c+1)*6*(m-s)
      ≤ (3*c+1)*2*(c-1)*m := by
  let f (x y : ℝ) := (3*c+1)*2*(c-1)*x-4*y*(c*(c-1)+y-1) -
        4*(x-y)*(c*(c-1)+(x-y)-1)-(3*c+1)*6*(x-y)
  let l := (c^2+1)/2
  let h := (c+1)*(c+2)/2-2
  let z := c-27
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have ce : c=27+z := by dsimp [z]; ring
  have corner₁ : 0 ≤ f l (3*c+6) := by dsimp only [f,l]; rw [ce]; ring_nf; positivity
  have corner₂ : 0 ≤ f h (3*c+6) := by dsimp only [f,h]; rw [ce]; ring_nf; positivity
  have corner₃ : 0 ≤ f l (l-c+2) := by dsimp only [f,l]; rw [ce]; ring_nf; positivity
  have corner₄ : 0 ≤ f h (h-c+2) := by dsimp only [f,h]; rw [ce]; ring_nf; positivity
  have lowLine : 0 ≤ f m (3*c+6) := by
    have eq (x : ℝ) : f x (3*c+6) = -4*x^2+(f 1 (3*c+6)-f 0 (3*c+6)+4)*x+f 0 (3*c+6) := by dsimp [f]; ring
    rw [eq] at corner₁ corner₂ ⊢
    exact concave_quadratic (by norm_num) lo hi corner₁ corner₂
  have highLine : 0 ≤ f m (m-c+2) := by
    have eq (x : ℝ) : f x (x-c+2) = -4*x^2+(f 1 (1-c+2)-f 0 (0-c+2)+4)*x+f 0 (0-c+2) := by dsimp [f]; ring
    rw [eq] at corner₃ corner₄ ⊢
    exact concave_quadratic (by norm_num) lo hi corner₃ corner₄
  have eq (y : ℝ) : f m y = -8*y^2+(f m 1-f m 0+8)*y+f m 0 := by dsimp [f]; ring
  rw [eq] at lowLine highLine
  have ans := concave_quadratic (by norm_num : (-8:ℝ) ≤ 0) big outsiders lowLine highLine
  rw [← eq] at ans
  dsimp [f] at ans
  linarith only [ans]

theorem diagonal_large_graph_block {n r c} (F : Finset (KSub n (r+2))) (R : KSub n r)
    (dim : n=r+2+c) (hc : 27 ≤ c) (big : 3*c+6 ≤ (graphBlock F R).card)
    (many : c ≤ (F \ graphBlock F R).card+2) : WithinBudget F c := by
  let S := graphBlock F R
  let T := F \ S
  have sub : S ⊆ F := Finset.filter_subset ..
  have union : S ∪ T=F := Finset.union_sdiff_of_subset sub
  have dis : Disjoint S T := Finset.disjoint_sdiff
  have mass := Finset.card_union_of_disjoint dis
  rw [union] at mass
  by_cases lo : 2*F.card ≤ c^2+1
  · exact diagonal_size_ranges F dim (by omega) (Or.inl lo)
  by_cases hi : c*(c+3) ≤ 2*F.card
  · exact diagonal_size_ranges F dim (by omega) (Or.inr hi)
  have even : 2 ∣ c*(c+3) := by
    rcases Nat.even_or_odd c with h|h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · exact dvd_mul_of_dvd_right (show Even (c+3) from h.add_odd (by decide)).two_dvd _
  obtain ⟨z,hz⟩ := even
  have upper : 2*F.card+4 ≤ (c+1)*(c+2) := by nlinarith only [show 2*F.card+2 ≤ c*(c+3) by omega]
  have sb := trimmed_cost_bound S dim (by omega : 5 ≤ c) (by omega)
  have tb := trimmed_cost_bound T dim (by omega : 5 ≤ c) (by omega)
  obtain ⟨A,pa,sa,ea⟩ := sb
  obtain ⟨B,pb,sb,eb⟩ := tb
  have cross : contacts T S ≤ T.card*3 := by
    apply le_trans (Finset.sum_le_sum (fun i hi => graph_block_cross F R i
      (show ¬ R.val ⊆ i.val from fun h => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)))) (by simp [T,S,graphBlock])
  have cost := split_cost S T dis A B pa pb sa sb
  rw [union] at cost
  have mR : (F.card:ℝ) = S.card+T.card := by exact_mod_cast mass
  have tsz : (F.card:ℝ)-S.card=T.card := by linarith
  have gate := graph_split_arithmetic (c := (c:ℝ)) (m := (F.card:ℝ)) (s := (S.card:ℝ))
    (by exact_mod_cast hc) (by have b := (Nat.cast_le (α := ℝ)).mpr (le_of_not_ge lo); push_cast at b; linarith)
    (by have b := (Nat.cast_le (α := ℝ)).mpr upper; push_cast at b; linarith)
    (by exact_mod_cast big) (by have b : (c:ℝ) ≤ T.card+2 := by exact_mod_cast many
                                linarith)
  rw [tsz] at gate
  have pay : trimCost F (A+B) ≤ 2*((c:ℝ)-1)*F.card := by
    apply le_of_mul_le_mul_left (a := 3*(c:ℝ)+1) _ (by positivity)
    rw [cost]
    have cb : (contacts T S:ℝ) ≤ T.card*3 := by exact_mod_cast cross
    nlinarith only [gate,ea,eb,mul_le_mul_of_nonneg_left cb (show 0 ≤ 2*(3*(c:ℝ)+1) by positivity)]
  by_cases sat : F.card ≤ c
  · exact (saturated_bound F sat).2
  have h := trimmed_spectral_bound F (A+B) (pa.add pb) (by omega : 0<c) (by omega)
  unfold WithinBudget
  have hm : (0:ℝ)<F.card := by exact_mod_cast (show 0<F.card by omega)
  apply le_of_mul_le_mul_left (a := 4*(F.card:ℝ)) _ (by positivity)
  push_cast at h ⊢
  nlinarith only [h,mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (α := ℝ) c),
    congrArg (fun z : ℝ => (2*F.card)*z) (choose_two c)]

end LewLab21
