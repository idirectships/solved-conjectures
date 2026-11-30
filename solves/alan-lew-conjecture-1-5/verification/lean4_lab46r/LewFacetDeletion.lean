import LewGraphDiagonal

open LewScissorsAndBookCovers LewLab9 LewLab11 LewLab
open Matrix hiding gram
namespace LewLab21

/-- Reinsertion for an affine rank estimate. The two adjacent ranks of the
smaller family pay for the diagonal term and for its incident edges. -/
theorem reinsert_affine {n r j D : ℕ} (F : Finset (KSub n (r+1))) (p : F)
    (fit : j+1 < F.card) (deg : (neighbors (F.erase p.val) p.val).card ≤ D)
    (b : ℝ) (below : sumTopEigs (F.erase p.val) j ≤ b - (r+D : ℝ))
    (same : sumTopEigs (F.erase p.val) (j+1) ≤ b) : sumTopEigs F (j+1) ≤ b+1 := by
  classical
  let H := F.erase p.val
  let e : H → F := incl p.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext (congrArg (fun u : F => u.val) eq)
  have size : H.card+1=F.card := by
    have := Finset.card_pos.mpr ⟨p.val,p.property⟩
    simp only [H,Finset.card_erase_of_mem p.property]
    omega
  obtain ⟨P,hp,hc,rank,idem,att⟩ := topSum_attained_rank (gram_psd F).1 (j+1)
  rw [Fintype.card_coe,min_eq_left (by omega),Nat.cast_add_one] at rank
  rw [gram_kyfan] at att
  let Q := P.submatrix e e
  let x := P p p
  have ps (i l : F) : P l i=P i l := congrFun (congrFun (hp.1 : Pᵀ=P) i) l
  have qp : Q.PosSemidef := hp.submatrix e
  have qc : (1-Q).PosSemidef := by
    have h := hc.submatrix e
    change ((1 : Matrix F F ℝ).submatrix e e - Q).PosSemidef at h
    rwa [Matrix.submatrix_one _ inj] at h
  have xp : 0 ≤ x := hp.diag_nonneg
  have xc : x ≤ 1 := by have := hc.diag_nonneg (i := p); simpa [x] using this
  have mass := split_at F p (fun i => P i i)
  change P.trace = x+Q.trace at mass
  rw [rank] at mass
  have interp := contraction_interpolate (gram_psd H).1 (j := j) (by simp; omega) qp qc x (by linarith)
  rw [gram_kyfan,gram_kyfan] at interp
  let z := ∑ i : H, kernel p.val i.val*P p (e i)
  have sqs := congrFun (congrFun idem p) p
  change (∑ i, P p i*P i p) = x at sqs
  rw [split_at F p] at sqs
  change x*x+(∑ i : H, P p (e i)*P (e i) p)=x at sqs
  simp_rw [ps p,← sq] at sqs
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : H => kernel p.val i.val) (fun i : H => P p (e i))
  rw [squared_neighbors H p.val (Finset.notMem_erase _ _)] at cs
  change z^2 ≤ _ at cs
  have d : ((neighbors H p.val).card:ℝ) ≤ D := by exact_mod_cast deg
  have sy : ∑ i : H, P p (e i)^2 = x*(1-x) := by linarith only [sqs]
  rw [sy] at cs
  have cost : 2*z ≤ 1+((D:ℝ)-1)*x := by
    have budget : 0 ≤ 1+((D:ℝ)-1)*x := by nlinarith only [xc,mul_nonneg (Nat.cast_nonneg (α := ℝ) D) xp]
    by_contra! bad
    have strict := mul_self_lt_mul_self budget bad
    nlinarith only [strict,cs,mul_le_mul_of_nonneg_right d (mul_nonneg xp (sub_nonneg.mpr xc)),
      sq_nonneg (1-((D:ℝ)+1)*x)]
  have gramEntry (i l : F) : gram F i l=kernel i.val l.val := rfl
  have split : (gram F*P).trace = ((r:ℝ)+1)*x+2*z+(gram H*Q).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    rw [split_at F p,split_at F p]
    change ((gram F p p*P p p)+∑ i : H, gram F p (e i)*P (e i) p)+
      (∑ i : H, ∑ l : F, gram F (e i) l*P l (e i)) = _
    simp_rw [split_at F p (fun l => gram F (e _) l*P l (e _))]
    rw [Finset.sum_add_distrib,gram_diag]
    have cross₁ (i : H) : gram F p (e i)*P (e i) p=kernel p.val i.val*P p (e i) := by rw [ps p]; rfl
    have cross₂ (i : H) : gram F (e i) p*P p (e i)=kernel p.val i.val*P p (e i) := by rw [gramEntry,kernel_comm]; rfl
    simp_rw [cross₁,cross₂]
    change ((r:ℝ)+1)*x + z + (z+(gram H*Q).trace) = ((r:ℝ)+1)*x+2*z+(gram H*Q).trace
    ring
  change sumTopEigs H j ≤ _ at below
  change sumTopEigs H (j+1) ≤ _ at same
  nlinarith only [interp,cost,split,att,mul_le_mul_of_nonneg_left below xp,
    mul_le_mul_of_nonneg_left same (sub_nonneg.mpr xc)]

/-- Adding a facet of degree at most k-1 preserves the rank-k inequality
when the smaller family satisfies it at k-1 and k. -/
theorem add_low_degree {n r j} (F : Finset (KSub n (r+1))) (p : F)
    (deg : (neighbors (F.erase p.val) p.val).card ≤ j)
    (below : WithinBudget (F.erase p.val) j) (same : WithinBudget (F.erase p.val) (j+1)) :
    WithinBudget F (j+1) := by
  by_cases sat : F.card ≤ j+1
  · exact (saturated_bound F sat).2
  unfold WithinBudget at below same ⊢
  have cnt : ((F.erase p.val).card:ℝ)+1=F.card := by
    exact_mod_cast (Finset.card_erase_add_one p.property)
  apply le_trans (reinsert_affine F p (by omega) deg _ ?_ same)
  · linarith only [cnt]
  · rw [Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    linarith only [below]

end LewLab21
