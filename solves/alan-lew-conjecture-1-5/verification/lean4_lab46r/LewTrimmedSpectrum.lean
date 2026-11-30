import LewKyFan
import LewRankCutoff

open LewScissorsAndBookCovers LewLab9 LewLab
open Matrix hiding gram
namespace LewLab21

def centeredKernel {n r} (i j : KSub n (r+1)) : ℝ :=
  if i=j then 0 else kernel i j

def trimCost {n r} (F : Finset (KSub n (r+1))) (B : Matrix (KSub n (r+1)) (KSub n (r+1)) ℝ) :=
  (∑ i ∈ F, ∑ j ∈ F, (centeredKernel i j + B i j)^2) + 4 * ∑ i ∈ F, B i i

theorem centered_square {n r} (i j : KSub n (r+1)) :
    (centeredKernel i j)^2 = if (i.val \ j.val).card = 1 then 1 else 0 := by
  by_cases eq : i=j
  · simp [eq,centeredKernel]
  · simp [centeredKernel,eq,kernel_sq eq]

theorem cross_energy {n r} (S T : Finset (KSub n (r+1))) :
    (∑ i ∈ S, ∑ j ∈ T, (centeredKernel i j)^2) = (LewLab11.contacts S T : ℝ) := by
  simp [LewLab11.contacts,neighbors,centered_square,Finset.sum_boole]

theorem untrimmed_cost {n r} (F : Finset (KSub n (r+1))) :
    trimCost F 0 = twiceRidgePairs F := by
  simp [trimCost,cross_energy,LewLab11.contacts,adjacency_sum]

/-- Completing the square against the centered spectral projector. -/
private theorem projection_price {ι : Type} [Fintype ι] [DecidableEq ι]
    (A P : Matrix ι ι ℝ) (hA : A.IsHermitian) (hP : P.PosSemidef)
    (idem : P*P=P) {k m : ℝ} (rank : P.trace=k) (order : (Fintype.card ι : ℝ)=m)
    (hk : 0<k) :
    4*m*(A*P).trace ≤ 4*m*(m-k) + k*((A*A).trace + 4*A.trace) := by
  let X := k • A - (2*m) • P + (2*k) • (1 : Matrix ι ι ℝ)
  have symm : Xᵀ=X := by
    have a : Aᵀ=A := hA
    have p : Pᵀ=P := hP.1
    simp [X,a,p]
  have pos : (Xᵀ*X).PosSemidef := posSemidef_conjTranspose_mul_self X
  have nn : 0 ≤ (X*X).trace := by simpa only [symm] using pos.trace_nonneg
  simp only [X,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,idem,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul,rank,order,Matrix.trace_mul_comm P A] at nn
  apply le_of_mul_le_mul_left (a := k) _ hk
  linarith only [nn]

/-- Any positive semidefinite correction to the centered Gram yields a Ky Fan
bound in terms of its entrywise squared norm and its trace. -/
theorem trimmed_spectral_bound {n r k} (F : Finset (KSub n (r+1)))
    (B : Matrix (KSub n (r+1)) (KSub n (r+1)) ℝ) (pos : B.PosSemidef)
    (hk : 0 < k) (fit : k ≤ F.card) :
    4*(F.card : ℝ)*(sumTopEigs F k - (r+1 : ℝ)*k) ≤
      4*(F.card : ℝ)*(F.card-k) + k*trimCost F B := by
  classical
  let G := gram F
  let C := B.submatrix (fun i : F => i.val) (fun i : F => i.val)
  let A := G + C - ((r:ℝ)+1) • 1
  have cp : C.PosSemidef := pos.submatrix _
  have herm : A.IsHermitian := ((gram_psd F).1.add cp.1).sub (isHermitian_one.smul (by rfl))
  have ent (i j : F) : A i j = centeredKernel i.val j.val + B i.val j.val := by
    by_cases eq : i=j
    · subst j
      simp [A,G,C,centeredKernel,gram_diag]
    · simp [A,G,C,centeredKernel,gram,kernel,boundary,Matrix.mul_apply,eq]
  have tr : (A*A).trace+4*A.trace = trimCost F B := by
    let symm : Aᵀ=A := herm
    have flip (i j : F) : A j i = A i j := congrFun (congrFun symm i) j
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    simp_rw [show ∀ i j : F, A i j*A j i = (A i j)^2 by intro i j; rw [flip i j,sq]]
    simp only [ent,trimCost,← Finset.sum_coe_sort F,centeredKernel,ite_true,zero_add]
  obtain ⟨P,hp,_,rank,idem,att⟩ := topSum_attained_rank (gram_psd F).1 k
  rw [Fintype.card_coe,min_eq_left fit] at rank
  have price := projection_price A P herm hp idem rank (by simp : (Fintype.card F : ℝ)=F.card)
    (by exact_mod_cast hk)
  rw [gram_kyfan] at att
  rw [tr] at price
  simp only [A,G,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,att,rank] at price
  have gain := psd_trace_product cp hp
  nlinarith only [price,mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) gain]

end LewLab21
