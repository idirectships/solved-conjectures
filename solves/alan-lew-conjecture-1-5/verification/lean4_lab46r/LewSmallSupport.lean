import LewCoface
import LewBounds
import LewKyFan

open LewScissorsAndBookCovers LewLab9 LewLab
open Matrix hiding gram
namespace LewLab11

private theorem trace_lap {n r} (H : Finset (KSub n (r+1))) :
    (lapSimp H).trace = H.card*((r:ℝ)+1) := by
  rw [lap_eq,Matrix.trace_mul_comm]
  change (gram H).trace = _
  simp [Matrix.trace,gram_diag,mul_add]

/-- If a contraction has excess trace above j, discard that trace by scaling.
Each discarded unit costs at most the spectral cap. -/
private theorem excess_mass {ι : Type} [Fintype ι] [DecidableEq ι]
    {cap : ℝ} {A Q : Matrix ι ι ℝ} (ha : A.PosSemidef) (hq : Q.PosSemidef) (hc : (1-Q).PosSemidef)
    (bound : (cap • 1 - A).PosSemidef) (j : ℕ) (hj : 0 < j) (mass : (j:ℝ) ≤ Q.trace) :
    (A*Q).trace ≤ topSum ha.1 j + cap*(Q.trace-j) := by
  let s := (j:ℝ)/Q.trace
  have pos : 0 < Q.trace := lt_of_lt_of_le (by exact_mod_cast hj) mass
  have sp : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) pos.le
  have le : s ≤ 1 := (div_le_one pos).mpr mass
  have scaled := contraction_topSum ha j (hq.smul sp)
    (show (1-s • Q).PosSemidef by
      convert hc.add (hq.smul (sub_nonneg.mpr le)) using 1
      rw [sub_smul,one_smul]; abel)
    (by rw [Matrix.trace_smul,smul_eq_mul]; exact (div_mul_cancel₀ _ pos.ne').le)
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at scaled
  have loss := psd_trace_product bound hq
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul] at loss
  have identity : s*Q.trace = j := div_mul_cancel₀ _ pos.ne'
  nlinarith only [scaled, mul_nonneg (sub_nonneg.mpr le) loss,congrArg (cap*·) identity]

/-- Transfer a Ky Fan bound from the missing facets on the cycle space. -/
theorem cycle_transfer {n r : ℕ} (F : Finset (KSub n (r+2))) (l j : ℕ)
    (hn : n ≠ 0) (hj : 0 < j)
    (size : (cycleProjector n r).trace = (l:ℝ)+j) :
    sumTopEigs F l ≤ n*(l:ℝ) - ((r:ℝ)+2)*Fᶜ.card + sumTopEigs Fᶜ j := by
  let C := cycleProjector n r
  let A := lapSimp F
  let B := lapSimp Fᶜ
  have cs : Cᵀ = C := cycle_projector_symmetric _ _
  have cc : C*C = C := cycle_projector_idempotent _ _
  have cm : (1-C).PosSemidef := by
    have h : ((1-C)ᵀ*(1-C)).PosSemidef := posSemidef_conjTranspose_mul_self _
    simpa only [transpose_sub,transpose_one,cs,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,cc,sub_self,sub_zero] using h
  have split : A+B = (n:ℝ) • C := missing_facets F hn
  have trB := trace_lap Fᶜ
  change B.trace = _ at trB
  have cb : C*B = B := by
    dsimp [B]; rw [lap_eq,← Matrix.mul_assoc,cycle_projector_on_cycles _ hn
      (family_boundary_squared Fᶜ)]
  have bc : B*C = B := by
    have h := congrArg Matrix.transpose cb
    have bs : Bᵀ = B := (lapSimp_isHermitian Fᶜ : B.IsHermitian)
    simpa only [transpose_mul,cs,bs] using h
  obtain ⟨P,hp,hpc,pm,_,att⟩ := topSum_attained (lapSimp_isHermitian F) l
  let Q := C*(1-P)*C
  have qp : Q.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,cs,Q] using hpc.conjTranspose_mul_mul_same C
  have remP : (C*P*C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,cs] using hp.conjTranspose_mul_mul_same C
  have qid : Q = C-C*P*C := by simp [Q,Matrix.mul_sub,Matrix.sub_mul,cc]
  have qc : (1-Q).PosSemidef := by rw [qid,sub_sub_eq_add_sub,add_sub_right_comm]; exact cm.add remP
  have cyc : (C*P*C).trace = (C*P).trace := by rw [Matrix.trace_mul_cycle,cc]
  have qm : Q.trace = (l:ℝ)+j-(C*P).trace := by rw [qid,Matrix.trace_sub,size,cyc]
  have ple : (C*P).trace ≤ l := by
    have h := psd_trace_product cm hp
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub] at h
    linarith
  have bcap : ((n:ℝ) • 1-B).PosSemidef := by
    have h := (cm.smul (Nat.cast_nonneg (α := ℝ) n)).add (lapSimp_posSemidef F)
    convert h using 1
    rw [smul_sub,← split]
    dsimp only [A]; abel
  have est := excess_mass (lapSimp_posSemidef Fᶜ) qp qc bcap j hj (by linarith)
  have trBQ : (B*Q).trace = B.trace - (B*P).trace := by
    rw [qid,Matrix.mul_sub,bc,Matrix.trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,bc,
      Matrix.trace_mul_cycle,cb]
  rw [trBQ,qm,native_topSum] at est
  have h := congrArg (fun M => (M*P).trace) split
  change ((A+B)*P).trace = (((n:ℝ) • C)*P).trace at h
  rw [Matrix.add_mul,Matrix.trace_add,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at h
  rw [native_topSum] at att
  change (A*P).trace = _ at att
  push_cast at trB
  linarith

/-- Complementary triangle families on five vertices share a rank-six
cycle space. A rank l bound transfers from the missing family at rank 6-l. -/
theorem five_vertex_transfer (F : Finset (KSub 5 3)) (l j : ℕ) (hj : 0 < j) (sizes : l+j=6) :
    sumTopEigs F l ≤ 5*(l:ℝ) - 3*(Fᶜ.card:ℝ) + sumTopEigs Fᶜ j := by
  suffices size : (cycleProjector 5 1).trace = (l:ℝ)+j by
    simpa only [Nat.cast_ofNat, Nat.cast_one, show (1:ℝ)+2=3 by norm_num] using cycle_transfer F l j (by decide) hj size
  have cards : F.card + Fᶜ.card = 10 := by rw [Finset.card_add_card_compl]; decide +kernel
  have h := congrArg Matrix.trace (missing_facets F (by decide))
  rw [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,trace_lap,trace_lap] at h
  have count : (F.card:ℝ)+Fᶜ.card=10 := by exact_mod_cast cards
  norm_num at h
  linarith [show (l:ℝ)+j=6 by exact_mod_cast sizes]

end LewLab11
