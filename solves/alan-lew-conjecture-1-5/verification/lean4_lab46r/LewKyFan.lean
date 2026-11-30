import Base10

open Matrix Polynomial LewScissorsAndBookCovers
namespace LewLab
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Padded top sum in a fixed coordinate space. -/
noncomputable def topSum {M : Matrix ι ι ℝ} (h : M.IsHermitian) (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card ι) with i.val < k, h.eigenvalues₀ i

private theorem capped_sum {m : ℕ} (a p : Fin m → ℝ) (k : ℕ) (desc : Antitone a)
    (ap : ∀ i, 0 ≤ a i) (pn : ∀ i, 0 ≤ p i) (pc : ∀ i, p i ≤ 1) (mass : ∑ i, p i ≤ k) :
    ∑ i, a i * p i ≤ ∑ i : Fin m with i.val < k, a i := by
  classical
  by_cases h : k < m
  · let z := a ⟨k,h⟩
    have split (i : Fin m) : a i*p i ≤ z*p i + (if i.val < k then a i-z else 0) := by
      split_ifs with hk
      · have le := desc (show i ≤ ⟨k,h⟩ from hk.le)
        nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (pc i))]
      · have le := desc (show (⟨k,h⟩ : Fin m) ≤ i from Nat.le_of_not_lt hk)
        nlinarith only [mul_nonneg (sub_nonneg.mpr le) (pn i)]
    have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => split i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_sub_distrib,
      Finset.sum_const,initial_card h.le,nsmul_eq_mul] at b
    nlinarith only [b,mul_le_mul_of_nonneg_left mass (ap ⟨k,h⟩)]
  · have eq : (Finset.univ.filter (fun i : Fin m => i.val < k)) = .univ :=
      Finset.filter_true_of_mem fun i _ => i.isLt.trans_le (Nat.le_of_not_lt h)
    rw [eq]
    exact Finset.sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (pc i) (ap i)

private theorem rotated_trace {M : Matrix ι ι ℝ} (h : M.IsHermitian) (P : Matrix ι ι ℝ) :
    let U : Matrix ι ι ℝ := h.eigenvectorUnitary
    (M*P).trace = ∑ i, h.eigenvalues i * (Uᵀ*P*U) i i := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have spec : M = U * diagonal h.eigenvalues * Uᵀ := h.spectral_theorem
  dsimp only
  conv_lhs => rw [spec]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U]
  simp [Matrix.trace, Matrix.diagonal_mul,Matrix.mul_assoc]
  rfl

/-- Ky Fan's upper bound for any positive contraction with trace at most k. -/
theorem contraction_topSum {M P : Matrix ι ι ℝ} (h : M.PosSemidef) (k : ℕ)
    (hp : P.PosSemidef) (cap : (1-P).PosSemidef) (mass : P.trace ≤ k) :
    (M*P).trace ≤ topSum h.1 k := by
  let U : Matrix ι ι ℝ := h.1.eigenvectorUnitary
  let Q := Uᵀ*P*U
  have uu : U*Uᵀ = 1 := Unitary.coe_mul_star_self h.1.eigenvectorUnitary
  have ut : Uᵀ*U = 1 := Unitary.coe_star_mul_self h.1.eigenvectorUnitary
  have qpos : Q.PosSemidef := hp.conjTranspose_mul_mul_same U
  have qc : (1-Q).PosSemidef := by
    have b : (Uᵀ*(1-P)*U).PosSemidef := cap.conjTranspose_mul_mul_same U
    simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,ut,Q] using b
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have val (i) : h.1.eigenvalues (e i) = h.1.eigenvalues₀ i := by simp [e,IsHermitian.eigenvalues]
  have tr : Q.trace = P.trace := by
    dsimp [Q]
    rw [Matrix.trace_mul_cycle,uu,Matrix.one_mul]
  rw [rotated_trace h.1,← e.sum_comp]
  simp only [val]
  apply capped_sum _ (fun i => Q (e i) (e i)) k h.1.eigenvalues₀_antitone
    (fun i => val i ▸ h.eigenvalues_nonneg (e i)) (fun _ => qpos.diag_nonneg)
  · intro i
    have b := qc.diag_nonneg (i := e i)
    simpa using b
  · rw [e.sum_comp (fun i => Q i i)]
    exact tr.le.trans mass

/-- A compression with nonintegral trace interpolates between adjacent
integer Ky Fan sums. -/
theorem contraction_interpolate {M Q : Matrix ι ι ℝ} (h : M.IsHermitian) {j : ℕ}
    (fits : j < Fintype.card ι) (hq : Q.PosSemidef) (hc : (1-Q).PosSemidef) (x : ℝ)
    (mass : Q.trace = (j:ℝ)+1-x) :
    (M*Q).trace ≤ x*topSum h j+(1-x)*topSum h (j+1) := by
  classical
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let D := Uᵀ*Q*U
  have dp : D.PosSemidef := hq.conjTranspose_mul_mul_same U
  have orth : U*Uᵀ=1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have dc : (1-D).PosSemidef := by
    have b := hc.conjTranspose_mul_mul_same U
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      show Uᵀ*U=1 from Unitary.coe_star_mul_self h.eigenvectorUnitary,D,
      Matrix.conjTranspose_eq_transpose_of_trivial] using b
  let a := h.eigenvalues₀
  let w (i : Fin (Fintype.card ι)) := D (e i) (e i)
  let v : Fin (Fintype.card ι) := ⟨j,fits⟩
  have weights : ∑ i, w i = (j:ℝ)+1-x := by
    change ∑ i, (fun z => D z z) (e i) = _
    rw [e.sum_comp (fun z => D z z)]
    change (Uᵀ*Q*U).trace = _
    rw [Matrix.trace_mul_cycle,orth,Matrix.one_mul,mass]
  have point (i) : a i*w i ≤ a v*w i + (if i.val<j then a i-a v else 0) := by
    have hi : w i ≤ 1 := by have h := dc.diag_nonneg (i := e i); simpa [w] using h
    split_ifs with lt
    · have le := h.eigenvalues₀_antitone (show i ≤ v from lt.le)
      change a v ≤ a i at le
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hi)]
    · have le := h.eigenvalues₀_antitone (show v ≤ i from Nat.le_of_not_lt lt)
      change a i ≤ a v at le
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ w i from dp.diag_nonneg (i := e i))]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,weights,← Finset.sum_filter,
    Finset.sum_sub_distrib,Finset.sum_const,initial_card fits.le,nsmul_eq_mul] at sum
  change _ ≤ _ + (topSum h j - _) at sum
  have jump : topSum h (j+1) = topSum h j+a v := by
    unfold topSum
    rw [show (Finset.univ.filter fun i : Fin (Fintype.card ι) => i.val<j+1) =
      insert v (Finset.univ.filter fun i => i.val<j) by ext i; simp [v,Fin.ext_iff]; omega,
      Finset.sum_insert (by simp [v])]
    exact add_comm .. 
  rw [rotated_trace h,← e.sum_comp (fun i => h.eigenvalues i*(Uᵀ*Q*U) i i)]
  change (∑ i, a (e.symm (e i))*w i) ≤ _
  simp only [Equiv.symm_apply_apply]
  rw [jump]
  linarith only [sum]

/-- A real orthogonal spectral projection attains the padded top sum, also when k exceeds
the matrix order. -/
theorem topSum_attained_rank {M : Matrix ι ι ℝ} (h : M.IsHermitian) (k : ℕ) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace = (min k (Fintype.card ι) : ℕ) ∧
      P*P=P ∧ (M*P).trace = topSum h k := by
  classical
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let w (i : ι) : ℝ := if (e.symm i).val < k then 1 else 0
  let D := diagonal w
  let P := U*D*Uᵀ
  have uu : U*Uᵀ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have ut : Uᵀ*U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have dp : D.PosSemidef := PosSemidef.diagonal (fun i => by dsimp [w]; split <;> norm_num)
  have dc : (1-D).PosSemidef := by
    dsimp only [D]
    rw [← Matrix.diagonal_one,Matrix.diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    simp [w]; split <;> norm_num
  have pp : P.PosSemidef := dp.mul_mul_conjTranspose_same U
  have pc : (1-P).PosSemidef := by
    have ht : (U*(1-D)*Uᵀ).PosSemidef := dc.mul_mul_conjTranspose_same U
    simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,uu,P] using ht
  have ddi : D*D = D := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [w]
  refine ⟨P,pp,pc,?_,?_,?_⟩
  · change (U*D*Uᵀ).trace = _
    rw [Matrix.trace_mul_cycle,ut,Matrix.one_mul,Matrix.trace_diagonal,← e.sum_comp]
    simp only [w,Equiv.symm_apply_apply,Finset.sum_boole]
    by_cases hk : k ≤ Fintype.card ι
    · rw [min_eq_left hk,initial_card hk]
    · rw [min_eq_right (by omega),Finset.filter_true_of_mem (fun i _ => by omega : ∀ i ∈ Finset.univ, (i : Fin (Fintype.card ι)).val < k)]
      simp
  · dsimp only [P]
    rw [Matrix.mul_assoc (U*D),← Matrix.mul_assoc Uᵀ,← Matrix.mul_assoc Uᵀ,ut,Matrix.one_mul,
      Matrix.mul_assoc U D,← Matrix.mul_assoc D,ddi,← Matrix.mul_assoc]
  · rw [rotated_trace h]
    have rotated : Uᵀ*P*U = D := by
      dsimp only [P]
      rw [← Matrix.mul_assoc Uᵀ,← Matrix.mul_assoc Uᵀ,ut,Matrix.one_mul,Matrix.mul_assoc,ut,Matrix.mul_one]
    change (∑ i, h.eigenvalues i * (Uᵀ*P*U) i i) = _
    rw [rotated,← e.sum_comp]
    simp [D,w,topSum,IsHermitian.eigenvalues,e,Finset.sum_filter]

theorem topSum_attained {M : Matrix ι ι ℝ} (h : M.IsHermitian) (k : ℕ) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace ≤ k ∧
      P*P=P ∧ (M*P).trace = topSum h k := by
  obtain ⟨P,hp,hc,tr,pp,att⟩ := topSum_attained_rank h k
  exact ⟨P,hp,hc,tr.le.trans (by exact_mod_cast min_le_left k (Fintype.card ι)),pp,att⟩

theorem topSum_subadditive {A B : Matrix ι ι ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef) (k : ℕ) :
    topSum (ha.add hb).1 k ≤ topSum ha.1 k + topSum hb.1 k := by
  obtain ⟨P,hp,hc,tr,_,eq⟩ := topSum_attained (ha.add hb).1 k
  rw [← eq,Matrix.add_mul,Matrix.trace_add]
  exact add_le_add (contraction_topSum ha k hp hc tr) (contraction_topSum hb k hp hc tr)

theorem psd_trace_product {A P : Matrix ι ι ℝ} (ha : A.PosSemidef) (hp : P.PosSemidef) :
    0 ≤ (A*P).trace := by
  rw [rotated_trace ha.1]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (ha.eigenvalues_nonneg i)
  exact (hp.conjTranspose_mul_mul_same (ha.1.eigenvectorUnitary : Matrix ι ι ℝ)).diag_nonneg

private theorem topSum_entries {M : Matrix ι ι ℝ} (h : M.IsHermitian) (k : ℕ) :
    topSum h k = ∑ i : Fin k, entry (List.ofFn h.eigenvalues₀) i.val := by
  classical
  unfold topSum
  rw [Finset.sum_filter]
  let f (i : ℕ) := entry (List.ofFn h.eigenvalues₀) i
  change _ = ∑ i : Fin k, f i.val
  have pad (i : Fin (Fintype.card ι)) : h.eigenvalues₀ i = f i.val := by simp [f,entry_eq,i.isLt]
  simp_rw [pad]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0),← Finset.sum_filter,
    Fin.sum_univ_eq_sum_range]
  exact Finset.sum_subset (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    fun i hi hn => by
      have nlt : ¬i < Fintype.card ι := fun hl => hn (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hl,Finset.mem_range.mp hi⟩)
      simp [f,entry_eq,nlt]

theorem topSum_of_charpoly_eq {κ : Type} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (ha : A.IsHermitian) (hb : B.PosSemidef)
    (eq : A.charpoly = B.charpoly) (k : ℕ) : topSum ha k = topSum hb.1 k := by
  have lists := sorted_pad ha hb 0 (by simpa using eq)
  simp only [List.replicate_zero,List.append_nil] at lists
  rw [topSum_entries,topSum_entries,lists]

/-- Rectangular Gram duality for all k, including padding on either side. -/
theorem gram_topSum_duality {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) (k : ℕ) :
    topSum (posSemidef_self_mul_conjTranspose A).1 k =
      topSum (posSemidef_conjTranspose_mul_self A).1 k := by
  have l : (A*Aᵀ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have r : (Aᵀ*A).PosSemidef := posSemidef_conjTranspose_mul_self A
  change topSum l.1 k = topSum r.1 k
  rw [topSum_entries,topSum_entries]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : Fintype.card κ ≤ Fintype.card ι
  · have poly := charpoly_mul_comm_of_le A Aᵀ hc
    rw [mul_comm (X ^ _) _] at poly
    rw [sorted_pad l.1 r _ poly,entry_pad]
  · have poly := charpoly_mul_comm_of_le Aᵀ A (le_of_not_ge hc)
    rw [mul_comm (X ^ _) _] at poly
    rw [sorted_pad r.1 l _ poly,entry_pad]

theorem native_topSum {n r} (F : Finset (KSub n (r+1))) (k : ℕ) :
    topSum (lapSimp_isHermitian F) k = sumTopEigs F k := by
  rw [topSum_entries]
  simp only [entry_eq,sumTopEigs]

theorem topSum_congr {A B : Matrix ι ι ℝ} (h : A=B) (ha : A.IsHermitian) (hb : B.IsHermitian) (k : ℕ) :
    topSum ha k = topSum hb k := by subst B; rfl

theorem gram_kyfan {n r} (F : Finset (KSub n (r+1))) (k : ℕ) :
    topSum (gram_psd F).1 k = sumTopEigs F k :=
  (gram_topSum_duality (boundary F) k).symm.trans
    ((topSum_congr (lap_eq F).symm _ _ k).trans (native_topSum F k))

theorem subfamily_sum_bound {n r} (F : Finset (KSub n (r+1))) (C : Finset (KSub n (r+1)))
    (sub : C ⊆ F) (k : ℕ) :
    sumTopEigs F k ≤ sumTopEigs C k + sumTopEigs (F \ C) k := by
  have eq : lapSimp F = lapSimp C + lapSimp (F \ C) := by
    ext e f
    exact (Finset.sum_sdiff sub).symm.trans (add_comm ..)
  rw [← native_topSum,← native_topSum,← native_topSum]
  rw [topSum_congr eq _ ((lapSimp_posSemidef C).add (lapSimp_posSemidef (F \ C))).1]
  exact topSum_subadditive (lapSimp_posSemidef C) (lapSimp_posSemidef (F \ C)) k

end LewLab
