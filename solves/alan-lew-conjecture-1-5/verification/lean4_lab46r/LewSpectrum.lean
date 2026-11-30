import LewComplement

open LewScissorsAndBookCovers Polynomial
open Matrix hiding gram

namespace LewLab9

private theorem reflected_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (herm : A.IsHermitian) (z : ℝ) :
    (z • 1 - A).charpoly = ∏ i, (X - C (z - herm.eigenvalues i)) := by
  let U : Matrix ι ι ℝ := herm.eigenvectorUnitary
  have orth : Uᵀ*U = 1 := Unitary.coe_star_mul_self herm.eigenvectorUnitary
  have orth' : U*Uᵀ = 1 := Unitary.coe_mul_star_self herm.eigenvectorUnitary
  have diag : Uᵀ*A*U = diagonal herm.eigenvalues := herm.conjStarAlgAut_star_eigenvectorUnitary
  have shift : Uᵀ*(z • 1 - A)*U = diagonal (fun i => z - herm.eigenvalues i) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, orth, diag]
    ext i j
    by_cases h : i=j <;> simp [h]
  rw [← charpoly_diagonal, ← shift, charpoly_mul_comm, ← Matrix.mul_assoc, orth', Matrix.one_mul]

variable {n r s : ℕ} (h : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))

set_option maxHeartbeats 700000 in
theorem dual_charpoly : (gram F).charpoly =
    ∏ j, (X - C ((n : ℝ) - (gram_psd (dualFamily h F)).1.eigenvalues j)) := by
  let e := dualIndex h F
  let G := gram (dualFamily h F)
  let H := G.submatrix e e
  let D := signature F
  have inv : D*D = 1 := signature_involution F
  have dual := facet_complementation h F
  change gram F + D*H*D = _ at dual
  have eq : gram F = D*((n : ℝ) • 1 - H)*D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, inv]
    exact eq_sub_of_add_eq dual
  rw [eq, charpoly_mul_comm, ← Matrix.mul_assoc, inv, Matrix.one_mul]
  have reindex : ((n : ℝ) • 1 - H) = ((n : ℝ) • 1 - G).submatrix e e := by
    simp [H, submatrix_sub, submatrix_smul, submatrix_one_equiv]
  rw [reindex]
  calc _ = ((n : ℝ) • 1 - G).charpoly := charpoly_reindex e.symm _
       _ = _ := reflected_charpoly G (gram_psd (dualFamily h F)).1 n

/-- Reflection reverses the ordered facet spectrum, including repeated and zero roots. -/
theorem dual_eigenvalue (i : Fin (Fintype.card F)) :
    (gram_psd F).1.eigenvalues₀ i =
      n - (gram_psd (dualFamily h F)).1.eigenvalues₀ (Fin.cast (Fintype.card_congr (dualIndex h F)) i.rev) := by
  let H := dualFamily h F
  let hc := Fintype.card_congr (dualIndex h F)
  let f (j : Fin (Fintype.card F)) : ℝ :=
    n - (gram_psd H).1.eigenvalues₀ (Fin.cast hc j.rev)
  have desc : Antitone f := by
    intro j k jk
    apply sub_le_sub_left
    apply (gram_psd H).1.eigenvalues₀_antitone
    exact Fin.rev_le_rev.mpr jk
  let u : Fin (Fintype.card H) ≃ H := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e := (Fin.revPerm.trans (finCongr hc)).trans u
  have poly : (gram F).charpoly = ∏ j, (X-C (f j)) := by
    rw [dual_charpoly h F, ← e.prod_comp (fun j => X - C ((n : ℝ) - (gram_psd H).1.eigenvalues j))]
    apply Finset.prod_congr rfl
    intro j _
    change X-C ((n : ℝ) - (gram_psd H).1.eigenvalues₀ (u.symm (u (Fin.cast hc j.rev)))) = _
    rw [Equiv.symm_apply_apply]
  have roots : (List.ofFn (gram_psd F).1.eigenvalues₀ : Multiset ℝ) = (List.ofFn f : Multiset ℝ) := by
    calc _ = (gram F).charpoly.roots := by
           rw [(gram_psd F).1.roots_charpoly_eq_eigenvalues₀, Fin.univ_val_map]; rfl
         _ = _ := by
           rw [poly, Polynomial.roots_prod]
           · simp [Fin.univ_val_map]
           · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  exact congrFun (List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp roots).eq_of_pairwise'
    (r := (· ≥ ·)) (gram_psd F).1.eigenvalues₀_antitone.sortedGE_ofFn.pairwise
      desc.sortedGE_ofFn.pairwise)) i

/-- Exact Ky Fan transfer. The reversed tail has the complementary index m-k. -/
theorem dual_top_sum {k : ℕ} (hk : k ≤ F.card) :
    sumTopEigs F k = (n : ℝ)*k - (F.card : ℝ)*(s+1) + sumTopEigs (dualFamily h F) (F.card-k) := by
  let H := dualFamily h F
  let hc := Fintype.card_congr (dualIndex h F)
  let e : Fin (Fintype.card F) ≃ Fin (Fintype.card H) := Fin.revPerm.trans (finCongr hc)
  let f := (gram_psd H).1.eigenvalues₀
  have kbound : k ≤ Fintype.card F := by simpa using hk
  have cardH : H.card = F.card := Finset.card_map ..
  have total : ∑ j, f j = (F.card : ℝ)*(s+1) := by
    have ht := saturated H (k := H.card) le_rfl
    rw [sum_gram, Finset.filter_true_of_mem (fun i _ => (Fintype.card_coe H) ▸ i.isLt), cardH] at ht
    exact ht
  have tails : (∑ i : Fin (Fintype.card F) with i.val < k, f (e i)) +
      (∑ j : Fin (Fintype.card H) with j.val < F.card-k, f j) = ∑ j, f j := by
    simp only [Finset.sum_filter]
    rw [← e.sum_comp (fun j => if j.val < F.card-k then f j else 0), ← e.sum_comp f, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have revval : (e i).val = F.card-(i.val+1) := by simp [e, Fin.rev]
    have lt : i.val < F.card := (Fintype.card_coe F) ▸ i.isLt
    by_cases small : i.val < k
    · rw [if_pos small, if_neg (by omega), add_zero]
    · rw [if_neg small, if_pos (by omega), zero_add]
  rw [total] at tails
  rw [sum_gram, sum_gram]
  simp_rw [dual_eigenvalue h F]
  change (∑ i : Fin (Fintype.card F) with i.val < k, ((n : ℝ)-f (e i))) = _
  rw [Finset.sum_sub_distrib, Finset.sum_const, initial_card kbound, nsmul_eq_mul]
  change _ = _ + ∑ j : Fin (Fintype.card H) with j.val < F.card-k, f j
  linarith

end LewLab9
