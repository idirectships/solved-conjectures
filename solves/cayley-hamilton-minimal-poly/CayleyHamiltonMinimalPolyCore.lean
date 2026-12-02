import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace CayleyHamiltonMinimalPolyCore

open Polynomial
open scoped Matrix

variable {R K n : Type*} [CommRing R] [Field K]

section General

variable [Fintype n] [DecidableEq n]

theorem cayley_hamilton (A : Matrix n n R) : aeval A A.charpoly = 0 :=
  A.aeval_self_charpoly

theorem minpoly_dvd_charpoly (A : Matrix n n K) : minpoly K A ∣ A.charpoly :=
  A.minpoly_dvd_charpoly

theorem minpoly_natDegree_le_card (A : Matrix n n K) :
    (minpoly K A).natDegree ≤ Fintype.card n := by
  rw [← A.charpoly_natDegree_eq_dim]
  exact natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero

/-- An eigenvalue witnessed by a nonzero column vector. -/
def IsEigenvalue (A : Matrix n n K) (μ : K) : Prop :=
  ∃ v : n → K, v ≠ 0 ∧ A.mulVec v = μ • v

theorem aeval_mulVec_of_eigenvalue {A : Matrix n n K} {v : n → K} {μ : K}
    (hv : A.mulVec v = μ • v) (p : K[X]) :
    (aeval A p).mulVec v = p.eval μ • v := by
  let e := (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] Module.End K (n → K))
  change e (aeval A p) v = _
  rw [← aeval_algHom_apply e]
  exact Module.End.aeval_apply_of_mem_apply_eq_smul hv

private theorem isRoot_of_annihilator {A : Matrix n n K} {μ : K} {p : K[X]}
    (hμ : IsEigenvalue A μ) (hp : aeval A p = 0) : p.IsRoot μ := by
  obtain ⟨v, hv, he⟩ := hμ
  apply Or.resolve_right _ hv
  apply smul_eq_zero.mp
  rw [← aeval_mulVec_of_eigenvalue he, hp, Matrix.zero_mulVec]

theorem isRoot_minpoly_of_eigenvalue {A : Matrix n n K} {μ : K}
    (hμ : IsEigenvalue A μ) : (minpoly K A).IsRoot μ :=
  isRoot_of_annihilator hμ (minpoly.aeval K A)

theorem isRoot_charpoly_of_eigenvalue {A : Matrix n n K} {μ : K}
    (hμ : IsEigenvalue A μ) : A.charpoly.IsRoot μ :=
  isRoot_of_annihilator hμ A.aeval_self_charpoly

/-- Removing the unit constant term from the characteristic polynomial gives an inverse. -/
theorem exists_inverse_polynomial_of_isUnit_det [Nonempty n] (A : Matrix n n R)
    (hdet : IsUnit A.det) :
    ∃ p : R[X], p.natDegree < Fintype.card n ∧ A * aeval A p = 1 ∧ aeval A p * A = 1 := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    exact ⟨0, by simpa using (Fintype.card_pos : 0 < Fintype.card n),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | inr h =>
    rw [A.det_eq_sign_charpoly_coeff] at hdet
    obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_right hdet
    let q := A.charpoly.divX
    have hq : q * X + C (u : R) = A.charpoly := hu ▸ A.charpoly.divX_mul_X_add
    let p := C (-(↑u⁻¹ : R)) * q
    have hpoly : X * p = 1 + C (-(↑u⁻¹ : R)) * A.charpoly := by
      rw [← hq]
      dsimp only [p]
      rw [mul_add, ← map_mul]
      simp
      ring
    have hright : A * aeval A p = 1 := by
      simpa [A.aeval_self_charpoly] using congrArg (aeval A) hpoly
    have hleft : aeval A p * A = 1 := by
      rw [mul_comm X p] at hpoly
      simpa [A.aeval_self_charpoly] using congrArg (aeval A) hpoly
    refine ⟨p, (natDegree_C_mul_le _ _).trans_lt ?_, hright, hleft⟩
    dsimp only [q]
    rw [natDegree_divX_eq_natDegree_tsub_one, A.charpoly_natDegree_eq_dim]
    exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one

theorem exists_inv_eq_aeval [Nonempty n] (A : Matrix n n K) (hdet : A.det ≠ 0) :
    ∃ p : K[X], p.natDegree < Fintype.card n ∧ A⁻¹ = aeval A p := by
  obtain ⟨p, hd, hr, _⟩ := exists_inverse_polynomial_of_isUnit_det A (isUnit_iff_ne_zero.mpr hdet)
  exact ⟨p, hd, Matrix.inv_eq_right_inv hr⟩

theorem exists_inv_eq_aeval_lt_minpoly [Nonempty n] (A : Matrix n n K) (hdet : A.det ≠ 0) :
    ∃ p : K[X], p.natDegree < (minpoly K A).natDegree ∧ A⁻¹ = aeval A p := by
  obtain ⟨p, _, hp⟩ := exists_inv_eq_aeval A hdet
  refine ⟨p %ₘ minpoly K A, natDegree_modByMonic_lt _ (minpoly.monic A.isIntegral) ?_, ?_⟩
  · intro h
    have hd := minpoly.natDegree_pos A.isIntegral
    simp [h] at hd
  · simpa using hp

theorem minpoly_dvd_X_pow_of_pow_eq_zero {A : Matrix n n K} {k : ℕ} (hk : A ^ k = 0) :
    minpoly K A ∣ X ^ k :=
  minpoly.dvd K A (by simpa using hk)

theorem minpoly_eq_X_pow_of_nilpotent {A : Matrix n n K} (h : ∃ k : ℕ, A ^ k = 0) :
    minpoly K A = X ^ (minpoly K A).natDegree := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow prime_X k).mp (minpoly_dvd_X_pow_of_pow_eq_zero hk)
  have he := eq_of_monic_of_associated (minpoly.monic A.isIntegral) (monic_X.pow i) hi
  rw [he, natDegree_X_pow]

theorem pow_card_eq_zero_of_nilpotent {A : Matrix n n K} (h : ∃ k : ℕ, A ^ k = 0) :
    A ^ Fintype.card n = 0 := by
  apply pow_eq_zero_of_le (minpoly_natDegree_le_card A)
  have ha := minpoly.aeval K A
  rw [minpoly_eq_X_pow_of_nilpotent h] at ha
  simpa using ha

theorem minpoly_dvd_of_idempotent {A : Matrix n n K} (h : A ^ 2 = A) :
    minpoly K A ∣ X ^ 2 - X :=
  minpoly.dvd K A (by simp [h])

theorem eigenvalue_of_idempotent {A : Matrix n n K} {μ : K} (h : A ^ 2 = A)
    (hμ : IsEigenvalue A μ) : μ = 0 ∨ μ = 1 := by
  have hr := isRoot_of_annihilator (p := X ^ 2 - X) hμ (by simp [h])
  apply eq_zero_or_one_of_sq_eq_self
  simpa [IsRoot, sub_eq_zero] using hr

/-- In range and kernel coordinates the projection has identity and zero diagonal blocks. -/
theorem trace_eq_finrank_range_of_idempotent {A : Matrix n n K} (h : A ^ 2 = A) :
    A.trace = (Module.finrank K (LinearMap.range (Matrix.toLin' A)) : K) := by
  classical
  let f := Matrix.toLin' A
  have hf : IsIdempotentElem f := by
    change Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' A = Matrix.toLinAlgEquiv' A
    rw [← map_mul, ← sq, h]
  let b := Module.Free.chooseBasis K (LinearMap.range f)
  let c := Module.Free.chooseBasis K (LinearMap.ker f)
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem f).mpr hf
  rw [← A.trace_toLin'_eq]
  change LinearMap.trace K _ f = (Module.finrank K (LinearMap.range f) : K)
  conv_lhs => rw [hp.eq_conj_prodMap, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace K (b.prod c), LinearMap.toMatrix_prodMap]
  simp [LinearMap.toMatrix_id, Matrix.trace, Matrix.diag,
    Module.finrank_eq_card_chooseBasisIndex, b, c]

theorem rational_trace_eq_rank {A : Matrix n n ℚ} (h : A ^ 2 = A) :
    ∃ r : ℕ, A.trace = (r : ℚ) ∧ r = Module.finrank ℚ (LinearMap.range A.toLin') :=
  ⟨_, trace_eq_finrank_range_of_idempotent h, rfl⟩

theorem minpoly_dvd_of_involution {A : Matrix n n K} (h : A ^ 2 = 1) :
    minpoly K A ∣ X ^ 2 - 1 :=
  minpoly.dvd K A (by simp [h])

theorem eigenvalue_of_involution {A : Matrix n n K} {μ : K} (h : A ^ 2 = 1)
    (hμ : IsEigenvalue A μ) : μ = 1 ∨ μ = -1 := by
  have hr := isRoot_of_annihilator (p := X ^ 2 - 1) hμ (by simp [h])
  apply sq_eq_one_iff.mp
  simpa [IsRoot, sub_eq_zero] using hr

theorem inv_eq_self_of_involution {A : Matrix n n R} (h : A ^ 2 = 1) : A⁻¹ = A :=
  Matrix.inv_eq_right_inv (by simpa only [sq] using h)

theorem det_sq_of_involution {A : Matrix n n R} (h : A ^ 2 = 1) : A.det ^ 2 = 1 := by
  simpa using congrArg Matrix.det h

end General

section Two

theorem charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A.charpoly = X ^ 2 - C A.trace * X + C A.det := by
  nontriviality R
  exact A.charpoly_fin_two

theorem cayley_hamilton_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 - A.trace • A + A.det • 1 = 0 := by
  have h := A.aeval_self_charpoly
  rw [charpoly_fin_two] at h
  simpa [Algebra.smul_def] using h

theorem adjugate_fin_two_entries (A : Matrix (Fin 2) (Fin 2) R) :
    A.adjugate = !![A 1 1, -A 0 1; -A 1 0, A 0 0] :=
  A.adjugate_fin_two

theorem adjugate_fin_two_eq (A : Matrix (Fin 2) (Fin 2) R) :
    A.adjugate = A.trace • 1 - A := by
  rw [adjugate_fin_two_entries, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mul_adjugate_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A * A.adjugate = A.det • 1 :=
  A.mul_adjugate

theorem inv_fin_two (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det ≠ 0) :
    A⁻¹ = A.det⁻¹ • (A.trace • 1 - A) := by
  rw [A.nonsing_inv_apply (isUnit_iff_ne_zero.mpr hdet), adjugate_fin_two_eq]
  simp

end Two

section Three

/-- The sum of the three principal minors of order two. -/
def principalMinorSum₃ (A : Matrix (Fin 3) (Fin 3) R) : R :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

theorem newton_girard_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    2 * principalMinorSum₃ A = A.trace ^ 2 - (A ^ 2).trace := by
  simp only [principalMinorSum₃, Matrix.trace_fin_three, sq, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem charpoly_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    A.charpoly = X ^ 3 - C A.trace * X ^ 2 + C (principalMinorSum₃ A) * X - C A.det := by
  simp [Matrix.charpoly, Matrix.det_fin_three, principalMinorSum₃, Matrix.trace_fin_three]
  ring

theorem cayley_hamilton_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    A ^ 3 - A.trace • A ^ 2 + principalMinorSum₃ A • A - A.det • 1 = 0 := by
  have h := A.aeval_self_charpoly
  rw [charpoly_fin_three] at h
  simpa [Algebra.smul_def] using h

theorem principalMinorSum₃_eq_div_two (A : Matrix (Fin 3) (Fin 3) K) (h₂ : (2 : K) ≠ 0) :
    principalMinorSum₃ A = (A.trace ^ 2 - (A ^ 2).trace) / 2 := by
  apply (eq_div_iff h₂).mpr
  rw [mul_comm, newton_girard_fin_three]

theorem charpoly_fin_three_newton_girard (A : Matrix (Fin 3) (Fin 3) K) (h₂ : (2 : K) ≠ 0) :
    A.charpoly = X ^ 3 - C A.trace * X ^ 2 + C ((A.trace ^ 2 - (A ^ 2).trace) / 2) * X
      - C A.det := by
  rw [charpoly_fin_three, principalMinorSum₃_eq_div_two A h₂]

theorem cayley_hamilton_fin_three_newton_girard (A : Matrix (Fin 3) (Fin 3) K)
    (h₂ : (2 : K) ≠ 0) :
    A ^ 3 - A.trace • A ^ 2 + ((A.trace ^ 2 - (A ^ 2).trace) / 2) • A - A.det • 1 = 0 := by
  rw [← principalMinorSum₃_eq_div_two A h₂, cayley_hamilton_fin_three]

end Three

section Examples

def jordan3 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

theorem jordan3_sq_ne_zero : jordan3 ^ 2 ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 2) h
  norm_num [jordan3, sq, Matrix.mul_apply, Fin.sum_univ_three] at he

theorem jordan3_cube_eq_zero : jordan3 ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jordan3, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

theorem charpoly_jordan3 : jordan3.charpoly = X ^ 3 := by
  rw [charpoly_fin_three]
  simp [jordan3, principalMinorSum₃, Matrix.det_fin_three]

theorem minpoly_jordan3 : minpoly ℚ jordan3 = X ^ 3 := by
  have h := minpoly_eq_X_pow_of_nilpotent ⟨3, jordan3_cube_eq_zero⟩
  have hd := minpoly_natDegree_le_card jordan3
  have ha := minpoly.aeval ℚ jordan3
  rw [h, map_pow, aeval_X] at ha
  have hl : ¬ (minpoly ℚ jordan3).natDegree ≤ 2 :=
    fun he => jordan3_sq_ne_zero (pow_eq_zero_of_le he ha)
  have hd' : (minpoly ℚ jordan3).natDegree = 3 := by
    rw [Fintype.card_fin] at hd
    omega
  rwa [hd'] at h

def rot2 : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

def shear2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]

/-- A nonzero off-diagonal entry rules out a scalar matrix and forces degree two. -/
private theorem minpoly_fin_two_of_offdiag {A : Matrix (Fin 2) (Fin 2) K} (h : A 0 1 ≠ 0) :
    minpoly K A = A.charpoly := by
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic A.isIntegral) A.charpoly_monic
    A.minpoly_dvd_charpoly
  rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin, minpoly.two_le_natDegree_iff A.isIntegral]
  rintro ⟨c, rfl⟩
  exact h (by simp [Matrix.algebraMap_matrix_apply])

theorem charpoly_rot2 : rot2.charpoly = X ^ 2 + 1 := by
  rw [charpoly_fin_two]
  norm_num [rot2, Matrix.det_fin_two]

theorem minpoly_eq_charpoly_rot2 : minpoly ℚ rot2 = rot2.charpoly :=
  minpoly_fin_two_of_offdiag (by norm_num [rot2])

theorem minpoly_rot2 : minpoly ℚ rot2 = X ^ 2 + 1 := by
  exact minpoly_eq_charpoly_rot2.trans charpoly_rot2

theorem charpoly_shear2 : shear2.charpoly = (X - 1) ^ 2 := by
  rw [charpoly_fin_two]
  simp [shear2, Matrix.det_fin_two]
  ring

theorem minpoly_eq_charpoly_shear2 : minpoly ℚ shear2 = shear2.charpoly :=
  minpoly_fin_two_of_offdiag (by norm_num [shear2])

theorem minpoly_shear2 : minpoly ℚ shear2 = (X - 1) ^ 2 := by
  exact minpoly_eq_charpoly_shear2.trans charpoly_shear2

theorem minpoly_scalar_fin_three (c : K) :
    minpoly K (c • (1 : Matrix (Fin 3) (Fin 3) K)) = X - C c := by
  rw [Algebra.smul_def, mul_one]
  exact minpoly.eq_X_sub_C_of_algebraMap_inj c (algebraMap K _).injective

theorem charpoly_scalar_fin_three (c : K) :
    (c • (1 : Matrix (Fin 3) (Fin 3) K)).charpoly = (X - C c) ^ 3 := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal]
  simp

theorem scalar_fin_three_degrees (c : K) :
    (minpoly K (c • (1 : Matrix (Fin 3) (Fin 3) K))).natDegree = 1 ∧
      (c • (1 : Matrix (Fin 3) (Fin 3) K)).charpoly.natDegree = 3 := by
  simp [minpoly_scalar_fin_three]

end Examples

end CayleyHamiltonMinimalPolyCore
