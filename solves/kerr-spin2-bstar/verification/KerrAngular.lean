import KerrCore
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Kerr
open Set

noncomputable def weight (m x : ℝ) := (1-x)^((2+m)/2) * (1+x)^((2-m)/2)

/-- The regular Jacobi factor in the interior, including half-integer exponents. -/
theorem weight_deriv (m : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (weight m) (-(m+2*x)*weight m x/p x) x := by
  have hl : 0 < 1-x := sub_pos.mpr hx.2
  have hr : 0 < 1+x := by linarith [hx.1]
  have dl : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    exact (hasDerivAt_id x).const_sub 1
  have dr : HasDerivAt (fun y : ℝ => 1+y) 1 x := by
    exact (hasDerivAt_id x).const_add 1
  apply ((dl.rpow_const (p := (2+m)/2) (Or.inl hl.ne')).mul
    (dr.rpow_const (p := (2-m)/2) (Or.inl hr.ne'))).congr_deriv
  simp only [weight, Real.rpow_sub_one hl.ne', Real.rpow_sub_one hr.ne']
  rw [show p x = (1-x)*(1+x) by unfold p; ring]
  field_simp
  ring

/-- The physical angular operator, including the radial eigenvalue shift. -/
noncomputable def shiftedOperator (c m : ℝ) (S : ℝ → ℝ) (x : ℝ) :=
  -deriv (fun t => p t * deriv S t) x + ((m+2*x)^2/p x + (4*x-2*m)*c + p x*c^2 + 2)*S x

/-- Conjugation of the original differential expression on the regular interior. -/
theorem conjugate (c m : ℝ) (u du : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1)
    (hu : ∀ t ∈ Ioo (-1) 1, HasDerivAt u (du t) t) (hd : DifferentiableAt ℝ du x) :
    shiftedOperator c m (fun t => weight m t*u t) x =
      weight m x*(-p x*deriv du x + drift m x*du x + potential c m x*u x) := by
  have hp (t : ℝ) (ht : t ∈ Ioo (-1) 1) : p t ≠ 0 := by
    have hl : 0 < 1-t := sub_pos.mpr ht.2
    have hr : 0 < 1+t := by linarith [ht.1]
    rw [show p t = (1-t)*(1+t) by unfold p; ring]
    exact (mul_pos hl hr).ne'
  have hflux : (fun t => p t * deriv (fun z => weight m z * u z) t) =ᶠ[nhds x]
      (fun t => weight m t * (p t * du t - (m+2*t)*u t)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [show deriv (fun z => weight m z*u z) t = _ from ((weight_deriv m ht).mul (hu t ht)).deriv]
    field_simp [hp t ht]
    ring
  have dp : HasDerivAt p (-2*x) x := by
    apply ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).congr_deriv
    simp
  have ds : HasDerivAt (fun z : ℝ => m+2*z) 2 x := by
    exact (((hasDerivAt_id x).const_mul 2).congr_deriv (mul_one _)).const_add m
  have hf := (weight_deriv m hx).mul ((dp.mul hd.hasDerivAt).sub (ds.mul (hu x hx)))
  unfold shiftedOperator
  rw [hflux.deriv_eq, show deriv (fun t => weight m t * (p t*du t-(m+2*t)*u t)) x = _ from hf.deriv]
  simp only [Pi.sub_apply, Pi.mul_apply, drift, potential]
  have hx0 := hp x hx
  field_simp
  unfold p
  ring

/-- The regular factor solves the equation used by the positive-trial comparison. -/
theorem regular_factor_equation (c m L : ℝ) (u du : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1)
    (hu : ∀ t ∈ Ioo (-1) 1, HasDerivAt u (du t) t) (hd : DifferentiableAt ℝ du x)
    (hS : shiftedOperator c m (fun t => weight m t*u t) x = L*(weight m x*u x)) :
    -p x*deriv du x + drift m x*du x + potential c m x*u x = L*u x := by
  have hl : 0 < 1-x := sub_pos.mpr hx.2
  have hr : 0 < 1+x := by linarith [hx.1]
  have hw : 0 < weight m x := mul_pos (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos hr _)
  rw [conjugate c m u du hx hu hd, ← mul_left_comm] at hS
  exact mul_left_cancel₀ hw.ne' hS

/-- Order-theoretic min-max comparison on one common family of trial spaces.
The index i ranges over the admissible spaces and j over test vectors in i. -/
theorem minmax_shift {I : Type*} {J : I → Type*} {Q R : (i : I) → J i → ℝ}
    {U V : I → ℝ} {lo hi δ : ℝ}
    (hQ : ∀ i, IsLUB (range (Q i)) (U i)) (hR : ∀ i, IsLUB (range (R i)) (V i))
    (h₀ : IsGLB (range U) lo) (h₁ : IsGLB (range V) hi)
    (hcomp : ∀ i j, Q i j - δ ≤ R i j) : lo - δ ≤ hi := by
  apply h₁.2
  rintro _ ⟨i,rfl⟩
  have hUV : U i ≤ V i + δ := by
    apply (hQ i).2
    rintro _ ⟨j,rfl⟩
    linarith [(hR i).1 (mem_range_self j), hcomp i j]
  linarith [h₀.1 (mem_range_self i)]

end Kerr
