import KerrResidual
import KerrAngular

namespace Kerr.Ground
open IPoly Set
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def Valid (T : Trial) : Prop :=
  0 < T.den ∧ 0 ≤ T.A ∧ 0 < T.B ∧ T.A*33^T.k < T.B*32^T.k ∧
    zeroBi (cancellation T) = true ∧ normCheck T = true

theorem Valid.small_error {T : Trial} (h : Valid T) {c : ℝ} (hc : 0 ≤ c) (hq : c ≤ 33/32) :
    ((T.A:ℝ)/T.B)*c^T.k ≤ 1 := by
  obtain ⟨_,hA,hB,hsmall,_,_⟩ := h
  have hA' : (0:ℝ) ≤ T.A := by exact_mod_cast hA
  have hB' : (0:ℝ) < T.B := by exact_mod_cast hB
  have hsmall' : (T.A:ℝ)*33^T.k < (T.B:ℝ)*32^T.k := by exact_mod_cast hsmall
  have hpow : c^T.k ≤ (33/32)^T.k := by gcongr
  calc
    _ ≤ ((T.A:ℝ)/T.B)*(33/32)^T.k := mul_le_mul_of_nonneg_left hpow (div_nonneg hA' hB'.le)
    _ ≤ 1 := by
      rw [div_pow, div_mul_div_comm, div_le_iff₀ (mul_pos hB' (by positivity)), one_mul]
      exact hsmall'.le

/-- Spectral input used for the five ground modes. The boundary behavior is
encoded as a regular factor times the Jacobi weight. -/
structure RegularGround (m c L : ℝ) where
  α : ℕ
  β : ℕ
  u : ℝ → ℝ
  du : ℝ → ℝ
  sum_exp : (α:ℝ)+β=4
  diff_exp : (α:ℝ)-β=2*m
  regular : ContinuousOn u (Icc (-1) 1)
  regular' : ContinuousOn du (Icc (-1) 1)
  deriv_u : ∀ x ∈ Ioo (-1) 1, HasDerivAt u (du x) x
  differentiable_du : ∀ x ∈ Ioo (-1) 1, DifferentiableAt ℝ du x
  positive : ∀ x ∈ Ioo (-1) 1, 0 < u x
  physicalEquation : ∀ x ∈ Ioo (-1) 1, shiftedOperator c m (fun t => weight m t*u t) x =
    L*(weight m x*u x)

theorem RegularGround.equation {m c L : ℝ} (mode : RegularGround m c L) (x : ℝ)
    (hx : x ∈ Ioo (-1) 1) : -p x * deriv mode.du x + drift m x * mode.du x +
      potential c m x * mode.u x = L * mode.u x :=
  regular_factor_equation c m L mode.u mode.du hx mode.deriv_u (mode.differentiable_du x hx)
    (mode.physicalEquation x hx)

theorem Valid.encloses {T : Trial} (h : Valid T) {c L : ℝ} (mode : RegularGround T.m c L)
    (hc : 0 ≤ c) (hq : c ≤ 33/32) : |L-eval c T.P/T.den| ≤ ((T.A:ℝ)/T.B)*c^T.k :=
  eigen_enclosure T mode.α mode.β mode.u mode.du mode.sum_exp mode.diff_exp mode.regular
    mode.regular' mode.deriv_u mode.differentiable_du mode.positive mode.equation h.2.2.2.2.1
    h.2.2.2.2.2 h.1 h.2.2.1 hc hq

theorem negTwo_valid : Valid negTwo := by unfold Valid; decide +kernel
theorem negOne_valid : Valid negOne := by unfold Valid; decide +kernel
theorem zero_valid : Valid zero := by unfold Valid; decide +kernel
theorem one_valid : Valid one := by unfold Valid; decide +kernel
theorem two_valid : Valid two := by unfold Valid; decide +kernel

end Kerr.Ground
