import KerrTrials
import KerrTransfer

namespace Kerr.Ground
open IPoly Set

/-- The constant trial supplies the rough interval for the Lipschitz estimate. -/
theorem RegularGround.crude {c m L : ℝ} (mode : RegularGround m c L) (hm : |m| ≤ 2)
    (hc : 0 ≤ c) (hq : c ≤ 33/32) : |L| ≤ 4+8*(33/32)+(33/32)^2 := by
  have h := ground_enclosure mode.α mode.β c m L 0 (4+8*(33/32)+(33/32)^2) mode.u mode.du
    (fun _ => 0) (fun _ => 0) mode.sum_exp mode.diff_exp mode.regular mode.regular'
    continuousOn_const continuousOn_const mode.deriv_u mode.differentiable_du
    (fun x _ => hasDerivAt_const x 0) (fun _ _ => differentiableAt_const _) mode.positive mode.equation
  simp only [sub_zero] at h
  apply h
  intro x hx
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have hp' : |p x| ≤ 1 := by
    have hh := sq_le_sq' hx.1.le hx.2.le
    apply abs_le.mpr
    dsimp [p]
    constructor <;> nlinarith [sq_nonneg x]
  have hn : |4*x-2*m| ≤ 8 := by
    grw [abs_sub, abs_mul, abs_mul, hx', hm]; norm_num
  simp only [localQuotient, deriv_const, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), potential]
  grw [abs_add_le, abs_add_le, abs_mul, abs_mul, hn, hp', abs_pow, abs_of_nonneg hc, hq]
  norm_num

theorem Valid.radial_envelopes {T : Trial} (h : Valid T) {c L : ℝ} (mode : RegularGround T.m c L)
    (hm : |(T.m:ℝ)| ≤ 2) (hc : 0 ≤ c) (hq : c ≤ 33/32) :
    let X := extremal c T.m (eval c T.P/T.den)
    let E := 24000*(((T.A:ℝ)/T.B)*c^T.k)
    X-E ≤ extremal c T.m L ∧ extremal c T.m L ≤ X+E :=
  transfer (by rwa [abs_of_nonneg hc]) hm (mode.crude hm hc hq) (h.encloses mode hc hq)
    (h.small_error hc hq)

noncomputable abbrev witnessC : ℝ := 92331/125000
noncomputable abbrev witnessU : ℝ := witnessC+1/10^12

private theorem witness_integer :
    (endpoint 92331 125000
      (lowerPoly two.m two.den (-two.A) two.B 15057250602 100000000 two.k two.P)).1 < 0 := by
  decide +kernel

theorem witness_bound {L : ℝ} (mode : RegularGround two.m witnessC L) :
    angular witnessC two.m L + 144*witnessU^2 < 15057250605/100000000 := by
  have hval : (↑(endpoint 92331 125000
      (lowerPoly two.m two.den (-two.A) two.B 15057250602 100000000 two.k two.P)).1 : ℝ) < 0 := by
    exact_mod_cast witness_integer
  obtain ⟨hn,hk⟩ := endpoint_spec 92331 125000 _ witnessC (by norm_num [witnessC])
  rw [hn,hk] at hval
  have hp := neg_of_mul_neg_left hval (by positivity)
  rw [lowerPoly_spec _ _ _ _ _ _ _ _ _ two_valid.1.ne' two_valid.2.2.1.ne' (by decide)] at hp
  have hB : (0:ℝ) < two.B := by exact_mod_cast two_valid.2.2.1
  have hd : (0:ℝ) < two.den := by exact_mod_cast two_valid.1
  have hcert := neg_of_mul_neg_right hp (mul_nonneg (mul_nonneg hB.le (by norm_num)) (pow_nonneg hd.le _))
  have he := (two_valid.radial_envelopes mode (by norm_num [two])
    (by norm_num [witnessC]) (by norm_num [witnessC])).2
  push_cast at hcert
  rw [neg_div, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc] at hcert
  have hF : extremal witnessC two.m L < 15057250602/100000000 := by linarith only [hcert, he]
  unfold extremal at hF
  calc
    _ < 15057250602/100000000 + 144*(witnessU^2-witnessC^2) := by linarith only [hF]
    _ < _ := by norm_num [witnessU,witnessC]

end Kerr.Ground
