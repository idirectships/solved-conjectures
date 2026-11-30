import KerrCore

namespace Kerr

/-- Multiplication by D^4 clears the denominator in the quartic.
C/D is the frequency and Y/D the shifted angular parameter. -/
private def homogeneous (D C m Y : ℝ) :=
  Y^2*(Y+2*D)^2 + 40*C*Y^2*(m*D-C) + 48*C*Y*(m*D+C)*D +
    144*C^2*(m*D-C)^2 + 144*C^2*D^2 - 151*D^4

private theorem homogeneous_spec (D c m L : ℝ) :
    homogeneous D (D*c) m (D*L) = D^4*(extremal c m L - 151) := by
  unfold homogeneous extremal angular
  ring

private theorem small_coefficients (e m : ℤ) (he : 3 ≤ e) (he' : e ≤ 5)
    (hm : -e ≤ m) (hm' : m ≤ e) (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    let D := 32*(a+b)
    let C := 33*a
    let Y := ((e:ℝ)*(e+1)-2+z)*D-(4+2*(m:ℝ))*C
    0 ≤ homogeneous D C m Y := by
  dsimp [homogeneous]
  interval_cases e <;> interval_cases m <;> push_cast <;> ring_nf <;> positivity

/-- All 27 excited sectors through degree five, including both frequency endpoints. -/
theorem excited_small (e m : ℤ) {c L : ℝ} (he : 3 ≤ e) (he' : e ≤ 5)
    (hm : -e ≤ m) (hm' : m ≤ e) (hc : 0 ≤ c) (hq : c ≤ 33/32)
    (hL : (e:ℝ)*(e+1)-2-(4+2*(m:ℝ))*c ≤ L) : 151 ≤ extremal c m L := by
  let z := L - ((e:ℝ)*(e+1)-2-(4+2*(m:ℝ))*c)
  have hs := small_coefficients e m he he' hm hm' c (33/32-c) z hc (by linarith) (sub_nonneg.mpr hL)
  dsimp only at hs
  rw [show (32:ℝ)*(c+(33/32-c))=33 by ring] at hs
  rw [show ((e:ℝ)*(e+1)-2+z)*33-(4+2*(m:ℝ))*(33*c) = 33*L by dsimp [z]; ring,
    homogeneous_spec] at hs
  linarith

private theorem tail_orthant (h z : ℝ) (hh : 0 ≤ h) (hz : 0 ≤ z) :
    let e := 6+h
    let q : ℝ := 33/32
    let Y := e*(e+1)-2-q*(4+2*e)+z
    0 ≤ Y ∧ 151 < Y^2*(Y+2)^2 - 40*q*(e+q)*Y^2 - 48*q*(e+q)*Y := by
  dsimp only
  constructor
  · ring_nf
    positivity
  · apply sub_pos.mp
    ring_nf
    positivity

/-- The whole infinite tail from min-max and the elementary angular shift. -/
theorem excited_tail {e m c L : ℝ} (he : 6 ≤ e) (hm : |m| ≤ e)
    (hc : 0 ≤ c) (hq : c ≤ 33/32)
    (hL : e*(e+1)-2-(4+2*m)*c ≤ L) : 151 < extremal c m L := by
  let q : ℝ := 33/32
  have hshift : (4+2*m)*c ≤ (4+2*e)*q :=
    mul_le_mul (by linarith [(abs_le.mp hm).2]) hq hc (by linarith)
  let z := L - (e*(e+1)-2-q*(4+2*e))
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hs := tail_orthant (e-6) z (by linarith) hz
  dsimp only at hs
  rw [show 6+(e-6)=e by ring,
    show e*(e+1)-2-33/32*(4+2*e)+z = L by dsimp [z,q]; ring] at hs
  obtain ⟨hpos, hfloor⟩ := hs
  have hminus : -(c*(m-c)) ≤ q*(e+q) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by dsimp [q]; linarith [(abs_le.mp hm).1]) hc |>.trans
      (mul_le_mul_of_nonneg_right hq (by dsimp [q]; linarith))
  have hplus : -(c*(m+c)) ≤ q*(e+q) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by dsimp [q]; linarith [(abs_le.mp hm).1]) hc |>.trans
      (mul_le_mul_of_nonneg_right hq (by dsimp [q]; linarith))
  have h₁ := mul_le_mul_of_nonneg_right hminus (sq_nonneg L)
  have h₂ := mul_le_mul_of_nonneg_right hplus hpos
  unfold extremal angular
  dsimp [q] at *
  nlinarith [sq_nonneg (c*(m-c)), sq_nonneg c]

end Kerr
