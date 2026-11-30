import KerrHorner
import Mathlib.Tactic.Eval

namespace Kerr.Ground
open IPoly

/-- A quadratic lower bound for the critical *polynomial envelope*. -/
private def H : Row := eval% (lowerPoly two.m two.den two.A two.B 0 1 two.k two.P)
private theorem H_spec : lowerPoly two.m two.den two.A two.B 0 1 two.k two.P = H := by decide +kernel
private def scaleH := two.B*two.den^4

deriving instance Lean.ToExpr for Division
deriving instance DecidableEq for Division
private def first : Division := eval% divide 92331 125000 H
private def second : Division := eval% divide 92331 125000 first.quotient
private theorem first_spec : divide 92331 125000 H = first := by decide +kernel
private theorem second_spec : divide 92331 125000 first.quotient = second := by decide +kernel

private def low := hornerLower 0 33 32 second.quotient
private theorem base_check :
    150572505988*scaleH*first.scale < 1000000000*first.constant := by decide +kernel
private theorem slope_check :
    100000*|125000*second.constant| ≤ 3*scaleH*first.scale*second.scale := by decide +kernel
private theorem curve_check :
    52*scaleH*first.scale*second.scale*low.2 ≤ 125000^2*low.1 := by decide +kernel

noncomputable abbrev envelope (x : ℝ) :=
  extremal x two.m (eval x two.P / two.den) - 24000*((two.A:ℝ)/two.B)*x^two.k

theorem quadratic_bound {x : ℝ} (hx : 0 ≤ x) (hq : x ≤ 33/32) :
    150572505988/1000000000 - (3/100000)*|x-92331/125000| + 52*(x-92331/125000)^2 <
      envelope x := by
  let y := x - 92331/125000
  have hfirst := divide_spec H 92331 125000 x (by decide)
  have hsecond := divide_spec first.quotient 92331 125000 x (by decide)
  rw [first_spec] at hfirst
  rw [second_spec] at hsecond
  obtain ⟨h₁,k₁⟩ := hfirst
  obtain ⟨h₂,k₂⟩ := hsecond
  have hh := lowerPoly_spec two.m two.den two.A two.B 0 1 two.k two.P x (by decide) (by decide) (by decide)
  rw [H_spec] at hh
  have hH : eval x H = (scaleH:ℝ)*envelope x := by
    simpa only [scaleH, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_zero, zero_div, sub_zero,
      mul_one] using hh
  have hscale : (0:ℝ) < scaleH := by exact_mod_cast (show 0 < scaleH by decide +kernel)
  have hbase : 150572505988*(scaleH:ℝ)*first.scale < 1000000000*first.constant := by
    exact_mod_cast base_check
  have hslope : 100000*|125000*(second.constant:ℝ)| ≤ 3*scaleH*first.scale*second.scale := by
    exact_mod_cast slope_check
  have hcurve : 52*(scaleH:ℝ)*first.scale*second.scale*low.2 ≤ 125000^2*low.1 := by
    exact_mod_cast curve_check
  obtain ⟨hz, hk⟩ := horner_sound second.quotient 0 33 32 (by decide) hx
    (by push_cast; linarith) (by push_cast; linarith)
  change (low.1:ℝ) ≤ eval x second.quotient*low.2 at hz
  change (0:ℝ) < low.2 at hk
  let S : ℝ := scaleH*first.scale*second.scale
  have hS : 0 < S := mul_pos (mul_pos hscale k₁) k₂
  have hC : 52*S ≤ 125000^2*eval x second.quotient := by
    apply le_of_mul_le_mul_right (a := (low.2:ℝ)) _ hk
    dsimp [S]; linarith only [hcurve,hz]
  have hB : (150572505988/1000000000)*S < first.constant*(second.scale:ℝ) := by
    have h := mul_lt_mul_of_pos_right hbase k₂
    dsimp [S]; linarith only [h]
  have hA : -(3/100000)*|y| *S ≤ 125000*second.constant*y := by
    have hab : |125000*(second.constant:ℝ)*y| ≤ (3/100000)*S*|y| := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      dsimp [S]; linarith only [hslope]
    linarith only [(abs_le.mp hab).1]
  rw [hH] at h₁
  have ident : S*envelope x = first.constant*second.scale +
      125000*second.constant*y + (125000^2*eval x second.quotient)*y^2 := by
    dsimp [S,y]
    push_cast at h₁ h₂ ⊢
    linear_combination (second.scale:ℝ)*h₁ + (125000*x-92331)*h₂
  change _ - _*|y| + _*y^2 < _
  apply lt_of_mul_lt_mul_right (a := S) _ hS.le
  linarith only [ident, hB, hA, mul_le_mul_of_nonneg_right hC (sq_nonneg y)]

theorem two_floor {c : ℝ} (hc : 0 ≤ 32*c) (hq : 32*c ≤ 33) :
    (1505725059001:ℝ)/10000000000 < envelope c := by
  apply lt_trans _ (quadratic_bound (by linarith) (by linarith))
  have h := sq_nonneg (|c-92331/125000| - (3/10400000))
  nlinarith only [h, sq_abs (c-92331/125000)]

private theorem outside {c : ℝ} (hc : 0 ≤ c) (hq : c ≤ 33/32)
    (hd : 48/1000000 ≤ |c-92331/125000|) : (1505725061:ℝ)/10000000 < envelope c := by
  apply lt_trans _ (quadratic_bound hc hq)
  have h := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ 52*(|c-92331/125000|+48/1000000)-3/100000 by linarith)
  nlinarith only [h,sq_abs (c-92331/125000)]

theorem two_left {c : ℝ} (hc : 0 ≤ 10000*c) (hq : 10000*c ≤ 7386) :
    (1505725061:ℝ)/10000000 < envelope c := by
  apply outside (by linarith) (by linarith)
  rw [abs_of_nonpos (by linarith : c-92331/125000 ≤ 0)]
  linarith

theorem two_right {c : ℝ} (hc : 73870 ≤ 100000*c) (hq : 100000*c ≤ 103125) :
    (1505725061:ℝ)/10000000 < envelope c := by
  apply outside (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ c-92331/125000)]
  linarith

end Kerr.Ground
