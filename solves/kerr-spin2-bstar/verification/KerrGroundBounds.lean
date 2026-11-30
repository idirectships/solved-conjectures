import KerrQuadratic

namespace Kerr.Ground
open IPoly

private theorem other_floor (T : Trial) (depth : ℕ) (hd : 0 < T.den) (hB : 0 < T.B)
    (pass : subdivide (lowerPoly T.m T.den T.A T.B 151 1 T.k T.P) 0 33 32 depth = true)
    {c : ℝ} (hc : 0 ≤ 32*c) (hq : 32*c ≤ 33) :
    151 < extremal c T.m (eval c T.P / T.den) - 24000*((T.A:ℝ)/T.B)*c^T.k := by
  have h := subdivide_sound _ 0 33 32 depth (by decide) (by linarith : 0 ≤ c)
    (by exact_mod_cast hc) (by exact_mod_cast hq) pass
  rw [lowerPoly_spec _ _ _ _ _ _ _ _ _ hd.ne' hB.ne' (by decide)] at h
  have hd' : (0:ℝ) < T.den := by exact_mod_cast hd
  have hB' : (0:ℝ) < T.B := by exact_mod_cast hB
  norm_num only [Int.cast_ofNat,Int.cast_one,mul_one,div_one] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hB' (pow_pos hd' 4))).mp h)

theorem negTwo_floor {c : ℝ} (hc : 0 ≤ 32*c) (hq : 32*c ≤ 33) :
    151 < extremal c negTwo.m (eval c negTwo.P / negTwo.den) -
      24000*((negTwo.A:ℝ)/negTwo.B)*c^negTwo.k :=
  other_floor negTwo 0 (by decide) (by decide) (by decide +kernel) hc hq

theorem negOne_floor {c : ℝ} (hc : 0 ≤ 32*c) (hq : 32*c ≤ 33) :
    151 < extremal c negOne.m (eval c negOne.P / negOne.den) -
      24000*((negOne.A:ℝ)/negOne.B)*c^negOne.k :=
  other_floor negOne 0 (by decide) (by decide) (by decide +kernel) hc hq

theorem zero_floor {c : ℝ} (hc : 0 ≤ 32*c) (hq : 32*c ≤ 33) :
    151 < extremal c zero.m (eval c zero.P / zero.den) -
      24000*((zero.A:ℝ)/zero.B)*c^zero.k :=
  other_floor zero 0 (by decide) (by decide) (by decide +kernel) hc hq

theorem one_floor {c : ℝ} (hc : 0 ≤ 32*c) (hq : 32*c ≤ 33) :
    151 < extremal c one.m (eval c one.P / one.den) -
      24000*((one.A:ℝ)/one.B)*c^one.k :=
  other_floor one 3 (by decide) (by decide) (by decide +kernel) hc hq

end Kerr.Ground
