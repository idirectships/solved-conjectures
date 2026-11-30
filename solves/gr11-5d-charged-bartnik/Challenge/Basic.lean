/-! Algebraic bridge for the 5D charged round quasi-spherical sandwich.
Core Lean only (no Mathlib).  Units: masses are divided by R^2/2, and
`q = Q^2/R^4` with `q < 1`.  Mode weights are the S^3 eigenvalues
`lam = l(l+2)`; the charged leaf operator on mode l is `3 + lam - 3 q`.
Analytic inputs (existence, corner positive mass, Hawking-type lower bound)
are stated in the report, not here. -/
namespace GR11

/-- Normalized upper-endpoint contribution of one mode with squared norm `s`. -/
def upMode (q lam s : Rat) : Rat := 3 * (1 - q) * s * (3 + lam - 3 * q)⁻¹

/-- Normalized Hawking-type contribution of one mode. -/
def loMode (s : Rat) : Rat := s

theorem denom_pos {q lam : Rat} (hq : q < 1) (hl : 0 ≤ lam) : 0 < 3 + lam - 3 * q := by
  grind

theorem inv_mul {d : Rat} (hd : 0 < d) : d * d⁻¹ = 1 :=
  Rat.mul_inv_cancel d (by grind)

/-- Dipole resolvent amplification: charged over uncharged equals `2/(2-q)`,
stated division-free: `(2-q) * (6 * (3*(2-q))⁻¹) = 2`. -/
theorem dipole_amplification {q : Rat} (hq : q < 1) :
    (2 - q) * (6 * (3 * (2 - q))⁻¹) = 2 := by
  have h : 0 < 3 * (2 - q) := by grind
  have := inv_mul h
  grind

/-- Exact per-mode gap between lower and upper endpoints. -/
theorem mode_gap {q lam s : Rat} (hq : q < 1) (hl : 0 ≤ lam) :
    loMode s - upMode q lam s = lam * s * (3 + lam - 3 * q)⁻¹ := by
  have := inv_mul (denom_pos hq hl)
  unfold loMode upMode
  grind

theorem mode_gap_nonneg {q lam s : Rat} (hq : q < 1) (hl : 0 ≤ lam) (hs : 0 ≤ s) :
    upMode q lam s ≤ loMode s := by
  have hd := denom_pos hq hl
  have hi : 0 < (3 + lam - 3 * q)⁻¹ := Rat.inv_pos.mpr hd
  have h := mode_gap (q := q) (lam := lam) (s := s) hq hl
  have : 0 ≤ lam * s * (3 + lam - 3 * q)⁻¹ :=
    Rat.mul_nonneg (Rat.mul_nonneg hl hs) (Rat.le_of_lt hi)
  grind

theorem mode_gap_pos {q lam s : Rat} (hq : q < 1) (hl : 0 < lam) (hs : 0 < s) :
    upMode q lam s < loMode s := by
  have hd := denom_pos (lam := lam) hq (by grind)
  have hi : 0 < (3 + lam - 3 * q)⁻¹ := Rat.inv_pos.mpr hd
  have h := mode_gap (q := q) (lam := lam) (s := s) hq (Rat.le_of_lt hl)
  have : 0 < lam * s * (3 + lam - 3 * q)⁻¹ :=
    Rat.mul_pos (Rat.mul_pos hl hs) hi
  grind

/-- Dipole (`lam = 3`, `s = b^2/4`): `(lo - up) * 4 (2-q) = b^2`. -/
theorem dipole_gap {q b : Rat} (hq : q < 1) :
    (loMode (b * b / 4) - upMode q 3 (b * b / 4)) * (4 * (2 - q)) = b * b := by
  have h := mode_gap (q := q) (lam := 3) (s := b * b / 4) hq (by grind)
  have hi := inv_mul (denom_pos (q := q) (lam := 3) hq (by grind))
  rw [h]
  grind

/-- Quadrupole (`lam = 8`, `s = c^2`): `(lo - up) * (11 - 3q) = 8 c^2`. -/
theorem quadrupole_gap {q c : Rat} (hq : q < 1) :
    (loMode (c * c) - upMode q 8 (c * c)) * (11 - 3 * q) = 8 * (c * c) := by
  have h := mode_gap (q := q) (lam := 8) (s := c * c) hq (by grind)
  have hi := inv_mul (denom_pos (q := q) (lam := 8) hq (by grind))
  rw [h]
  grind

theorem sq_pos_of_ne {b : Rat} (hb : b ≠ 0) : 0 < b * b := by
  by_cases h : 0 < b
  · exact Rat.mul_pos h h
  · have hn : 0 < -b := by grind
    have := Rat.mul_pos hn hn
    grind

/-- Strict improvement over the mean-only (static) benchmark: the dipole
contributes a strictly positive amount to the upper-endpoint reduction. -/
theorem dipole_improves {q b : Rat} (hq : q < 1) (hb : b ≠ 0) :
    0 < upMode q 3 (b * b / 4) := by
  have hb2 := sq_pos_of_ne hb
  have hi : 0 < (3 + 3 - 3 * q)⁻¹ := Rat.inv_pos.mpr (by grind)
  unfold upMode
  have h1 : 0 < 3 * (1 - q) * (b * b / 4) := by
    have : 0 < b * b / 4 := by grind
    exact Rat.mul_pos (by grind) this
  exact Rat.mul_pos h1 hi

theorem quadrupole_improves {q c : Rat} (hq : q < 1) (hc : c ≠ 0) :
    0 < upMode q 8 (c * c) := by
  have hc2 := sq_pos_of_ne hc
  have hi : 0 < (3 + 8 - 3 * q)⁻¹ := Rat.inv_pos.mpr (by grind)
  unfold upMode
  exact Rat.mul_pos (Rat.mul_pos (by grind) hc2) hi

/-- Spherical consistency: constant mode has no gap. -/
theorem spherical_no_gap {q s : Rat} (hq : q < 1) :
    loMode s - upMode q 0 s = 0 := by
  have := mode_gap (q := q) (lam := 0) (s := s) hq (by grind)
  grind

end GR11
