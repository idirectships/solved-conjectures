import Std

/-! Exact algebra used by the KNdS dipole certificate. All variables here are
rational. The analytic eigenvalue and transmission proofs are in the report. -/
namespace KNDS

def delta (r a h mass chargeSq : Rat) : Rat :=
  (r^2 + a^2) * (1 - h*r^2) - 2*mass*r + chargeSq

/-- Reconstruct the Carter quartic from the three positive roots and spin. -/
theorem horizon_factorization (x y z r a h : Rat)
    (scale : h * ((x+y+z)^2 - (x*y+y*z+x*z) + a^2) = 1) :
    delta r a h (h*((x+y+z)*(x*y+y*z+x*z)-x*y*z)/2)
      (h*x*y*z*(x+y+z)-a^2) =
      -h*(r-x)*(r-y)*(r-z)*(r+(x+y+z)) := by
  unfold delta
  grind

/-- Factor out the displacement at the inner root. Evaluating the cofactor
at zero gives minus the magnitude of the inner slope. -/
theorem at_inner (x y z h t : Rat) :
    -h*((x+t)-x)*((x+t)-y)*((x+t)-z)*((x+t)+(x+y+z)) =
    -t*(h*(y-x-t)*(z-x-t)*(2*x+y+z+t)) := by
  grind

/-- Positivity of the magnitude of the inner slope. -/
theorem inner_slope_pos (x y z h : Rat) (hx : 0 < x) (hy : x < y)
    (hz : y < z) (hh : 0 < h) : 0 < h*(y-x)*(z-x)*(2*x+y+z) := by
  apply Rat.mul_pos
  · apply Rat.mul_pos
    · exact Rat.mul_pos hh (by grind)
    · grind
  · grind

theorem below_half (s k : Rat) (hk : 0 < k) :
    s/k < 1/2 ↔ 2*s < k := by
  rw [Rat.div_lt_iff hk]
  grind

theorem above_half (s k : Rat) (hk : 0 < k) :
    1/2 < s/k ↔ k < 2*s := by
  rw [Rat.lt_div_iff hk]
  grind

/-- An upper witness for an infimum suffices on the lower side. -/
theorem gap_below_of_mode (gap s k : Rat) (hk : 0 < k)
    (hw : gap ≤ s) (hm : 2*s < k) : gap/k < 1/2 := by
  apply (below_half gap k hk).2
  grind

/-- Exact arithmetic separating the two certified large-box enclosures. -/
theorem slab_margins :
    (522948 : Rat)/1048576 < 1/2 ∧ (1 : Rat)/2 < 526216/1048576 := by
  decide +kernel

end KNDS
