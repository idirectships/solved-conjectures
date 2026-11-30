import Std

/-! Exact algebra behind the RNdS (a = 0) spin-hierarchy certificate.
All variables are rational. The Frobenius/ODE enclosures are computed and
checked by `verify_gr12_spin_qnm.py`; this file proves the standalone algebraic
bridge: horizon factorisation, the u = 1/r polynomial form, the Kodama-Ishibashi
root identities, monotonicity used for the q enclosure, and the final
inequalities between the certified beta enclosures. -/
namespace GR12

/-- Delta(r) = r^2 f(r) for Reissner-Nordstrom-de Sitter, h = Lambda/3. -/
def delta (r h mass chargeSq : Rat) : Rat :=
  r^2 * (1 - h*r^2) - 2*mass*r + chargeSq

/-- Quartic in u = 1/r: D(u) = h - u^2 + 2 M u^3 - Q^2 u^4. -/
def dpoly (u h mass chargeSq : Rat) : Rat :=
  h - u^2 + 2*mass*u^3 - chargeSq*u^4

/-- Horizon factorisation of Delta from the three positive roots. -/
theorem horizon_factorization (x y z r h : Rat)
    (scale : h * ((x+y+z)^2 - (x*y+y*z+x*z)) = 1) :
    delta r h (h*((x+y+z)*(x*y+y*z+x*z)-x*y*z)/2) (h*x*y*z*(x+y+z)) =
      -h*(r-x)*(r-y)*(r-z)*(r+(x+y+z)) := by
  unfold delta
  grind

/-- The same quartic in u: D(u) = h (1-xu)(1-yu)(1-zu)(1+Su). -/
theorem dpoly_factorization (x y z u h : Rat)
    (scale : h * ((x+y+z)^2 - (x*y+y*z+x*z)) = 1) :
    dpoly u h (h*((x+y+z)*(x*y+y*z+x*z)-x*y*z)/2) (h*x*y*z*(x+y+z)) =
      h*(1-x*u)*(1-y*u)*(1-z*u)*(1+(x+y+z)*u) := by
  unfold dpoly
  grind

/-- D(1/r) r^4 = -Delta(r) for r != 0. -/
theorem dpoly_delta (r h mass chargeSq : Rat) (hr : r ≠ 0) :
    dpoly (1/r) h mass chargeSq * r^4 = -delta r h mass chargeSq := by
  unfold dpoly delta
  have : r * (1/r) = 1 := by grind
  grind

/-- Displacement at the inner root: the cofactor at zero is minus the inner slope. -/
theorem at_inner (x y z h t : Rat) :
    -h*((x+t)-x)*((x+t)-y)*((x+t)-z)*((x+t)+(x+y+z)) =
    -t*(h*(y-x-t)*(z-x-t)*(2*x+y+z+t)) := by
  grind

/-- Positivity of the magnitude of the inner slope (kappa_- > 0). -/
theorem inner_slope_pos (x y z h : Rat) (hx : 0 < x) (hy : x < y)
    (hz : y < z) (hh : 0 < h) : 0 < h*(y-x)*(z-x)*(2*x+y+z) := by
  apply Rat.mul_pos
  · apply Rat.mul_pos
    · exact Rat.mul_pos hh (by grind)
    · grind
  · grind

/-- Kodama-Ishibashi: a root q of q^2 - 6Mq - 4 mu2 Q^2 satisfies (3M - q)^2 = 9M^2 + 4 mu2 Q^2. -/
theorem ki_discriminant (q mass mu2 chargeSq : Rat)
    (hq : q^2 - 6*mass*q - 4*mu2*chargeSq = 0) :
    (3*mass - q)^2 = 9*mass^2 + 4*mu2*chargeSq := by
  grind

/-- Two distinct roots of the quadratic have sum 6M and product -4 mu2 Q^2. -/
theorem ki_vieta (q1 q2 mass mu2 chargeSq : Rat) (hne : q1 ≠ q2)
    (h1 : q1^2 - 6*mass*q1 - 4*mu2*chargeSq = 0)
    (h2 : q2^2 - 6*mass*q2 - 4*mu2*chargeSq = 0) :
    q1 + q2 = 6*mass ∧ q1*q2 = -4*mu2*chargeSq := by
  have hsum : q1 + q2 = 6*mass := by
    have : (q1 - q2) * (q1 + q2 - 6*mass) = 0 := by grind
    have hne' : q1 - q2 ≠ 0 := by grind
    grind
  refine ⟨hsum, ?_⟩
  grind

/-- On the branch q >= 3M the quadratic is strictly increasing: a sign change of
P on a bracket above 3M isolates exactly one root. -/
theorem quadratic_strict_mono (mass c a b : Rat) (ha : 3*mass ≤ a) (hab : a < b) :
    a^2 - 6*mass*a - c < b^2 - 6*mass*b - c := by
  have key : (b^2 - 6*mass*b - c) - (a^2 - 6*mass*a - c) = (b - a) * (a + b - 6*mass) := by
    grind
  have pos : 0 < (b - a) * (a + b - 6*mass) :=
    Rat.mul_pos (by grind) (by grind)
  grind

/-- Same on the lower branch q <= 3M (strictly decreasing). -/
theorem quadratic_strict_anti (mass c a b : Rat) (hb : b ≤ 3*mass) (hab : a < b) :
    b^2 - 6*mass*b - c < a^2 - 6*mass*a - c := by
  have key : (a^2 - 6*mass*a - c) - (b^2 - 6*mass*b - c) = (b - a) * (6*mass - a - b) := by
    grind
  have pos : 0 < (b - a) * (6*mass - a - b) :=
    Rat.mul_pos (by grind) (by grind)
  grind

theorem below_half (s k : Rat) (hk : 0 < k) :
    s/k < 1/2 ↔ 2*s < k := by
  rw [Rat.div_lt_iff hk]
  grind

theorem above_half (s k : Rat) (hk : 0 < k) :
    1/2 < s/k ↔ k < 2*s := by
  rw [Rat.lt_div_iff hk]
  grind

/-- A mode in [sLo, sHi] over kappa in [kLo, kHi] has beta above 1/2 whenever
kHi < 2 sLo. -/
theorem beta_above_half (s sLo kLo kHi : Rat) (hk : 0 < kLo) (hkk : kLo ≤ kHi)
    (hs : sLo ≤ s) (hsep : kHi < 2*sLo) : 1/2 < s/kHi := by
  have hkpos : 0 < kHi := by grind
  exact (above_half s kHi hkpos).2 (by grind)

/-- Ordering of two certified beta enclosures from the endpoints. -/
theorem beta_order (b1 a2 x1 x2 : Rat) (h1 : x1 ≤ b1) (h2 : a2 ≤ x2)
    (hsep : b1 < a2) : x1 < x2 := by
  grind

/-- Exact arithmetic on the certified enclosures (numerators over 10^6). The
scalar, Phi+ and Phi- brackets for s / kappa_- from the verifier. -/
theorem certified_margins :
    (1 : Rat)/2 < 941443/1000000 ∧
    (941779 : Rat)/1000000 < 1412262/1000000 ∧
    (1412598 : Rat)/1000000 < 1413555/1000000 ∧
    (2 : Rat)/5 < (1412262 - 941779)/1000000 := by
  decide +kernel

end GR12

#print axioms GR12.horizon_factorization
#print axioms GR12.dpoly_factorization
#print axioms GR12.dpoly_delta
#print axioms GR12.inner_slope_pos
#print axioms GR12.ki_discriminant
#print axioms GR12.ki_vieta
#print axioms GR12.quadratic_strict_mono
#print axioms GR12.quadratic_strict_anti
#print axioms GR12.beta_above_half
#print axioms GR12.beta_order
#print axioms GR12.certified_margins
