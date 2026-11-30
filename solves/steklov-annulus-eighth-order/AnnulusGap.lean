import Std

/-! Scalar ring identities for the exceptional-radius calculation in Section 3. -/
namespace AnnulusGap

theorem exceptionalPolynomial {R : Type} [Lean.Grind.CommRing R] (y : R) :
    2*y*(1+2*y)^2 - (1+2*y-y^2) = (y+1)*(8*y^2+y-1) := by grind

theorem simpleFactor {R : Type} [Lean.Grind.CommRing R] (u v : R) :
    (8*u^2+u-1) - (8*v^2+v-1) = (u-v)*(8*(u+v)+1) := by grind

theorem radicalIdentity {R : Type} [Lean.Grind.CommRing R] (y : R) :
    (16*y+1)^2 - 33 = 32*(8*y^2+y-1) := by grind

/-- Sufficiency of the exceptional polynomial for the cleared mode-two
kernel equation, after the spectral parameter has been eliminated. -/
theorem exceptionalKernel {R : Type} [Lean.Grind.CommRing R] (x y : R)
    (hy : x*x = y) (he : 8*y^2+y-1 = 0) :
    (1+2*y-y^2) - 2*(x*(1+2*y))^2 = 0 := by
  have hp := exceptionalPolynomial y
  grind

end AnnulusGap
