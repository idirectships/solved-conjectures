import Mathlib

namespace LewLab11

def contactLimits : List (ℕ × ℕ) := [(6,24),(7,28),(8,34),(8,50),(9,54)]

def exteriorAllowance (d a : ℕ) := if d-a ≤ 3 then d-a else 0

set_option maxRecDepth 8192 in
/-- Arithmetic for the three root edges and the degree-two and degree-three
tips. Everything in this table is an integer count. -/
private theorem finite_fan_table :
    ∀ w ∈ contactLimits, ∀ d : Fin 7, w.2 < w.1*d.val → d.val < w.1 →
    ∀ x y : Fin 7, x.val+y.val ≤ d.val →
      let z := d.val-x.val-y.val
      d.val ≤ x.val+4 → d.val ≤ y.val+4 → d.val ≤ z+4 →
      ∀ g₂ g₃ : Fin 7, g₂.val+2*g₃.val ≤ d.val →
      let u := d.val-g₂.val-2*g₃.val
      g₂.val+g₃.val ≤ u →
      let t := w.1-1-d.val
      (u ≤ 2 → 0 < t) →
      let q := max (exteriorAllowance d.val x.val) (max (exteriorAllowance d.val y.val)
        (exteriorAllowance d.val z))
      2*d.val + x.val*(x.val-1)+y.val*(y.val-1)+z*(z-1)+2*g₂.val+6*g₃.val+
        2*(if u ≤ 2 then (t-1)*q+min q 2 else t*q)+t*(t-1) ≤ w.2 := by
  decide +kernel

theorem fan_arithmetic {m p d t x y z g₂ g₃ u : ℕ} (w : (m,p) ∈ contactLimits)
    (need : p < m*d) (size : 1+d+t=m) (rows : x+y+z=d)
    (hx : d ≤ x+4) (hy : d ≤ y+4) (hz : d ≤ z+4)
    (cols : u+g₂+2*g₃=d) (types : g₂+g₃ ≤ u) (fresh : u ≤ 2 → 0<t) :
    let q := max (exteriorAllowance d x) (max (exteriorAllowance d y) (exteriorAllowance d z))
    2*d + x*(x-1)+y*(y-1)+z*(z-1)+2*g₂+6*g₃+
        2*(if u ≤ 2 then (t-1)*q+min q 2 else t*q)+t*(t-1) ≤ p := by
  have hd : d < 7 := by omega
  have h := finite_fan_table (m,p) w ⟨d,hd⟩ need (by change d < m; omega) ⟨x,by omega⟩ ⟨y,by omega⟩
    (by dsimp; omega)
  change d ≤ x+4 → d ≤ y+4 → d ≤ d-x-y+4 → _ at h
  rw [show d-x-y=z by omega] at h
  specialize h hx hy hz ⟨g₂,by omega⟩ ⟨g₃,by omega⟩ (by dsimp; omega)
  dsimp only at h
  rw [show d-g₂-2*g₃=u by omega, show m-1-d=t by omega] at h
  exact h types fresh

end LewLab11
