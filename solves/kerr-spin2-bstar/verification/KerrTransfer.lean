import KerrCore

namespace Kerr

/-- A divided difference bound also covers L=P. Every constant is rational. -/
theorem quartic_lipschitz {c m L P : ℝ} (hc : |c| ≤ 33/32) (hm : |m| ≤ 2)
    (hL : |L| ≤ 15) (hP : |P| ≤ 15) :
    |extremal c m L - extremal c m P| ≤ 24000 * |L-P| := by
  let q : ℝ := 33/32
  let f := fun y : ℝ => extremal c m y
  have fac : f L - f P = (L-P) *
      ((L+P)*(L^2+P^2+4+40*c*(m-c)) + 4*(L^2+L*P+P^2) + 48*c*(m+c)) := by
    dsimp [f, extremal, angular]; ring
  have hs : |L+P| ≤ 15+15 := (abs_add_le ..).trans (add_le_add hL hP)
  have hminus : |m-c| ≤ 2+q := (abs_sub m c).trans (add_le_add hm hc)
  have hplus : |m+c| ≤ 2+q := (abs_add_le ..).trans (add_le_add hm hc)
  have hsqL : |L^2| ≤ 15^2 := by rw [abs_pow]; gcongr
  have hsqP : |P^2| ≤ 15^2 := by rw [abs_pow]; gcongr
  have hLP : |L*P| ≤ 15*15 := by rw [abs_mul]; gcongr
  have hcross : |40*c*(m-c)| ≤ 40*q*(2+q) := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 40)]; gcongr
  have hlast : |48*c*(m+c)| ≤ 48*q*(2+q) := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 48)]; gcongr
  have hA : |L^2+P^2+4+40*c*(m-c)| ≤ 15^2+15^2+4+40*q*(2+q) := by
    grw [abs_add_le, abs_add_le (L^2+P^2), abs_add_le (L^2), hsqL, hsqP, hcross]
    norm_num
  have hB : |L^2+L*P+P^2| ≤ 15^2+15*15+15^2 := by
    grw [abs_add_le, abs_add_le (L^2), hsqL, hLP, hsqP]
  change |f L - f P| ≤ _
  rw [fac, abs_mul, mul_comm (24000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  grw [abs_add_le, abs_add_le, abs_mul, abs_mul 4, hs, hA, hB, hlast]
  norm_num [q]

theorem transfer {c m L P error : ℝ} (hc : |c| ≤ 33/32) (hm : |m| ≤ 2)
    (hL : |L| ≤ 4+8*(33/32)+(33/32)^2) (herr : |L-P| ≤ error) (he : error ≤ 1) :
    extremal c m P - 24000*error ≤ extremal c m L ∧
    extremal c m L ≤ extremal c m P + 24000*error := by
  have hP : |P| ≤ 15 := by
    have hh := abs_add_le L (-(L-P))
    rw [show L + -(L-P) = P by ring, abs_neg] at hh
    linarith
  obtain ⟨hl,hu⟩ := abs_le.mp (quartic_lipschitz (L := L) hc hm (by linarith) hP)
  constructor <;> linarith

end Kerr
