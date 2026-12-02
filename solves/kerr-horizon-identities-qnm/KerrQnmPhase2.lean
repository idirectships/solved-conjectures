import Mathlib

/-!
# Kerr and de Sitter horizon identities

We prove real algebraic identities and conditional sign bounds for the specified
Teukolsky–Starobinsky polynomials, horizon quantities, and flux model.
The separation eigenvalues are parameters. Deriving these formulas from field
equations or establishing a quasinormal-mode spectrum is outside the scope here.

## Conventions

- **Units and mode phase:** Geometric/Planck units `G = c = ħ = k_B = 1` with
  harmonic mode phase `exp(-i ω t + i m φ)`.
- **Spin-1 eigenvalue (`lam`):** Teukolsky separation constant
  `lam = E_{1ℓm} - 2 + (a ω)² - 2 a m ω`, so `lam + 2 = ℓ(ℓ + 1)` at `a = 0`
  and `tsConst1 = [ℓ(ℓ + 1)]²` in Schwarzschild.
- **Spin-2 eigenvalue (`L`):** Chandrasekhar separation constant
  `L = Q - 2 = E_{2ℓm} + (a ω)² - 2 a m ω - 2`, so `L = (ℓ - 1)(ℓ + 2)` and
  `L + 2 = ℓ(ℓ + 1)` at `a = 0` (giving `L² (L + 2)² = 576` at `ℓ = 2`).
- **Horizons and flux:** The physical Kerr black-hole regime is `0 < M`,
  `|a| ≤ M` (`0 < |a| ≤ M` for `kappaMinus`, which uses the positive-magnitude
  convention). `horizonFlux < 0` denotes net energy extraction from the horizon.
  The RN-dS / SdS surface-gravity formulas coincide with `(1/2) |f'(r_h)|` on
  the physical horizon-root constraint surface.
-/

noncomputable section
namespace KerrHorizonIdentities

/-! ## Spin-one Teukolsky–Starobinsky constant -/

def tsConst1 (a ω m lam : ℝ) : ℝ :=
  (lam + 2) ^ 2 + 4 * a * ω * m - 4 * a ^ 2 * ω ^ 2

section SpinOne
variable (a ω m lam : ℝ)

theorem tsConst1_factored :
    tsConst1 a ω m lam = (lam + 2) ^ 2 + 4 * (a * ω) * (m - a * ω) := by
  unfold tsConst1
  ring

theorem tsConst1_completed_square :
    tsConst1 a ω m lam = (lam + 2) ^ 2 + m ^ 2 - (2 * a * ω - m) ^ 2 := by
  unfold tsConst1
  ring

theorem tsConst1_reflect_spin : tsConst1 (-a) ω (-m) lam = tsConst1 a ω m lam := by
  unfold tsConst1
  ring

theorem tsConst1_reflect_frequency : tsConst1 a (-ω) (-m) lam = tsConst1 a ω m lam := by
  unfold tsConst1
  ring

theorem tsConst1_schwarzschild : tsConst1 0 ω m lam = (lam + 2) ^ 2 := by
  simp [tsConst1]

theorem tsConst1_schwarzschild_nonneg : 0 ≤ tsConst1 0 ω m lam := by
  rw [tsConst1_schwarzschild]
  exact sq_nonneg _

theorem tsConst1_schwarzschild_pos (h : lam + 2 ≠ 0) : 0 < tsConst1 0 ω m lam := by
  rw [tsConst1_schwarzschild]
  exact sq_pos_of_ne_zero h

theorem tsConst1_lower_bound (h : 0 ≤ (a * ω) * (m - a * ω)) :
    (lam + 2) ^ 2 ≤ tsConst1 a ω m lam ∧ 0 ≤ (lam + 2) ^ 2 := by
  rw [tsConst1_factored, mul_assoc 4]
  exact ⟨le_add_of_nonneg_right (by positivity), sq_nonneg _⟩

theorem tsConst1_pos_of_product (h : 0 ≤ (a * ω) * (m - a * ω)) (hl : lam + 2 ≠ 0) :
    0 < tsConst1 a ω m lam :=
  (sq_pos_of_ne_zero hl).trans_le (tsConst1_lower_bound a ω m lam h).1

theorem tsConst1_pos_of_square_lt (h : (2 * a * ω - m) ^ 2 < (lam + 2) ^ 2 + m ^ 2) :
    0 < tsConst1 a ω m lam := by
  rw [tsConst1_completed_square]
  exact sub_pos.mpr h

/-- Axisymmetric (`m = 0`) spin-1 lower bound assuming `2 ≤ E`.
Note: `2 ≤ E` holds at `a * ω = 0` (where `E = ℓ(ℓ + 1) ≥ 2`) and for higher
modes/regimes where the spin-1 spheroidal eigenvalue satisfies `E ≥ 2`, but does
**not** hold for the fundamental `ℓ = 1, m = 0` mode at nonzero `a * ω` (where
`E_{110}(c) = 2 - (3/5) c² + O(c⁴) < 2`). -/
theorem tsConst1_axisymmetric_bound (E : ℝ) (hE : 2 ≤ E) :
    4 ≤ tsConst1 a ω 0 (E + (a * ω) ^ 2 - 2) := by
  have h : 0 ≤ (E - 2) * (E + 2 + 2 * (a * ω) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hE) (by nlinarith [sq_nonneg (a * ω)])
  unfold tsConst1
  nlinarith only [h, sq_nonneg ((a * ω) ^ 2)]

/-- Strict positivity for axisymmetric (`m = 0`) spin-1 modes satisfying `2 ≤ E`;
see `tsConst1_axisymmetric_bound` for the `ℓ = 1, m = 0, a * ω ≠ 0` caveat. -/
theorem tsConst1_axisymmetric_pos (E : ℝ) (hE : 2 ≤ E) :
    0 < tsConst1 a ω 0 (E + (a * ω) ^ 2 - 2) :=
  lt_of_lt_of_le (by norm_num) (tsConst1_axisymmetric_bound a ω E hE)

theorem tsConst1_pos_of_frequency_bound
    (h : 4 * (a * ω) * (a * ω - m) < (lam + 2) ^ 2) : 0 < tsConst1 a ω m lam := by
  unfold tsConst1
  linarith only [h]

theorem tsConst1_pos_of_abs_bound (hl : 2 * |a * ω| < lam + 2) (hm : 0 ≤ a * ω * m) :
    0 < tsConst1 a ω m lam := by
  have hs := pow_lt_pow_left₀ hl (by positivity : 0 ≤ 2 * |a * ω|) (by decide : 2 ≠ 0)
  rw [mul_pow, sq_abs] at hs
  unfold tsConst1
  linarith only [hs, hm]

end SpinOne

/-! ## Spin-two Teukolsky–Starobinsky constant -/

def B2 (c m L : ℝ) : ℝ :=
  L ^ 2 * (L + 2) ^ 2 + 40 * c * L ^ 2 * (m - c) +
    48 * c * L * (m + c) + 144 * c ^ 2 * (m - c) ^ 2

def tsConst2 (M a ω m L : ℝ) : ℝ :=
  B2 (a * ω) m L + 144 * M ^ 2 * ω ^ 2

section SpinTwo
variable (M a ω c m L : ℝ)

theorem tsConst2_expanded :
    tsConst2 M a ω m L = L ^ 2 * (L + 2) ^ 2 + 144 * a ^ 2 * ω ^ 2 * (m - a * ω) ^ 2
      - 40 * a ^ 2 * ω ^ 2 * L ^ 2 + 40 * a * m * ω * L ^ 2 + 48 * a ^ 2 * ω ^ 2 * L
      + 48 * a * m * ω * L + 144 * M ^ 2 * ω ^ 2 := by
  unfold tsConst2 B2
  ring

theorem B2_square_identity :
    B2 c m L = (L * (L + 2) + 12 * c * (m - c)) ^ 2 +
      16 * c * L ^ 2 * (m - c) + 96 * c ^ 2 * L := by
  unfold B2
  ring

theorem B2_reflect : B2 (-c) (-m) L = B2 c m L := by
  unfold B2
  ring

theorem tsConst2_reflect_spin : tsConst2 M (-a) ω (-m) L = tsConst2 M a ω m L := by
  simp [tsConst2, B2_reflect]

theorem tsConst2_reflect_frequency : tsConst2 M a (-ω) (-m) L = tsConst2 M a ω m L := by
  simp [tsConst2, B2_reflect]

theorem tsConst2_lower_envelope (ha : |a| ≤ M) :
    B2 (a * ω) m L + 144 * (a * ω) ^ 2 ≤ tsConst2 M a ω m L := by
  have hs := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at hs
  unfold tsConst2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ω)]

theorem tsConst2_strict_lower_envelope (ha : |a| < M) (hω : ω ≠ 0) :
    B2 (a * ω) m L + 144 * (a * ω) ^ 2 < tsConst2 M a ω m L := by
  have hs := pow_lt_pow_left₀ ha (abs_nonneg a) (by decide : 2 ≠ 0)
  rw [sq_abs] at hs
  unfold tsConst2
  nlinarith only [mul_pos (sub_pos.mpr hs) (sq_pos_of_ne_zero hω)]

theorem tsConst2_schwarzschild :
    tsConst2 M 0 ω m L = L ^ 2 * (L + 2) ^ 2 + 144 * M ^ 2 * ω ^ 2 := by
  simp [tsConst2, B2]

theorem tsConst2_schwarzschild_pos (h : (L ≠ 0 ∧ L ≠ -2) ∨ M * ω ≠ 0) :
    0 < tsConst2 M 0 ω m L := by
  rw [tsConst2_schwarzschild]
  rcases h with ⟨hL, hL'⟩ | hMω
  · have hs := sq_pos_of_ne_zero (show L + 2 ≠ 0 by intro he; apply hL'; linarith)
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hL) hs) (by positivity)
  · nlinarith only [sq_pos_of_ne_zero hMω, mul_nonneg (sq_nonneg L) (sq_nonneg (L + 2))]

theorem tsConst2_schwarzschild_bound (hL : 4 ≤ L) : 576 ≤ tsConst2 M 0 ω m L := by
  have hprod : 4 * 6 ≤ L * (L + 2) := mul_le_mul hL (by linarith) (by norm_num) (by linarith)
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 * 6) hprod 2
  rw [tsConst2_schwarzschild]
  nlinarith only [hs, sq_nonneg (M * ω)]

theorem B2_axisymmetric_square :
    B2 c 0 L = (12 * c ^ 2 - (5 * L ^ 2 - 6 * L) / 3) ^ 2 +
      16 / 9 * L ^ 3 * (6 - L) := by
  unfold B2
  ring

theorem B2_axisymmetric_nonneg (h0 : 0 ≤ L) (h6 : L ≤ 6) : 0 ≤ B2 c 0 L := by
  rw [B2_axisymmetric_square]
  have h := sub_nonneg.mpr h6
  positivity

private theorem tsConst2_pos_of_mass_term (hB : 0 ≤ B2 (a * ω) m L) (h : M * ω ≠ 0) :
    0 < tsConst2 M a ω m L := by
  unfold tsConst2
  nlinarith only [hB, sq_pos_of_ne_zero h]

theorem tsConst2_axisymmetric_pos (hM : 0 < M) (hω : ω ≠ 0) (h0 : 0 ≤ L) (h6 : L ≤ 6) :
    0 < tsConst2 M a ω 0 L :=
  tsConst2_pos_of_mass_term M a ω 0 L (B2_axisymmetric_nonneg _ _ h0 h6)
    (mul_ne_zero hM.ne' hω)

/-- Group the terms by powers of the separation parameter to compare their signs. -/
private theorem B2_grouped :
    B2 c m L = L ^ 2 * ((L + 2) ^ 2 + 40 * (c * (m - c))) +
      48 * L * (c * (m + c)) + 144 * (c * (m - c)) ^ 2 := by
  unfold B2
  ring

private theorem B2_ge_leading (hL : 0 ≤ L) (hp : 0 ≤ c * (m + c)) :
    L ^ 2 * ((L + 2) ^ 2 + 40 * (c * (m - c))) ≤ B2 c m L := by
  rw [B2_grouped]
  linarith only [mul_nonneg hL hp, sq_nonneg (c * (m - c))]

theorem B2_nonneg_of_product (hL : 0 ≤ L) (hc : 0 ≤ c * (m - c)) : 0 ≤ B2 c m L := by
  have hp : 0 ≤ c * (m + c) := by nlinarith only [hc, sq_nonneg c]
  exact le_trans (by positivity) (B2_ge_leading c m L hL hp)

theorem tsConst2_pos_of_product (hL : 0 ≤ L) (hc : 0 ≤ (a * ω) * (m - a * ω))
    (h : 0 < L ∨ M * ω ≠ 0) : 0 < tsConst2 M a ω m L := by
  rcases h with hL' | hMω
  · have hp : 0 ≤ (a * ω) * (m + a * ω) := by nlinarith only [hc, sq_nonneg (a * ω)]
    have hlead := B2_ge_leading (a * ω) m L hL hp
    have hB : 0 < B2 (a * ω) m L := lt_of_lt_of_le (by positivity) hlead
    exact add_pos_of_pos_of_nonneg hB (by positivity : 0 ≤ 144 * M ^ 2 * ω ^ 2)
  · exact tsConst2_pos_of_mass_term M a ω m L (B2_nonneg_of_product _ _ _ hL hc) hMω

theorem B2_nonneg_of_frequency_bound (hL : 0 ≤ L) (hp : 0 ≤ c * (m + c))
    (hb : 40 * c * (c - m) ≤ (L + 2) ^ 2) : 0 ≤ B2 c m L := by
  have hbr : 0 ≤ (L + 2) ^ 2 + 40 * (c * (m - c)) := by linarith only [hb]
  exact (mul_nonneg (sq_nonneg L) hbr).trans (B2_ge_leading c m L hL hp)

theorem tsConst2_pos_of_frequency_bound (hL : 0 ≤ L) (hp : 0 ≤ (a * ω) * (m + a * ω))
    (hb : 40 * (a * ω) * (a * ω - m) ≤ (L + 2) ^ 2) (hM : 0 < M) (hω : ω ≠ 0) :
    0 < tsConst2 M a ω m L :=
  tsConst2_pos_of_mass_term M a ω m L (B2_nonneg_of_frequency_bound _ _ _ hL hp hb)
    (mul_ne_zero hM.ne' hω)

private theorem B2_corotating_bound (hm : 0 ≤ c * m) (hb : 7 * |c| ≤ L) :
    4 * L ^ 2 ≤ B2 c m L := by
  have hL : 0 ≤ L := le_trans (by positivity) hb
  have hp : 0 ≤ c * (m + c) := by nlinarith only [hm, sq_nonneg c]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 7 * |c|) hb 2
  rw [mul_pow, sq_abs] at hs
  have hbr : 4 ≤ (L + 2) ^ 2 + 40 * (c * (m - c)) := by
    nlinarith only [hs, hL, hm, sq_nonneg c]
  rw [mul_comm 4]
  exact (mul_le_mul_of_nonneg_left hbr (sq_nonneg L)).trans (B2_ge_leading c m L hL hp)

theorem B2_corotating_nonneg (hm : 0 ≤ c * m) (hb : 7 * |c| ≤ L) : 0 ≤ B2 c m L :=
  le_trans (by positivity) (B2_corotating_bound c m L hm hb)

theorem tsConst2_corotating_pos (hm : 0 ≤ (a * ω) * m) (hb : 7 * |a * ω| ≤ L)
    (h : 0 < L ∨ M * ω ≠ 0) : 0 < tsConst2 M a ω m L := by
  rcases h with hL | hMω
  · have hB := lt_of_lt_of_le (by positivity) (B2_corotating_bound _ _ _ hm hb)
    exact add_pos_of_pos_of_nonneg hB (by positivity : 0 ≤ 144 * M ^ 2 * ω ^ 2)
  · exact tsConst2_pos_of_mass_term M a ω m L (B2_corotating_nonneg _ _ _ hm hb) hMω

end SpinTwo

/-! ## Kerr horizons, thermodynamics, and flux -/

def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

def rPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

def rMinus (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)

def areaPlus (M a : ℝ) : ℝ := 4 * Real.pi * ((rPlus M a) ^ 2 + a ^ 2)

def areaMinus (M a : ℝ) : ℝ := 4 * Real.pi * ((rMinus M a) ^ 2 + a ^ 2)

def kappaPlus (M a : ℝ) : ℝ :=
  (rPlus M a - rMinus M a) / (2 * ((rPlus M a) ^ 2 + a ^ 2))

/-- The inner surface gravity uses the positive-magnitude convention. -/
def kappaMinus (M a : ℝ) : ℝ :=
  (rPlus M a - rMinus M a) / (2 * ((rMinus M a) ^ 2 + a ^ 2))

def hawkingTemp (M a : ℝ) : ℝ := kappaPlus M a / (2 * Real.pi)

def omegaH (M a : ℝ) : ℝ := a / (2 * M * rPlus M a)

def horizonFlux (M a ω m amp : ℝ) : ℝ := ω * (ω - m * omegaH M a) * amp

section Horizons
variable {M a : ℝ}

private theorem discriminant_nonneg (ha : |a| ≤ M) : 0 ≤ M ^ 2 - a ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rwa [sq_abs, ← sub_nonneg] at h

private theorem discriminant_pos (ha : |a| < M) : 0 < M ^ 2 - a ^ 2 := by
  have h := pow_lt_pow_left₀ ha (abs_nonneg a) (by decide : 2 ≠ 0)
  rwa [sq_abs, ← sub_pos] at h

theorem horizon_sum (M a : ℝ) : rPlus M a + rMinus M a = 2 * M := by
  unfold rPlus rMinus
  ring

theorem horizon_gap (M a : ℝ) :
    rPlus M a - rMinus M a = 2 * Real.sqrt (M ^ 2 - a ^ 2) := by
  unfold rPlus rMinus
  ring

theorem horizon_product (ha : |a| ≤ M) : rPlus M a * rMinus M a = a ^ 2 := by
  unfold rPlus rMinus
  nlinarith only [Real.sq_sqrt (discriminant_nonneg ha)]

theorem kerrDelta_factor (ha : |a| ≤ M) (r : ℝ) :
    kerrDelta M a r = (r - rPlus M a) * (r - rMinus M a) := by
  unfold kerrDelta
  linear_combination r * horizon_sum M a - horizon_product ha

theorem kerrDelta_rPlus (ha : |a| ≤ M) : kerrDelta M a (rPlus M a) = 0 := by
  simp [kerrDelta_factor ha]

theorem kerrDelta_rMinus (ha : |a| ≤ M) : kerrDelta M a (rMinus M a) = 0 := by
  simp [kerrDelta_factor ha]

theorem rPlus_sq_add (ha : |a| ≤ M) : (rPlus M a) ^ 2 + a ^ 2 = 2 * M * rPlus M a := by
  linarith only [show (rPlus M a) ^ 2 - 2 * M * rPlus M a + a ^ 2 = 0 from kerrDelta_rPlus ha]

theorem rMinus_sq_add (ha : |a| ≤ M) : (rMinus M a) ^ 2 + a ^ 2 = 2 * M * rMinus M a := by
  linarith only [show (rMinus M a) ^ 2 - 2 * M * rMinus M a + a ^ 2 = 0 from kerrDelta_rMinus ha]

private theorem sqrt_discriminant_le (hM : 0 ≤ M) : Real.sqrt (M ^ 2 - a ^ 2) ≤ M :=
  Real.sqrt_le_iff.mpr ⟨hM, sub_le_self _ (sq_nonneg a)⟩

theorem mass_lt_rPlus (ha : |a| < M) : M < rPlus M a :=
  lt_add_of_pos_right _ (Real.sqrt_pos.2 (discriminant_pos ha))

theorem rPlus_le_twice_mass (hM : 0 ≤ M) : rPlus M a ≤ 2 * M := by
  unfold rPlus
  linarith only [sqrt_discriminant_le (a := a) hM]

theorem rMinus_nonneg (hM : 0 ≤ M) : 0 ≤ rMinus M a :=
  sub_nonneg.mpr (sqrt_discriminant_le hM)

theorem rMinus_lt_mass (ha : |a| < M) : rMinus M a < M :=
  sub_lt_self _ (Real.sqrt_pos.2 (discriminant_pos ha))

theorem rPlus_pos (hM : 0 < M) : 0 < rPlus M a :=
  add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)

theorem rMinus_pos (hM : 0 < M) (ha : a ≠ 0) : 0 < rMinus M a :=
  sub_pos.mpr ((Real.sqrt_lt' hM).mpr (sub_lt_self _ (sq_pos_of_ne_zero ha)))

theorem areaPlus_eq (ha : |a| ≤ M) : areaPlus M a = 8 * Real.pi * M * rPlus M a := by
  rw [areaPlus, rPlus_sq_add ha]
  ring

theorem areaMinus_eq (ha : |a| ≤ M) : areaMinus M a = 8 * Real.pi * M * rMinus M a := by
  rw [areaMinus, rMinus_sq_add ha]
  ring

theorem areaPlus_pos (hM : 0 < M) : 0 < areaPlus M a := by
  have hr := rPlus_pos (a := a) hM
  unfold areaPlus
  positivity

theorem area_product (ha : |a| ≤ M) :
    areaPlus M a * areaMinus M a = (8 * Real.pi * M * a) ^ 2 := by
  rw [areaPlus_eq ha, areaMinus_eq ha]
  linear_combination (8 * Real.pi * M) ^ 2 * horizon_product ha

theorem kappaPlus_eq (ha : |a| ≤ M) :
    kappaPlus M a = Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * rPlus M a) := by
  rw [kappaPlus, horizon_gap, rPlus_sq_add ha, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem kappaMinus_eq (ha : |a| ≤ M) :
    kappaMinus M a = Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * rMinus M a) := by
  rw [kappaMinus, horizon_gap, rMinus_sq_add ha, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem kappaPlus_pos (hM : 0 < M) (ha : |a| < M) : 0 < kappaPlus M a := by
  rw [kappaPlus_eq ha.le]
  exact div_pos (Real.sqrt_pos.2 (discriminant_pos ha))
    (mul_pos (by positivity) (rPlus_pos hM))

theorem kappaPlus_extremal (ha : |a| = M) : kappaPlus M a = 0 := by
  rw [kappaPlus_eq ha.le, ← sq_abs a, ha, sub_self, Real.sqrt_zero, zero_div]

theorem kappaPlus_schwarzschild (hM : 0 < M) : kappaPlus M 0 = 1 / (4 * M) := by
  have ha : |(0 : ℝ)| ≤ M := by simpa using hM.le
  simp only [kappaPlus_eq ha, rPlus, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_sq hM.le]
  field_simp
  ring

theorem kappaPlus_le_schwarzschild (hM : 0 < M) (ha : |a| ≤ M) :
    kappaPlus M a ≤ 1 / (4 * M) := by
  rw [kappaPlus_eq ha, div_le_div_iff₀ (mul_pos (by positivity) (rPlus_pos hM)) (by positivity)]
  unfold rPlus
  nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr (sqrt_discriminant_le (a := a) hM.le))]

theorem kappaPlus_lt_schwarzschild (hM : 0 < M) (ha : |a| ≤ M) (hne : a ≠ 0) :
    kappaPlus M a < 1 / (4 * M) := by
  rw [kappaPlus_eq ha, div_lt_div_iff₀ (mul_pos (by positivity) (rPlus_pos hM)) (by positivity)]
  unfold rPlus
  have hr : 0 < M - Real.sqrt (M ^ 2 - a ^ 2) := rMinus_pos hM hne
  nlinarith only [mul_pos hM hr]

theorem kappaPlus_lt_kappaMinus (hM : 0 < M) (ha : |a| < M) (hne : 0 < |a|) :
    kappaPlus M a < kappaMinus M a := by
  rw [kappaPlus_eq ha.le, kappaMinus_eq ha.le]
  apply div_lt_div_of_pos_left (Real.sqrt_pos.2 (discriminant_pos ha))
    (mul_pos (by positivity) (rMinus_pos hM (abs_pos.mp hne)))
  exact mul_lt_mul_of_pos_left ((rMinus_lt_mass ha).trans (mass_lt_rPlus ha)) (by positivity)

theorem kappa_ratio (hM : 0 < M) (ha : |a| < M) (hne : 0 < |a|) :
    kappaPlus M a / kappaMinus M a = rMinus M a / rPlus M a := by
  rw [kappaPlus_eq ha.le, kappaMinus_eq ha.le]
  have hs := (Real.sqrt_pos.2 (discriminant_pos ha)).ne'
  have hp := (rPlus_pos (a := a) hM).ne'
  have hm := (rMinus_pos hM (abs_pos.mp hne)).ne'
  field_simp

theorem kappa_reciprocal_gap (hM : 0 < M) (ha : |a| < M) (hne : a ≠ 0) :
    1 / kappaPlus M a - 1 / kappaMinus M a = 4 * M := by
  rw [kappaPlus_eq ha.le, kappaMinus_eq ha.le]
  have hs := (Real.sqrt_pos.2 (discriminant_pos ha)).ne'
  have hp := (rPlus_pos (a := a) hM).ne'
  have hm := (rMinus_pos hM hne).ne'
  field_simp
  linear_combination 2 * horizon_gap M a

theorem hawkingTemp_eq (ha : |a| ≤ M) :
    hawkingTemp M a = Real.sqrt (M ^ 2 - a ^ 2) / (4 * Real.pi * M * rPlus M a) := by
  rw [hawkingTemp, kappaPlus_eq ha, div_div]
  congr 1
  ring

theorem hawkingTemp_pos (hM : 0 < M) (ha : |a| < M) : 0 < hawkingTemp M a :=
  div_pos (kappaPlus_pos hM ha) (by positivity)

theorem hawkingTemp_extremal (ha : |a| = M) : hawkingTemp M a = 0 := by
  rw [hawkingTemp, kappaPlus_extremal ha, zero_div]

theorem hawkingTemp_le_schwarzschild (hM : 0 < M) (ha : |a| ≤ M) :
    hawkingTemp M a ≤ 1 / (8 * Real.pi * M) := by
  calc
    hawkingTemp M a ≤ (1 / (4 * M)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (kappaPlus_le_schwarzschild hM ha) (by positivity)
    _ = _ := by rw [div_div]; congr 1; ring

theorem omegaH_eq (ha : |a| ≤ M) : omegaH M a = a / ((rPlus M a) ^ 2 + a ^ 2) := by
  rw [omegaH, rPlus_sq_add ha]

theorem omegaH_bounds (ha : 0 < a) (haM : a < M) : 0 < omegaH M a ∧ omegaH M a < 1 / (2 * M) := by
  have hM := ha.trans haM
  have hs : |a| < M := by rwa [abs_of_pos ha]
  have hr := rPlus_pos (a := a) hM
  unfold omegaH
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm a]
    exact mul_lt_mul_of_pos_left (haM.trans (mass_lt_rPlus hs)) (by positivity)

theorem omegaH_extremal (hM : 0 < M) : omegaH M M = 1 / (2 * M) := by
  simp only [omegaH, rPlus, sub_self, Real.sqrt_zero, add_zero]
  field_simp

theorem smarr (hM : 0 < M) (ha : |a| ≤ M) :
    kappaPlus M a * areaPlus M a / (4 * Real.pi) + 2 * omegaH M a * (M * a) = M := by
  rw [kappaPlus_eq ha, areaPlus_eq ha, omegaH]
  have hp := (rPlus_pos (a := a) hM).ne'
  field_simp [Real.pi_ne_zero]
  unfold rPlus
  nlinarith only [Real.sq_sqrt (discriminant_nonneg ha)]

end Horizons

section Flux
variable (M a ω m amp : ℝ)

theorem horizonFlux_neg_iff (hamp : 0 < amp) (hm : 0 < m * omegaH M a) :
    horizonFlux M a ω m amp < 0 ↔ 0 < ω ∧ ω < m * omegaH M a := by
  simp only [horizonFlux, mul_neg_iff, hamp, not_lt_of_ge hamp.le, and_false, false_or, and_true]
  constructor
  · rintro (⟨hω, hd⟩ | ⟨hω, hd⟩)
    · exact ⟨hω, sub_neg.mp hd⟩
    · linarith
  · rintro ⟨hω, hd⟩
    exact Or.inl ⟨hω, sub_neg.mpr hd⟩

theorem horizonFlux_threshold : horizonFlux M a (m * omegaH M a) m amp = 0 := by
  simp [horizonFlux]

theorem horizonFlux_zero : horizonFlux M a 0 m amp = 0 := by
  simp [horizonFlux]

theorem horizonFlux_pos_above (hamp : 0 < amp) (hm : 0 < m * omegaH M a)
    (hω : m * omegaH M a < ω) : 0 < horizonFlux M a ω m amp :=
  mul_pos (mul_pos (hm.trans hω) (sub_pos.mpr hω)) hamp

theorem horizonFlux_pos_below (hamp : 0 < amp) (hm : 0 < m * omegaH M a)
    (hω : ω < 0) : 0 < horizonFlux M a ω m amp :=
  mul_pos (mul_pos_of_neg_of_neg hω (sub_neg.mpr (hω.trans hm))) hamp

theorem horizonFlux_absorption (h : a = 0 ∨ m = 0) (hω : ω ≠ 0) (hamp : 0 < amp) :
    0 < horizonFlux M a ω m amp := by
  have hz : m * omegaH M a = 0 := by
    rcases h with rfl | rfl <;> simp [omegaH]
  rw [horizonFlux, hz, sub_zero, ← sq]
  exact mul_pos (sq_pos_of_ne_zero hω) hamp

theorem first_law_factor (δM : ℝ) (hω : ω ≠ 0) :
    δM - omegaH M a * ((m / ω) * δM) = ((ω - m * omegaH M a) / ω) * δM := by
  field_simp

theorem first_law_pos (δM : ℝ) (hδ : δM < 0) (hω : 0 < ω) (hw : ω < m * omegaH M a) :
    0 < δM - omegaH M a * ((m / ω) * δM) := by
  rw [first_law_factor M a ω m δM hω.ne']
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hw) hω) hδ

end Flux

/-! ## Reissner–Nordström–de Sitter and Schwarzschild–de Sitter surface gravities -/

def rndsKappaPlus (Λ r_c r_p r_m : ℝ) : ℝ :=
  Λ / (6 * r_p ^ 2) * (r_c - r_p) * (r_p - r_m) * (2 * r_p + r_c + r_m)

def rndsKappaCosmo (Λ r_c r_p r_m : ℝ) : ℝ :=
  Λ / (6 * r_c ^ 2) * (r_c - r_p) * (r_c - r_m) * (2 * r_c + r_p + r_m)

section DeSitter
variable {Λ r_c r_p r_m : ℝ}

theorem rndsKappaPlus_pos (hΛ : 0 < Λ) (hm : 0 < r_m) (hp : r_m < r_p) (hc : r_p < r_c) :
    0 < rndsKappaPlus Λ r_c r_p r_m := by
  have hp' := hm.trans hp
  have hc' := hp'.trans hc
  unfold rndsKappaPlus
  exact mul_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hc)) (sub_pos.mpr hp)) (by positivity)

theorem rndsKappaCosmo_pos (hΛ : 0 < Λ) (hm : 0 < r_m) (hp : r_m < r_p) (hc : r_p < r_c) :
    0 < rndsKappaCosmo Λ r_c r_p r_m := by
  have hp' := hm.trans hp
  have hc' := hp'.trans hc
  unfold rndsKappaCosmo
  exact mul_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hc)) (sub_pos.mpr (hp.trans hc)))
    (by positivity)

theorem sds_surface_gravity_gap (Λ : ℝ) (hp : r_p ≠ 0) (hc : r_c ≠ 0) :
    rndsKappaPlus Λ r_c r_p 0 - rndsKappaCosmo Λ r_c r_p 0 =
      Λ * (r_c - r_p) ^ 2 * (r_c + r_p) / (6 * r_p * r_c) := by
  unfold rndsKappaPlus rndsKappaCosmo
  field_simp
  ring

theorem sds_cosmo_lt_plus (hΛ : 0 < Λ) (hp : 0 < r_p) (hc : r_p < r_c) :
    rndsKappaCosmo Λ r_c r_p 0 < rndsKappaPlus Λ r_c r_p 0 := by
  apply sub_pos.mp
  rw [sds_surface_gravity_gap Λ hp.ne' (hp.trans hc).ne']
  have hgap := sub_pos.mpr hc
  have hc' := hp.trans hc
  positivity

end DeSitter
end KerrHorizonIdentities
end
