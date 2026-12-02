import Mathlib

/-!
# Kerr black hole thermodynamics

In units with `G = c = ℏ = k_B = 1`, the Kerr parameters are mass `M`,
specific angular momentum `a`, and angular momentum `J = M * a`.
The first law is proved as a differential identity on the subextremal family (`|a| < M`),
and the third-law results establish the zero-temperature extremal limit (`a → M⁻`,
with nonzero extremal entropy `S = 2 * π * M ^ 2`) rather than dynamical unattainability.
The binary merger efficiency bounds are conditional on Hawking's (1971) area theorem
for the initial and final horizons.
-/

namespace BlackHoleThermodynamicsCore

noncomputable section

/-- Boyer–Lindquist radius of the outer Kerr horizon (physical for `|a| ≤ M`; `Real.sqrt` clamps to `0` otherwise). -/
def rPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Area of the outer horizon in mass and spin coordinates (physical for `M > 0`, `|a| ≤ M`). -/
def horizonArea (M a : ℝ) : ℝ := 8 * Real.pi * M * rPlus M a

/-- Surface gravity of the outer horizon (physical for `M > 0`, `|a| ≤ M`). -/
def surfaceGravity (M a : ℝ) : ℝ := Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * rPlus M a)

/-- Angular velocity of the outer horizon. -/
def horizonAngularVelocity (M a : ℝ) : ℝ := a / (2 * M * rPlus M a)

/-- Bekenstein–Hawking entropy in Planck units. -/
def bekensteinHawkingEntropy (M a : ℝ) : ℝ := horizonArea M a / 4

/-- Hawking temperature measured at infinity. -/
def hawkingTemperature (M a : ℝ) : ℝ := surfaceGravity M a / (2 * Real.pi)

/-- Horizon area as a function of mass and angular momentum (physical for `M ≥ 0`, `J ^ 2 ≤ M ^ 4`). -/
def areaMJ (M J : ℝ) : ℝ := 8 * Real.pi * (M ^ 2 + Real.sqrt (M ^ 4 - J ^ 2))

variable {M a : ℝ}

private theorem sqrt_discriminant_MJ (hM : 0 ≤ M) (a : ℝ) :
    Real.sqrt (M ^ 4 - (M * a) ^ 2) = M * Real.sqrt (M ^ 2 - a ^ 2) := by
  rw [show M ^ 4 - (M * a) ^ 2 = M ^ 2 * (M ^ 2 - a ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-- The two area formulas agree after substituting the angular momentum `J = M * a`. -/
theorem areaMJ_eq_horizonArea (hM : 0 ≤ M) (a : ℝ) :
    areaMJ M (M * a) = horizonArea M a := by
  unfold areaMJ horizonArea rPlus
  rw [sqrt_discriminant_MJ hM]
  ring

/-- Entropy in terms of the mass and outer horizon radius. -/
theorem bekensteinHawkingEntropy_eq (M a : ℝ) :
    bekensteinHawkingEntropy M a = 2 * Real.pi * M * rPlus M a := by
  unfold bekensteinHawkingEntropy horizonArea
  ring

/-- Positive mass gives a positive outer horizon radius. -/
theorem rPlus_pos (hM : 0 < M) (a : ℝ) : 0 < rPlus M a :=
  add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)

/-- The horizon area is positive for positive mass. -/
theorem horizonArea_pos (hM : 0 < M) (a : ℝ) : 0 < horizonArea M a :=
  mul_pos (by positivity) (rPlus_pos hM a)

/-- The horizon entropy is positive for positive mass. -/
theorem bekensteinHawkingEntropy_pos (hM : 0 < M) (a : ℝ) :
    0 < bekensteinHawkingEntropy M a := div_pos (horizonArea_pos hM a) (by norm_num)

/-- At fixed positive mass, the extremal area is a lower bound. -/
theorem horizonArea_lower_bound (hM : 0 < M) (a : ℝ) :
    8 * Real.pi * M ^ 2 ≤ horizonArea M a := by
  unfold horizonArea rPlus
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity)

/-- At fixed positive mass, the Schwarzschild area is an upper bound for Kerr horizons. -/
theorem horizonArea_upper_bound (hM : 0 < M) (ha : |a| ≤ M) :
    horizonArea M a ≤ 16 * Real.pi * M ^ 2 := by
  have hsq : a ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hM.le).mpr ha
  have hs : Real.sqrt (M ^ 2 - a ^ 2) ≤ M := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hM.le).mp
    rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]
    exact sub_le_self _ (sq_nonneg _)
  calc
    horizonArea M a ≤ 8 * Real.pi * M * (M + M) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hs M) (by positivity)
    _ = _ := by ring

/-- Area of a Schwarzschild horizon. -/
theorem horizonArea_schwarzschild (hM : 0 ≤ M) :
    horizonArea M 0 = 16 * Real.pi * M ^ 2 := by
  simp only [horizonArea, rPlus, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_sq hM]
  ring

private theorem extremal_discriminant (ha : |a| = M) : M ^ 2 - a ^ 2 = 0 := by
  rw [← ha, sq_abs, sub_self]

/-- Area at either extremal spin. -/
theorem horizonArea_extremal (ha : |a| = M) : horizonArea M a = 8 * Real.pi * M ^ 2 := by
  simp only [horizonArea, rPlus, extremal_discriminant ha, Real.sqrt_zero, add_zero]
  ring

/-- Bekenstein–Hawking entropy at either extremal spin (`S = 2 * π * M ^ 2`). -/
theorem bekensteinHawkingEntropy_extremal (ha : |a| = M) :
    bekensteinHawkingEntropy M a = 2 * Real.pi * M ^ 2 := by
  unfold bekensteinHawkingEntropy
  rw [horizonArea_extremal ha]
  ring

private theorem discriminant_pos (ha : |a| < M) : 0 < M ^ 2 - a ^ 2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp ha
  nlinarith only [mul_pos (sub_pos.mpr hr) (show 0 < M + a by linarith)]

/-- Subextremal Kerr horizons have positive surface gravity. -/
theorem surfaceGravity_pos (hM : 0 < M) (ha : |a| < M) : 0 < surfaceGravity M a :=
  div_pos (Real.sqrt_pos.mpr (discriminant_pos ha)) (mul_pos (by positivity) (rPlus_pos hM a))

/-- The subextremal Hawking temperature is strictly positive. -/
theorem hawkingTemperature_pos (hM : 0 < M) (ha : |a| < M) : 0 < hawkingTemperature M a :=
  div_pos (surfaceGravity_pos hM ha) (by positivity)

/-- Surface gravity vanishes at extremality. -/
theorem surfaceGravity_extremal (ha : |a| = M) : surfaceGravity M a = 0 := by
  simp [surfaceGravity, extremal_discriminant ha]

/-- The extremal Hawking temperature is zero. -/
theorem hawkingTemperature_extremal (ha : |a| = M) : hawkingTemperature M a = 0 := by
  simp [hawkingTemperature, surfaceGravity_extremal ha]

/-- Both orientations of extremal spin have zero surface gravity and temperature. -/
theorem extremal_endpoints (hM : 0 ≤ M) :
    surfaceGravity M M = 0 ∧ hawkingTemperature M M = 0 ∧
    surfaceGravity M (-M) = 0 ∧ hawkingTemperature M (-M) = 0 := by
  have hp := abs_of_nonneg hM
  have hn : |-M| = M := (abs_neg M).trans hp
  exact ⟨surfaceGravity_extremal hp, hawkingTemperature_extremal hp,
    surfaceGravity_extremal hn, hawkingTemperature_extremal hn⟩

open Filter Topology

private theorem continuousAt_surfaceGravity (hM : 0 < M) (a : ℝ) :
    ContinuousAt (surfaceGravity M) a := by
  unfold surfaceGravity rPlus
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact (mul_pos (by positivity) (rPlus_pos hM a)).ne'

/-- Surface gravity tends to zero as the spin approaches the extremal value from below. -/
theorem tendsto_surfaceGravity_extremal (hM : 0 < M) :
    Tendsto (surfaceGravity M) (nhdsWithin M (Set.Iio M)) (𝓝 0) := by
  rw [← surfaceGravity_extremal (abs_of_pos hM)]
  exact (continuousAt_surfaceGravity hM M).continuousWithinAt

/-- The Hawking temperature has the same zero-temperature limit. -/
theorem tendsto_hawkingTemperature_extremal (hM : 0 < M) :
    Tendsto (hawkingTemperature M) (nhdsWithin M (Set.Iio M)) (𝓝 0) := by
  change Tendsto (fun a => surfaceGravity M a / (2 * Real.pi)) _ _
  simpa only [zero_div] using
    (tendsto_surfaceGravity_extremal hM).div_const (2 * Real.pi)

/-! ## The first law and Smarr relation -/

variable {Mf Jf : ℝ → ℝ} {t M' J' : ℝ}

/-- The differential of the area along a trajectory through a subextremal Kerr state. -/
theorem hasDerivAt_areaMJ_trajectory (hM : 0 < M) (ha : |a| < M)
    (dM : HasDerivAt Mf M' t) (dJ : HasDerivAt Jf J' t)
    (hMt : Mf t = M) (hJt : Jf t = M * a) :
    HasDerivAt (fun s => areaMJ (Mf s) (Jf s))
      ((8 * Real.pi / surfaceGravity M a) * M' -
       (8 * Real.pi * horizonAngularVelocity M a / surfaceGravity M a) * J') t := by
  have hd : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (discriminant_pos ha)
  have hr : Mf t ^ 4 - Jf t ^ 2 ≠ 0 := by
    rw [hMt, hJt, show M ^ 4 - (M * a) ^ 2 = M ^ 2 * (M ^ 2 - a ^ 2) by ring]
    exact (mul_pos (by positivity) (discriminant_pos ha)).ne'
  have dr := (Real.hasDerivAt_sqrt hr).comp t ((dM.fun_pow 4).sub (dJ.fun_pow 2))
  apply (((dM.fun_pow 2).add dr).const_mul (8 * Real.pi)).congr_deriv
  rw [hMt, hJt, sqrt_discriminant_MJ hM.le]
  unfold surfaceGravity horizonAngularVelocity
  field_simp [hM.ne', hd.ne', (rPlus_pos hM a).ne']
  unfold rPlus
  ring

/-- Mass partial derivative at fixed angular momentum. -/
theorem hasDerivAt_areaMJ_M (hM : 0 < M) (ha : |a| < M) :
    HasDerivAt (fun m => areaMJ m (M * a)) (8 * Real.pi / surfaceGravity M a) M := by
  simpa only [mul_one, mul_zero, sub_zero] using
    hasDerivAt_areaMJ_trajectory hM ha (hasDerivAt_id' M) (hasDerivAt_const M (M * a)) rfl rfl

/-- At fixed angular momentum with `κ / (8 * π)` evaluated at `(M, a)`, the `M`-derivative of `(κ / (8 * π)) * areaMJ m J` is `1`. -/
theorem firstLaw_partial_M (hM : 0 < M) (ha : |a| < M) :
    HasDerivAt (fun m => (surfaceGravity M a / (8 * Real.pi)) * areaMJ m (M * a)) 1 M := by
  apply ((hasDerivAt_areaMJ_M hM ha).const_mul _).congr_deriv
  field_simp [Real.pi_ne_zero, (surfaceGravity_pos hM ha).ne']

/-- Angular momentum partial derivative at fixed mass. -/
theorem hasDerivAt_areaMJ_J (hM : 0 < M) (ha : |a| < M) :
    HasDerivAt (fun j => areaMJ M j)
      (-(8 * Real.pi * horizonAngularVelocity M a / surfaceGravity M a)) (M * a) := by
  simpa only [mul_zero, zero_sub, mul_one] using hasDerivAt_areaMJ_trajectory hM ha
    (hasDerivAt_const (M * a) M) (hasDerivAt_id' (M * a)) rfl rfl

/-- At fixed mass with `κ` and `Ω` evaluated at `(M, a)`, the `J`-derivative of `(κ / (8 * π)) * areaMJ M j + Ω * j` is `0`. -/
theorem firstLaw_partial_J (hM : 0 < M) (ha : |a| < M) :
    HasDerivAt (fun j => (surfaceGravity M a / (8 * Real.pi)) * areaMJ M j +
      horizonAngularVelocity M a * j) 0 (M * a) := by
  apply (((hasDerivAt_areaMJ_J hM ha).const_mul _).add
    (hasDerivAt_const_mul (horizonAngularVelocity M a))).congr_deriv
  field_simp [Real.pi_ne_zero, (surfaceGravity_pos hM ha).ne']
  ring

/-- First law of mechanics along a differentiable Kerr trajectory. -/
theorem firstLaw_trajectory {A' : ℝ} (hM : 0 < M) (ha : |a| < M)
    (dM : HasDerivAt Mf M' t) (dJ : HasDerivAt Jf J' t)
    (hMt : Mf t = M) (hJt : Jf t = M * a)
    (dA : HasDerivAt (fun s => areaMJ (Mf s) (Jf s)) A' t) :
    M' = (surfaceGravity M a / (8 * Real.pi)) * A' + horizonAngularVelocity M a * J' := by
  rw [dA.unique (hasDerivAt_areaMJ_trajectory hM ha dM dJ hMt hJt)]
  field_simp [Real.pi_ne_zero, (surfaceGravity_pos hM ha).ne']
  ring

/-- Thermodynamic first law, with entropy given by one quarter of the area. -/
theorem firstLaw_trajectory_thermo {S' : ℝ} (hM : 0 < M) (ha : |a| < M)
    (dM : HasDerivAt Mf M' t) (dJ : HasDerivAt Jf J' t)
    (hMt : Mf t = M) (hJt : Jf t = M * a)
    (dS : HasDerivAt (fun s => areaMJ (Mf s) (Jf s) / 4) S' t) :
    M' = hawkingTemperature M a * S' + horizonAngularVelocity M a * J' := by
  have dA : HasDerivAt (fun s => areaMJ (Mf s) (Jf s)) (S' * 4) t := by
    simpa using dS.mul_const 4
  rw [firstLaw_trajectory hM ha dM dJ hMt hJt dA]
  unfold hawkingTemperature
  ring

/-- Smarr's mass formula, including the extremal boundary. -/
theorem smarr_relation (hM : 0 < M) (ha : |a| ≤ M) :
    M = (surfaceGravity M a / (4 * Real.pi)) * horizonArea M a +
      2 * horizonAngularVelocity M a * (M * a) := by
  have hs : a ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hM.le).mpr ha
  have hd := Real.sq_sqrt (sub_nonneg.mpr hs)
  unfold surfaceGravity horizonArea horizonAngularVelocity
  field_simp [hM.ne', Real.pi_ne_zero, (rPlus_pos hM a).ne']
  unfold rPlus
  linear_combination (norm := ring_nf) -8 * hd

/-- Smarr's formula in terms of temperature, entropy, and angular momentum. -/
theorem smarr_relation_thermo (hM : 0 < M) (ha : |a| ≤ M) :
    M = 2 * hawkingTemperature M a * bekensteinHawkingEntropy M a +
      2 * horizonAngularVelocity M a * (M * a) := by
  calc
    M = _ := smarr_relation hM ha
    _ = _ := by unfold hawkingTemperature bekensteinHawkingEntropy; ring

/-! ## Area increase and merger efficiency -/

/-- Fraction of the total initial mass radiated in a binary merger. -/
def radiatedEfficiency (M1 M2 mFinal : ℝ) : ℝ := 1 - mFinal / (M1 + M2)

section Merger

variable {M1 M2 mFinal a1 a2 af q : ℝ}

/-- Hawking's area inequality for two Schwarzschild progenitors implies `mFinal ≥ √(M1 ^ 2 + M2 ^ 2)`. -/
theorem schwarzschild_merger_mass_lower_bound (h1 : 0 < M1) (h2 : 0 < M2)
    (hf : 0 < mFinal) (haf : |af| ≤ mFinal)
    (hArea : horizonArea M1 0 + horizonArea M2 0 ≤ horizonArea mFinal af) :
    Real.sqrt (M1 ^ 2 + M2 ^ 2) ≤ mFinal := by
  have h := hArea.trans (horizonArea_upper_bound hf haf)
  rw [horizonArea_schwarzschild h1.le, horizonArea_schwarzschild h2.le, ← mul_add] at h
  exact Real.sqrt_le_iff.mpr ⟨hf.le, (mul_le_mul_iff_right₀ (by positivity)).mp h⟩

/-- Express a homogeneous mass bound in terms of the mass ratio. -/
private theorem normalized_mass_bound (h1 : 0 < M1) (h2 : 0 < M2) (k : ℝ) :
    Real.sqrt ((M1 ^ 2 + M2 ^ 2) / k) / (M1 + M2) =
    Real.sqrt ((1 + (M2 / M1) ^ 2) / k) / (1 + M2 / M1) := by
  have hnum : (M1 ^ 2 + M2 ^ 2) / k = M1 ^ 2 * ((1 + (M2 / M1) ^ 2) / k) := by
    rw [mul_div_assoc']
    congr 1
    field_simp
  rw [hnum, Real.sqrt_mul (sq_nonneg M1), Real.sqrt_sq h1.le]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  field_simp

/-- Radiative efficiency bound for Schwarzschild progenitors as a function of the mass ratio. -/
theorem schwarzschild_merger_efficiency_mass_ratio (h1 : 0 < M1) (h2 : 0 < M2)
    (hf : 0 < mFinal) (haf : |af| ≤ mFinal)
    (hArea : horizonArea M1 0 + horizonArea M2 0 ≤ horizonArea mFinal af) :
    radiatedEfficiency M1 M2 mFinal ≤ 1 - Real.sqrt (1 + (M2 / M1) ^ 2) / (1 + M2 / M1) := by
  have hratio := normalized_mass_bound h1 h2 1
  simp only [div_one] at hratio
  rw [← hratio]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (schwarzschild_merger_mass_lower_bound h1 h2 hf haf hArea) (by positivity)) 1

/-- Among positive mass ratios, equal masses give the largest Schwarzschild cap. -/
theorem mass_ratio_efficiency_cap_le_equal_mass (hq : 0 < q) :
    1 - Real.sqrt (1 + q ^ 2) / (1 + q) ≤ 1 - 1 / Real.sqrt 2 := by
  apply sub_le_sub_left
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  nlinarith only [sq_nonneg (q - 1)]

/-- The Schwarzschild mass-ratio cap reaches its maximum exactly at equal masses. -/
theorem mass_ratio_efficiency_cap_eq_equal_mass_iff (hq : 0 < q) :
    1 - Real.sqrt (1 + q ^ 2) / (1 + q) = 1 - 1 / Real.sqrt 2 ↔ q = 1 := by
  have htwo : 0 < Real.sqrt 2 := by positivity
  rw [sub_right_inj, div_eq_div_iff (by positivity) htwo.ne', one_mul]
  constructor
  · intro h
    have hs := congrArg (fun x : ℝ => x ^ 2) h
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hs
    nlinarith only [hs, sq_nonneg (q - 1)]
  · rintro rfl
    norm_num [← sq, Real.sq_sqrt]

/-- Exact efficiency bound for equal-mass Schwarzschild progenitors. -/
theorem schwarzschild_equal_mass_efficiency_bound (hM : 0 < M) (hf : 0 < mFinal)
    (haf : |af| ≤ mFinal) (hArea : horizonArea M 0 + horizonArea M 0 ≤ horizonArea mFinal af) :
    radiatedEfficiency M M mFinal ≤ 1 - 1 / Real.sqrt 2 :=
  (schwarzschild_merger_efficiency_mass_ratio hM hM hf haf hArea).trans
    (mass_ratio_efficiency_cap_le_equal_mass (div_pos hM hM))

/-- The exact equal-mass cap is below 29.29 percent. -/
theorem hawking_2929_bound : 1 - 1 / Real.sqrt 2 < 2929 / 10000 := by
  have hs : Real.sqrt 2 < 10000 / 7071 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
    (show (7071 / 10000 : ℝ) * Real.sqrt 2 < 1 by linarith)
  linarith

/-- Numeric sanity check: the equal-mass Schwarzschild cap `1 - 1 / √2` exceeds `29.28%`. -/
theorem hawking_2928_lower_bound : (2928 / 10000 : ℝ) < 1 - 1 / Real.sqrt 2 := by
  have hs : (10000 / 7072 : ℝ) < Real.sqrt 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have h := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
    (show 1 < (7072 / 10000 : ℝ) * Real.sqrt 2 by linarith)
  linarith

/-- Schwarzschild progenitors radiate less than 29.29 percent of their total initial mass. -/
theorem schwarzschild_merger_efficiency_lt_2929 (h1 : 0 < M1) (h2 : 0 < M2)
    (hf : 0 < mFinal) (haf : |af| ≤ mFinal)
    (hArea : horizonArea M1 0 + horizonArea M2 0 ≤ horizonArea mFinal af) :
    radiatedEfficiency M1 M2 mFinal < 2929 / 10000 :=
  lt_of_le_of_lt ((schwarzschild_merger_efficiency_mass_ratio h1 h2 hf haf hArea).trans
    (mass_ratio_efficiency_cap_le_equal_mass (div_pos h2 h1))) hawking_2929_bound

/-- For extremal initial horizons, the remnant mass is at least the quadratic mean. -/
theorem extremal_merger_mass_lower_bound (ha1 : |a1| = M1) (ha2 : |a2| = M2)
    (hf : 0 < mFinal) (haf : |af| ≤ mFinal)
    (hArea : horizonArea M1 a1 + horizonArea M2 a2 ≤ horizonArea mFinal af) :
    Real.sqrt ((M1 ^ 2 + M2 ^ 2) / 2) ≤ mFinal := by
  have h := hArea.trans (horizonArea_upper_bound hf haf)
  rw [horizonArea_extremal ha1, horizonArea_extremal ha2, ← mul_add,
    show 16 * Real.pi * mFinal ^ 2 = 8 * Real.pi * (2 * mFinal ^ 2) by ring] at h
  have hs := (mul_le_mul_iff_right₀ (by positivity)).mp h
  exact Real.sqrt_le_iff.mpr ⟨hf.le, by linarith⟩

/-- Radiative efficiency bound for extremal progenitors as a function of the mass ratio (standalone corollary). -/
theorem extremal_merger_efficiency_mass_ratio (h1 : 0 < M1) (h2 : 0 < M2)
    (ha1 : |a1| = M1) (ha2 : |a2| = M2) (hf : 0 < mFinal) (haf : |af| ≤ mFinal)
    (hArea : horizonArea M1 a1 + horizonArea M2 a2 ≤ horizonArea mFinal af) :
    radiatedEfficiency M1 M2 mFinal ≤
      1 - Real.sqrt ((1 + (M2 / M1) ^ 2) / 2) / (1 + M2 / M1) := by
  rw [← normalized_mass_bound h1 h2 2]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (extremal_merger_mass_lower_bound ha1 ha2 hf haf hArea) (by positivity)) 1

/-- The quadratic mean bound limits radiated energy to at most half the total initial mass. -/
theorem extremal_merger_efficiency_le_half (h1 : 0 < M1) (h2 : 0 < M2)
    (ha1 : |a1| = M1) (ha2 : |a2| = M2) (hf : 0 < mFinal) (haf : |af| ≤ mFinal)
    (hArea : horizonArea M1 a1 + horizonArea M2 a2 ≤ horizonArea mFinal af) :
    radiatedEfficiency M1 M2 mFinal ≤ 1 / 2 := by
  have hr := extremal_merger_mass_lower_bound ha1 ha2 hf haf hArea
  have hm : (M1 + M2) / 2 ≤ Real.sqrt ((M1 ^ 2 + M2 ^ 2) / 2) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (M1 - M2)]
  have hdiv := (le_div_iff₀ (add_pos h1 h2)).mpr
    (show (1 / 2 : ℝ) * (M1 + M2) ≤ mFinal by linarith [hm.trans hr])
  unfold radiatedEfficiency
  linarith

/-- Equal-mass extremal progenitors with antiparallel spins `(+M, -M)` (zero net angular
momentum) merging into a `J = 0` Schwarzschild remnant saturate both the area bound and
the `1 / 2` radiative-efficiency ceiling. -/
theorem extremal_merger_efficiency_attained (hM : 0 < M) :
    horizonArea M M + horizonArea M (-M) = horizonArea M 0 ∧ radiatedEfficiency M M M = 1 / 2 := by
  constructor
  · rw [horizonArea_extremal (abs_of_pos hM),
      horizonArea_extremal (by rw [abs_neg, abs_of_pos hM]),
      horizonArea_schwarzschild hM.le]
    ring
  · unfold radiatedEfficiency
    field_simp
    ring

end Merger

end

end BlackHoleThermodynamicsCore
