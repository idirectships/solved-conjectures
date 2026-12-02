import Mathlib

/-!
# Effective potentials in Schwarzschild geometry

The first two sections establish exterior positivity for the Regge–Wheeler and
Zerilli potentials. The Chandrasekhar–Detweiler identities express both
gravitational potentials in terms of the same superpotential. In those identities
multiplication by the Schwarzschild lapse converts the radial derivative into
the tortoise-coordinate derivative.

The final sections identify the photon sphere by a sharp global bound on `r > 0`
and the innermost stable circular orbit by the sign of the second radial derivative.
Radial differentiation of the timelike potential holds angular momentum fixed.
Scope: Schwarzschild geometry only; the tortoise coordinate is used only in the
Darboux-factorization interpretation rather than defined separately.
-/

namespace BlackHolePotentialsCore

noncomputable section

/-! ## The Regge–Wheeler potential -/

/-- The Schwarzschild lapse factor. -/
def fSchwarzschild (M r : ℝ) : ℝ := 1 - 2 * M / r

/-- The Regge–Wheeler potential for angular mode `l` and spin `s`. -/
def reggeWheelerPotential (M r l s : ℝ) : ℝ :=
  fSchwarzschild M r * (l * (l + 1) / r ^ 2 - 2 * M * (s ^ 2 - 1) / r ^ 3)

theorem fSchwarzschild_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    0 < fSchwarzschild M r := by
  have hr₀ : 0 < r := by linarith
  exact sub_pos.mpr ((div_lt_one hr₀).2 hr)

theorem hasDerivAt_fSchwarzschild {M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fSchwarzschild M) (2 * M / r ^ 2) r := by
  apply ((hasDerivAt_const r (1 : ℝ)).sub
    ((hasDerivAt_const r (2 * M)).div (hasDerivAt_id r) hr)).congr_deriv
  simp [neg_div]

theorem fSchwarzschild_horizon {M : ℝ} (hM : M ≠ 0) : fSchwarzschild M (2 * M) = 0 := by
  simp [fSchwarzschild, hM]

/-- The Regge–Wheeler potential vanishes at the horizon `r = 2M` (for `M ≠ 0`; at `M = 0` it holds via Lean's division-by-zero convention). -/
theorem reggeWheeler_horizon (M l s : ℝ) : reggeWheelerPotential M (2 * M) l s = 0 := by
  by_cases hM : M = 0
  · simp [reggeWheelerPotential, hM]
  · simp [reggeWheelerPotential, fSchwarzschild_horizon hM]

theorem reggeWheeler_scalar_pos {M r l : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hl : 0 ≤ l) :
    0 < reggeWheelerPotential M r l 0 := by
  have hr₀ : 0 < r := by linarith
  apply mul_pos (fSchwarzschild_pos hM hr)
  have ha : 0 ≤ l * (l + 1) / r ^ 2 := by positivity
  have hb : 0 < 2 * M / r ^ 3 := by positivity
  convert add_pos_of_nonneg_of_pos ha hb using 1
  ring

theorem reggeWheeler_electromagnetic_pos {M r l : ℝ} (hM : 0 < M) (hr : 2 * M < r)
    (hl : 1 ≤ l) : 0 < reggeWheelerPotential M r l 1 := by
  have hr₀ : 0 < r := by linarith
  have hl₀ : 0 < l := by linarith
  apply mul_pos (fSchwarzschild_pos hM hr)
  simp
  positivity

theorem reggeWheeler_axial_factorization (M r l : ℝ) :
    reggeWheelerPotential M r l 2 = (r - 2 * M) * (l * (l + 1) * r - 6 * M) / r ^ 4 := by
  by_cases hr : r = 0
  · simp [hr, reggeWheelerPotential]
  · unfold reggeWheelerPotential fSchwarzschild
    field_simp
    ring

theorem reggeWheeler_axial_pos {M r l : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hl : 2 ≤ l) :
    0 < reggeWheelerPotential M r l 2 := by
  have hr₀ : 0 < r := by linarith
  have hl₆ : 6 ≤ l * (l + 1) := by nlinarith [sq_nonneg (l - 2)]
  have hnum : 0 < l * (l + 1) * r - 6 * M := by
    linarith [mul_le_mul_of_nonneg_right hl₆ hr₀.le]
  rw [reggeWheeler_axial_factorization]
  exact div_pos (mul_pos (sub_pos.mpr hr) hnum) (pow_pos hr₀ _)

theorem reggeWheeler_scalar_nat_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) (l : ℕ) :
    0 < reggeWheelerPotential M r l 0 :=
  reggeWheeler_scalar_pos hM hr (Nat.cast_nonneg l)

theorem reggeWheeler_electromagnetic_nat_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r)
    {l : ℕ} (hl : 1 ≤ l) : 0 < reggeWheelerPotential M r l 1 :=
  reggeWheeler_electromagnetic_pos hM hr (by exact_mod_cast hl)

theorem reggeWheeler_axial_nat_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r)
    {l : ℕ} (hl : 2 ≤ l) : 0 < reggeWheelerPotential M r l 2 :=
  reggeWheeler_axial_pos hM hr (by exact_mod_cast hl)

theorem reggeWheeler_pos {M r l s : ℝ} (hM : 0 < M) (hr : 2 * M < r)
    (hs : s = 0 ∨ s = 1 ∨ s = 2) (hl : s ≤ l) : 0 < reggeWheelerPotential M r l s := by
  rcases hs with rfl | rfl | rfl
  · exact reggeWheeler_scalar_pos hM hr hl
  · exact reggeWheeler_electromagnetic_pos hM hr hl
  · exact reggeWheeler_axial_pos hM hr hl

/-! ## The Zerilli potential -/

/-- The angular parameter for the even-parity gravitational potential. -/
def zerilliLambda (l : ℝ) : ℝ := (l - 1) * (l + 2) / 2

/-- The even-parity Zerilli potential. -/
def zerilliPotential (M r lam : ℝ) : ℝ :=
  fSchwarzschild M r *
    ((2 * lam ^ 2 * (lam + 1) * r ^ 3 + 6 * lam ^ 2 * M * r ^ 2 +
      18 * lam * M ^ 2 * r + 18 * M ^ 3) / (r ^ 3 * (lam * r + 3 * M) ^ 2))

theorem zerilliLambda_identity (l : ℝ) : 2 * (zerilliLambda l + 1) = l * (l + 1) := by
  unfold zerilliLambda
  ring

theorem two_le_zerilliLambda {l : ℝ} (hl : 2 ≤ l) : 2 ≤ zerilliLambda l := by
  unfold zerilliLambda
  nlinarith [sq_nonneg (l - 2)]

theorem zerilli_pos {M r lam : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hlam : 0 < lam) :
    0 < zerilliPotential M r lam := by
  have hr₀ : 0 < r := by linarith
  apply mul_pos (fSchwarzschild_pos hM hr)
  positivity

theorem zerilli_pos_of_two_le {M r lam : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hlam : 2 ≤ lam) :
    0 < zerilliPotential M r lam :=
  zerilli_pos hM hr (by linarith)

theorem zerilli_mode_pos {M r l : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hl : 2 ≤ l) :
    0 < zerilliPotential M r (zerilliLambda l) :=
  zerilli_pos_of_two_le hM hr (two_le_zerilliLambda hl)

/-- The Zerilli potential vanishes at the horizon `r = 2M` (for `M ≠ 0`; at `M = 0` it holds via Lean's division-by-zero convention). -/
theorem zerilli_horizon (M lam : ℝ) : zerilliPotential M (2 * M) lam = 0 := by
  by_cases hM : M = 0
  · simp [zerilliPotential, hM]
  · simp [zerilliPotential, fSchwarzschild_horizon hM]

/-! ## Chandrasekhar–Detweiler identities -/

/-- The constant offset in the two Darboux partner potentials. -/
def cdBeta (M lam : ℝ) : ℝ := -(lam * (lam + 1) / (3 * M)) ^ 2

/-- The Chandrasekhar–Detweiler superpotential. -/
def cdSuperpotential (M lam r : ℝ) : ℝ :=
  3 * M * fSchwarzschild M r / (r * (lam * r + 3 * M)) + lam * (lam + 1) / (3 * M)

/-- The radial derivative of the superpotential in rational form. -/
def cdSuperpotentialDeriv (M lam r : ℝ) : ℝ :=
  3 * M * (-2 * lam * r ^ 2 + (6 * lam - 3) * M * r + 12 * M ^ 2) /
    (r ^ 3 * (lam * r + 3 * M) ^ 2)

theorem hasDerivAt_cdSuperpotential {M lam r : ℝ} (hr : r ≠ 0) (hd : lam * r + 3 * M ≠ 0) :
    HasDerivAt (cdSuperpotential M lam) (cdSuperpotentialDeriv M lam r) r := by
  have hx := hasDerivAt_id r
  have hf := hasDerivAt_fSchwarzschild (M := M) hr
  have hden := hx.mul ((hx.const_mul lam).add_const (3 * M))
  apply (((hf.const_mul (3 * M)).div hden (mul_ne_zero hr hd)).add_const
    (lam * (lam + 1) / (3 * M))).congr_deriv
  unfold cdSuperpotentialDeriv
  dsimp [fSchwarzschild]
  field_simp
  ring

theorem zerilli_darboux {M r lam : ℝ} (hM : M ≠ 0) (hr : r ≠ 0) (hd : lam * r + 3 * M ≠ 0) :
    zerilliPotential M r lam = (cdSuperpotential M lam r) ^ 2 +
      fSchwarzschild M r * deriv (cdSuperpotential M lam) r + cdBeta M lam := by
  rw [(hasDerivAt_cdSuperpotential hr hd).deriv]
  unfold zerilliPotential cdSuperpotential cdSuperpotentialDeriv cdBeta fSchwarzschild
  generalize he : lam * r + 3 * M = d at hd ⊢
  field_simp
  rw [← he]
  ring

theorem reggeWheeler_darboux {M r l lam : ℝ} (hM : M ≠ 0) (hr : r ≠ 0)
    (hd : lam * r + 3 * M ≠ 0) (hlam : lam = zerilliLambda l) :
    reggeWheelerPotential M r l 2 = (cdSuperpotential M lam r) ^ 2 -
      fSchwarzschild M r * deriv (cdSuperpotential M lam) r + cdBeta M lam := by
  have hang : l * (l + 1) = 2 * (lam + 1) := by rw [hlam, zerilliLambda_identity]
  rw [(hasDerivAt_cdSuperpotential hr hd).deriv, reggeWheeler_axial_factorization, hang]
  unfold cdSuperpotential cdSuperpotentialDeriv cdBeta fSchwarzschild
  generalize he : lam * r + 3 * M = d at hd ⊢
  field_simp
  rw [← he]
  ring

theorem darboux_difference {M r l : ℝ} (hM : M ≠ 0) (hr : r ≠ 0)
    (hd : zerilliLambda l * r + 3 * M ≠ 0) :
    zerilliPotential M r (zerilliLambda l) - reggeWheelerPotential M r l 2 =
      2 * fSchwarzschild M r * deriv (cdSuperpotential M (zerilliLambda l)) r := by
  rw [zerilli_darboux hM hr hd, reggeWheeler_darboux hM hr hd rfl]
  ring

/-! ## The photon sphere -/

/-- The null effective potential per unit squared angular momentum. -/
def nullEffectivePotential (M r : ℝ) : ℝ := (1 - 2 * M / r) / r ^ 2

/-- The critical impact parameter at the photon sphere. -/
def criticalImpactParam (M : ℝ) : ℝ := 3 * Real.sqrt 3 * M

theorem photonSphere_gap {M r : ℝ} (hM : M ≠ 0) (hr : r ≠ 0) :
    1 / (27 * M ^ 2) - nullEffectivePotential M r =
      (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by
  unfold nullEffectivePotential
  field_simp
  ring

theorem nullEffectivePotential_photonSphere {M : ℝ} (hM : 0 < M) :
    nullEffectivePotential M (3 * M) = 1 / (27 * M ^ 2) := by
  symm
  apply sub_eq_zero.mp
  simpa using photonSphere_gap hM.ne' (show 3 * M ≠ 0 by positivity)

theorem criticalImpactParam_inv_sq (M : ℝ) :
    1 / (criticalImpactParam M) ^ 2 = 1 / (27 * M ^ 2) := by
  simp only [criticalImpactParam, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem nullEffectivePotential_le {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    nullEffectivePotential M r ≤ 1 / (27 * M ^ 2) := by
  apply sub_nonneg.mp
  rw [photonSphere_gap hM.ne' hr.ne']
  positivity

theorem nullEffectivePotential_eq_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    nullEffectivePotential M r = 1 / (27 * M ^ 2) ↔ r = 3 * M := by
  constructor
  · intro heq
    by_contra hne
    have hs : 0 < (r - 3 * M) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hgap := photonSphere_gap hM.ne' hr.ne'
    rw [heq, sub_self] at hgap
    have hpos : 0 < (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by positivity
    exact hpos.ne' hgap.symm
  · rintro rfl
    exact nullEffectivePotential_photonSphere hM

theorem nullEffectivePotential_lt_photonSphere {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hne : r ≠ 3 * M) : nullEffectivePotential M r < nullEffectivePotential M (3 * M) := by
  rw [nullEffectivePotential_photonSphere hM]
  exact lt_of_le_of_ne (nullEffectivePotential_le hM hr)
    (fun h => hne ((nullEffectivePotential_eq_iff hM hr).mp h))

theorem hasDerivAt_nullEffectivePotential {M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (nullEffectivePotential M) (2 * (3 * M - r) / r ^ 4) r := by
  have hx := hasDerivAt_id r
  have hf := hasDerivAt_fSchwarzschild (M := M) hr
  apply (hf.div (hx.pow 2) (pow_ne_zero 2 hr)).congr_deriv
  dsimp [fSchwarzschild]
  field_simp
  ring

theorem deriv_nullEffectivePotential_photonSphere {M : ℝ} (hM : 0 < M) :
    deriv (nullEffectivePotential M) (3 * M) = 0 := by
  rw [(hasDerivAt_nullEffectivePotential (show 3 * M ≠ 0 by positivity)).deriv]
  simp

theorem deriv_nullEffectivePotential_pos {M r : ℝ} (hr : 0 < r) (h : r < 3 * M) :
    0 < deriv (nullEffectivePotential M) r := by
  rw [(hasDerivAt_nullEffectivePotential hr.ne').deriv]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (pow_pos hr _)

theorem deriv_nullEffectivePotential_neg {M r : ℝ} (hM : 0 < M) (h : 3 * M < r) :
    deriv (nullEffectivePotential M) r < 0 := by
  have hr : 0 < r := by linarith
  rw [(hasDerivAt_nullEffectivePotential hr.ne').deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h)) (pow_pos hr _)

theorem strictMonoOn_nullEffectivePotential (M : ℝ) :
    StrictMonoOn (nullEffectivePotential M) (Set.Ioo 0 (3 * M)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · exact fun _ hx => (hasDerivAt_nullEffectivePotential hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨h₀, h₃⟩ := interior_subset hx
    exact deriv_nullEffectivePotential_pos h₀ h₃

theorem strictAntiOn_nullEffectivePotential {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (nullEffectivePotential M) (Set.Ioi (3 * M)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro x hx
    have hx₀ : 0 < x := lt_trans (by positivity : 0 < 3 * M) hx
    exact (hasDerivAt_nullEffectivePotential hx₀.ne').continuousAt.continuousWithinAt
  · exact fun _ hx => deriv_nullEffectivePotential_neg hM (interior_subset hx)

theorem deriv2_nullEffectivePotential_photonSphere {M : ℝ} (hM : 0 < M) :
    deriv (deriv (nullEffectivePotential M)) (3 * M) = -2 / (81 * M ^ 4) := by
  have hr : 3 * M ≠ 0 := by positivity
  have hx := hasDerivAt_id (3 * M)
  have hnum := ((hasDerivAt_const (3 * M) (3 * M)).sub hx).const_mul 2
  have h := hnum.div (hx.pow 4) (pow_ne_zero 4 hr)
  have heq : deriv (nullEffectivePotential M) =ᶠ[nhds (3 * M)]
      (fun x => 2 * (3 * M - x) / x ^ 4) :=
    (eventually_ne_nhds hr).mono fun _ hx₀ => (hasDerivAt_nullEffectivePotential hx₀).deriv
  rw [(h.congr_of_eventuallyEq heq).deriv]
  dsimp
  field_simp
  ring

theorem deriv2_nullEffectivePotential_photonSphere_neg {M : ℝ} (hM : 0 < M) :
    deriv (deriv (nullEffectivePotential M)) (3 * M) < 0 := by
  rw [deriv2_nullEffectivePotential_photonSphere hM]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-! ## Timelike circular orbits and the ISCO -/

/-- The timelike `E^2` effective potential at fixed angular momentum `L` (so `8/9` is `E^2` at the ISCO). -/
def timelikeEffectivePotential (M L r : ℝ) : ℝ := (1 - 2 * M / r) * (1 + L ^ 2 / r ^ 2)

/-- The first radial derivative at fixed angular momentum. -/
def timelikeEffectivePotentialDeriv (M L r : ℝ) : ℝ :=
  2 * (M * r ^ 2 - L ^ 2 * r + 3 * M * L ^ 2) / r ^ 4

/-- The second radial derivative at fixed angular momentum. -/
def timelikeEffectivePotentialDeriv2 (M L r : ℝ) : ℝ :=
  2 * (-2 * M * r ^ 2 + 3 * L ^ 2 * r - 12 * M * L ^ 2) / r ^ 5

/-- The squared angular momentum required for a circular orbit of radius `r`. -/
def circularOrbitAngMomSq (M r : ℝ) : ℝ := M * r ^ 2 / (r - 3 * M)

theorem hasDerivAt_timelikeEffectivePotential {M L r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (timelikeEffectivePotential M L) (timelikeEffectivePotentialDeriv M L r) r := by
  have hx := hasDerivAt_id r
  have hf := hasDerivAt_fSchwarzschild (M := M) hr
  have hg := (hasDerivAt_const r (1 : ℝ)).add
    ((hasDerivAt_const r (L ^ 2)).div (hx.pow 2) (pow_ne_zero 2 hr))
  apply (hf.mul hg).congr_deriv
  unfold timelikeEffectivePotentialDeriv
  dsimp [fSchwarzschild]
  field_simp
  ring

theorem hasDerivAt_timelikeEffectivePotentialDeriv {M L r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (timelikeEffectivePotentialDeriv M L) (timelikeEffectivePotentialDeriv2 M L r) r := by
  have hx := hasDerivAt_id r
  have hnum := ((((hx.pow 2).const_mul M).sub (hx.const_mul (L ^ 2))).add_const
    (3 * M * L ^ 2)).const_mul 2
  apply (hnum.div (hx.pow 4) (pow_ne_zero 4 hr)).congr_deriv
  unfold timelikeEffectivePotentialDeriv2
  dsimp
  field_simp
  ring

theorem hasDerivAt_deriv_timelikeEffectivePotential {M L r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (timelikeEffectivePotential M L)) (timelikeEffectivePotentialDeriv2 M L r) r :=
  (hasDerivAt_timelikeEffectivePotentialDeriv hr).congr_of_eventuallyEq
    ((eventually_ne_nhds hr).mono fun _ hx => (hasDerivAt_timelikeEffectivePotential hx).deriv)

theorem timelike_circular_iff {M L r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    deriv (timelikeEffectivePotential M L) r = 0 ↔ L ^ 2 = circularOrbitAngMomSq M r := by
  have hr₀ : 0 < r := by linarith
  have hd := (sub_pos.mpr hr).ne'
  rw [(hasDerivAt_timelikeEffectivePotential hr₀.ne').deriv]
  unfold timelikeEffectivePotentialDeriv circularOrbitAngMomSq
  rw [div_eq_iff (pow_ne_zero 4 hr₀.ne'), eq_div_iff hd]
  constructor <;> intro h <;> linarith

/-- Differentiate at fixed angular momentum before imposing the circular-orbit condition. -/
theorem timelike_deriv2_circular {M L r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (hL : L ^ 2 = circularOrbitAngMomSq M r) :
    deriv (deriv (timelikeEffectivePotential M L)) r =
      2 * M * (r - 6 * M) / (r ^ 3 * (r - 3 * M)) := by
  have hr₀ : 0 < r := by linarith
  have hd := (sub_pos.mpr hr).ne'
  rw [(hasDerivAt_deriv_timelikeEffectivePotential hr₀.ne').deriv]
  unfold timelikeEffectivePotentialDeriv2
  rw [hL]
  unfold circularOrbitAngMomSq
  generalize he : r - 3 * M = d at hd ⊢
  field_simp
  rw [← he]
  ring

theorem timelike_stable_iff {M L r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (hL : L ^ 2 = circularOrbitAngMomSq M r) :
    0 < deriv (deriv (timelikeEffectivePotential M L)) r ↔ 6 * M < r := by
  have hr₀ : 0 < r := by linarith
  have hd := mul_pos (pow_pos hr₀ 3) (sub_pos.mpr hr)
  rw [timelike_deriv2_circular hM hr hL, lt_div_iff₀ hd, zero_mul,
    mul_pos_iff_of_pos_left (by positivity : 0 < 2 * M), sub_pos]

theorem timelike_marginal_iff {M L r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (hL : L ^ 2 = circularOrbitAngMomSq M r) :
    deriv (deriv (timelikeEffectivePotential M L)) r = 0 ↔ r = 6 * M := by
  have hr₀ : 0 < r := by linarith
  have hd := mul_pos (pow_pos hr₀ 3) (sub_pos.mpr hr)
  rw [timelike_deriv2_circular hM hr hL, div_eq_iff hd.ne', zero_mul]
  simp [hM.ne', sub_eq_zero]

theorem timelike_unstable_iff {M L r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (hL : L ^ 2 = circularOrbitAngMomSq M r) :
    deriv (deriv (timelikeEffectivePotential M L)) r < 0 ↔ r < 6 * M := by
  have hr₀ : 0 < r := by linarith
  have hd := mul_pos (pow_pos hr₀ 3) (sub_pos.mpr hr)
  have hp : 0 < 2 * M := by positivity
  rw [timelike_deriv2_circular hM hr hL, div_lt_iff₀ hd, zero_mul, mul_neg_iff]
  simp [hp, hp.not_gt, sub_neg]

theorem circularOrbitAngMomSq_isco {M : ℝ} (hM : 0 < M) :
    circularOrbitAngMomSq M (6 * M) = 12 * M ^ 2 := by
  unfold circularOrbitAngMomSq
  apply (div_eq_iff (by linarith : 6 * M - 3 * M ≠ 0)).mpr
  ring

/-- The angular-momentum excess is a square times `M / (r - 3 * M)` outside the photon sphere (nonnegative for `0 < M`). -/
theorem circularOrbitAngMomSq_gap {M r : ℝ} (hr : 3 * M < r) :
    circularOrbitAngMomSq M r - 12 * M ^ 2 = M * (r - 6 * M) ^ 2 / (r - 3 * M) := by
  have hd := (sub_pos.mpr hr).ne'
  unfold circularOrbitAngMomSq
  generalize he : r - 3 * M = d at hd ⊢
  field_simp
  rw [← he]
  ring

theorem circularOrbitAngMomSq_lower_bound {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    12 * M ^ 2 ≤ circularOrbitAngMomSq M r := by
  apply sub_nonneg.mp
  rw [circularOrbitAngMomSq_gap hr]
  exact div_nonneg (mul_nonneg hM.le (sq_nonneg _)) (sub_pos.mpr hr).le

theorem circularOrbitAngMomSq_eq_iff {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    circularOrbitAngMomSq M r = 12 * M ^ 2 ↔ r = 6 * M := by
  rw [← sub_eq_zero, circularOrbitAngMomSq_gap hr, div_eq_iff (sub_pos.mpr hr).ne', zero_mul]
  simp [hM.ne', sub_eq_zero]

theorem timelike_isco_cubic {M L r : ℝ} (hr : r ≠ 0) (hL : L ^ 2 = 12 * M ^ 2) :
    timelikeEffectivePotential M L r - 8 / 9 = (r - 6 * M) ^ 3 / (9 * r ^ 3) := by
  unfold timelikeEffectivePotential
  rw [hL]
  field_simp
  ring

theorem timelike_isco_energy {M L : ℝ} (hM : 0 < M) (hL : L ^ 2 = 12 * M ^ 2) :
    timelikeEffectivePotential M L (6 * M) = 8 / 9 := by
  have h := timelike_isco_cubic (show 6 * M ≠ 0 by positivity) hL
  exact sub_eq_zero.mp (by simpa using h)

end

end BlackHolePotentialsCore
