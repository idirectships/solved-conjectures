import Mathlib

/-!
# Kerr Ergosphere, Christodoulou–Ruffini Mass Formula, and Extremal Shadow Limits

Formalization of core algebraic and analytic properties of the Kerr spacetime in
geometrized units ($G = c = 1$) and Lorentzian signature `(-,+,+,+)`:

- Outer and inner horizons `rPlus`, `rMinus`, outer ergosurface (static limit) `rErgo`,
  and the sign of Boyer–Lindquist `g_tt` on the outer ergosphere.
- Christodoulou's irreducible mass `irreducibleMass`, outer-horizon area `16π M_irr²`, the
  Christodoulou–Ruffini mass-energy formula, and the reversible rotational energy extraction
  fraction `extractableEnergyFraction` with ceiling `1 - 1 / √2 ∈ (29.28%, 29.29%)`.
- Bardeen's spherical photon orbit impact parameters `xi` and `eta`, the double-root Carter
  potential conditions, the Schwarzschild limit at `r = 3M`, and the extremal (`a = M`)
  near-horizon (NHEK) limits `xi → 2M`, `eta → 3M²` as `r → M⁺`.

Scope & Conventions: Physical subextremal Kerr black holes satisfy `M > 0` and `a² ≤ M²`.
Outside this regime (or at removable singularities such as `a = 0` or `r = M`), Lean's total
`Real.sqrt` and division-by-zero conventions apply without physical meaning. Horizon and
ergosphere results address the outer horizon (`rPlus`) and outer ergosphere (`rPlus < r < rErgo`);
shadow results are formulated in terms of Bardeen's impact parameters `(ξ, η)` and scoped to an
equatorial observer (`θ₀ = π/2`, where screen coordinates satisfy `α = -ξ` and `|β| = √η`).

References:
- R. Penrose, *Gravitational collapse: the role of general relativity*, Riv. Nuovo Cim. 1 (1969).
- D. Christodoulou, *Reversible and irreversible transformations in black-hole physics*,
  Phys. Rev. Lett. 25 (1970), 1596–1597.
- D. Christodoulou and R. Ruffini, *Reversible transformations of a charged black hole*,
  Phys. Rev. D 4 (1971), 3552–3555.
- J. M. Bardeen, *Timelike and null geodesics in the Kerr metric*, in *Black Holes*
  (Les Houches 1972), Gordon & Breach (1973).
-/

namespace KerrShadowPenroseCore

noncomputable section

/-! ## Horizons, the outer static limit, and the sign of the stationary metric component -/

/-- Boyer–Lindquist radius of the outer Kerr horizon. -/
def rPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Boyer–Lindquist radius of the inner Kerr horizon. -/
def rMinus (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)

/-- Radius of the outer static limit (outer ergosurface) at colatitude `θ`; physically
meaningful in the subextremal regime `a² ≤ M²`. -/
def rErgo (M a θ : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2 * (Real.cos θ) ^ 2)

/-- The Boyer–Lindquist function Σ. -/
def kerrSigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * (Real.cos θ) ^ 2

/-- Squared norm of the stationary Killing field in signature `(-,+,+,+)`. -/
def g_tt (M a r θ : ℝ) : ℝ := -(1 - 2 * M * r / kerrSigma a r θ)

variable {M a r θ : ℝ}

/-- The inner horizon radius never exceeds the outer horizon radius. -/
theorem rMinus_le_rPlus (M a : ℝ) : rMinus M a ≤ rPlus M a := by
  unfold rMinus rPlus
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

private theorem staticTerm_le (a θ : ℝ) : a ^ 2 * (Real.cos θ) ^ 2 ≤ a ^ 2 := by
  simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (x := θ)) (sq_nonneg a)

theorem rPlus_le_rErgo (M a θ : ℝ) : rPlus M a ≤ rErgo M a θ :=
  add_le_add_right (Real.sqrt_le_sqrt (sub_le_sub_left (staticTerm_le a θ) (M ^ 2))) M

theorem rErgo_le_two_mul (hM : 0 ≤ M) (a θ : ℝ) : rErgo M a θ ≤ 2 * M := by
  have h := Real.sqrt_le_sqrt
    (sub_le_self (M ^ 2) (mul_nonneg (sq_nonneg a) (sq_nonneg (Real.cos θ))))
  rw [Real.sqrt_sq hM] at h
  unfold rErgo
  linarith

theorem rErgo_eq_rPlus_of_cos_sq (hθ : (Real.cos θ) ^ 2 = 1) :
    rErgo M a θ = rPlus M a := by simp [rErgo, rPlus, hθ]

theorem rErgo_zero (M a : ℝ) : rErgo M a 0 = rPlus M a :=
  rErgo_eq_rPlus_of_cos_sq (by simp)

theorem rErgo_pi (M a : ℝ) : rErgo M a Real.pi = rPlus M a :=
  rErgo_eq_rPlus_of_cos_sq (by simp)

theorem rErgo_eq_two_mul_of_cos_eq_zero (hM : 0 ≤ M) (hθ : Real.cos θ = 0) :
    rErgo M a θ = 2 * M := by simp [rErgo, hθ, Real.sqrt_sq hM, two_mul]

theorem rErgo_pi_div_two (hM : 0 ≤ M) (a : ℝ) : rErgo M a (Real.pi / 2) = 2 * M :=
  rErgo_eq_two_mul_of_cos_eq_zero hM Real.cos_pi_div_two

/-- Nonzero spin separates the two surfaces at every nonpolar latitude. -/
theorem rPlus_lt_rErgo (hsub : a ^ 2 ≤ M ^ 2) (ha : a ≠ 0) (hθ : Real.sin θ ≠ 0) :
    rPlus M a < rErgo M a θ := by
  have hc : (Real.cos θ) ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hθ]
  have h := mul_lt_mul_of_pos_left hc (sq_pos_of_ne_zero ha)
  exact add_lt_add_right (Real.sqrt_lt_sqrt (sub_nonneg.mpr hsub) (by linarith)) M

private theorem staticRoot_sq (hsub : a ^ 2 ≤ M ^ 2) :
    (rErgo M a θ - M) ^ 2 = M ^ 2 - a ^ 2 * (Real.cos θ) ^ 2 := by
  simpa [rErgo] using Real.sq_sqrt (sub_nonneg.mpr ((staticTerm_le a θ).trans hsub))

private theorem mass_le_static (M a θ : ℝ) : M ≤ rErgo M a θ :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

private theorem sigma_pos (a θ : ℝ) (hr : 0 < r) : 0 < kerrSigma a r θ := by
  unfold kerrSigma
  positivity

theorem g_tt_at_static_limit (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2) :
    g_tt M a (rErgo M a θ) θ = 0 := by
  have hSigma := sigma_pos a θ (hM.trans_le (mass_le_static M a θ))
  have heq : 2 * M * rErgo M a θ = kerrSigma a (rErgo M a θ) θ := by
    unfold kerrSigma
    nlinarith only [staticRoot_sq (θ := θ) hsub]
  simp [g_tt, heq, hSigma.ne']

theorem g_tt_pos_inside (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2)
    (hr : rPlus M a < r ∧ r < rErgo M a θ) : 0 < g_tt M a r θ := by
  have hMr : M < r := lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hr.1
  have hs := (sq_lt_sq₀ (sub_nonneg.mpr hMr.le)
    (sub_nonneg.mpr (mass_le_static M a θ))).2 (sub_lt_sub_right hr.2 M)
  have hSigma := sigma_pos a θ (hM.trans hMr)
  unfold g_tt
  rw [neg_pos, sub_neg, one_lt_div hSigma]
  unfold kerrSigma
  nlinarith only [hs, staticRoot_sq (θ := θ) hsub]

theorem g_tt_neg_outside (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2)
    (hr : rErgo M a θ < r) : g_tt M a r θ < 0 := by
  have hMe := mass_le_static M a θ
  have hs := (sq_lt_sq₀ (sub_nonneg.mpr hMe) (sub_nonneg.mpr (hMe.trans hr.le))).2
    (sub_lt_sub_right hr M)
  have hSigma := sigma_pos a θ ((hM.trans_le hMe).trans hr)
  unfold g_tt
  rw [neg_lt_zero, sub_pos, div_lt_one hSigma]
  unfold kerrSigma
  nlinarith only [hs, staticRoot_sq (θ := θ) hsub]

/-! ## Irreducible mass, horizon area, and extractable energy -/

/-- Christodoulou's irreducible mass (`M_irr² = M * rPlus / 2`; Christodoulou 1970). -/
def irreducibleMass (M a : ℝ) : ℝ :=
  Real.sqrt ((M ^ 2 + M * Real.sqrt (M ^ 2 - a ^ 2)) / 2)

/-- Area of a spatial section of the outer horizon. -/
def horizonArea (M a : ℝ) : ℝ := 4 * Real.pi * ((rPlus M a) ^ 2 + a ^ 2)

theorem two_mul_irreducibleMass_sq (hM : 0 ≤ M) (a : ℝ) :
    2 * (irreducibleMass M a) ^ 2 = M * rPlus M a := by
  unfold irreducibleMass rPlus
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem horizon_quadratic (hsub : a ^ 2 ≤ M ^ 2) :
    (rPlus M a) ^ 2 + a ^ 2 = 2 * M * rPlus M a := by
  unfold rPlus
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hsub)]

theorem horizonArea_eq (hM : 0 ≤ M) (hsub : a ^ 2 ≤ M ^ 2) :
    horizonArea M a = 16 * Real.pi * (irreducibleMass M a) ^ 2 := by
  unfold horizonArea
  rw [horizon_quadratic hsub, mul_assoc 2 M, ← two_mul_irreducibleMass_sq hM]
  ring

/-- Christodoulou–Ruffini (1971) mass-energy formula in geometrized units (`G = c = 1`)
with angular momentum `J = M * a`. -/
theorem christodoulou_ruffini (hM : 0 < M) (hsub : a ^ 2 ≤ M ^ 2) :
    M ^ 2 = (irreducibleMass M a) ^ 2 + (M * a) ^ 2 / (4 * (irreducibleMass M a) ^ 2) := by
  have hr : 0 < rPlus M a := add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)
  have hmass := two_mul_irreducibleMass_sq hM.le a
  have hpos : 0 < 4 * (irreducibleMass M a) ^ 2 := by linarith [mul_pos hM hr]
  apply (sub_eq_iff_eq_add').mp
  apply (eq_div_iff hpos.ne').2
  calc
    (M ^ 2 - (irreducibleMass M a) ^ 2) * (4 * (irreducibleMass M a) ^ 2) =
        2 * M ^ 2 * (2 * (irreducibleMass M a) ^ 2) - (2 * (irreducibleMass M a) ^ 2) ^ 2 := by ring
    _ = (M * a) ^ 2 := by
      rw [hmass]
      linear_combination -(M ^ 2) * horizon_quadratic hsub

theorem div_sqrt_two_le_irreducibleMass (hM : 0 ≤ M) (a : ℝ) :
    M / Real.sqrt 2 ≤ irreducibleMass M a := by
  calc
    M / Real.sqrt 2 = Real.sqrt (M ^ 2 / 2) := by rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM]
    _ ≤ irreducibleMass M a := by
      apply Real.sqrt_le_sqrt
      linarith only [mul_nonneg hM (Real.sqrt_nonneg (M ^ 2 - a ^ 2))]

theorem irreducibleMass_le (hM : 0 ≤ M) (a : ℝ) : irreducibleMass M a ≤ M := by
  have hs := Real.sqrt_le_sqrt (sub_le_self (M ^ 2) (sq_nonneg a))
  rw [Real.sqrt_sq hM] at hs
  calc
    irreducibleMass M a ≤ Real.sqrt (M ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_le_mul_of_nonneg_left hs hM]
    _ = M := Real.sqrt_sq hM

theorem irreducibleMass_zero (hM : 0 ≤ M) : irreducibleMass M 0 = M := by
  have h : (M ^ 2 + M * M) / 2 = M ^ 2 := by ring
  simp [irreducibleMass, Real.sqrt_sq hM, h]

theorem irreducibleMass_extremal (hM : 0 ≤ M) (hext : |a| = M) :
    irreducibleMass M a = M / Real.sqrt 2 := by
  have hsq : a ^ 2 = M ^ 2 := by rw [← hext, sq_abs]
  simp [irreducibleMass, hsq, Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM]

/-- Christodoulou–Ruffini maximum extractable rotational energy fraction `1 - M_irr / M`
of the black hole's total mass-energy recoverable by reversible spin-down (Christodoulou 1970;
ceiling `1 - 1/√2 ≈ 29.29%` at extremality). Note: this is the global extractable mass
fraction, distinct from the single-decay Penrose process efficiency ceiling
`(√2 - 1)/2 ≈ 20.7%` (Wald 1974). -/
def extractableEnergyFraction (M a : ℝ) : ℝ := 1 - irreducibleMass M a / M

theorem extractableEnergyFraction_nonneg (hM : 0 < M) (a : ℝ) :
    0 ≤ extractableEnergyFraction M a :=
  sub_nonneg.mpr ((div_le_one hM).2 (irreducibleMass_le hM.le a))

theorem extractableEnergyFraction_le (hM : 0 < M) (a : ℝ) :
    extractableEnergyFraction M a ≤ 1 - 1 / Real.sqrt 2 := by
  apply sub_le_sub_left
  apply (le_div_iff₀ hM).2
  simpa [div_eq_mul_inv, mul_comm] using div_sqrt_two_le_irreducibleMass hM.le a

theorem extractableEnergyFraction_zero (hM : 0 < M) : extractableEnergyFraction M 0 = 0 := by
  simp [extractableEnergyFraction, irreducibleMass_zero hM.le, hM.ne']

theorem extractableEnergyFraction_extremal (hM : 0 < M) (hext : |a| = M) :
    extractableEnergyFraction M a = 1 - 1 / Real.sqrt 2 := by
  rw [extractableEnergyFraction, irreducibleMass_extremal hM.le hext]
  congr 1
  field_simp

/-- Rational bounds enclosing the maximum reversible extraction fraction. -/
theorem extractableEnergyFraction_ceiling_tight :
    2928 / 10000 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 2929 / 10000 := by
  have h : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h]
  constructor
  · have hu : Real.sqrt 2 < 14144 / 10000 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1 (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    linarith
  · have hl : 14142 / 10000 < Real.sqrt 2 :=
      (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1 (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    linarith

/-- Coarse rational bounds on the maximum reversible extraction fraction (`29% < 1 - 1/√2 < 30%`). -/
theorem extractableEnergyFraction_ceiling :
    29 / 100 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 30 / 100 := by
  obtain ⟨hl, hu⟩ := extractableEnergyFraction_ceiling_tight
  constructor <;> linarith

/-! ## Spherical photon orbits and the shadow impact parameters -/

/-- Bardeen (1973) axial impact parameter `ξ = L_z / E` along the spherical photon-orbit
family (meaningful for `a ≠ 0`, `r ≠ M`). -/
def xi (M a r : ℝ) : ℝ :=
  -(r ^ 2 * (r - 3 * M) + a ^ 2 * (r + M)) / (a * (r - M))

/-- Bardeen (1973) Carter impact parameter `η = Q / E²` along the spherical photon-orbit
family (meaningful for `a ≠ 0`, `r ≠ M`). -/
def eta (M a r : ℝ) : ℝ :=
  r ^ 3 * (4 * a ^ 2 * M - r * (r - 3 * M) ^ 2) / (a ^ 2 * (r - M) ^ 2)

/-- Carter radial potential for a null geodesic with energy normalized to one. -/
def radialPotential (M a ξ η r : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2 - a * ξ) ^ 2 - (r ^ 2 - 2 * M * r + a ^ 2) * (η + (ξ - a) ^ 2)

/-- Radial derivative taken with the impact parameters held fixed. -/
def radialPotentialDeriv (M a ξ η r : ℝ) : ℝ :=
  4 * r * (r ^ 2 + a ^ 2 - a * ξ) - 2 * (r - M) * (η + (ξ - a) ^ 2)

theorem hasDerivAt_radialPotential (M a ξ η r : ℝ) :
    HasDerivAt (radialPotential M a ξ η) (radialPotentialDeriv M a ξ η r) r := by
  have hP := (((hasDerivAt_pow 2 r).add_const (a ^ 2)).sub_const (a * ξ)).fun_pow 2
  have hΔ := ((hasDerivAt_pow 2 r).sub ((hasDerivAt_id r).const_mul (2 * M))).add_const (a ^ 2)
  convert hP.sub (hΔ.mul_const (η + (ξ - a) ^ 2)) using 1
  · rfl
  · unfold radialPotentialDeriv
    dsimp
    ring

/-- Bardeen's parametrization `(xi M a r, eta M a r)` satisfies the double-root conditions
`R(r) = 0` and `R'(r) = 0` for the Carter radial potential. -/
theorem spherical_orbit_conditions (ha : a ≠ 0) (hr : r ≠ M) :
    radialPotential M a (xi M a r) (eta M a r) r = 0 ∧
    radialPotentialDeriv M a (xi M a r) (eta M a r) r = 0 := by
  unfold radialPotential radialPotentialDeriv xi eta
  constructor <;> field_simp [ha, sub_ne_zero.mpr hr] <;> ring

theorem eta_nonneg_iff (hr : 0 < r) (ha : a ≠ 0) (hrM : r ≠ M) :
    0 ≤ eta M a r ↔ r * (r - 3 * M) ^ 2 ≤ 4 * a ^ 2 * M := by
  have hd := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero (sub_ne_zero.mpr hrM))
  rw [eta, le_div_iff₀ hd, zero_mul, mul_nonneg_iff_of_pos_left (pow_pos hr 3), sub_nonneg]

theorem eta_eq_zero_iff (hr : 0 < r) (ha : a ≠ 0) (hrM : r ≠ M) :
    eta M a r = 0 ↔ r * (r - 3 * M) ^ 2 = 4 * a ^ 2 * M := by
  have hd := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero (sub_ne_zero.mpr hrM))
  rw [eta, div_eq_iff hd.ne', zero_mul, mul_eq_zero, sub_eq_zero]
  simp [hr.ne', eq_comm]

/-- `xi` vanishes precisely at roots of `r^3 - 3*M*r^2 + a^2*r + a^2*M` (the polar
spherical photon-orbit radius). -/
theorem xi_eq_zero_iff (ha : a ≠ 0) (hr : r ≠ M) :
    xi M a r = 0 ↔ r ^ 3 - 3 * M * r ^ 2 + a ^ 2 * r + a ^ 2 * M = 0 := by
  rw [xi, div_eq_iff (mul_ne_zero ha (sub_ne_zero.mpr hr)), zero_mul, neg_eq_zero]
  ring_nf

theorem xi_three_mul (hM : M ≠ 0) (ha : a ≠ 0) : xi M a (3 * M) = -2 * a := by
  have hd : 3 * M - M ≠ 0 := by simpa [show 3 * M - M = 2 * M by ring] using hM
  unfold xi
  field_simp [ha, hd]
  ring

theorem eta_three_mul (hM : M ≠ 0) (ha : a ≠ 0) : eta M a (3 * M) = 27 * M ^ 2 := by
  have hd : 3 * M - M ≠ 0 := by simpa [show 3 * M - M = 2 * M by ring] using hM
  unfold eta
  field_simp [ha, hd]
  ring

/-- Squared equatorial-observer screen radius `α² + β² = ξ² + η` evaluated at `r = 3M`. -/
theorem shadow_radius_sq_three_mul (hM : M ≠ 0) (ha : a ≠ 0) :
    (xi M a (3 * M)) ^ 2 + eta M a (3 * M) = 27 * M ^ 2 + 4 * a ^ 2 := by
  rw [xi_three_mul hM ha, eta_three_mul hM ha]
  ring

/-- The squared shadow radius at `r = 3M` has a removable singularity in the spin. -/
theorem schwarzschild_shadow_limit (M : ℝ) :
    Filter.Tendsto (fun a => (xi M a (3 * M)) ^ 2 + eta M a (3 * M))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (27 * M ^ 2)) := by
  by_cases hM : M = 0
  · subst M
    simp [xi, eta]
  have hc : Continuous (fun a : ℝ => 27 * M ^ 2 + 4 * a ^ 2) := by fun_prop
  apply Filter.Tendsto.congr' _ (by simpa using hc.continuousWithinAt.tendsto (x := 0))
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (shadow_radius_sq_three_mul hM ha).symm

/-- Arithmetic identity rewriting the Schwarzschild critical value `27 * M^2` as `(3√3 M)^2`. -/
theorem schwarzschild_shadow_radius_sq (M : ℝ) : 27 * M ^ 2 = (3 * Real.sqrt 3 * M) ^ 2 := by
  linear_combination -9 * M ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-! ## Extremal shadow and its near-horizon edge -/

/-- After cancellation, the axial parameter extends polynomially in the radius. -/
theorem xi_extremal (hM : M ≠ 0) (hr : r ≠ M) :
    xi M M r = 2 * M - (r - M) ^ 2 / M := by
  unfold xi
  field_simp [hM, sub_ne_zero.mpr hr]
  ring

theorem eta_extremal (hM : M ≠ 0) (hr : r ≠ M) :
    eta M M r = r ^ 3 * (4 * M - r) / M ^ 2 := by
  unfold eta
  field_simp [hM, sub_ne_zero.mpr hr]
  ring

theorem eta_extremal_nonneg_iff (hM : 0 < M) (hr : M < r) :
    0 ≤ eta M M r ↔ r ≤ 4 * M := by
  rw [eta_extremal hM.ne' hr.ne', le_div_iff₀ (pow_pos hM 2), zero_mul,
    mul_nonneg_iff_of_pos_left (pow_pos (hM.trans hr) 3), sub_nonneg]

theorem xi_extremal_four_mul (hM : M ≠ 0) : xi M M (4 * M) = -7 * M := by
  have hr : 4 * M ≠ M := fun h => hM (by linarith)
  rw [xi_extremal hM hr]
  field_simp
  ring

theorem eta_extremal_four_mul (hM : M ≠ 0) : eta M M (4 * M) = 0 := by
  have hr : 4 * M ≠ M := fun h => hM (by linarith)
  simp [eta_extremal hM hr]

/-- Right-hand limit of the axial impact parameter `xi` (equatorial screen coordinate
`α = -xi`) at the extremal horizon `r → M⁺`. -/
theorem xi_nhek_limit (M : ℝ) :
    Filter.Tendsto (fun r => xi M M r) (nhdsWithin M (Set.Ioi M)) (nhds (2 * M)) := by
  by_cases hM : M = 0
  · subst M
    simp [xi]
  have hc : Continuous (fun r : ℝ => 2 * M - (r - M) ^ 2 / M) := by fun_prop
  apply Filter.Tendsto.congr' _ (by simpa using hc.continuousWithinAt.tendsto (x := M))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (xi_extremal hM (ne_of_gt hr)).symm

/-- Right-hand limit of the Carter parameter at the extremal horizon. -/
theorem eta_nhek_limit (M : ℝ) :
    Filter.Tendsto (fun r => eta M M r) (nhdsWithin M (Set.Ioi M)) (nhds (3 * M ^ 2)) := by
  by_cases hM : M = 0
  · subst M
    simp [eta]
  have hc : Continuous (fun r : ℝ => r ^ 3 * (4 * M - r) / M ^ 2) := by fun_prop
  have he : M ^ 3 * (4 * M - M) / M ^ 2 = 3 * M ^ 2 := by field_simp; ring
  apply Filter.Tendsto.congr' _ (by simpa only [he] using hc.continuousWithinAt.tendsto (x := M))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (eta_extremal hM (ne_of_gt hr)).symm

theorem xi_extremal_bounds (hM : 0 < M) (hr : M < r) (hu : r ≤ 4 * M) :
    -7 * M ≤ xi M M r ∧ xi M M r < 2 * M := by
  rw [xi_extremal hM.ne' hr.ne']
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr hr.le) (by positivity : 0 ≤ 3 * M)).2
    (by linarith : r - M ≤ 3 * M)
  constructor
  · rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ hM]
    nlinarith only [hsq]
  · exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne')) hM)

/-- Arithmetic helper for the equatorial extremal shadow width `2M - (-7M) = 9M`,
corresponding to `xi ∈ [-7M, 2M)` from `xi_extremal_bounds` (with endpoints
`xi_extremal_four_mul` and `xi_nhek_limit`). -/
theorem extremal_shadow_width (M : ℝ) : 2 * M - (-7 * M) = 9 * M := by ring

private theorem nhek_half_height (hM : 0 ≤ M) : Real.sqrt (3 * M ^ 2) = Real.sqrt 3 * M := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hM]

/-- Arithmetic helper for the equatorial NHEK vertical edge height `2√(3M²) = 2√3 M`
at the endpoint limit `η → 3M²` (`eta_nhek_limit`), assuming the NHEK segment spans
`η ∈ [0, 3M²]`. -/
theorem nhek_edge_height (hM : 0 ≤ M) :
    2 * Real.sqrt (3 * M ^ 2) = 2 * Real.sqrt 3 * M := by rw [nhek_half_height hM, mul_assoc]

/-- Arithmetic helper bounding the equatorial screen ordinate `√η ≤ √3 M` on `η ∈ [0, 3M²]`. -/
theorem nhek_ordinate_le (hM : 0 ≤ M) {η : ℝ} (hη : η ∈ Set.Icc 0 (3 * M ^ 2)) :
    Real.sqrt η ≤ Real.sqrt 3 * M := (Real.sqrt_le_sqrt hη.2).trans_eq (nhek_half_height hM)

end

end KerrShadowPenroseCore
