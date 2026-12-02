import Mathlib

/-!
# Algebraic equatorial circular-orbit formulas for Kerr (BPT 1972)

This file formalizes the algebraic horizon, circular-orbit specific energy and
angular momentum, photon-orbit cubic, ISCO polynomial, and radiative-efficiency
identities of Bardeen, Press, and Teukolsky (1972), using geometric units
(`G = c = 1`) where radii `r` and the spin parameter `a` have the same units as
the mass `M`, with `a ≥ 0`, specific energy `E` and angular momentum `L` per
unit rest mass, and branch parameter `σ = +1` for prograde motion and `σ = -1`
for retrograde motion.

## Scope and limitations

- The formulas `kerrDelta`, `rPlus`, `rMinus`, `orbitDenomPoly`,
  `circularEnergy`, `circularAngMom`, `photonCubic`, `iscoPoly`, and
  `radiativeEfficiency` are defined directly from Bardeen, Press, and Teukolsky
  (1972); this file does not derive them from the Kerr metric or geodesic
  equations, nor does it formalize radial stability (`∂²V_eff/∂r² = 0`).
- Root existence and ordering bounds are proved for `orbitDenomPoly` and
  `iscoPoly`, without proving root uniqueness or the full exterior ordering
  `r_+ < r_ph < r_ISCO`.
- Because `Real.sqrt` and division in Lean are totalized (`Real.sqrt x = 0` for
  `x ≤ 0`, `x / 0 = 0`), the horizon functions are physically meaningful for
  `M > 0` and `|a| ≤ M`, and `circularEnergy` / `circularAngMom` are physically
  meaningful for `M > 0`, `0 ≤ a ≤ M`, and `r` strictly outside the
  corresponding exterior photon orbit (`r > r_ph ≥ r_+`, where
  `orbitDenomPoly M a σ r > 0`; stability additionally requires `r ≥ r_ISCO`).
  In particular, at the extremal prograde ISCO (`a = M`, `r = M`),
  `circularEnergy M M 1 M` takes the junk value `0 / 0 = 0`; the value
  `1 / √3` is established here as the right-hand limit `r → M⁺` along the
  extremal (`a = M`) circular-orbit family (`extremal_prograde_energy_tendsto`),
  as opposed to the subextremal spin limit `a → M⁻` along `r_ISCO(a)`.
-/

namespace KerrGeodesicISCOCore

noncomputable section

def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

def rPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

def rMinus (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)

theorem horizon_sum (M a : ℝ) : rPlus M a + rMinus M a = 2 * M := by
  unfold rPlus rMinus
  ring

theorem horizon_product {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    rPlus M a * rMinus M a = a ^ 2 := by
  unfold rPlus rMinus
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr h)]

theorem kerrDelta_factor {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) (r : ℝ) :
    kerrDelta M a r = (r - rPlus M a) * (r - rMinus M a) := by
  unfold kerrDelta
  linear_combination r * horizon_sum M a - horizon_product h

theorem kerrDelta_rPlus {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    kerrDelta M a (rPlus M a) = 0 := by
  rw [kerrDelta_factor h]
  simp

theorem kerrDelta_rMinus {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    kerrDelta M a (rMinus M a) = 0 := by
  rw [kerrDelta_factor h]
  simp

theorem kerrDelta_exterior_pos {M a r : ℝ} (h : a ^ 2 ≤ M ^ 2)
    (hr : rPlus M a < r) : 0 < kerrDelta M a r := by
  have horder : rMinus M a ≤ rPlus M a := by
    unfold rPlus rMinus
    linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  rw [kerrDelta_factor h]
  exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr (horder.trans_lt hr))

theorem subextremal_horizons {M a : ℝ} (h : |a| < M) :
    rMinus M a < M ∧ M < rPlus M a ∧ rMinus M a < rPlus M a := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hd : 0 < M ^ 2 - a ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hr) (show 0 < M + a by linarith)]
  have hs := Real.sqrt_pos.mpr hd
  unfold rMinus rPlus
  exact ⟨by linarith, by linarith, by linarith⟩

theorem rPlus_extremal (M : ℝ) : rPlus M M = M := by simp [rPlus]

theorem rMinus_extremal (M : ℝ) : rMinus M M = M := by simp [rMinus]

theorem extremal_horizons_coincide (M : ℝ) : rPlus M M = rMinus M M := by
  rw [rPlus_extremal, rMinus_extremal]

theorem kerrDelta_extremal (M r : ℝ) : kerrDelta M M r = (r - M) ^ 2 := by
  unfold kerrDelta
  ring

theorem extremal_of_abs_eq {M a : ℝ} (h : |a| = M) (r : ℝ) :
    rPlus M a = M ∧ rMinus M a = M ∧ kerrDelta M a r = (r - M) ^ 2 := by
  have hs : a ^ 2 = M ^ 2 := by rw [← h, sq_abs]
  refine ⟨?_, ?_, ?_⟩
  · simp [rPlus, hs]
  · simp [rMinus, hs]
  · rw [kerrDelta, hs]
    ring

def orbitDenomPoly (M a σ r : ℝ) : ℝ :=
  r ^ 2 - 3 * M * r + 2 * σ * a * Real.sqrt (M * r)

def circularEnergy (M a σ r : ℝ) : ℝ :=
  (r ^ 2 - 2 * M * r + σ * a * Real.sqrt (M * r)) /
    (r * Real.sqrt (orbitDenomPoly M a σ r))

def circularAngMom (M a σ r : ℝ) : ℝ :=
  σ * Real.sqrt (M * r) * (r ^ 2 - 2 * σ * a * Real.sqrt (M * r) + a ^ 2) /
    (r * Real.sqrt (orbitDenomPoly M a σ r))

theorem circular_denom_pos {M a σ r : ℝ} (hr : 0 < r)
    (hd : 0 < orbitDenomPoly M a σ r) :
    0 < r * Real.sqrt (orbitDenomPoly M a σ r) :=
  mul_pos hr (Real.sqrt_pos.mpr hd)

theorem circularEnergy_sq {M a σ r : ℝ} (hd : 0 ≤ orbitDenomPoly M a σ r) :
    circularEnergy M a σ r ^ 2 =
      (r ^ 2 - 2 * M * r + σ * a * Real.sqrt (M * r)) ^ 2 /
        (r ^ 2 * orbitDenomPoly M a σ r) := by
  rw [circularEnergy, div_pow, mul_pow, Real.sq_sqrt hd]

theorem circularAngMom_sq {M a σ r : ℝ} (hd : 0 ≤ orbitDenomPoly M a σ r) :
    circularAngMom M a σ r ^ 2 =
      (σ * Real.sqrt (M * r) * (r ^ 2 - 2 * σ * a * Real.sqrt (M * r) + a ^ 2)) ^ 2 /
        (r ^ 2 * orbitDenomPoly M a σ r) := by
  rw [circularAngMom, div_pow, mul_pow r, Real.sq_sqrt hd]

theorem circularAngMom_sq_of_branch {M a σ r : ℝ} (hσ : σ ^ 2 = 1) (hmr : 0 ≤ M * r)
    (hd : 0 ≤ orbitDenomPoly M a σ r) :
    circularAngMom M a σ r ^ 2 =
      (M * r) * (r ^ 2 - 2 * σ * a * Real.sqrt (M * r) + a ^ 2) ^ 2 /
        (r ^ 2 * orbitDenomPoly M a σ r) := by
  rw [circularAngMom_sq hd, mul_pow (σ * Real.sqrt (M * r)), mul_pow σ, hσ,
    Real.sq_sqrt hmr, one_mul]

theorem orbitDenomPoly_schwarzschild (M σ r : ℝ) :
    orbitDenomPoly M 0 σ r = r * (r - 3 * M) := by
  unfold orbitDenomPoly
  ring

theorem circularEnergy_schwarzschild {M r : ℝ} (σ : ℝ) (hr : 0 < r)
    (h : 3 * M < r) :
    circularEnergy M 0 σ r = (r - 2 * M) / Real.sqrt (r * (r - 3 * M)) := by
  have hs := Real.sqrt_pos.mpr (mul_pos hr (sub_pos.mpr h))
  rw [circularEnergy, orbitDenomPoly_schwarzschild]
  apply (div_eq_div_iff (mul_pos hr hs).ne' hs.ne').2
  ring

theorem circularAngMom_schwarzschild {M r : ℝ} (hr : 0 < r) (h : 3 * M < r) :
    circularAngMom M 0 1 r = r * Real.sqrt M / Real.sqrt (r - 3 * M) := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have ht := Real.sqrt_pos.mpr hr
  rw [circularAngMom, orbitDenomPoly_schwarzschild, Real.sqrt_mul hr.le,
    Real.sqrt_mul' M hr.le]
  apply (div_eq_div_iff (mul_pos hr (mul_pos ht hs)).ne' hs.ne').2
  ring

/-! The substitution (r = M u^2) removes the radical on the positive branch. -/

private theorem sqrt_scaled {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    Real.sqrt (M * (M * u ^ 2)) = M * u := by
  rw [show M * (M * u ^ 2) = (M * u) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hM hu)]

private theorem radius_as_square {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    r = M * Real.sqrt (r / M) ^ 2 := by
  rw [Real.sq_sqrt (div_pos hr hM).le]
  rw [mul_comm M, div_mul_cancel₀ r hM.ne']

def extremalEnergyExtension (u : ℝ) : ℝ :=
  (u ^ 2 + u - 1) / (u * Real.sqrt (u * (u + 2)))

theorem extremal_energy_scaled {M u : ℝ} (hM : 0 < M) (hu : 1 < u) :
    circularEnergy M M 1 (M * u ^ 2) = extremalEnergyExtension u := by
  have hu₀ : 0 < u := by linarith
  have hn : (M * u ^ 2) ^ 2 - 2 * M * (M * u ^ 2) +
      1 * M * Real.sqrt (M * (M * u ^ 2)) =
      M ^ 2 * u * (u - 1) * (u ^ 2 + u - 1) := by
    rw [sqrt_scaled hM.le hu₀.le]
    ring
  have hd : orbitDenomPoly M M 1 (M * u ^ 2) =
      (M * (u - 1)) ^ 2 * (u * (u + 2)) := by
    rw [orbitDenomPoly, sqrt_scaled hM.le hu₀.le]
    ring
  have hs := Real.sqrt_pos.mpr (mul_pos hu₀ (show 0 < u + 2 by linarith))
  have hf := mul_pos hM (sub_pos.mpr hu)
  rw [circularEnergy, hn, hd, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hf.le, extremalEnergyExtension]
  apply (div_eq_div_iff (mul_pos (mul_pos hM (pow_pos hu₀ 2)) (mul_pos hf hs)).ne'
    (mul_pos hu₀ hs).ne').2
  ring

theorem extremal_energy_reduced {M r : ℝ} (hM : 0 < M) (hr : M < r) :
    let u := Real.sqrt (r / M)
    1 < u ∧ circularEnergy M M 1 r =
      (u ^ 2 + u - 1) / (u * Real.sqrt (u * (u + 2))) := by
  dsimp only
  have hu : 1 < Real.sqrt (r / M) := by
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2
    rw [one_pow]
    exact (one_lt_div hM).2 hr
  refine ⟨hu, ?_⟩
  calc
    circularEnergy M M 1 r = circularEnergy M M 1 (M * Real.sqrt (r / M) ^ 2) :=
      congrArg (circularEnergy M M 1) (radius_as_square hM (hM.trans hr))
    _ = _ := extremal_energy_scaled hM hu

theorem extremal_energy_extension_continuous : ContinuousAt extremalEnergyExtension 1 := by
  unfold extremalEnergyExtension
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · change (1 : ℝ) * Real.sqrt (1 * (1 + 2)) ≠ 0
    positivity

theorem extremal_energy_extension_one : extremalEnergyExtension 1 = 1 / Real.sqrt 3 := by
  norm_num [extremalEnergyExtension]

/-- Right-hand limit of the extremal (`a = M`) prograde circular-orbit specific energy as `r → M⁺`.
At `r = M` itself, `circularEnergy M M 1 M` evaluates to `0 / 0 = 0` in Lean; this theorem
establishes `1 / √3` as the `r → M⁺` limit along the extremal circular-orbit family (rather
than the subextremal `a → M⁻` limit along `r_ISCO(a)`). -/
theorem extremal_prograde_energy_tendsto {M : ℝ} (hM : 0 < M) :
    Filter.Tendsto (circularEnergy M M 1) (nhdsWithin M (Set.Ioi M))
      (nhds (1 / Real.sqrt 3)) := by
  have hcomp : Filter.Tendsto (fun r => extremalEnergyExtension (Real.sqrt (r / M)))
      (nhdsWithin M (Set.Ioi M)) (nhds (1 / Real.sqrt 3)) := by
    have hsqrt : Filter.Tendsto (fun r => Real.sqrt (r / M))
        (nhdsWithin M (Set.Ioi M)) (nhds 1) := by
      have hc : ContinuousAt (fun r => Real.sqrt (r / M)) M := by fun_prop
      simpa [div_self hM.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hext : Filter.Tendsto extremalEnergyExtension (nhds 1) (nhds (1 / Real.sqrt 3)) := by
      simpa [extremal_energy_extension_one] using extremal_energy_extension_continuous.tendsto
    exact hext.comp hsqrt
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (extremal_energy_reduced hM hr).2.symm

def photonCubic (M a r : ℝ) : ℝ := r * (r - 3 * M) ^ 2 - 4 * a ^ 2 * M

theorem photonCubic_iff {M a r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    photonCubic M a r = 0 ↔
      orbitDenomPoly M a 1 r = 0 ∨ orbitDenomPoly M a (-1) r = 0 := by
  have h : orbitDenomPoly M a 1 r * orbitDenomPoly M a (-1) r = r * photonCubic M a r := by
    unfold orbitDenomPoly photonCubic
    linear_combination (-4 * a ^ 2) * Real.sq_sqrt (mul_pos hM hr).le
  rw [← mul_eq_zero, h, mul_eq_zero]
  simp [hr.ne']

theorem photonCubic_of_orbitDenomPoly {M a σ r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hσ : σ ^ 2 = 1) (h : orbitDenomPoly M a σ r = 0) : photonCubic M a r = 0 := by
  have hf : (σ - 1) * (σ + 1) = 0 := by nlinarith only [hσ]
  apply (photonCubic_iff hM hr).2
  rcases mul_eq_zero.mp hf with hp | hm
  · left
    rwa [show σ = 1 by linarith] at h
  · right
    rwa [show σ = -1 by linarith] at h

theorem photonCubic_schwarzschild_iff {M r : ℝ} (hr : 0 < r) :
    photonCubic M 0 r = 0 ↔ r = 3 * M := by
  simp [photonCubic, hr.ne', sub_eq_zero]

theorem photon_denom_schwarzschild_iff {M r : ℝ} (σ : ℝ) (hr : 0 < r) :
    orbitDenomPoly M 0 σ r = 0 ↔ r = 3 * M := by
  simp [orbitDenomPoly_schwarzschild, hr.ne', sub_eq_zero]

private theorem scaled_root_iff {f : ℝ → ℝ} {M r k : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hk : 0 ≤ k)
    (hf : ∀ u : ℝ, 0 < u → (f (M * u ^ 2) = 0 ↔ u = k)) :
    f r = 0 ↔ r = M * k ^ 2 := by
  let u := Real.sqrt (r / M)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hr hM)
  have he : r = M * u ^ 2 := radius_as_square hM hr
  rw [he, hf u hu]
  constructor
  · intro h
    rw [h]
  · intro h
    have hs : u ^ 2 = k ^ 2 := mul_left_cancel₀ hM.ne' h
    calc
      u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.le).symm
      _ = Real.sqrt (k ^ 2) := congrArg Real.sqrt hs
      _ = k := Real.sqrt_sq hk

theorem photon_extremal_prograde_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    orbitDenomPoly M M 1 r = 0 ↔ r = M := by
  have h := scaled_root_iff (f := orbitDenomPoly M M 1) hM hr (k := 1) (by norm_num) (by
    intro u hu
    have hf : orbitDenomPoly M M 1 (M * u ^ 2) = M ^ 2 * u * (u - 1) ^ 2 * (u + 2) := by
      rw [orbitDenomPoly, sqrt_scaled hM.le hu.le]
      ring
    rw [hf]
    simp [hM.ne', hu.ne', (show 0 < u + 2 by linarith).ne', sub_eq_zero])
  simpa using h

theorem photon_extremal_retrograde_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    orbitDenomPoly M M (-1) r = 0 ↔ r = 4 * M := by
  have h := scaled_root_iff (f := orbitDenomPoly M M (-1)) hM hr (k := 2) (by norm_num) (by
    intro u hu
    have hf : orbitDenomPoly M M (-1) (M * u ^ 2) = M ^ 2 * u * (u + 1) ^ 2 * (u - 2) := by
      rw [orbitDenomPoly, sqrt_scaled hM.le hu.le]
      ring
    rw [hf]
    simp [hM.ne', hu.ne', (show 0 < u + 1 by linarith).ne', sub_eq_zero])
  simpa only [show M * (2 : ℝ) ^ 2 = 4 * M by ring] using h

private theorem exists_zero_Icc {f : ℝ → ℝ} {l h : ℝ} (hlh : l ≤ h)
    (hf : Continuous f) (hl : f l ≤ 0) (hh : 0 ≤ f h) :
    ∃ r ∈ Set.Icc l h, f r = 0 :=
  intermediate_value_Icc hlh hf.continuousOn ⟨hl, hh⟩

private theorem orbit_continuous (M a σ : ℝ) : Continuous (orbitDenomPoly M a σ) := by
  unfold orbitDenomPoly
  fun_prop

theorem photon_prograde_exists {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) :
    ∃ r ∈ Set.Icc M (3 * M), orbitDenomPoly M a 1 r = 0 := by
  apply exists_zero_Icc (l := M) (h := 3 * M) (by linarith) (orbit_continuous M a 1)
  · rw [orbitDenomPoly, Real.sqrt_mul_self hM.le]
    nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr haM)]
  · unfold orbitDenomPoly
    nlinarith only [mul_nonneg ha (Real.sqrt_nonneg (M * (3 * M)))]

theorem photon_retrograde_exists {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) :
    ∃ r ∈ Set.Icc (3 * M) (4 * M), orbitDenomPoly M a (-1) r = 0 := by
  apply exists_zero_Icc (l := 3 * M) (h := 4 * M) (by linarith) (orbit_continuous M a (-1))
  · unfold orbitDenomPoly
    nlinarith only [mul_nonneg ha (Real.sqrt_nonneg (M * (3 * M)))]
  · rw [orbitDenomPoly, show M * (4 * M) = (2 * M) ^ 2 by ring,
      Real.sqrt_sq (show 0 ≤ 2 * M by linarith)]
    nlinarith only [mul_nonneg hM.le (sub_nonneg.mpr haM)]

private theorem lt_of_square_lt {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra! hxy
  have hp := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y by linarith)
  nlinarith only [h, hp]

/-- Ordering of the prograde (`p`) and retrograde (`q`) circular photon-orbit radii.
The lower bound `hp : M ≤ p` excludes the unphysical sub-horizon root of
`orbitDenomPoly M a 1` in `(0, M)` that exists for `0 < a < M`; non-vacuity is
witnessed by `photon_prograde_exists`, which produces a root in `[M, 3M]`. -/
theorem photon_ordering {M a p q : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hp : M ≤ p) (hpro : orbitDenomPoly M a 1 p = 0)
    (hq : 0 < q) (hret : orbitDenomPoly M a (-1) q = 0) :
    p ≤ 3 * M ∧ 3 * M ≤ q ∧ q ≤ 4 * M := by
  unfold orbitDenomPoly at hpro hret
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    nlinarith only [hpro, mul_pos (hM.trans_le hp) (sub_pos.mpr h),
      mul_nonneg ha (Real.sqrt_nonneg (M * p))]
  · by_contra! h
    nlinarith only [hret, mul_pos hq (sub_pos.mpr h), mul_nonneg ha (Real.sqrt_nonneg (M * q))]
  · by_contra! h
    have hgap := mul_pos hq (sub_pos.mpr h)
    have hs : Real.sqrt (M * q) < q / 2 := by
      apply lt_of_square_lt (show 0 ≤ q / 2 by linarith)
      rw [Real.sq_sqrt (mul_pos hM hq).le]
      nlinarith only [hgap]
    nlinarith only [hret, hgap, mul_nonneg (sub_nonneg.mpr haM) (Real.sqrt_nonneg (M * q)),
      mul_nonneg hM.le (sub_nonneg.mpr hs.le)]

def iscoPoly (M a σ r : ℝ) : ℝ :=
  r ^ 2 - 6 * M * r + 8 * σ * a * Real.sqrt (M * r) - 3 * a ^ 2

def radiativeEfficiency (E : ℝ) : ℝ := 1 - E

theorem isco_schwarzschild_iff {M r : ℝ} (σ : ℝ) (hr : 0 < r) :
    iscoPoly M 0 σ r = 0 ↔ r = 6 * M := by
  have h : iscoPoly M 0 σ r = r * (r - 6 * M) := by unfold iscoPoly; ring
  simp [h, hr.ne', sub_eq_zero]

theorem schwarzschild_isco_energy {M : ℝ} (hM : 0 < M) :
    circularEnergy M 0 1 (6 * M) = 2 * Real.sqrt 2 / 3 := by
  rw [circularEnergy_schwarzschild (M := M) (r := 6 * M) 1 (by linarith) (by linarith),
    show 6 * M * (6 * M - 3 * M) = (3 * M) ^ 2 * 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show 0 ≤ 3 * M by linarith)]
  refine (div_eq_div_iff ?_ ?_).2 ?_
  · positivity
  · norm_num
  · linear_combination (-6 * M) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem schwarzschild_isco_energy_sq {M : ℝ} (hM : 0 < M) :
    circularEnergy M 0 1 (6 * M) ^ 2 = 8 / 9 := by
  calc
    _ = (2 : ℝ) ^ 2 * 2 / 3 ^ 2 := by
      rw [schwarzschild_isco_energy hM, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = _ := by norm_num

theorem schwarzschild_isco_efficiency {M : ℝ} (hM : 0 < M) :
    radiativeEfficiency (circularEnergy M 0 1 (6 * M)) = 1 - 2 * Real.sqrt 2 / 3 := by
  rw [radiativeEfficiency, schwarzschild_isco_energy hM]

theorem isco_extremal_prograde_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    iscoPoly M M 1 r = 0 ↔ r = M := by
  have h := scaled_root_iff (f := iscoPoly M M 1) hM hr (k := 1) (by norm_num) (by
    intro u hu
    have hf : iscoPoly M M 1 (M * u ^ 2) = M ^ 2 * (u - 1) ^ 3 * (u + 3) := by
      rw [iscoPoly, sqrt_scaled hM.le hu.le]
      ring
    rw [hf]
    simp [hM.ne', (show 0 < u + 3 by linarith).ne', sub_eq_zero])
  simpa using h

theorem isco_extremal_retrograde_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    iscoPoly M M (-1) r = 0 ↔ r = 9 * M := by
  have h := scaled_root_iff (f := iscoPoly M M (-1)) hM hr (k := 3) (by norm_num) (by
    intro u hu
    have hf : iscoPoly M M (-1) (M * u ^ 2) = M ^ 2 * (u - 3) * (u + 1) ^ 3 := by
      rw [iscoPoly, sqrt_scaled hM.le hu.le]
      ring
    rw [hf]
    simp [hM.ne', (show 0 < u + 1 by linarith).ne', sub_eq_zero])
  simpa only [show M * (3 : ℝ) ^ 2 = 9 * M by ring] using h

theorem extremal_prograde_isco_energy_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow]

private theorem efficiency_interval {E l h : ℝ} (hE : 0 ≤ E) (hl : 0 ≤ 1 - l)
    (hs₁ : (1 - h) ^ 2 < E ^ 2) (hs₂ : E ^ 2 < (1 - l) ^ 2) :
    l < radiativeEfficiency E ∧ radiativeEfficiency E < h := by
  unfold radiativeEfficiency
  exact ⟨by linarith [lt_of_square_lt hl hs₂], by linarith [lt_of_square_lt hE hs₁]⟩

theorem extremal_prograde_isco_efficiency :
    42 / 100 < radiativeEfficiency (1 / Real.sqrt 3) ∧
      radiativeEfficiency (1 / Real.sqrt 3) < 43 / 100 := by
  apply efficiency_interval
  · positivity
  · norm_num
  · rw [extremal_prograde_isco_energy_sq]
    norm_num
  · rw [extremal_prograde_isco_energy_sq]
    norm_num

/-- Right-hand limit of the extremal prograde radiative efficiency as `r → M⁺`. -/
theorem extremal_prograde_efficiency_tendsto {M : ℝ} (hM : 0 < M) :
    Filter.Tendsto (fun r => radiativeEfficiency (circularEnergy M M 1 r))
      (nhdsWithin M (Set.Ioi M)) (nhds (radiativeEfficiency (1 / Real.sqrt 3))) := by
  have hcont : ContinuousAt radiativeEfficiency (1 / Real.sqrt 3) := by
    unfold radiativeEfficiency
    fun_prop
  exact hcont.tendsto.comp (extremal_prograde_energy_tendsto hM)

theorem extremal_retrograde_isco_energy {M : ℝ} (hM : 0 < M) :
    circularEnergy M M (-1) (9 * M) = 5 / (3 * Real.sqrt 3) := by
  have hs : Real.sqrt (M * (9 * M)) = 3 * M := by
    rw [show M * (9 * M) = (3 * M) ^ 2 by ring, Real.sqrt_sq (show 0 ≤ 3 * M by linarith)]
  have hd : orbitDenomPoly M M (-1) (9 * M) = (4 * M) ^ 2 * 3 := by
    rw [orbitDenomPoly, hs]
    ring
  rw [circularEnergy, hs, hd, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ 4 * M by linarith)]
  refine (div_eq_div_iff ?_ ?_).2 ?_
  · positivity
  · positivity
  · ring

theorem extremal_retrograde_isco_energy_sq {M : ℝ} (hM : 0 < M) :
    circularEnergy M M (-1) (9 * M) ^ 2 = 25 / 27 := by
  calc
    _ = (5 : ℝ) ^ 2 / (3 ^ 2 * 3) := by
      rw [extremal_retrograde_isco_energy hM, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    _ = _ := by norm_num

theorem extremal_retrograde_isco_efficiency {M : ℝ} (hM : 0 < M) :
    3 / 100 < radiativeEfficiency (circularEnergy M M (-1) (9 * M)) ∧
      radiativeEfficiency (circularEnergy M M (-1) (9 * M)) < 4 / 100 := by
  apply efficiency_interval
  · rw [extremal_retrograde_isco_energy hM]
    positivity
  · norm_num
  · rw [extremal_retrograde_isco_energy_sq hM]
    norm_num
  · rw [extremal_retrograde_isco_energy_sq hM]
    norm_num

private theorem isco_continuous (M a σ : ℝ) : Continuous (iscoPoly M a σ) := by
  unfold iscoPoly
  fun_prop

theorem isco_prograde_exists {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) :
    ∃ r ∈ Set.Icc M (6 * M), iscoPoly M a 1 r = 0 := by
  apply exists_zero_Icc (l := M) (h := 6 * M) (by linarith) (isco_continuous M a 1)
  · rw [iscoPoly, Real.sqrt_mul_self hM.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr haM) (show 0 ≤ 5 * M - 3 * a by linarith)]
  · have hs : M ≤ Real.sqrt (M * (6 * M)) := by
      calc
        M = Real.sqrt (M * M) := (Real.sqrt_mul_self hM.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (show M ≤ 6 * M by linarith) hM.le)
    unfold iscoPoly
    nlinarith only [mul_nonneg ha (show 0 ≤ 8 * Real.sqrt (M * (6 * M)) - 3 * a by linarith)]

theorem isco_retrograde_exists {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) :
    ∃ r ∈ Set.Icc (6 * M) (9 * M), iscoPoly M a (-1) r = 0 := by
  apply exists_zero_Icc (l := 6 * M) (h := 9 * M) (by linarith) (isco_continuous M a (-1))
  · unfold iscoPoly
    nlinarith only [mul_nonneg ha (Real.sqrt_nonneg (M * (6 * M))), sq_nonneg a]
  · rw [iscoPoly, show M * (9 * M) = (3 * M) ^ 2 by ring, Real.sqrt_sq (show 0 ≤ 3 * M by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr haM) (show 0 ≤ 27 * M + 3 * a by linarith)]

/-! Sign bounds for the dimensionless ISCO equation, with spin (b = a/M). -/

private def iscoQuartic (b σ u : ℝ) : ℝ := u ^ 4 - 6 * u ^ 2 + 8 * σ * b * u - 3 * b ^ 2

private theorem iscoPoly_scaled {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (b σ : ℝ) :
    iscoPoly M (M * b) σ (M * u ^ 2) = M ^ 2 * iscoQuartic b σ u := by
  rw [iscoPoly, sqrt_scaled hM hu, iscoQuartic]
  ring

private theorem prograde_quartic_bounds {u b : ℝ} (hu : 0 < u) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (he : iscoQuartic b 1 u = 0) : 1 ≤ u ^ 2 ∧ u ^ 2 ≤ 6 := by
  unfold iscoQuartic at he
  constructor
  · by_contra! h
    have hu₁ : u < 1 := lt_of_square_lt (by norm_num) (by simpa only [one_pow] using h)
    rcases le_or_gt u (3 / 4) with hs | hs
    · have hgap : 0 < 2 - 3 * u ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 3 / 4 + u by linarith)]
      nlinarith only [he, sq_nonneg (3 * b - 4 * u), mul_pos (pow_pos hu 2) hgap]
    · have hc := mul_nonneg (sub_nonneg.mpr hb₁)
        (show 0 ≤ 8 * u - 3 * (1 + b) by linarith)
      have hf := mul_pos (pow_pos (sub_pos.mpr hu₁) 3) (show 0 < u + 3 by linarith)
      nlinarith only [he, hc, hf]
  · by_contra! h
    have hu₁ : 1 < u := lt_of_square_lt hu.le (by nlinarith only [h])
    nlinarith only [he, mul_pos (pow_pos hu 2) (sub_pos.mpr h),
      mul_nonneg hb (show 0 ≤ 8 * u - 3 * b by linarith)]

private theorem retrograde_quartic_bounds {u b : ℝ} (hu : 0 < u) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (he : iscoQuartic b (-1) u = 0) : 6 ≤ u ^ 2 ∧ u ^ 2 ≤ 9 := by
  unfold iscoQuartic at he
  constructor
  · by_contra! h
    nlinarith only [he, mul_pos (pow_pos hu 2) (sub_pos.mpr h), mul_nonneg hb hu.le, sq_nonneg b]
  · by_contra! h
    have hu₃ : 3 < u := lt_of_square_lt hu.le (by nlinarith only [h])
    have hf := mul_pos (sub_pos.mpr hu₃) (pow_pos (show 0 < u + 1 by linarith) 3)
    have hc := mul_nonneg (sub_nonneg.mpr hb₁) (show 0 ≤ 8 * u + 3 * (1 + b) by linarith)
    nlinarith only [he, hf, hc]

private theorem isco_root_coordinates {M a σ r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (he : iscoPoly M a σ r = 0) :
    ∃ u : ℝ, 0 < u ∧ r = M * u ^ 2 ∧ iscoQuartic (a / M) σ u = 0 := by
  let u := Real.sqrt (r / M)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hr hM)
  have hrad : r = M * u ^ 2 := radius_as_square hM hr
  have hspin : M * (a / M) = a := by rw [mul_comm M, div_mul_cancel₀ a hM.ne']
  refine ⟨u, hu, hrad, ?_⟩
  have hf := iscoPoly_scaled hM.le hu.le (a / M) σ
  rw [hspin, ← hrad, he] at hf
  exact (mul_eq_zero.mp hf.symm).resolve_left (pow_ne_zero 2 hM.ne')

theorem isco_ordering {M a p q : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hp : 0 < p) (hpro : iscoPoly M a 1 p = 0)
    (hq : 0 < q) (hret : iscoPoly M a (-1) q = 0) :
    M ≤ p ∧ p ≤ 6 * M ∧ 6 * M ≤ q ∧ q ≤ 9 * M := by
  have hb := div_nonneg ha hM.le
  have hb₁ : a / M ≤ 1 := (div_le_one hM).2 haM
  obtain ⟨u, hu, hpR, he₁⟩ := isco_root_coordinates hM hp hpro
  obtain ⟨v, hv, hqR, he₂⟩ := isco_root_coordinates hM hq hret
  obtain ⟨h₁, h₂⟩ := prograde_quartic_bounds hu hb hb₁ he₁
  obtain ⟨h₃, h₄⟩ := retrograde_quartic_bounds hv hb hb₁ he₂
  rw [hpR, hqR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₁ hM.le]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hM.le]
  · linarith only [mul_le_mul_of_nonneg_left h₃ hM.le]
  · linarith only [mul_le_mul_of_nonneg_left h₄ hM.le]

end

end KerrGeodesicISCOCore
