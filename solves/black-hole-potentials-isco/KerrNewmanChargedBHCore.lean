import Mathlib

/-!
# Kerr–Newman black holes

Algebraic and differential identities for Kerr–Newman black-hole horizons,
thermodynamic quantities, reversible extraction bounds, and the outer
Reissner–Nordström photon-sphere critical point.

## Scope and conventions
- **Units & parameters:** Geometric/Gaussian units (`G = c = 1`, `4πε₀ = 1`)
  in Boyer–Lindquist parameters `(M, a, Q)` with angular momentum `J = M * a`
  and `Δ(r) = r^2 - 2 M r + a^2 + Q^2`.
- **Scope:** All theorems are verified as algebraic and calculus identities on
  the standard closed-form horizon formulas. This file does not derive the
  Kerr–Newman metric or solve the Einstein–Maxwell field equations.
- **Total-function conventions:** Because Lean's `Real.sqrt x = 0` for `x < 0`
  and `x / 0 = 0`, the definitions are physically meaningful only on the
  black-hole domain `0 < M` and `a^2 + Q^2 ≤ M^2` (enforced by explicit
  hypotheses in the theorems).
-/

namespace KerrNewmanChargedBHCore

noncomputable section

def delta (M a Q r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2
def rPlus (M a Q : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
def rMinus (M a Q : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)

section Horizons

variable {M a Q r : ℝ}

theorem rPlus_add_rMinus : rPlus M a Q + rMinus M a Q = 2 * M := by
  unfold rPlus rMinus
  ring

private theorem sqrt_gap_sq (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 :=
  Real.sq_sqrt (by linarith)

theorem rPlus_mul_rMinus (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    rPlus M a Q * rMinus M a Q = a ^ 2 + Q ^ 2 := by
  unfold rPlus rMinus
  nlinarith only [sqrt_gap_sq hsub]

theorem delta_eq_factorized (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    delta M a Q r = (r - rPlus M a Q) * (r - rMinus M a Q) := by
  unfold delta rPlus rMinus
  nlinarith only [sqrt_gap_sq hsub]

theorem delta_rPlus_eq_zero (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    delta M a Q (rPlus M a Q) = 0 := by
  simp [delta_eq_factorized hsub]

theorem delta_rMinus_eq_zero (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    delta M a Q (rMinus M a Q) = 0 := by
  simp [delta_eq_factorized hsub]

theorem rPlus_sq_add_a_sq (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    rPlus M a Q ^ 2 + a ^ 2 = 2 * M * rPlus M a Q - Q ^ 2 := by
  have h := delta_rPlus_eq_zero hsub
  unfold delta at h
  linarith

private theorem sqrt_gap_le (hM : 0 ≤ M) :
    Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ≤ M := by
  calc
    _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg Q])
    _ = M := Real.sqrt_sq hM

theorem rPlus_bounds (hM : 0 ≤ M) : M ≤ rPlus M a Q ∧ rPlus M a Q ≤ 2 * M := by
  unfold rPlus
  constructor <;> linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2),
    sqrt_gap_le (a := a) (Q := Q) hM]

theorem rMinus_bounds (hM : 0 ≤ M) : 0 ≤ rMinus M a Q ∧ rMinus M a Q ≤ M := by
  unfold rMinus
  constructor <;> linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2),
    sqrt_gap_le (a := a) (Q := Q) hM]

theorem rMinus_le_rPlus : rMinus M a Q ≤ rPlus M a Q := by
  unfold rMinus rPlus
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2)]

theorem rMinus_lt_rPlus (hsub : a ^ 2 + Q ^ 2 < M ^ 2) :
    rMinus M a Q < rPlus M a Q := by
  unfold rMinus rPlus
  linarith [Real.sqrt_pos.2 (show 0 < M ^ 2 - a ^ 2 - Q ^ 2 by linarith)]

theorem delta_pos_of_gt_rPlus (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hr : rPlus M a Q < r) :
    0 < delta M a Q r := by
  rw [delta_eq_factorized hsub]
  exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr (rMinus_le_rPlus.trans_lt hr))

theorem delta_neg_between_horizons (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    (hm : rMinus M a Q < r) (hp : r < rPlus M a Q) : delta M a Q r < 0 := by
  rw [delta_eq_factorized hsub]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hp) (sub_pos.mpr hm)

end Horizons

def horizonArea (M a Q : ℝ) : ℝ := 4 * Real.pi * (rPlus M a Q ^ 2 + a ^ 2)
def irreducibleMass (M a Q : ℝ) : ℝ := Real.sqrt (horizonArea M a Q / (16 * Real.pi))
def surfaceGravity (M a Q : ℝ) : ℝ := (rPlus M a Q - M) / (rPlus M a Q ^ 2 + a ^ 2)
def horizonAngularVelocity (M a Q : ℝ) : ℝ := a / (rPlus M a Q ^ 2 + a ^ 2)
def horizonElectricPotential (M a Q : ℝ) : ℝ := Q * rPlus M a Q / (rPlus M a Q ^ 2 + a ^ 2)
/-- Christodoulou–Ruffini reversible-process upper bound `1 - M_irr / M` on
the extractable mass-energy fraction (including electromagnetic energy for
`Q ≠ 0`); this is a thermodynamic ceiling, not the efficiency of a specific
extraction mechanism. -/
def extractableFraction (M a Q : ℝ) : ℝ := 1 - irreducibleMass M a Q / M

section Mechanics

variable {M a Q : ℝ}

theorem horizonArea_eq_linear (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    horizonArea M a Q = 4 * Real.pi * (2 * M * rPlus M a Q - Q ^ 2) := by
  rw [horizonArea, rPlus_sq_add_a_sq hsub]

theorem rPlus_sq_add_a_sq_pos (hM : 0 < M) : 0 < rPlus M a Q ^ 2 + a ^ 2 := by
  have hr := hM.trans_le (rPlus_bounds (a := a) (Q := Q) hM.le).1
  positivity

theorem horizonArea_pos (hM : 0 < M) : 0 < horizonArea M a Q :=
  mul_pos (by positivity) (rPlus_sq_add_a_sq_pos hM)

private theorem radius_sq_bounds (hM : 0 ≤ M) (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    M ^ 2 ≤ rPlus M a Q ^ 2 + a ^ 2 ∧ rPlus M a Q ^ 2 + a ^ 2 ≤ 4 * M ^ 2 := by
  obtain ⟨hl, hu⟩ := rPlus_bounds (a := a) (Q := Q) hM
  constructor
  · exact ((sq_le_sq₀ hM (hM.trans hl)).2 hl).trans (le_add_of_nonneg_right (sq_nonneg a))
  · rw [rPlus_sq_add_a_sq hsub]
    nlinarith [mul_le_mul_of_nonneg_left hu hM, sq_nonneg Q]

theorem horizonArea_bounds (hM : 0 ≤ M) (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    4 * Real.pi * M ^ 2 ≤ horizonArea M a Q ∧ horizonArea M a Q ≤ 16 * Real.pi * M ^ 2 := by
  obtain ⟨hl, hu⟩ := radius_sq_bounds hM hsub
  unfold horizonArea
  constructor
  · exact mul_le_mul_of_nonneg_left hl (by positivity)
  · calc
      _ ≤ 4 * Real.pi * (4 * M ^ 2) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring

theorem irreducibleMass_sq : irreducibleMass M a Q ^ 2 = (rPlus M a Q ^ 2 + a ^ 2) / 4 := by
  unfold irreducibleMass horizonArea
  rw [Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]
  ring

theorem irreducibleMass_sq_linear (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    irreducibleMass M a Q ^ 2 = (2 * M * rPlus M a Q - Q ^ 2) / 4 := by
  rw [irreducibleMass_sq, rPlus_sq_add_a_sq hsub]

theorem irreducibleMass_pos (hM : 0 < M) : 0 < irreducibleMass M a Q :=
  Real.sqrt_pos.2 (div_pos (horizonArea_pos hM) (by positivity))

theorem irreducibleMass_bounds (hM : 0 ≤ M) (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    M / 2 ≤ irreducibleMass M a Q ∧ irreducibleMass M a Q ≤ M := by
  obtain ⟨hl, hu⟩ := radius_sq_bounds hM hsub
  have hi : 0 ≤ irreducibleMass M a Q := Real.sqrt_nonneg _
  constructor
  · apply (sq_le_sq₀ (by positivity) hi).1
    rw [irreducibleMass_sq]
    linarith
  · apply (sq_le_sq₀ hi hM).1
    rw [irreducibleMass_sq]
    linarith

/-- Three-parameter Christodoulou–Ruffini mass formula, verified as an implicit
algebraic identity with `J = M * a` (so `M` appears on both sides). -/
theorem christodoulou_ruffini_mass_formula (hM : 0 < M) (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    M ^ 2 = (irreducibleMass M a Q + Q ^ 2 / (4 * irreducibleMass M a Q)) ^ 2 +
      (M * a) ^ 2 / (4 * irreducibleMass M a Q ^ 2) := by
  let m := irreducibleMass M a Q
  change M ^ 2 = (m + Q ^ 2 / (4 * m)) ^ 2 + (M * a) ^ 2 / (4 * m ^ 2)
  have hm : m ≠ 0 := (irreducibleMass_pos hM).ne'
  have hgeom : 4 * m ^ 2 = rPlus M a Q ^ 2 + a ^ 2 := by
    dsimp [m]
    rw [irreducibleMass_sq]
    ring
  have hlin : 4 * m ^ 2 + Q ^ 2 = 2 * M * rPlus M a Q := by
    linarith only [hgeom, rPlus_sq_add_a_sq hsub]
  have hpoly : 4 * M ^ 2 * (4 * m ^ 2) = (4 * m ^ 2 + Q ^ 2) ^ 2 + 4 * (M * a) ^ 2 := by
    rw [hlin, hgeom]
    ring
  field_simp [hm]
  linear_combination hpoly

/-- Three-parameter Smarr identity `M = (κ / 4π) A + 2 Ω_H J + Φ_H Q` with
`J = M * a`, verified directly on the horizon formulas. -/
theorem smarr_formula (hM : 0 < M) (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    M = surfaceGravity M a Q / (4 * Real.pi) * horizonArea M a Q +
      2 * horizonAngularVelocity M a Q * (M * a) + horizonElectricPotential M a Q * Q := by
  unfold surfaceGravity horizonArea horizonAngularVelocity horizonElectricPotential
  field_simp [(rPlus_sq_add_a_sq_pos (a := a) (Q := Q) hM).ne', Real.pi_ne_zero]
  linear_combination -(rPlus M a Q) * rPlus_sq_add_a_sq hsub

end Mechanics

section FirstLaw

/-- Rate of change of the outer radius along a strictly subextremal family. -/
def rPlusRate (M a Q dM da dQ : ℝ) : ℝ :=
  dM + (M * dM - a * da - Q * dQ) / Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)

variable {M a Q : ℝ → ℝ} {t dM da dQ : ℝ}

theorem rPlus_hasDerivAt (hM : HasDerivAt M dM t) (ha : HasDerivAt a da t)
    (hQ : HasDerivAt Q dQ t) (hs : a t ^ 2 + Q t ^ 2 < M t ^ 2) :
    HasDerivAt (fun s => rPlus (M s) (a s) (Q s))
      (rPlusRate (M t) (a t) (Q t) dM da dQ) t := by
  have hg : 0 < M t ^ 2 - a t ^ 2 - Q t ^ 2 := by linarith
  have hd := (((hM.pow 2).sub (ha.pow 2)).sub (hQ.pow 2)).sqrt hg.ne'
  apply (hM.add hd).congr_deriv
  simp [rPlusRate]
  ring

theorem horizonArea_hasDerivAt (hM : HasDerivAt M dM t) (ha : HasDerivAt a da t)
    (hQ : HasDerivAt Q dQ t) (hs : a t ^ 2 + Q t ^ 2 < M t ^ 2) :
    HasDerivAt (fun s => horizonArea (M s) (a s) (Q s))
      (8 * Real.pi * (rPlus (M t) (a t) (Q t) *
        rPlusRate (M t) (a t) (Q t) dM da dQ + a t * da)) t := by
  have hr := rPlus_hasDerivAt hM ha hQ hs
  apply (((hr.pow 2).add (ha.pow 2)).const_mul (4 * Real.pi)).congr_deriv
  simp
  ring

/-- Three-parameter first law of black-hole mechanics along any family
`(M(s), a(s), Q(s))` differentiable at `t` in the strictly subextremal region
`0 < M t`, `a t ^ 2 + Q t ^ 2 < M t ^ 2`. The derivatives `A'` and `J'` (of
`horizonArea` and `J = M * a`) are uniquely pinned by `HasDerivAt.unique`. -/
theorem first_law_hasDerivAt (hM : HasDerivAt M dM t) (ha : HasDerivAt a da t)
    (hQ : HasDerivAt Q dQ t) (hpos : 0 < M t) (hs : a t ^ 2 + Q t ^ 2 < M t ^ 2) :
    ∃ A' J' : ℝ, HasDerivAt (fun s => horizonArea (M s) (a s) (Q s)) A' t ∧
      HasDerivAt (fun s => M s * a s) J' t ∧
      dM = surfaceGravity (M t) (a t) (Q t) / (8 * Real.pi) * A' +
        horizonAngularVelocity (M t) (a t) (Q t) * J' +
        horizonElectricPotential (M t) (a t) (Q t) * dQ := by
  refine ⟨_, _, horizonArea_hasDerivAt hM ha hQ hs, hM.mul ha, ?_⟩
  let r := rPlus (M t) (a t) (Q t)
  let dr := rPlusRate (M t) (a t) (Q t) dM da dQ
  have hg : 0 < M t ^ 2 - a t ^ 2 - Q t ^ 2 := by linarith
  have hrad : (r - M t) * dr = r * dM - a t * da - Q t * dQ := by
    dsimp [r, dr, rPlus, rPlusRate]
    rw [add_sub_cancel_left]
    field_simp [(Real.sqrt_pos.2 hg).ne']
    ring
  have hden : r ^ 2 + a t ^ 2 ≠ 0 := (rPlus_sq_add_a_sq_pos hpos).ne'
  change dM = (r - M t) / (r ^ 2 + a t ^ 2) / (8 * Real.pi) *
    (8 * Real.pi * (r * dr + a t * da)) + a t / (r ^ 2 + a t ^ 2) *
    (dM * a t + M t * da) + Q t * r / (r ^ 2 + a t ^ 2) * dQ
  field_simp [hden, Real.pi_ne_zero]
  linear_combination -r * hrad

end FirstLaw

section Extraction

variable {M a Q : ℝ}

private theorem sq_eq_of_abs_eq {x y : ℝ} (h : |x| = y) : x ^ 2 = y ^ 2 := by
  rw [← h, sq_abs]

theorem extremal_RN_rPlus (hQ : |Q| = M) : rPlus M 0 Q = M := by
  simp [rPlus, sq_eq_of_abs_eq hQ]

theorem extremal_RN_horizonArea (hQ : |Q| = M) :
    horizonArea M 0 Q = 4 * Real.pi * M ^ 2 := by
  simp [horizonArea, extremal_RN_rPlus hQ]

theorem extremal_RN_irreducibleMass (hQ : |Q| = M) : irreducibleMass M 0 Q = M / 2 := by
  have hM : 0 ≤ M := hQ ▸ abs_nonneg Q
  have hi : 0 ≤ irreducibleMass M 0 Q := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hi (by positivity)).1
  rw [irreducibleMass_sq, extremal_RN_rPlus hQ]
  ring

theorem extremal_RN_extractableFraction (hM : 0 < M) (hQ : |Q| = M) :
    extractableFraction M 0 Q = 1 / 2 := by
  rw [extractableFraction, extremal_RN_irreducibleMass hQ]
  field_simp [hM.ne']
  ring

/-- Universal Christodoulou–Ruffini reversible extraction bound `0 ≤ η ≤ 1/2`
across all subextremal and extremal Kerr–Newman black holes, saturated at
extremal Reissner–Nordström (`a = 0`, `|Q| = M`). -/
theorem extractableFraction_le_half (hM : 0 < M) (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    0 ≤ extractableFraction M a Q ∧ extractableFraction M a Q ≤ 1 / 2 := by
  obtain ⟨hl, hu⟩ := irreducibleMass_bounds hM.le hsub
  unfold extractableFraction
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hM).2 (by linarith))
  · have h := (le_div_iff₀ hM).2 (show 1 / 2 * M ≤ irreducibleMass M a Q by linarith)
    linarith

theorem extremal_Kerr_irreducibleMass (hM : 0 < M) (ha : |a| = M) :
    irreducibleMass M a 0 = M / Real.sqrt 2 := by
  have hr : rPlus M a 0 = M := by simp [rPlus, sq_eq_of_abs_eq ha]
  have hi : 0 < irreducibleMass M a 0 := irreducibleMass_pos hM
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)).2
  have heq : (irreducibleMass M a 0 * Real.sqrt 2) ^ 2 = M ^ 2 := by
    rw [mul_pow, irreducibleMass_sq, hr, sq_eq_of_abs_eq ha, hs]
    ring
  nlinarith [mul_pos hi (by positivity : 0 < Real.sqrt 2)]

theorem extremal_Kerr_extractableFraction (hM : 0 < M) (ha : |a| = M) :
    extractableFraction M a 0 = 1 - 1 / Real.sqrt 2 := by
  rw [extractableFraction, extremal_Kerr_irreducibleMass hM ha]
  field_simp [hM.ne']

theorem extremal_Kerr_extractableFraction_bounds :
    292 / 1000 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 293 / 1000 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have lo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num) hpos.le).1
    rw [hs]
    norm_num
  have hi : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
    apply (sq_lt_sq₀ hpos.le (by norm_num)).1
    rw [hs]
    norm_num
  constructor <;> field_simp <;> linarith

theorem extremal_RN_beats_extremal_Kerr (hM : 0 < M) (ha : |a| = M) (hQ : |Q| = M) :
    extractableFraction M a 0 < extractableFraction M 0 Q := by
  rw [extremal_Kerr_extractableFraction hM ha, extremal_RN_extractableFraction hM hQ]
  linarith [extremal_Kerr_extractableFraction_bounds.2]

end Extraction

def rPhotonRN (M Q : ℝ) : ℝ := (3 * M + Real.sqrt (9 * M ^ 2 - 8 * Q ^ 2)) / 2
def nullPotentialRN (M Q r : ℝ) : ℝ := (r ^ 2 - 2 * M * r + Q ^ 2) / r ^ 4

section PhotonSphere

variable {M Q : ℝ}

private theorem charge_sq_le (hQ : |Q| ≤ M) : Q ^ 2 ≤ M ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg Q) ((abs_nonneg Q).trans hQ)).2 hQ

theorem rPhotonRN_bounds (hM : 0 ≤ M) (hQ : |Q| ≤ M) :
    2 * M ≤ rPhotonRN M Q ∧ rPhotonRN M Q ≤ 3 * M := by
  have hl := Real.sqrt_le_sqrt (show M ^ 2 ≤ 9 * M ^ 2 - 8 * Q ^ 2 by
    linarith [charge_sq_le hQ])
  have hu := Real.sqrt_le_sqrt (show 9 * M ^ 2 - 8 * Q ^ 2 ≤ (3 * M) ^ 2 by
    nlinarith [sq_nonneg Q])
  rw [Real.sqrt_sq hM] at hl
  rw [Real.sqrt_sq (by positivity)] at hu
  unfold rPhotonRN
  constructor <;> linarith

theorem rPhotonRN_schwarzschild (hM : 0 ≤ M) : rPhotonRN M 0 = 3 * M := by
  have h : 9 * M ^ 2 - 8 * (0 : ℝ) ^ 2 = (3 * M) ^ 2 := by ring
  rw [rPhotonRN, h, Real.sqrt_sq (by positivity)]
  ring

theorem rPhotonRN_extremal (hM : 0 ≤ M) (hQ : |Q| = M) : rPhotonRN M Q = 2 * M := by
  have h : 9 * M ^ 2 - 8 * Q ^ 2 = M ^ 2 := by rw [sq_eq_of_abs_eq hQ]; ring
  rw [rPhotonRN, h, Real.sqrt_sq hM]
  ring

theorem rPhotonRN_root (hQ : |Q| ≤ M) :
    rPhotonRN M Q ^ 2 - 3 * M * rPhotonRN M Q + 2 * Q ^ 2 = 0 := by
  have hd : 0 ≤ 9 * M ^ 2 - 8 * Q ^ 2 := by linarith [charge_sq_le hQ, sq_nonneg M]
  unfold rPhotonRN
  nlinarith only [Real.sq_sqrt hd]

theorem rPlus_lt_rPhotonRN (hM : 0 < M) (hQ : |Q| ≤ M) : rPlus M 0 Q < rPhotonRN M Q := by
  by_cases hz : Q = 0
  · subst Q
    rw [rPhotonRN_schwarzschild hM.le]
    linarith [(rPlus_bounds (a := 0) (Q := 0) hM.le).2]
  · have hd : 0 ≤ M ^ 2 - Q ^ 2 := sub_nonneg.mpr (charge_sq_le hQ)
    have hs : Real.sqrt (M ^ 2 - Q ^ 2) < M := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hM.le).1
      rw [Real.sq_sqrt hd]
      linarith [sq_pos_of_ne_zero hz]
    apply lt_of_lt_of_le _ (rPhotonRN_bounds hM.le hQ).1
    simp only [rPlus, zero_pow (by decide : 2 ≠ 0), sub_zero]
    linarith

/-- Critical-point condition `V'(r_ph) = 0` for the Reissner–Nordström radial
null effective potential `nullPotentialRN M Q` at the outer photon-sphere
radius `rPhotonRN M Q` on `0 < M`, `|Q| ≤ M`. This certifies stationarity
(`V' = 0`) only, not second-derivative instability (`V'' < 0`). -/
theorem nullPotentialRN_hasDerivAt_zero_at_rPhotonRN (hM : 0 < M) (hQ : |Q| ≤ M) :
    HasDerivAt (nullPotentialRN M Q) 0 (rPhotonRN M Q) := by
  let r := rPhotonRN M Q
  have hr : 0 < r := lt_of_lt_of_le (by linarith) (rPhotonRN_bounds hM.le hQ).1
  have hx := hasDerivAt_id r
  have hn := ((hx.pow 2).sub (hx.const_mul (2 * M))).add_const (Q ^ 2)
  apply (hn.div (hx.pow 4) (pow_ne_zero 4 hr.ne')).congr_deriv
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  change ((2 : ℝ) * r ^ (2 - 1) * 1 - 2 * M * 1) * r ^ 4 -
    (r ^ 2 - 2 * M * r + Q ^ 2) * (4 * r ^ (4 - 1) * 1) = 0
  have heq : r ^ 2 - 3 * M * r + 2 * Q ^ 2 = 0 := rPhotonRN_root hQ
  linear_combination -2 * r ^ 3 * heq

end PhotonSphere

end

end KerrNewmanChargedBHCore
