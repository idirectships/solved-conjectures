import KerrGroundBounds
import KerrModes
import KerrWitness

namespace Kerr
open Set Ground

/-- The remaining analytic interface. L uses the shifted eigenvalue convention.
All four properties concern the physical regular angular spectrum. -/
structure AngularSpectrum where
  L : ℤ → ℤ → ℝ → ℝ
  reflection : ∀ (m e : ℤ) (c : ℝ), L (-m) e (-c) = L m e c
  angular_nonneg : ∀ (m e : ℤ) (c : ℝ), 2 ≤ e → |m| ≤ e → 0 ≤ angular c m (L m e c)
  comparison : ∀ (m e : ℤ) (c : ℝ), 2 ≤ e → |m| ≤ e → 0 ≤ c → c ≤ 33/32 →
    (e:ℝ)*(e+1)-2-(4+2*(m:ℝ))*c ≤ L m e c
  ground : ∀ (m : ℤ) (c : ℝ), |m| ≤ 2 → 0 ≤ c → c ≤ 33/32 → Nonempty (RegularGround m c (L m 2 c))

/-- The radial polynomial on the strictly subextremal family. -/
def values (S : AngularSpectrum) : Set ℝ :=
  {v | ∃ (M a ω : ℝ) (m e : ℤ), 0 < M ∧ |a| < M ∧ 2 ≤ e ∧ |m| ≤ e ∧
    v = angular (a*ω) m (S.L m e (a*ω)) + 144*(M*ω)^2}

private theorem ground_lower {c L : ℝ} (m : ℤ) (hm : |m| ≤ 2) (hc : 0 ≤ c)
    (hq : c ≤ 33/32) (mode : RegularGround m c L) :
    1505725059001/10000000000 < extremal c m L := by
  have hlo : 0 ≤ 32*c := by positivity
  have hhi : 32*c ≤ 33 := by linarith
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  interval_cases m
  all_goals first
    | have h := negTwo_floor hlo hhi
      have h' := (negTwo_valid.radial_envelopes mode (by norm_num [negTwo]) hc hq).1
      change 1505725059001/10000000000 < extremal c negTwo.m L
      linarith only [h, h']
    | have h := negOne_floor hlo hhi
      have h' := (negOne_valid.radial_envelopes mode (by norm_num [negOne]) hc hq).1
      change 1505725059001/10000000000 < extremal c negOne.m L
      linarith only [h, h']
    | have h := zero_floor hlo hhi
      have h' := (zero_valid.radial_envelopes mode (by norm_num [Ground.zero]) hc hq).1
      change 1505725059001/10000000000 < extremal c Ground.zero.m L
      linarith only [h, h']
    | have h := one_floor hlo hhi
      have h' := (one_valid.radial_envelopes mode (by norm_num [one]) hc hq).1
      change 1505725059001/10000000000 < extremal c one.m L
      linarith only [h, h']
    | have h := two_floor hlo hhi
      have h' := (two_valid.radial_envelopes mode (by norm_num [two]) hc hq).1
      change 1505725059001/10000000000 < extremal c two.m L
      linarith only [h, h']

private theorem nonnegative_frequency (S : AngularSpectrum) (m e : ℤ) {c : ℝ}
    (he : 2 ≤ e) (hm : |m| ≤ e) (hc : 0 ≤ c) :
    1505725059001/10000000000 < extremal c m (S.L m e c) := by
  rcases le_or_gt (33/32) c with hq | hq
  · exact lt_trans (by norm_num : (1505725059001:ℝ)/10000000000 < 151)
      (large_frequency (by rwa [abs_of_nonneg hc]) (S.angular_nonneg m e c he hm))
  have hL := S.comparison m e c he hm hc hq.le
  rcases eq_or_lt_of_le he with htwo | hthree
  · subst e
    obtain ⟨mode⟩ := S.ground m c hm hc hq.le
    exact ground_lower m hm hc hq.le mode
  rcases le_or_gt e 5 with hsmall | hlarge
  · exact lt_of_lt_of_le (by norm_num : (1505725059001:ℝ)/10000000000 < 151)
      (excited_small e m (by omega) hsmall (abs_le.mp hm).1 (abs_le.mp hm).2 hc hq.le hL)
  · have he' : (6:ℝ) ≤ e := by exact_mod_cast (show (6:ℤ) ≤ e by omega)
    have hm' : |(m:ℝ)| ≤ e := by exact_mod_cast hm
    exact lt_trans (by norm_num : (1505725059001:ℝ)/10000000000 < 151)
      (excited_tail he' hm' hc hq.le hL)

/-- The full critical-mode level set below the requested upper endpoint
is confined to the open frequency window. -/
theorem critical_window {c L : ℝ} (mode : RegularGround two.m c L)
    (hc : 0 ≤ c) (hq : c ≤ 33/32) (h : extremal c two.m L ≤ 1505725061/10000000) :
    7386/10000 < c ∧ c < 7387/10000 := by
  have he := (two_valid.radial_envelopes mode (by norm_num [two]) hc hq).1
  constructor
  · by_contra! hb
    have hh := two_left (c := c) (by positivity) (by linarith)
    linarith only [hh, he, h]
  · by_contra! hb
    have hh := two_right (c := c) (by linarith) (by linarith)
    linarith only [hh, he, h]

/-- Includes negative c, the zero frequency and the open rotation endpoints. -/
theorem mode_floor (S : AngularSpectrum) (M a ω : ℝ) (m e : ℤ) (ha : |a| < M)
    (he : 2 ≤ e) (hm : |m| ≤ e) :
    1505725059001/10000000000 < angular (a*ω) m (S.L m e (a*ω)) + 144*(M*ω)^2 := by
  apply lt_of_lt_of_le _ (extremal_le_radial ha)
  rcases le_or_gt 0 (a*ω) with hc | hc
  · exact nonnegative_frequency S m e he hm hc
  · have h := nonnegative_frequency S (-m) e he (by simpa using hm) (neg_nonneg.mpr hc.le)
    rw [S.reflection] at h
    push_cast at h
    have reflect (t n Y : ℝ) : extremal (-t) (-n) Y = extremal t n Y := by
      unfold extremal angular; ring
    rwa [reflect] at h

theorem floor_enclosure (S : AngularSpectrum) :
    1505725059/10000000 < sInf (values S) ∧ sInf (values S) < 1505725061/10000000 := by
  let w := angular witnessC 2 (S.L 2 2 witnessC) + 144*witnessU^2
  have hw : w ∈ values S := by
    refine ⟨1, witnessC/witnessU, witnessU, 2, 2, by norm_num, by norm_num [witnessC,witnessU],
      by decide, by decide, ?_⟩
    have hp : witnessU ≠ 0 := by norm_num [witnessU,witnessC]
    simp [w, div_mul_cancel₀ _ hp]
  obtain ⟨mode⟩ := S.ground 2 witnessC (by decide) (by norm_num [witnessC]) (by norm_num [witnessC])
  have hupper : w < 15057250605/100000000 := witness_bound mode
  have hlower : (1505725059001/10000000000:ℝ) ∈ lowerBounds (values S) := by
    rintro v ⟨M,a,ω,m,e,_,ha,he,hm,rfl⟩
    exact (mode_floor S M a ω m e ha he hm).le
  constructor
  · exact lt_of_lt_of_le (by norm_num : (1505725059:ℝ)/10000000 < 1505725059001/10000000000)
      (le_csInf ⟨w,hw⟩ hlower)
  · exact (csInf_le ⟨_,hlower⟩ hw).trans_lt (hupper.trans (by norm_num))

end Kerr

#print axioms Kerr.floor_enclosure
#print axioms Kerr.critical_window
#print axioms Kerr.casteljau_bisect
