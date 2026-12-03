import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GaussianHeatKernelFourierCore

open Filter MeasureTheory
open scoped FourierTransform Topology

theorem gaussian_integral {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) := by
  simpa only [abs_of_pos ha] using integral_gaussian (abs a)

theorem gaussian_second_moment_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq ha (show (-1 : ℝ) < 2 by norm_num)

theorem gaussian_second_moment {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y * Real.exp (-a * y ^ 2))
      (Real.exp (-a * x ^ 2) - (2 * a) * (x ^ 2 * Real.exp (-a * x ^ 2))) x := by
    refine ((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_mul (-a)).exp)).congr_deriv ?_
    ring
  have hg := integrable_exp_neg_mul_sq ha
  have hm := (gaussian_second_moment_integrable ha).const_mul (2 * a)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hg.sub hm)
    (integrable_mul_exp_neg_mul_sq ha)
  rw [integral_sub hg hm, integral_const_mul, gaussian_integral ha] at h
  apply (eq_div_iff (show 2 * a ≠ 0 by positivity)).2
  exact (mul_comm _ _).trans (sub_eq_zero.mp h).symm

noncomputable def normalDensity (σ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2))

/-- The normalized Gaussian written with the denominator of its exponent as parameter. -/
private noncomputable def scaledGaussian (w x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * w))⁻¹ * Real.exp (-(1 / w) * x ^ 2)

private theorem scaledGaussian_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (scaledGaussian w) :=
  (integrable_exp_neg_mul_sq (one_div_pos.mpr hw)).const_mul _

private theorem scaledGaussian_mass {w : ℝ} (hw : 0 < w) :
    ∫ x : ℝ, scaledGaussian w x = 1 := by
  unfold scaledGaussian
  rw [integral_const_mul, gaussian_integral (one_div_pos.mpr hw)]
  rw [show Real.pi / (1 / w) = Real.pi * w by simp [div_eq_mul_inv]]
  exact inv_mul_cancel₀ (by positivity)

private theorem scaledGaussian_second_moment {w : ℝ} (hw : 0 < w) :
    ∫ x : ℝ, x ^ 2 * scaledGaussian w x = w / 2 := by
  have factor (x : ℝ) : x ^ 2 * scaledGaussian w x =
      (Real.sqrt (Real.pi * w))⁻¹ * (x ^ 2 * Real.exp (-(1 / w) * x ^ 2)) := by
    unfold scaledGaussian
    ring
  simp_rw [factor]
  rw [integral_const_mul, gaussian_second_moment (one_div_pos.mpr hw)]
  rw [show Real.pi / (1 / w) = Real.pi * w by simp [div_eq_mul_inv]]
  have hroot : Real.sqrt (Real.pi * w) ≠ 0 := by positivity
  field_simp [hroot, hw.ne']

private theorem normalDensity_eq_scaledGaussian {σ : ℝ} (hσ : 0 < σ) :
    normalDensity σ = scaledGaussian (2 * σ ^ 2) := by
  funext x
  unfold normalDensity scaledGaussian
  rw [show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
    Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity), Real.sqrt_sq hσ.le]
  rw [show -(x ^ 2) / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * x ^ 2 by ring]

theorem normalDensity_integral {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, normalDensity σ x = 1 := by
  rw [normalDensity_eq_scaledGaussian hσ]
  exact scaledGaussian_mass (by positivity)

theorem normalDensity_variance {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, x ^ 2 * normalDensity σ x = σ ^ 2 := by
  rw [normalDensity_eq_scaledGaussian hσ,
    scaledGaussian_second_moment (w := 2 * σ ^ 2) (by positivity)]
  ring

theorem gaussian_fourier_transform {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      (Real.sqrt (Real.pi / a) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / (a : ℂ)) := by
  let k : ℂ := -2 * (Real.pi : ℂ) * (ξ : ℂ)
  have phase (x : ℝ) : -2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) =
      Complex.I * k * (x : ℂ) := by
    dsimp only [k]
    ring
  have freq : -k ^ 2 / (4 * (a : ℂ)) = -(Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / (a : ℂ) := by
    dsimp only [k]
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    ring
  have amplitude : (Real.sqrt (Real.pi / a) : ℂ) =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp_rw [phase]
  calc
    _ = ∫ x : ℝ, Complex.exp (Complex.I * k * (x : ℂ)) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = _ := by
      rw [← freq, amplitude]
      simpa using fourierIntegral_gaussian (b := (a : ℂ)) (show 0 < (a : ℂ).re from ha) k

theorem gaussian_fourier_self_dual_integral (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  rw [gaussian_fourier_transform Real.pi_pos, div_self Real.pi_ne_zero, Real.sqrt_one,
    Complex.ofReal_one, one_mul]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem gaussian_fourier_self_dual :
    (𝓕 fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) =
      fun ξ : ℝ => Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  simpa using fourier_gaussian_pi (b := (1 : ℂ)) (by simp)

noncomputable def heatKernel (t x : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * t))

theorem heatKernel_eq_inv_sqrt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x = (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (4 * t)) := by
  rw [heatKernel, Real.rpow_neg (show 0 ≤ 4 * Real.pi * t by positivity), Real.sqrt_eq_rpow]

theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatKernel t x := by
  rw [heatKernel_eq_inv_sqrt ht]
  positivity

theorem heatKernel_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  simp only [heatKernel, neg_sq]

private theorem heatKernel_eq_scaledGaussian {t : ℝ} (ht : 0 < t) :
    heatKernel t = scaledGaussian (4 * t) := by
  funext x
  rw [heatKernel_eq_inv_sqrt ht, scaledGaussian,
    show Real.pi * (4 * t) = 4 * Real.pi * t by ring,
    show -(x ^ 2) / (4 * t) = -(1 / (4 * t)) * x ^ 2 by ring]

theorem heatKernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) := by
  rw [heatKernel_eq_scaledGaussian ht]
  exact scaledGaussian_integrable (by positivity)

theorem heatKernel_mass_conservation {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, heatKernel t x = 1 := by
  rw [heatKernel_eq_scaledGaussian ht]
  exact scaledGaussian_mass (by positivity)

theorem heatKernel_second_moment {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, x ^ 2 * heatKernel t x = 2 * t := by
  rw [heatKernel_eq_scaledGaussian ht,
    scaledGaussian_second_moment (w := 4 * t) (by positivity)]
  ring

theorem heatKernel_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel s x)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x) t := by
  let p : ℝ := -(1 / 2 : ℝ)
  have hb : 4 * Real.pi * t ≠ 0 := by positivity
  have hp : HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ p)
      (-(1 / (2 * t)) * (4 * Real.pi * t) ^ p) t := by
    refine ((hasDerivAt_const_mul (x := t) (4 * Real.pi)).rpow_const
      (p := p) (Or.inl hb)).congr_deriv ?_
    rw [Real.rpow_sub_one hb]
    dsimp [p]
    field_simp [Real.pi_ne_zero, ht.ne']
  have he : HasDerivAt (fun s : ℝ => -(x ^ 2) / (4 * s)) (x ^ 2 / (4 * t ^ 2)) t := by
    refine ((hasDerivAt_const t (-(x ^ 2))).fun_div (hasDerivAt_const_mul 4)
      (show 4 * t ≠ 0 by positivity)).congr_deriv ?_
    field_simp [ht.ne']
    ring
  refine (hp.mul he.exp).congr_deriv ?_
  change (-(1 / (2 * t)) * (4 * Real.pi * t) ^ p) * Real.exp (-(x ^ 2) / (4 * t)) +
      (4 * Real.pi * t) ^ p * (Real.exp (-(x ^ 2) / (4 * t)) * (x ^ 2 / (4 * t ^ 2))) =
    (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) *
      ((4 * Real.pi * t) ^ p * Real.exp (-(x ^ 2) / (4 * t)))
  ring

theorem heatKernel_hasDerivAt_space {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => heatKernel t y) (-(x / (2 * t)) * heatKernel t x) x := by
  have he : HasDerivAt (fun y : ℝ => -(y ^ 2) / (4 * t)) (-(x / (2 * t))) x := by
    refine ((hasDerivAt_pow 2 x).neg.div_const (4 * t)).congr_deriv ?_
    field_simp [ht.ne']
    ring
  refine (he.exp.const_mul ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
  unfold heatKernel
  ring

theorem heatKernel_hasDerivAt_space_second {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => deriv (heatKernel t) y)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x) x := by
  have hd : deriv (heatKernel t) = fun y => -(y / (2 * t)) * heatKernel t y :=
    funext fun y => (heatKernel_hasDerivAt_space ht y).deriv
  rw [hd]
  refine ((((hasDerivAt_id' x).div_const (2 * t)).neg).mul
    (heatKernel_hasDerivAt_space ht x)).congr_deriv ?_
  change -(1 / (2 * t)) * heatKernel t x +
      (-(x / (2 * t))) * (-(x / (2 * t)) * heatKernel t x) =
    (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x
  field_simp [ht.ne']
  ring

theorem heatKernel_satisfies_heat_equation {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => heatKernel s x) t = deriv (fun y => deriv (heatKernel t) y) x :=
  (heatKernel_hasDerivAt_time ht x).deriv.trans (heatKernel_hasDerivAt_space_second ht x).deriv.symm

/-- Completing the square factors the product into its mass and a translated kernel. -/
private theorem heatKernel_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    heatKernel s (x - y) * heatKernel t y =
      heatKernel (s + t) x * heatKernel (s * t / (s + t)) (y - t * x / (s + t)) := by
  have hst := add_pos hs ht
  have hr := div_pos (mul_pos hs ht) hst
  have scale : (4 * Real.pi * s) * (4 * Real.pi * t) =
      (4 * Real.pi * (s + t)) * (4 * Real.pi * (s * t / (s + t))) := by
    field_simp [hst.ne']
  have exponent : -((x - y) ^ 2) / (4 * s) + -(y ^ 2) / (4 * t) =
      -(x ^ 2) / (4 * (s + t)) + -((y - t * x / (s + t)) ^ 2) / (4 * (s * t / (s + t))) := by
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  rw [heatKernel_eq_inv_sqrt hs, heatKernel_eq_inv_sqrt ht, heatKernel_eq_inv_sqrt hst,
    heatKernel_eq_inv_sqrt hr]
  conv_lhs =>
    rw [mul_mul_mul_comm, ← mul_inv, ← Real.sqrt_mul (show 0 ≤ 4 * Real.pi * s by positivity),
      ← Real.exp_add]
  conv_rhs =>
    rw [mul_mul_mul_comm, ← mul_inv, ← Real.sqrt_mul (show 0 ≤ 4 * Real.pi * (s + t) by positivity),
      ← Real.exp_add]
  rw [scale, exponent]

theorem heatKernel_conv_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ => heatKernel s (x - y) * heatKernel t y) := by
  simp_rw [heatKernel_product hs ht]
  exact ((heatKernel_integrable (div_pos (mul_pos hs ht) (add_pos hs ht))).comp_sub_right
    (t * x / (s + t))).const_mul _

theorem heatKernel_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, heatKernel s (x - y) * heatKernel t y = heatKernel (s + t) x := by
  simp_rw [heatKernel_product hs ht]
  rw [integral_const_mul, integral_sub_right_eq_self (heatKernel (s * t / (s + t))),
    heatKernel_mass_conservation (div_pos (mul_pos hs ht) (add_pos hs ht)), mul_one]

theorem heatKernel_le_peak {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ≤ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
  unfold heatKernel
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
    (by positivity))

theorem heatKernel_at_zero (t : ℝ) : heatKernel t 0 = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
  simp [heatKernel]

noncomputable def heatEvolution (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y : ℝ, heatKernel t (x - y) * u₀ y

private theorem heatEvolution_integrand_bound {t : ℝ} (ht : 0 < t) (x y u : ℝ) :
    ‖heatKernel t (x - y) * u‖ ≤ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * |u| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht _)]
  exact mul_le_mul_of_nonneg_right (heatKernel_le_peak ht _) (abs_nonneg u)

theorem heatEvolution_integrable {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ => heatKernel t (x - y) * u₀ y) := by
  have hc : Continuous (fun y : ℝ => heatKernel t (x - y)) := by
    unfold heatKernel
    fun_prop
  exact (hu₀.abs.const_mul _).mono' (hc.aestronglyMeasurable.mul hu₀.aestronglyMeasurable)
    (Eventually.of_forall fun y => heatEvolution_integrand_bound ht x y (u₀ y))

theorem heatEvolution_L1_Linf_decay {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀) {t : ℝ} (ht : 0 < t)
    (x : ℝ) : |heatEvolution u₀ t x| ≤
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * ∫ y : ℝ, |u₀ y| := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun y : ℝ => heatKernel t (x - y) * u₀ y)
    (hu₀.abs.const_mul _)
    (Eventually.of_forall fun y => heatEvolution_integrand_bound ht x y (u₀ y))

theorem heatEvolution_uniform_decay {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀) :
    ∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x : ℝ, |heatEvolution u₀ t x| < ε := by
  intro ε hε
  have hscale : Tendsto (fun t : ℝ => 4 * Real.pi * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show 0 < 4 * Real.pi by positivity)).mpr tendsto_id
  have hpeak : Tendsto (fun t : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).comp hscale
  have hbound : Tendsto (fun t : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      ∫ y : ℝ, |u₀ y|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpeak.mul_const (∫ y : ℝ, |u₀ y|)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hbound.eventually_lt_const hε)
  refine ⟨max T 1, zero_lt_one.trans_le (le_max_right _ _), fun t ht x => ?_⟩
  have ht' : 0 < t := zero_lt_one.trans_le ((le_max_right T 1).trans ht)
  exact (heatEvolution_L1_Linf_decay hu₀ ht' x).trans_lt (hT t ((le_max_left T 1).trans ht))

theorem heatEvolution_tendsto_zero {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀) (x : ℝ) :
    Tendsto (fun t => heatEvolution u₀ t x) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, _, hT⟩ := heatEvolution_uniform_decay hu₀ ε hε
  exact eventually_atTop.mpr ⟨T, fun t ht => by simpa only [Real.dist_eq, sub_zero] using hT t ht x⟩

theorem heatEvolution_gaussian_control {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) (x : ℝ) :
    heatEvolution (heatKernel t₀) t x = heatKernel (t + t₀) x :=
  heatKernel_semigroup ht ht₀ x

end GaussianHeatKernelFourierCore
