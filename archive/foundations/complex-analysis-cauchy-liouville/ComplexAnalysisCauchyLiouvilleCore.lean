import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Defs

/-
# Complex Analysis Core: Cauchy Integral Theory, Liouville, Maximum Modulus, and Schwarz Lemma

This standalone module formalizes foundational theorems of one-variable complex analysis:

1. **Cauchy Integral Theorem, Cauchy Integral Formula, and Mean Value Property** on disks.
2. **Cauchy Derivative Estimates, Liouville Theorem, and Polynomial-Growth Liouville Corollaries**
   (including affine rigidity for entire functions of linear growth).
3. **Fundamental Theorem of Algebra (proved via Liouville theorem)**, the **Maximum Modulus
   Principle** for local maxima on preconnected open sets, and **Schwarz Lemma (inequality form)**.
4. **Concrete Non-Vacuity Controls** on `z ^ 2`, `Complex.exp`, and `z / (2 - z)` over the unit
   disk.
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace ComplexAnalysisCauchyLiouvilleCore

/- ## Section 1: Cauchy Integral Theorem, Cauchy Integral Formula, and Mean Value Property -/

/-- **Cauchy Integral Theorem on a Closed Disk:**
If `f : ℂ → ℂ` is complex differentiable on `closedBall c R` with `0 ≤ R`, then its circle
integral around `C(c, R)` vanishes. -/
theorem cauchy_integral_theorem_closedBall {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    (∮ z in C(c, R), f z) = 0 :=
  (hf.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR

/-- **Cauchy Integral Formula on a Disk:**
If `f : ℂ → ℂ` is complex differentiable on `closedBall c R` with `0 < R` and `w ∈ ball c R`,
then `(2 * π * I)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z = f w`. -/
theorem cauchy_integral_formula_disk {c w : ℂ} {R : ℝ} (_hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hw : w ∈ ball c R) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) = f w :=
  (hf.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    hw

/-- **Mean Value Property (Circle-Average Form):**
If `f : ℂ → ℂ` is complex differentiable on `closedBall c R` with `0 ≤ R`, then its circle
average `Real.circleAverage f c R` equals `f c`. -/
theorem mean_value_property_circleAverage {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    Real.circleAverage f c R = f c := by
  have hdiff : DiffContOnCl ℂ f (ball c |R|) := by
    rw [abs_of_nonneg hR]
    exact (hf.mono closure_ball_subset_closedBall).diffContOnCl
  exact hdiff.circleAverage

/-- **Mean Value Property (Explicit Angular Integral Form):**
If `f : ℂ → ℂ` is complex differentiable on `closedBall c R` with `0 ≤ R`, then
`f c = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f (c + R * exp (θ * I))`. -/
theorem mean_value_property_angular {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    f c = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have havg := mean_value_property_circleAverage hR hf
  rw [← havg, Real.circleAverage_def]
  simp only [circleMap, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

/- ## Section 2: Cauchy Derivative Estimates and Liouville Theorem -/

/-- **Cauchy Estimate for the `n`-th Derivative:**
If `0 < R`, `f : ℂ → ℂ` is complex differentiable on `closedBall c R`, and `‖f z‖ ≤ M` for every
`z ∈ sphere c R`, then `‖iteratedDeriv n f c‖ ≤ (Nat.factorial n : ℝ) * M / R ^ n`. -/
theorem cauchy_estimate_iteratedDeriv {c : ℂ} {R M : ℝ} (n : ℕ) (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ ≤ (Nat.factorial n : ℝ) * M / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hf.mono closure_ball_subset_closedBall).diffContOnCl hM

/-- **Cauchy Estimate for the First Derivative:**
If `0 < R`, `f : ℂ → ℂ` is complex differentiable on `closedBall c R`, and `‖f z‖ ≤ M` for every
`z ∈ sphere c R`, then `‖deriv f c‖ ≤ M / R`. -/
theorem cauchy_estimate_deriv {c : ℂ} {R M : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R := by
  simpa [iteratedDeriv_one, Nat.factorial_one, pow_one] using
    cauchy_estimate_iteratedDeriv 1 hR hf hM

/-- **Liouville Theorem (Two-Point Form):**
Every bounded entire function `f : ℂ → ℂ` is constant. -/
theorem liouville_constant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M) :
    ∀ z w : ℂ, f z = f w := by
  rcases hb with ⟨M, hM⟩
  have hbdd : Bornology.IsBounded (range f) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [mem_closedBall_zero_iff]
    exact (hM z).trans (le_max_left M 0)
  exact hf.apply_eq_apply_of_bounded hbdd

/-- **Liouville Theorem (Existential Constant Form):**
Every bounded entire function `f : ℂ → ℂ` equals a fixed constant everywhere. -/
theorem liouville_exists_const {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c :=
  ⟨f 0, fun z => liouville_constant hf hb z 0⟩

/-- **Polynomial-Growth Liouville Corollary (Pointwise Form):**
If `f : ℂ → ℂ` is entire and `‖f z‖ ≤ C * (1 + ‖z‖ ^ d)` for all `z : ℂ`, then
`iteratedDeriv (d + 1) f z = 0` for every `z : ℂ`. -/
theorem liouville_polynomial_growth_pointwise {f : ℂ → ℂ} {d : ℕ} (hf : Differentiable ℂ f)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖ ^ d)) :
    ∀ z : ℂ, iteratedDeriv (d + 1) f z = 0 := by
  rcases hgrowth with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : (0 : ℝ) < 1 + ‖(0 : ℂ)‖ ^ d := by positivity
    nlinarith [norm_nonneg (f 0)]
  intro z
  have hle : ∀ R : ℝ, 0 < R →
      ‖iteratedDeriv (d + 1) f z‖ ≤
        ((Nat.factorial (d + 1) : ℝ) * C * (1 + (‖z‖ + R) ^ d)) / R ^ (d + 1) := by
    intro R hR
    have hbound : ∀ w ∈ sphere z R, ‖f w‖ ≤ C * (1 + (‖z‖ + R) ^ d) := by
      intro w hw
      have hw_norm : ‖w‖ ≤ ‖z‖ + R := by
        have hdist : ‖w - z‖ = R := mem_sphere_iff_norm.mp hw
        calc
          ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z‖ + R := by rw [hdist, add_comm]
      calc
        ‖f w‖ ≤ C * (1 + ‖w‖ ^ d) := hC w
        _ ≤ C * (1 + (‖z‖ + R) ^ d) := by
          gcongr
    have hcauchy :=
      cauchy_estimate_iteratedDeriv (d + 1) hR hf.differentiableOn hbound
    simpa [mul_assoc] using hcauchy
  have htend :
      Tendsto (fun R : ℝ =>
        ((Nat.factorial (d + 1) : ℝ) * C * (1 + (‖z‖ + R) ^ d)) / R ^ (d + 1))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => (‖z‖ / R + 1) ^ d * R⁻¹) atTop (𝓝 ((0 + 1) ^ d * 0)) := by
      refine Tendsto.mul ?_ tendsto_inv_atTop_zero
      refine (Tendsto.add ?_ tendsto_const_nhds).pow d
      exact tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ => (R ^ (d + 1))⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (Nat.succ_ne_zero d)).inv_tendsto_atTop
    have hsum : Tendsto (fun R : ℝ =>
        (Nat.factorial (d + 1) : ℝ) * C * ((R ^ (d + 1))⁻¹ + (‖z‖ / R + 1) ^ d * R⁻¹))
        atTop (𝓝 ((Nat.factorial (d + 1) : ℝ) * C * (0 + (0 + 1) ^ d * 0))) :=
      tendsto_const_nhds.mul (h2.add h1)
    simp only [zero_add, one_pow, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRne : R ≠ 0 := hR.ne'
    have hpow : (‖z‖ + R) ^ d / R ^ (d + 1) = (‖z‖ / R + 1) ^ d * R⁻¹ := by
      rw [pow_succ, ← div_div, ← div_pow, add_div, div_self hRne, div_eq_mul_inv]
    rw [← hpow]
    ring
  have hnorm_le : ‖iteratedDeriv (d + 1) f z‖ ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hle R hR
  exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))

/-- **Polynomial-Growth Liouville Corollary (Functional Form):**
If `f : ℂ → ℂ` is entire and `‖f z‖ ≤ C * (1 + ‖z‖ ^ d)` for all `z : ℂ`, then
`iteratedDeriv (d + 1) f = 0`. -/
theorem liouville_polynomial_growth {f : ℂ → ℂ} {d : ℕ} (hf : Differentiable ℂ f)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖ ^ d)) :
    iteratedDeriv (d + 1) f = 0 :=
  funext (liouville_polynomial_growth_pointwise hf hgrowth)

/-- **Linear-Growth Entire Functions are Affine (Explicit Formula):**
If `f : ℂ → ℂ` is entire and satisfies `‖f z‖ ≤ C * (1 + ‖z‖)` for all `z : ℂ`, then
`f z = deriv f 0 * z + f 0` for all `z : ℂ`. -/
theorem liouville_linear_growth_eq_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)) :
    ∀ z : ℂ, f z = deriv f 0 * z + f 0 := by
  have hgrowth1 : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖ ^ 1) := by
    simpa [pow_one] using hgrowth
  have hderiv2 : ∀ z : ℂ, deriv (deriv f) z = 0 := by
    intro z
    have h := liouville_polynomial_growth_pointwise (d := 1) hf hgrowth1 z
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hderiv_diff : Differentiable ℂ (deriv f) :=
    (hf.contDiff (n := 2)).differentiable_iteratedDeriv 1 (by norm_num) |> fun h => by
      simpa [iteratedDeriv_one] using h
  have hderiv_const : ∀ z : ℂ, deriv f z = deriv f 0 :=
    fun z => is_const_of_deriv_eq_zero hderiv_diff hderiv2 z 0
  let g : ℂ → ℂ := fun z => f z - deriv f 0 * z
  have hg_diff : Differentiable ℂ g :=
    hf.sub ((differentiable_const (deriv f 0)).mul differentiable_id)
  have hg_deriv : ∀ z : ℂ, deriv g z = 0 := by
    intro z
    have h1 : HasDerivAt f (deriv f z) z := (hf z).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => deriv f 0 * w) (deriv f 0) z := by
      simpa using (hasDerivAt_id z).const_mul (deriv f 0)
    have hsub : HasDerivAt g (deriv f z - deriv f 0) z := h1.fun_sub h2
    rw [hsub.deriv, hderiv_const z, sub_self]
  intro z
  have hgz : g z = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv z 0
  dsimp [g] at hgz
  simp only [mul_zero, sub_zero] at hgz
  linear_combination hgz

/-- **Linear-Growth Entire Functions are Affine (Existential Form):**
If `f : ℂ → ℂ` is entire and satisfies `‖f z‖ ≤ C * (1 + ‖z‖)` for all `z : ℂ`, then
there exist `a b : ℂ` such that `∀ z : ℂ, f z = a * z + b`. -/
theorem liouville_linear_growth_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)) :
    ∃ a b : ℂ, ∀ z : ℂ, f z = a * z + b :=
  ⟨deriv f 0, f 0, liouville_linear_growth_eq_affine hf hgrowth⟩

/- ## Section 3: Fundamental Theorem of Algebra (via Liouville), Maximum Modulus, and Schwarz Lemma -/

/-- **Fundamental Theorem of Algebra (via Liouville Theorem):**
Every nonconstant complex polynomial `p : Polynomial ℂ` (`0 < p.natDegree`) has a complex root.
The proof proceeds directly by contradiction via Liouville theorem on `z ↦ (p.eval z)⁻¹`. -/
theorem fundamental_theorem_of_algebra_via_liouville (p : Polynomial ℂ)
    (hdeg : 0 < p.natDegree) : ∃ z : ℂ, p.eval z = 0 := by
  by_contra hno
  push Not at hno
  have hdiff_inv : Differentiable ℂ (fun z : ℂ => (p.eval z)⁻¹) :=
    p.differentiable.inv hno
  set n : ℕ := p.natDegree
  have hp_ne : p ≠ 0 := by
    intro h0
    simp [n, h0] at hdeg
  have hlc_pos : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  set S : ℝ := ∑ i ∈ Finset.range n, ‖p.coeff i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set R : ℝ := max 1 ((S + 1) / ‖p.leadingCoeff‖)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_nonneg : 0 ≤ R := zero_le_one.trans hR_ge1
  have hlarge : ∀ z : ℂ, R ≤ ‖z‖ → (1 : ℝ) ≤ ‖p.eval z‖ := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := hR_ge1.trans hz
    have hz_lc : S + 1 ≤ ‖p.leadingCoeff‖ * ‖z‖ := by
      have hdiv : (S + 1) / ‖p.leadingCoeff‖ ≤ ‖z‖ := (le_max_right _ _).trans hz
      have hmul := (div_le_iff₀ hlc_pos).mp hdiv
      linarith
    have heval : p.eval z =
        p.leadingCoeff * z ^ n + ∑ i ∈ Finset.range n, p.coeff i * z ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hsum_le : ‖∑ i ∈ Finset.range n, p.coeff i * z ^ i‖ ≤ S * ‖z‖ ^ (n - 1) := by
      calc
        ‖∑ i ∈ Finset.range n, p.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, ‖p.coeff i‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          have hi_le : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hi_le) (norm_nonneg _)
        _ = S * ‖z‖ ^ (n - 1) := by rw [← Finset.sum_mul]
    have hpow_ge1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
    have hlead_eq : ‖p.leadingCoeff * z ^ n‖ = (‖p.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (n - 1) := by
      rw [norm_mul, norm_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hdeg]
    have htri : ‖p.leadingCoeff * z ^ n‖ - ‖∑ i ∈ Finset.range n, p.coeff i * z ^ i‖ ≤
        ‖p.eval z‖ := by
      rw [heval]
      have h := norm_sub_norm_le (p.leadingCoeff * z ^ n)
        (-(∑ i ∈ Finset.range n, p.coeff i * z ^ i))
      simpa [sub_neg_eq_add, norm_neg] using h
    have hstep : (S + 1) * ‖z‖ ^ (n - 1) ≤ (‖p.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (n - 1) :=
      mul_le_mul_of_nonneg_right hz_lc (by positivity)
    linarith
  have hcompact : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  have hcont_on : ContinuousOn (fun z : ℂ => ‖(p.eval z)⁻¹‖) (closedBall (0 : ℂ) R) :=
    hdiff_inv.continuous.norm.continuousOn
  rcases hcompact.exists_bound_of_continuousOn hcont_on with ⟨M, hM⟩
  have hbound : ∃ B : ℝ, ∀ z : ℂ, ‖(p.eval z)⁻¹‖ ≤ B := by
    refine ⟨max M 1, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ R
    · have hzmem : z ∈ closedBall (0 : ℂ) R := by
        simpa [mem_closedBall_zero_iff] using hz
      have hMz := hM z hzmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hMz
      exact hMz.trans (le_max_left M 1)
    · have hge1 : (1 : ℝ) ≤ ‖p.eval z‖ := hlarge z (le_of_not_ge hz)
      have hinv_le : ‖(p.eval z)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hge1
      exact hinv_le.trans (le_max_right M 1)
  have hinv_const : ∀ z : ℂ, (p.eval z)⁻¹ = (p.eval 0)⁻¹ :=
    fun z => liouville_constant hdiff_inv hbound z 0
  have heval_const : ∀ z : ℂ, p.eval z = p.eval 0 := by
    intro z
    exact inv_injective (hinv_const z)
  have hp_eq : p = Polynomial.C (p.eval 0) := by
    apply Polynomial.funext
    intro z
    simpa [Polynomial.eval_C] using heval_const z
  have hdeg0 : p.natDegree = 0 := by
    rw [hp_eq]
    exact Polynomial.natDegree_C _
  omega

/-- **Maximum Modulus Principle (Local Maximum Form on Preconnected Open Sets):**
If `U : Set ℂ` is open and preconnected, `f : ℂ → ℂ` is complex differentiable on `U`, `z₀ ∈ U`,
and `z ↦ ‖f z‖` attains a local maximum at `z₀`, then `f` is constant on `U`. -/
theorem maximum_modulus_principle_localMax {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hmax : IsLocalMax (fun z => ‖f z‖) z₀) :
    EqOn f (fun _ => f z₀) U := by
  have hd_nhds : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z := by
    filter_upwards [hU_open.mem_nhds hz₀] with z hz
    exact hf.differentiableAt (hU_open.mem_nhds hz)
  have hev_eq : ∀ᶠ z in 𝓝 z₀, f z = f z₀ :=
    Complex.eventually_eq_of_isLocalMax_norm hd_nhds hmax
  have han_f : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU_open
  have han_c : AnalyticOnNhd ℂ (fun _ : ℂ => f z₀) U := analyticOnNhd_const
  exact han_f.eqOn_of_preconnected_of_eventuallyEq han_c hU_conn hz₀ hev_eq

/-- **Schwarz Lemma (Pointwise Modulus Bound):**
If `f : ℂ → ℂ` is complex differentiable on the unit disk `ball 0 1`, `f 0 = 0`, and
`∀ z ∈ ball 0 1, ‖f z‖ ≤ 1`, then `‖f z‖ ≤ ‖z‖` for all `z ∈ ball 0 1`. -/
theorem schwarz_lemma_norm_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ ‖z‖ := by
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    simpa [mem_closedBall_zero_iff] using hbound z hz
  intro z hz
  exact Complex.norm_le_norm_of_mapsTo_ball hf hmaps hf0 (mem_ball_zero_iff.mp hz)

/-- **Schwarz Lemma (Derivative Bound at the Origin):**
If `f : ℂ → ℂ` is complex differentiable on the unit disk `ball 0 1`, `f 0 = 0`, and
`∀ z ∈ ball 0 1, ‖f z‖ ≤ 1`, then `‖deriv f 0‖ ≤ 1`. -/
theorem schwarz_lemma_deriv_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    ‖deriv f 0‖ ≤ 1 := by
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) 1) := by
    intro z hz
    simpa [hf0, mem_closedBall_zero_iff] using hbound z hz
  exact Complex.norm_deriv_le_one_of_mapsTo_ball hf hmaps zero_lt_one

/-- **Schwarz Lemma (Combined Inequality Form):**
Packages both the pointwise bound `∀ z ∈ ball 0 1, ‖f z‖ ≤ ‖z‖` and the derivative bound
`‖deriv f 0‖ ≤ 1`. -/
theorem schwarz_lemma {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 :=
  ⟨schwarz_lemma_norm_le hf hf0 hbound, schwarz_lemma_deriv_le_one hf hf0 hbound⟩

/- ## Section 4: Concrete Non-Vacuity Controls -/

/- ### Control 1: `f(z) = z ^ 2` on the Unit Disk -/

/-- The circle integral of `z ^ 2` over the unit circle vanishes. -/
theorem control_sq_circleIntegral :
    (∮ z in C((0 : ℂ), (1 : ℝ)), z ^ 2) = 0 :=
  cauchy_integral_theorem_closedBall zero_le_one (differentiable_id.pow 2).differentiableOn

/-- The Cauchy integral formula recovers `w ^ 2` for every `w` in the open unit disk. -/
theorem control_sq_cauchy_formula {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • (z ^ 2)) =
      w ^ 2 :=
  cauchy_integral_formula_disk zero_lt_one (differentiable_id.pow 2).differentiableOn hw

/-- The mean value of `z ^ 2` around the unit circle is `0`. -/
theorem control_sq_mean_value :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((0 : ℂ) + (1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 =
      0 := by
  have h := mean_value_property_angular (c := (0 : ℂ)) (R := (1 : ℝ)) zero_le_one
    (f := fun z : ℂ => z ^ 2) (differentiable_id.pow 2).differentiableOn
  simpa using h.symm

/-- First derivative check and Cauchy estimate verification for `z ^ 2` at `0`. -/
theorem control_sq_deriv_zero :
    ‖deriv (fun z : ℂ => z ^ 2) 0‖ = 0 ∧ ‖deriv (fun z : ℂ => z ^ 2) 0‖ ≤ (1 : ℝ) / 1 := by
  have hderiv : deriv (fun z : ℂ => z ^ 2) 0 = 0 := by simp
  refine ⟨by simp [hderiv], ?_⟩
  exact cauchy_estimate_deriv (c := (0 : ℂ)) (R := (1 : ℝ)) (M := (1 : ℝ)) zero_lt_one
    (differentiable_id.pow 2).differentiableOn (fun z hz => by
      have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
      simp [norm_pow, hz1])

/-- Second derivative check showing tightness of the Cauchy estimate for `z ^ 2` at `0`. -/
theorem control_sq_iteratedDeriv_two_zero :
    ‖iteratedDeriv 2 (fun z : ℂ => z ^ 2) 0‖ = 2 ∧
      ‖iteratedDeriv 2 (fun z : ℂ => z ^ 2) 0‖ ≤ (Nat.factorial 2 : ℝ) * 1 / (1 : ℝ) ^ 2 := by
  have h1 : deriv (fun z : ℂ => z ^ 2) = fun z : ℂ => 2 * z := by
    funext z
    simp
  have h2 : iteratedDeriv 2 (fun z : ℂ => z ^ 2) 0 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    simp
  refine ⟨by simp [h2], ?_⟩
  exact cauchy_estimate_iteratedDeriv (c := (0 : ℂ)) (R := (1 : ℝ)) (M := (1 : ℝ)) 2 zero_lt_one
    (differentiable_id.pow 2).differentiableOn (fun z hz => by
      have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
      simp [norm_pow, hz1])

/- ### Control 2: `Complex.exp` on the Unit Disk -/

/-- The circle integral of `Complex.exp` over the unit circle vanishes. -/
theorem control_exp_circleIntegral :
    (∮ z in C((0 : ℂ), (1 : ℝ)), Complex.exp z) = 0 :=
  cauchy_integral_theorem_closedBall zero_le_one Complex.differentiable_exp.differentiableOn

/-- The Cauchy integral formula for `Complex.exp` at the origin yields `1`. -/
theorem control_exp_cauchy_formula_zero :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), (1 : ℝ)), z⁻¹ • Complex.exp z) = 1 := by
  have h := cauchy_integral_formula_disk (c := (0 : ℂ)) (w := (0 : ℂ)) (R := (1 : ℝ))
    zero_lt_one Complex.differentiable_exp.differentiableOn (mem_ball_self zero_lt_one)
  simpa [Complex.exp_zero] using h

/-- The mean value property for `Complex.exp` on the unit circle yields `1`. -/
theorem control_exp_mean_value_zero :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  have h := mean_value_property_angular (c := (0 : ℂ)) (R := (1 : ℝ)) zero_le_one
    Complex.differentiable_exp.differentiableOn
  simpa [Complex.exp_zero] using h.symm

/-- Every iterated derivative of `Complex.exp` at `0` equals `1`. -/
theorem control_exp_iteratedDeriv_zero (n : ℕ) :
    iteratedDeriv n Complex.exp 0 = 1 := by
  have h : iteratedDeriv n Complex.exp = Complex.exp := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      exact Complex.deriv_exp
  rw [h, Complex.exp_zero]

/- ### Control 3: `f(z) = z / (2 - z)` on the Unit Disk -/

/-- The Möbius map `z ↦ z / (2 - z)` is complex differentiable on the closed unit disk. -/
theorem control_mobius_differentiableOn_closedBall :
    DifferentiableOn ℂ (fun z : ℂ => z / (2 - z)) (closedBall (0 : ℂ) 1) := by
  refine differentiableOn_id.div ((differentiableOn_const (2 : ℂ)).sub differentiableOn_id) ?_
  intro z hz hzero
  have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
  have hzeq : z = 2 := by linear_combination -hzero
  rw [hzeq] at hz1
  norm_num at hz1

/-- On the open unit disk, `‖z / (2 - z)‖ ≤ 1`. -/
theorem control_mobius_norm_le_one :
    ∀ z ∈ ball (0 : ℂ) 1, ‖z / (2 - z)‖ ≤ 1 := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hdenom : 1 < ‖(2 : ℂ) - z‖ := by
    have htri : ‖(2 : ℂ)‖ - ‖z‖ ≤ ‖(2 : ℂ) - z‖ := norm_sub_norm_le (2 : ℂ) z
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  rw [norm_div]
  have hpos : 0 < ‖(2 : ℂ) - z‖ := by linarith
  rw [div_le_one hpos]
  linarith

/-- Schwarz lemma applies to `z ↦ z / (2 - z)` on `ball 0 1`, giving `‖z / (2 - z)‖ ≤ ‖z‖` and
`‖deriv (fun z => z / (2 - z)) 0‖ ≤ 1`. -/
theorem control_mobius_schwarz :
    (∀ z ∈ ball (0 : ℂ) 1, ‖z / (2 - z)‖ ≤ ‖z‖) ∧
      ‖deriv (fun z : ℂ => z / (2 - z)) 0‖ ≤ 1 :=
  schwarz_lemma
    (control_mobius_differentiableOn_closedBall.mono ball_subset_closedBall)
    (by simp)
    control_mobius_norm_le_one

/-- Exact derivative of `z ↦ z / (2 - z)` at `0` is `2⁻¹`. -/
theorem control_mobius_deriv_zero :
    deriv (fun z : ℂ => z / (2 - z)) 0 = (2 : ℂ)⁻¹ := by
  have hnum : HasDerivAt (fun z : ℂ => z) 1 (0 : ℂ) := hasDerivAt_id 0
  have hden : HasDerivAt (fun z : ℂ => (2 : ℂ) - z) (-1) (0 : ℂ) := by
    simpa using (hasDerivAt_const (0 : ℂ) (2 : ℂ)).fun_sub (hasDerivAt_id 0)
  have hdiv : HasDerivAt (fun z : ℂ => z / (2 - z))
      ((1 * ((2 : ℂ) - 0) - 0 * (-1)) / ((2 : ℂ) - 0) ^ 2) (0 : ℂ) :=
    hnum.fun_div hden (by norm_num : (2 : ℂ) - 0 ≠ 0)
  rw [hdiv.deriv]
  norm_num

/-- Cauchy integral formula for `z ↦ z / (2 - z)` for `w` in the open unit disk integrated over the unit circle. -/
theorem control_mobius_cauchy_formula {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • (z / (2 - z))) = w / (2 - w) :=
  cauchy_integral_formula_disk zero_lt_one control_mobius_differentiableOn_closedBall hw

end ComplexAnalysisCauchyLiouvilleCore
