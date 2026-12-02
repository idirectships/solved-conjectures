import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/- Wallis integrals, the central binomial coefficient, and the factorial remainder. -/
namespace StirlingWallisAsymptoticsCore

open Real Filter Set
open scoped Topology BigOperators

noncomputable def wallisIntegral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(π / 2), sin x ^ n

theorem wallisIntegral_zero : wallisIntegral 0 = π / 2 := by
  simp [wallisIntegral]

theorem wallisIntegral_one : wallisIntegral 1 = 1 := by
  simp [wallisIntegral, integral_sin]

theorem wallisIntegral_add_two (n : ℕ) :
    wallisIntegral (n + 2) = ((n : ℝ) + 1) / (n + 2) * wallisIntegral n := by
  simp [wallisIntegral, integral_sin_pow]

theorem wallisIntegral_pos (n : ℕ) : 0 < wallisIntegral n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [wallisIntegral_zero]; positivity
  | one => rw [wallisIntegral_one]; norm_num
  | more n ih _ => rw [wallisIntegral_add_two]; positivity

theorem wallisIntegral_antitone_step (n : ℕ) : wallisIntegral (n + 1) ≤ wallisIntegral n := by
  apply intervalIntegral.integral_mono_on (by positivity)
    ((continuous_sin.pow _).intervalIntegrable ..) ((continuous_sin.pow _).intervalIntegrable ..)
  intro x hx
  exact pow_le_pow_of_le_one (sin_nonneg_of_mem_Icc ⟨hx.1, by linarith [hx.2, pi_pos]⟩)
    (sin_le_one x) (by omega)

theorem wallisIntegral_mul_succ (n : ℕ) :
    ((n : ℝ) + 1) * wallisIntegral (n + 1) * wallisIntegral n = π / 2 := by
  induction n with
  | zero => simp [wallisIntegral_one, wallisIntegral_zero]
  | succ n ih =>
    rw [wallisIntegral_add_two, ← ih, Nat.cast_succ]
    field_simp
    ring

theorem wallisIntegral_ratio_lower (n : ℕ) :
    (n : ℝ) / (n + 1) ≤ wallisIntegral (n + 1) / wallisIntegral n := by
  rw [le_div_iff₀ (wallisIntegral_pos n)]
  cases n with
  | zero => simpa using (wallisIntegral_pos 1).le
  | succ n =>
    rw [wallisIntegral_add_two, Nat.cast_succ, add_assoc]
    norm_num
    exact mul_le_mul_of_nonneg_left (wallisIntegral_antitone_step n) (by positivity)

theorem wallisIntegral_ratio_upper (n : ℕ) : wallisIntegral (n + 1) / wallisIntegral n ≤ 1 :=
  (div_le_one (wallisIntegral_pos n)).2 (wallisIntegral_antitone_step n)

private theorem tendsto_succ_ratio :
    Tendsto (fun n : ℕ => wallisIntegral (n + 1) / wallisIntegral n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h) tendsto_const_nhds
    _ wallisIntegral_ratio_upper
  intro n
  calc
    1 - ((n : ℝ) + 1)⁻¹ = n / ((n : ℝ) + 1) := by field_simp; ring
    _ ≤ _ := wallisIntegral_ratio_lower n

private theorem tendsto_double : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, fun n hn => by omega⟩

theorem tendsto_wallisIntegral_even_div_odd :
    Tendsto (fun n : ℕ => wallisIntegral (2 * n) / wallisIntegral (2 * n + 1)) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (tendsto_succ_ratio.comp tendsto_double).inv₀ (by norm_num)

private theorem wallis_partial_product (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ)) ^ 2 / ((2 * k - 1) * (2 * k + 1))) =
      π / 2 * (wallisIntegral (2 * n + 1) / wallisIntegral (2 * n)) := by
  induction n with
  | zero => simp [wallisIntegral_one, wallisIntegral_zero, pi_ne_zero]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.mul_succ,
      show 2 * n + 2 + 1 = (2 * n + 1) + 2 by omega,
      wallisIntegral_add_two (2 * n + 1), wallisIntegral_add_two (2 * n)]
    push_cast
    rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 by ring]
    field_simp [show wallisIntegral (2 * n) ≠ 0 from (wallisIntegral_pos _).ne']
    ring

theorem tendsto_wallis_product :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.Icc 1 n,
      (2 * (k : ℝ)) ^ 2 / ((2 * k - 1) * (2 * k + 1))) atTop (𝓝 (π / 2)) := by
  simp_rw [wallis_partial_product]
  simpa [Function.comp_def] using (tendsto_succ_ratio.comp tendsto_double).const_mul (π / 2)

theorem wallisIntegral_two_mul (n : ℕ) :
    wallisIntegral (2 * n) = (π / 2) * (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by
  induction n with
  | zero => simp [wallisIntegral_zero]
  | succ n ih =>
    have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    change wallisIntegral (2 * (n + 1)) = π / 2 * (Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1)
    rw [Nat.mul_succ, wallisIntegral_add_two, ih, pow_succ, ← Nat.centralBinom_eq_two_mul_choose]
    push_cast
    field_simp
    linear_combination -2 * h

private theorem choose_pos (n : ℕ) : 0 < (Nat.choose (2 * n) n : ℝ) := by
  exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)

theorem wallisIntegral_two_mul_add_one (n : ℕ) :
    wallisIntegral (2 * n + 1) = (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ)) := by
  have h := wallisIntegral_mul_succ (2 * n)
  rw [wallisIntegral_two_mul] at h
  push_cast at h
  apply (eq_div_iff (mul_pos (by positivity) (choose_pos n)).ne').2
  field_simp at h
  linear_combination h

/- Comparing consecutive integrals gives both square bounds before taking roots. -/
private theorem choose_sq_bounds (n : ℕ) :
    ((4 : ℝ) ^ n) ^ 2 ≤ π * ((n : ℝ) + 1 / 2) * (Nat.choose (2 * n) n : ℝ) ^ 2 ∧
    π * n * (Nat.choose (2 * n) n : ℝ) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := by
  have hc := choose_pos n
  have hlo := wallisIntegral_antitone_step (2 * n)
  have hhi := wallisIntegral_ratio_lower (2 * n)
  rw [le_div_iff₀ (wallisIntegral_pos _)] at hhi
  rw [wallisIntegral_two_mul, wallisIntegral_two_mul_add_one] at hlo hhi
  push_cast at hhi
  field_simp at hlo hhi
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

theorem centralBinom_lower (n : ℕ) :
    (4 : ℝ) ^ n / sqrt (π * ((n : ℝ) + 1 / 2)) ≤ (Nat.choose (2 * n) n : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity [choose_pos n])
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact (choose_sq_bounds n).1

theorem centralBinom_upper {n : ℕ} (hn : 1 ≤ n) :
    (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n / sqrt (π * (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact (choose_sq_bounds n).2

private theorem tendsto_recip_linear {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => 1 / (a * n + b)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ b (tendsto_natCast_atTop_atTop.const_mul_atTop ha))

theorem tendsto_centralBinom_asymptotic :
    Tendsto (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) * sqrt (π * n)) / (4 : ℝ) ^ n)
      atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_recip_linear (b := 1) (by norm_num : (0 : ℝ) < 2))).sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h) tendsto_const_nhds
  · filter_upwards with n
    have he : 1 - (2 * (n : ℝ) + 1)⁻¹ = (π * n) / (π * (n + 1 / 2)) := by
      field_simp
      ring
    rw [he, Real.sqrt_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have hl := (div_le_iff₀ (by positivity)).1 (centralBinom_lower n)
    calc
      _ ≤ sqrt (π * n) * ((Nat.choose (2 * n) n : ℝ) * sqrt (π * (n + 1 / 2))) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_le_one (by positivity)]
    exact (le_div_iff₀ (by positivity : 0 < sqrt (π * (n : ℝ)))).1 (centralBinom_upper hn)

/- The logarithmic increment is bounded by differentiating two rational corrections. -/
private noncomputable def logRatio (x : ℝ) := log ((1 + x) / (1 - x))
private noncomputable def lowerGap (x : ℝ) := logRatio x - 2 * x - 2 * x ^ 3 / 3
private noncomputable def upperGap (x : ℝ) :=
  2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) - logRatio x

private theorem logRatio_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt logRatio (2 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hs : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  unfold logRatio
  convert (((((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hm.ne').log
    (div_pos hp hm).ne')) using 1
  · rfl
  · simp [field, *]
    ring

private theorem lowerGap_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt lowerGap (2 * x ^ 4 / (1 - x ^ 2)) x := by
  have hd := hasDerivAt_id x
  have hs : 0 < 1 - x ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 + x) (by linarith : 0 < 1 - x)]
  unfold lowerGap
  convert (((logRatio_deriv hx hx').sub (hd.const_mul 2)).sub (((hd.pow 3).const_mul 2).div_const 3))
    using 1
  · rfl
  · simp [field, *]

private theorem upperGap_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt upperGap (4 * x ^ 4 / (3 * (1 - x ^ 2) ^ 2)) x := by
  have hd := hasDerivAt_id x
  have hs : 0 < 1 - x ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 + x) (by linarith : 0 < 1 - x)]
  unfold upperGap
  convert (((hd.const_mul 2).add (((hd.pow 3).const_mul 2).div
    (((hd.pow 2).const_sub 1).const_mul 3) (show 3 * (1 - x ^ 2) ≠ 0 by positivity))).sub (logRatio_deriv hx hx'))
    using 1
  · rfl
  · simp [field, *]
    ring

private theorem gap_pos {f d : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hzero : f 0 = 0) (hd : ∀ x, 0 ≤ x → x < 1 → HasDerivAt f (d x) x)
    (hp : ∀ x, 0 < x → x < 1 → 0 < d x) : 0 < f t := by
  have hm : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact fun x hx => (hd x hx.1 (hx.2.trans_lt ht')).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x hx.1.le (hx.2.trans ht')).deriv]
      exact hp x hx.1 (hx.2.trans ht')
  rw [← hzero]
  exact hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht

private theorem logRatio_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    2 * t + 2 * t ^ 3 / 3 < logRatio t ∧
      logRatio t < 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by
  have lo := gap_pos (f := lowerGap) ht ht' (by simp [lowerGap, logRatio])
    (fun _ => lowerGap_deriv) (fun x hx hx' => by
      have : 0 < 1 - x ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 + x) (by linarith : 0 < 1 - x)]
      positivity)
  have hi := gap_pos (f := upperGap) ht ht' (by simp [upperGap, logRatio])
    (fun _ => upperGap_deriv) (fun x hx hx' => by
      have : 0 < 1 - x ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 + x) (by linarith : 0 < 1 - x)]
      positivity)
  unfold lowerGap at lo
  unfold upperGap at hi
  constructor <;> linarith

private theorem log_increment_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) <
        (x + 1 / 2) * log ((x + 1) / x) - 1 ∧
    (x + 1 / 2) * log ((x + 1) / x) - 1 < 1 / (12 * x) - 1 / (12 * (x + 1)) := by
  have hx₀ : 0 < x := by linarith
  let t := 1 / (2 * x + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hs : 0 < 1 - t ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 + t) (by linarith : 0 < 1 - t)]
  have hr : logRatio t = log ((x + 1) / x) := by
    unfold logRatio t
    congr 1
    field_simp
    ring
  obtain ⟨hl, hu⟩ := logRatio_bounds ht ht'
  rw [hr] at hl hu
  have hp : 0 < x + 1 / 2 := by linarith
  constructor
  · calc
      _ = 12 / ((12 * x + 1) * (12 * (x + 1) + 1)) := by field_simp; ring
      _ < 1 / (3 * (2 * x + 1) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ = (x + 1 / 2) * (2 * t + 2 * t ^ 3 / 3) - 1 := by unfold t; field_simp; ring
      _ < _ := sub_lt_sub_right (mul_lt_mul_of_pos_left hl hp) _
  · calc
      _ < (x + 1 / 2) * (2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2))) - 1 :=
        sub_lt_sub_right (mul_lt_mul_of_pos_left hu hp) _
      _ = _ := by
        field_simp
        unfold t
        field_simp
        ring

noncomputable def stirlingLogErr (n : ℕ) : ℝ :=
  log (Nat.factorial n : ℝ) - ((n : ℝ) + 1 / 2) * log n + n

private theorem stirlingLogErr_step {n : ℕ} (hn : 1 ≤ n) :
    stirlingLogErr n - stirlingLogErr (n + 1) =
      ((n : ℝ) + 1 / 2) * log ((n + 1) / (n : ℝ)) - 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [stirlingLogErr, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    log_mul (by positivity : (n : ℝ) + 1 ≠ 0) (by positivity : (Nat.factorial n : ℝ) ≠ 0),
    log_div (by positivity : (n : ℝ) + 1 ≠ 0) hp.ne']
  ring

private noncomputable def lowerSeq (n : ℕ) := stirlingLogErr n - 1 / (12 * (n : ℝ))
private noncomputable def upperSeq (n : ℕ) := stirlingLogErr n - 1 / (12 * (n : ℝ) + 1)

private theorem corrected_steps {n : ℕ} (hn : 1 ≤ n) :
    lowerSeq n < lowerSeq (n + 1) ∧ upperSeq (n + 1) < upperSeq n := by
  have hb := log_increment_bounds (x := n) (by exact_mod_cast hn)
  rw [← stirlingLogErr_step hn] at hb
  simp only [lowerSeq, upperSeq, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith [hb.1, hb.2]

theorem stirlingLogErr_sub_upper_strictMonoOn :
    StrictMonoOn (fun n : ℕ => stirlingLogErr n - 1 / (12 * (n : ℝ))) (Ici 1) :=
  strictMonoOn_of_lt_succ ordConnected_Ici fun _ _ hn _ => (corrected_steps hn).1

theorem stirlingLogErr_sub_lower_strictAntiOn :
    StrictAntiOn (fun n : ℕ => stirlingLogErr n - 1 / (12 * (n : ℝ) + 1)) (Ici 1) :=
  strictAntiOn_of_succ_lt ordConnected_Ici fun _ _ hn _ => (corrected_steps hn).2

private noncomputable def limitErr := sSup (lowerSeq '' Ici 1)

private theorem lowerSeq_limit : Tendsto lowerSeq atTop (𝓝 limitErr) := by
  apply Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici
    stirlingLogErr_sub_upper_strictMonoOn.monotoneOn
  refine ⟨upperSeq 1, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  apply le_trans (b := upperSeq n)
  · have hp : 0 < (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  · exact stirlingLogErr_sub_lower_strictAntiOn.antitoneOn (mem_Ici.mpr le_rfl) hn hn

private theorem stirlingLogErr_limit : Tendsto stirlingLogErr atTop (𝓝 limitErr) := by
  have h := lowerSeq_limit.add (tendsto_recip_linear (b := 0) (by norm_num : (0 : ℝ) < 12))
  simpa [lowerSeq] using h

private theorem upperSeq_limit : Tendsto upperSeq atTop (𝓝 limitErr) := by
  unfold upperSeq
  simpa only [sub_zero] using stirlingLogErr_limit.sub
    (tendsto_recip_linear (b := 1) (by norm_num : (0 : ℝ) < 12))

private theorem strict_limit_bounds {n : ℕ} (hn : 1 ≤ n) :
    lowerSeq n < limitErr ∧ limitErr < upperSeq n := by
  have hn' : n + 1 ∈ Ici 1 := by simp
  constructor
  · apply (corrected_steps hn).1.trans_le
    apply ge_of_tendsto lowerSeq_limit
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    exact stirlingLogErr_sub_upper_strictMonoOn.monotoneOn hn' (hn'.trans hm) hm
  · apply lt_of_le_of_lt _ (corrected_steps hn).2
    apply le_of_tendsto upperSeq_limit
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    exact stirlingLogErr_sub_lower_strictAntiOn.antitoneOn hn' (hn'.trans hm) hm

/- The factorial identity at the doubled index fixes the constant left by telescoping. -/
private theorem log_central_identity {n : ℕ} (hn : 1 ≤ n) :
    log (((Nat.choose (2 * n) n : ℝ) * sqrt (π * n)) / (4 : ℝ) ^ n) =
      stirlingLogErr (2 * n) - 2 * stirlingLogErr n + log (sqrt (2 * π)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc := choose_pos n
  have hf : (Nat.choose (2 * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
      (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast (show (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial by
      simpa [show 2 * n - n = n by omega] using
        Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega))
  have hfour : log 4 = 2 * log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 2
    norm_num
  unfold stirlingLogErr
  rw [← hf]
  push_cast
  simp (disch := positivity) only [log_div, log_mul, log_sqrt, log_pow, hfour]
  ring

private theorem limitErr_eq : limitErr = log (sqrt (2 * π)) := by
  have h₁ := (stirlingLogErr_limit.comp tendsto_double).sub (stirlingLogErr_limit.const_mul 2)
  have h₂ := h₁.add_const (log (sqrt (2 * π)))
  have h₃ := tendsto_centralBinom_asymptotic.log (by norm_num)
  have h₄ := h₃.congr' (eventually_ge_atTop 1 |>.mono fun n hn => log_central_identity hn)
  have he := tendsto_nhds_unique h₂ h₄
  rw [log_one] at he
  linarith

theorem exp_stirlingLogErr_limit :
    Tendsto (fun n => exp (stirlingLogErr n)) atTop (𝓝 (sqrt (2 * π))) := by
  simpa only [Function.comp_def, limitErr_eq, exp_log (by positivity : 0 < sqrt (2 * π))] using
    (Real.continuous_exp.tendsto limitErr).comp stirlingLogErr_limit

private theorem log_factorial_ratio {n : ℕ} (hn : 1 ≤ n) :
    log ((Nat.factorial n : ℝ) / (sqrt (2 * π * n) * ((n : ℝ) / exp 1) ^ n)) =
      stirlingLogErr n - log (sqrt (2 * π)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  simp (disch := positivity) only [stirlingLogErr, log_div, log_mul, log_pow, log_sqrt, log_exp]
  ring

private theorem robbins_ratio_bounds {n : ℕ} (hn : 1 ≤ n) :
    exp (1 / (12 * (n : ℝ) + 1)) <
        (Nat.factorial n : ℝ) / (sqrt (2 * π * n) * ((n : ℝ) / exp 1) ^ n) ∧
    (Nat.factorial n : ℝ) / (sqrt (2 * π * n) * ((n : ℝ) / exp 1) ^ n) <
        exp (1 / (12 * (n : ℝ))) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := strict_limit_bounds hn
  unfold lowerSeq at hl
  unfold upperSeq at hu
  rw [limitErr_eq] at hl hu
  rw [← Real.lt_log_iff_exp_lt (by positivity), ← Real.log_lt_iff_lt_exp (by positivity),
    log_factorial_ratio hn]
  constructor <;> linarith

theorem robbins_stirling_lower {n : ℕ} (hn : 1 ≤ n) :
    sqrt (2 * π * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ) + 1)) <
      (Nat.factorial n : ℝ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  simpa only [mul_comm (exp _)] using (lt_div_iff₀ (by positivity)).1 (robbins_ratio_bounds hn).1

theorem robbins_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) <
      sqrt (2 * π * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ))) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  simpa only [mul_comm (exp _)] using (div_lt_iff₀ (by positivity)).1 (robbins_ratio_bounds hn).2

theorem tendsto_stirling_asymptotic :
    Tendsto (fun n : ℕ => (Nat.factorial n : ℝ) /
      (sqrt (2 * π * n) * ((n : ℝ) / exp 1) ^ n)) atTop (𝓝 1) := by
  have hlo := (Real.continuous_exp.tendsto 0).comp
    (tendsto_recip_linear (b := 1) (by norm_num : (0 : ℝ) < 12))
  have hhi := (Real.continuous_exp.tendsto 0).comp
    (tendsto_recip_linear (b := 0) (by norm_num : (0 : ℝ) < 12))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [exp_zero] using hlo)
    (by simpa only [Function.comp_def, add_zero, exp_zero] using hhi)
  · exact (eventually_ge_atTop 1).mono fun _ hn => (robbins_ratio_bounds hn).1.le
  · exact (eventually_ge_atTop 1).mono fun _ hn => (robbins_ratio_bounds hn).2.le

/- Small indices check the normalization of the integrals and both pairs of bounds. -/
theorem wallisIntegral_two : wallisIntegral 2 = π / 4 := by
  rw [wallisIntegral_add_two 0, wallisIntegral_zero]
  push_cast
  ring

theorem wallisIntegral_three : wallisIntegral 3 = 2 / 3 := by
  rw [wallisIntegral_add_two 1, wallisIntegral_one]
  norm_num

theorem wallisIntegral_four : wallisIntegral 4 = 3 * π / 16 := by
  rw [wallisIntegral_add_two 2, wallisIntegral_two]
  push_cast
  ring

theorem centralBinom_bounds_one :
    4 / sqrt (π * (3 / 2)) ≤ 2 ∧ 2 ≤ 4 / sqrt π := by
  have h := And.intro (centralBinom_lower 1) (centralBinom_upper (n := 1) (by decide))
  norm_num [Nat.choose] at h ⊢
  exact h

theorem centralBinom_bounds_two :
    16 / sqrt (π * (5 / 2)) ≤ 6 ∧ 6 ≤ 16 / sqrt (π * 2) := by
  have h := And.intro (centralBinom_lower 2) (centralBinom_upper (n := 2) (by decide))
  norm_num [Nat.choose] at h ⊢
  exact h

theorem centralBinom_bounds_three :
    64 / sqrt (π * (7 / 2)) ≤ 20 ∧ 20 ≤ 64 / sqrt (π * 3) := by
  have h := And.intro (centralBinom_lower 3) (centralBinom_upper (n := 3) (by decide))
  norm_num [Nat.choose] at h ⊢
  exact h

theorem robbins_stirling_bounds_one :
    sqrt (2 * π) * (1 / exp 1) * exp (1 / 13) < 1 ∧
      1 < sqrt (2 * π) * (1 / exp 1) * exp (1 / 12) := by
  have h := And.intro (robbins_stirling_lower (n := 1) (by decide))
    (robbins_stirling_upper (n := 1) (by decide))
  norm_num [Nat.factorial] at h ⊢
  exact h

theorem robbins_stirling_bounds_two :
    sqrt (4 * π) * (2 / exp 1) ^ 2 * exp (1 / 25) < 2 ∧
      2 < sqrt (4 * π) * (2 / exp 1) ^ 2 * exp (1 / 24) := by
  have h := And.intro (robbins_stirling_lower (n := 2) (by decide))
    (robbins_stirling_upper (n := 2) (by decide))
  simp only [Nat.cast_ofNat] at h
  rw [show 2 * π * 2 = 4 * π by ring] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

theorem robbins_stirling_bounds_three :
    sqrt (6 * π) * (3 / exp 1) ^ 3 * exp (1 / 37) < 6 ∧
      6 < sqrt (6 * π) * (3 / exp 1) ^ 3 * exp (1 / 36) := by
  have h := And.intro (robbins_stirling_lower (n := 3) (by decide))
    (robbins_stirling_upper (n := 3) (by decide))
  simp only [Nat.cast_ofNat] at h
  rw [show 2 * π * 3 = 6 * π by ring] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

end StirlingWallisAsymptoticsCore
