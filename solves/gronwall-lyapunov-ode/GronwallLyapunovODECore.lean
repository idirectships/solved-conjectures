import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GronwallLyapunovODE

open Set Filter
open scoped BigOperators Topology

section Gronwall

private theorem antitone_Icc_of_derivative {u du : ℝ → ℝ} {l r : ℝ}
    (h : ∀ s ∈ Icc l r, HasDerivAt u (du s) s ∧ du s ≤ 0) : AntitoneOn u (Icc l r) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc l r)
    (fun s hs => (h s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (h s (interior_subset hs)).1.hasDerivWithinAt)
    (fun s hs => (h s (interior_subset hs)).2)

private theorem exp_linear_deriv (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
  simpa using ((hasDerivAt_id' t).const_mul a).exp

theorem diff_gronwall_Icc {u u' : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t ∧ u' t ≤ a * u t)
    (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
    u t ≤ u t₀ * Real.exp (a * (t - t₀)) := by
  -- Multiplying by the integrating factor cancels the linear growth term.
  have hm : AntitoneOn (fun s => u s * Real.exp (-a * s)) (Icc t₀ t₁) := by
    apply antitone_Icc_of_derivative (du := fun s => (u' s - a * u s) * Real.exp (-a * s))
    intro s hs
    obtain ⟨hd, hle⟩ := h s hs
    constructor
    · convert hd.mul (exp_linear_deriv (-a) s) using 1; ring
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.exp_pos _).le
  have hle := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  calc
    u t = (u t * Real.exp (-a * t)) * Real.exp (a * t) := by
      rw [mul_assoc, ← Real.exp_add, show -a * t + a * t = 0 by ring]; simp
    _ ≤ (u t₀ * Real.exp (-a * t₀)) * Real.exp (a * t) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem diff_gronwall_Ici {u u' : ℝ → ℝ} {a t₀ : ℝ}
    (h : ∀ t ≥ t₀, HasDerivAt u (u' t) t ∧ u' t ≤ a * u t)
    (t : ℝ) (ht : t₀ ≤ t) : u t ≤ u t₀ * Real.exp (a * (t - t₀)) :=
  diff_gronwall_Icc (t₁ := t) (fun s hs => h s hs.1) t ⟨ht, le_rfl⟩

theorem diff_gronwall_inhom_Icc {u u' : ℝ → ℝ} {a b t₀ t₁ : ℝ} (ha : a ≠ 0)
    (h : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t ∧ u' t ≤ a * u t + b)
    (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
    u t ≤ u t₀ * Real.exp (a * (t - t₀)) + (b / a) * (Real.exp (a * (t - t₀)) - 1) := by
  have hshift := diff_gronwall_Icc (u := fun s => u s + b / a) (u' := u') (a := a)
    (t₀ := t₀) (t₁ := t₁) (fun s hs => ⟨(h s hs).1.add_const _,
      by simpa [mul_add, mul_div_cancel₀ _ ha, mul_comm a b, ← mul_div_assoc] using (h s hs).2⟩)
    t ht
  linarith

theorem diff_gronwall_inhom_zero_Icc {u u' : ℝ → ℝ} {b t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t ∧ u' t ≤ b)
    (t : ℝ) (ht : t ∈ Icc t₀ t₁) : u t ≤ u t₀ + b * (t - t₀) := by
  have hm : AntitoneOn (fun s => u s - b * s) (Icc t₀ t₁) := by
    apply antitone_Icc_of_derivative (du := fun s => u' s - b)
    intro s hs
    exact ⟨by simpa [Pi.sub_def] using (h s hs).1.sub ((hasDerivAt_id' s).const_mul b),
      sub_nonpos.mpr (h s hs).2⟩
  have hle := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp at hle
  linarith

theorem discrete_gronwall_affine {u : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ n, u (n + 1) ≤ (1 + a) * u n + b) (n : ℕ) :
    u n ≤ (1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      u (n + 1) ≤ (1 + a) * u n + b := h n
      _ ≤ (1 + a) * ((1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k) + b :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity)) b
      _ = _ := by rw [geom_sum_succ, pow_succ]; ring

theorem discrete_gronwall_affine_div {u : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ n, u (n + 1) ≤ (1 + a) * u n + b) (n : ℕ) :
    u n ≤ (1 + a) ^ n * u 0 + (b / a) * ((1 + a) ^ n - 1) := by
  have hle := discrete_gronwall_affine ha.le h n
  rw [geom_sum_eq (by linarith : 1 + a ≠ 1), add_sub_cancel_left] at hle
  convert hle using 1; ring

theorem discrete_gronwall_hom_exp {u : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h₀ : 0 ≤ u 0)
    (h : ∀ n, u (n + 1) ≤ (1 + a) * u n) (n : ℕ) :
    u n ≤ u 0 * Real.exp (a * n) := by
  have hle := discrete_gronwall_affine (b := 0) ha (by simpa using h) n
  simp only [zero_mul, add_zero] at hle
  rw [mul_comm a, Real.exp_nat_mul, mul_comm (u 0)]
  exact hle.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp a) n) h₀)

theorem discrete_gronwall_sum_prod {u β : ℕ → ℝ} {α : ℝ} (hβ : ∀ k, 0 ≤ β k)
    (h : ∀ n, u n ≤ α + ∑ k ∈ Finset.range n, β k * u k) (n : ℕ) :
    u n ≤ α * ∏ k ∈ Finset.range n, (1 + β k) := by
  -- The partial upper bound satisfies a multiplicative recurrence even when α is negative.
  let S (m : ℕ) := α + ∑ k ∈ Finset.range m, β k * u k
  have hstep (m : ℕ) : S (m + 1) ≤ (1 + β m) * S m := by
    calc
      S (m + 1) = S m + β m * u m := by simp [S, Finset.sum_range_succ, add_assoc]
      _ ≤ S m + β m * S m := add_le_add_right (mul_le_mul_of_nonneg_left (h m) (hβ m)) _
      _ = _ := by ring
  apply (h n).trans
  change S n ≤ _
  induction n with
  | zero => simp [S]
  | succ n ih =>
    calc
      S (n + 1) ≤ (1 + β n) * S n := hstep n
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hβ n))
      _ = _ := by rw [Finset.prod_range_succ]; ring

theorem discrete_gronwall_sum_exp {u β : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α) (hβ : ∀ k, 0 ≤ β k)
    (h : ∀ n, u n ≤ α + ∑ k ∈ Finset.range n, β k * u k) (n : ℕ) :
    u n ≤ α * Real.exp (∑ k ∈ Finset.range n, β k) :=
  (discrete_gronwall_sum_prod hβ h n).trans
    (mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum _ hβ) hα)

end Gronwall

private theorem exp_double (z : ℝ) : Real.exp (2 * z) = Real.exp z ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

section ODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x y : ℝ → E} {f : ℝ → E → E} {L t₀ t₁ : ℝ}

theorem hasDerivAt_norm_sq_sub {x' y' : E} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => ‖x s - y s‖ ^ 2)
      (2 * inner ℝ (x t - y t) (x' - y')) t :=
  (hx.sub hy).norm_sq

theorem ode_continuous_dependence_Icc (_hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc t₀ t₁, ∀ u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivAt x (f t (x t)) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivAt y (f t (y t)) t)
    (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
    ‖x t - y t‖ ≤ ‖x t₀ - y t₀‖ * Real.exp (L * (t - t₀)) := by
  -- The squared distance is differentiable even where the trajectories meet.
  have hs := diff_gronwall_Icc (u := fun s => ‖x s - y s‖ ^ 2) (a := 2 * L)
    (t₀ := t₀) (t₁ := t₁) (fun s h => ⟨hasDerivAt_norm_sq_sub (hx s h) (hy s h), by
      calc
        2 * inner ℝ _ _ ≤ 2 * (‖x s - y s‖ * ‖f s (x s) - f s (y s)‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
        _ ≤ 2 * (‖x s - y s‖ * (L * ‖x s - y s‖)) := by
          gcongr
          exact hlip s h _ _
        _ = _ := by ring⟩) t ht
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [mul_pow, mul_assoc, exp_double] using hs

theorem ode_uniqueness_Icc (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc t₀ t₁, ∀ u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivAt x (f t (x t)) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivAt y (f t (y t)) t)
    (h₀ : x t₀ = y t₀) (t : ℝ) (ht : t ∈ Icc t₀ t₁) : x t = y t := by
  simpa [h₀, sub_eq_zero] using ode_continuous_dependence_Icc hL hlip hx hy t ht

theorem ode_continuous_dependence_Ici (hL : 0 ≤ L)
    (hlip : ∀ t ≥ t₀, ∀ u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hx : ∀ t ≥ t₀, HasDerivAt x (f t (x t)) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y (f t (y t)) t)
    (t : ℝ) (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ ‖x t₀ - y t₀‖ * Real.exp (L * (t - t₀)) :=
  ode_continuous_dependence_Icc (t₁ := t) hL (fun s hs => hlip s hs.1)
    (fun s hs => hx s hs.1) (fun s hs => hy s hs.1) t ⟨ht, le_rfl⟩

theorem ode_uniqueness_Ici (hL : 0 ≤ L)
    (hlip : ∀ t ≥ t₀, ∀ u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hx : ∀ t ≥ t₀, HasDerivAt x (f t (x t)) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y (f t (y t)) t)
    (h₀ : x t₀ = y t₀) (t : ℝ) (ht : t₀ ≤ t) : x t = y t := by
  simpa [h₀, sub_eq_zero] using ode_continuous_dependence_Ici hL hlip hx hy t ht

end ODE

section Lyapunov

variable {E : Type*}
variable {V : E → ℝ} {x : ℝ → E} {dV : ℝ → ℝ} {t₀ t₁ c₁ c₂ α : ℝ}

theorem lyapunov_monotone_Icc [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun s => V (x s)) (dV t) t ∧ dV t ≤ 0)
    (t : ℝ) (ht : t ∈ Icc t₀ t₁) : V (x t) ≤ V (x t₀) :=
  antitone_Icc_of_derivative h (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem lyapunov_monotone_Ici [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ t ≥ t₀, HasDerivAt (fun s => V (x s)) (dV t) t ∧ dV t ≤ 0)
    (t : ℝ) (ht : t₀ ≤ t) : V (x t) ≤ V (x t₀) :=
  lyapunov_monotone_Icc (t₁ := t) (fun s hs => h s hs.1) t ⟨ht, le_rfl⟩

private theorem norm_bound_of_quadratic [NormedAddCommGroup E] {p q : E} {r : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hr : 0 ≤ r) (h : c₁ * ‖p‖ ^ 2 ≤ c₂ * ‖q‖ ^ 2 * r ^ 2) :
    ‖p‖ ≤ Real.sqrt (c₂ / c₁) * ‖q‖ * r := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)]
  apply (mul_le_mul_iff_right₀ hc₁).mp
  calc
    c₁ * ‖p‖ ^ 2 ≤ c₂ * ‖q‖ ^ 2 * r ^ 2 := h
    _ = _ := by field_simp

theorem lyapunov_norm_bound_Ici [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hV : ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ V u ∧ V u ≤ c₂ * ‖u‖ ^ 2)
    (h : ∀ t ≥ t₀, HasDerivAt (fun s => V (x s)) (dV t) t ∧ dV t ≤ 0)
    (t : ℝ) (ht : t₀ ≤ t) : ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * ‖x t₀‖ := by
  have hle := (hV (x t)).1.trans ((lyapunov_monotone_Ici h t ht).trans (hV (x t₀)).2)
  simpa using norm_bound_of_quadratic hc₁ hc₂ zero_le_one (by simpa using hle)

theorem lyapunov_stability_eps_delta [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hV : ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ V u ∧ V u ≤ c₂ * ‖u‖ ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : ℝ → E) (dV : ℝ → ℝ),
      (∀ t ≥ t₀, HasDerivAt (fun s => V (x s)) (dV t) t ∧ dV t ≤ 0) →
      ‖x t₀‖ < δ → ∀ t ≥ t₀, ‖x t‖ < ε := by
  have hK : 0 < Real.sqrt (c₂ / c₁) := Real.sqrt_pos.2 (div_pos hc₂ hc₁)
  refine ⟨ε / Real.sqrt (c₂ / c₁), div_pos hε hK, fun x dV h h₀ t ht => ?_⟩
  exact (lyapunov_norm_bound_Ici hc₁ hc₂ hV h t ht).trans_lt
    (by simpa [mul_comm] using (lt_div_iff₀ hK).mp h₀)

theorem lyapunov_exp_decay_V_Ici [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ t ≥ t₀, HasDerivAt (fun s => V (x s)) (dV t) t ∧ dV t ≤ -α * V (x t))
    (t : ℝ) (ht : t₀ ≤ t) :
    V (x t) ≤ V (x t₀) * Real.exp (-α * (t - t₀)) :=
  diff_gronwall_Ici h t ht

theorem lyapunov_exp_decay_norm_Ici [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hV : ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ V u ∧ V u ≤ c₂ * ‖u‖ ^ 2)
    (h : ∀ t ≥ t₀, HasDerivAt (fun s => V (x s)) (dV t) t ∧ dV t ≤ -α * V (x t))
    (t : ℝ) (ht : t₀ ≤ t) :
    ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * ‖x t₀‖ * Real.exp (-(α / 2) * (t - t₀)) := by
  apply norm_bound_of_quadratic hc₁ hc₂ (Real.exp_pos _).le
  calc
    c₁ * ‖x t‖ ^ 2 ≤ V (x t) := (hV _).1
    _ ≤ V (x t₀) * Real.exp (-α * (t - t₀)) := lyapunov_exp_decay_V_Ici h t ht
    _ ≤ (c₂ * ‖x t₀‖ ^ 2) * Real.exp (-α * (t - t₀)) :=
      mul_le_mul_of_nonneg_right (hV _).2 (Real.exp_pos _).le
    _ = _ := by rw [← exp_double]; congr 2; ring

theorem lyapunov_exp_tendsto_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hV : ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ V u ∧ V u ≤ c₂ * ‖u‖ ^ 2)
    (h : ∀ t ≥ t₀, HasDerivAt (fun s => V (x s)) (dV t) t ∧ dV t ≤ -α * V (x t)) :
    Tendsto (fun t => ‖x t‖) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (x t))
    ((eventually_ge_atTop t₀).mono fun t ht => lyapunov_exp_decay_norm_Ici hc₁ hc₂ hV h t ht)
  have hshift : Tendsto (fun t : ℝ => t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have he := Real.tendsto_exp_atBot.comp
    (hshift.const_mul_atTop_of_neg (show -(α / 2) < 0 by linarith))
  simpa [Function.comp_def] using he.const_mul (Real.sqrt (c₂ / c₁) * ‖x t₀‖)

end Lyapunov

section Oscillators

noncomputable def harmonicEnergy (ω : ℝ) (x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v t ^ 2 + ω ^ 2 * x t ^ 2)

variable {ω γ : ℝ} {x v : ℝ → ℝ}

private theorem harmonicEnergy_deriv {t acc : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v acc t) :
    HasDerivAt (harmonicEnergy ω x v) (v t * (acc + ω ^ 2 * x t)) t := by
  convert ((hv.pow 2).add ((hx.pow 2).const_mul (ω ^ 2))).const_mul (1 / 2 : ℝ) using 1
  · rfl
  · norm_num; ring

theorem undamped_oscillator_energy_deriv
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-(ω ^ 2) * x t) t)
    (t : ℝ) : HasDerivAt (harmonicEnergy ω x v) 0 t := by
  simpa using harmonicEnergy_deriv (ω := ω) (hx t) (hv t)

private theorem eq_initial_of_zero_deriv {u : ℝ → ℝ} (h : ∀ t, HasDerivAt u 0 t)
    (t : ℝ) : u t = u 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

theorem undamped_oscillator_energy_conserved
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-(ω ^ 2) * x t) t)
    (t : ℝ) : harmonicEnergy ω x v t = harmonicEnergy ω x v 0 :=
  eq_initial_of_zero_deriv (undamped_oscillator_energy_deriv hx hv) t

theorem undamped_oscillator_cosine_witness (A ω : ℝ) :
    let x := fun t => A * Real.cos (ω * t)
    let v := fun t => -A * ω * Real.sin (ω * t)
    (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (-(ω ^ 2) * x t) t) ∧
      ∀ t, harmonicEnergy ω x v t = (1 / 2 : ℝ) * A ^ 2 * ω ^ 2 := by
  dsimp only
  have hω (t : ℝ) : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · convert ((hω t).cos.const_mul A) using 1; ring
  · convert ((hω t).sin.const_mul (-A * ω)) using 1; ring
  · calc
      _ = (1 / 2 : ℝ) * A ^ 2 * ω ^ 2 *
          (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by unfold harmonicEnergy; ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem damped_oscillator_energy_deriv
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-2 * γ * v t - ω ^ 2 * x t) t)
    (t : ℝ) : HasDerivAt (harmonicEnergy ω x v) (-2 * γ * v t ^ 2) t := by
  convert harmonicEnergy_deriv (ω := ω) (hx t) (hv t) using 1
  ring

theorem damped_oscillator_energy_dissipation (hγ : 0 < γ)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-2 * γ * v t - ω ^ 2 * x t) t) :
    (∀ t ≥ 0, harmonicEnergy ω x v t ≤ harmonicEnergy ω x v 0) ∧
      ∀ t, v t ≠ 0 → -2 * γ * v t ^ 2 < 0 := by
  constructor
  · intro t ht
    have hrate (s : ℝ) : -2 * γ * v s ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have h := diff_gronwall_inhom_zero_Icc (b := 0) (t₀ := 0) (t₁ := t)
      (fun s _ => ⟨damped_oscillator_energy_deriv hx hv s, hrate s⟩) t ⟨ht, le_rfl⟩
    simpa using h
  · intro t ht
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero ht)

end Oscillators

section LinearDecay

variable {x : ℝ → ℝ} {α : ℝ}

theorem linear_decay_exact_solution (h : ∀ t, HasDerivAt x (-α * x t) t)
    (t : ℝ) : x t = x 0 * Real.exp (-α * t) := by
  have hd (s : ℝ) : HasDerivAt (fun r => x r * Real.exp (α * r)) 0 s := by
    convert (h s).mul (exp_linear_deriv α s) using 1; ring
  have hc := eq_initial_of_zero_deriv hd t
  simp only [mul_zero, Real.exp_zero, mul_one] at hc
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_ne_zero _)]
  exact hc

theorem linear_decay_lyapunov_exact (h : ∀ t, HasDerivAt x (-α * x t) t)
    (t : ℝ) : x t ^ 2 = x 0 ^ 2 * Real.exp (-2 * α * t) := by
  rw [linear_decay_exact_solution h t, mul_pow, ← exp_double]
  congr 2
  ring

theorem linear_decay_tendsto_zero (hα : 0 < α) (h : ∀ t, HasDerivAt x (-α * x t) t) :
    Tendsto x atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hx : x = fun t => x 0 * Real.exp (-α * t) := funext (linear_decay_exact_solution h)
  rw [hx]
  simpa [Function.comp_def] using he.const_mul (x 0)

end LinearDecay

end GronwallLyapunovODE
