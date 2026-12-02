import Mathlib

/-!
# SU(2) Weyl Characters, Independent-Plaquette Area Law, and Lattice Walk-Counting Majorant

This standalone Lean 4 / Mathlib module proves three analytic and combinatorial building
blocks for `SU(2)` lattice gauge theory with zero `sorry`, zero `native_decide`, and only
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **SU(2) Weyl Characters & Orthogonality:** Using index `n = 2j` (twice the spin) in the
   conjugacy angle `θ ∈ [0, π]`, proves the Chebyshev recurrence, Clebsch–Gordan product
   rule (`su2Char_mul`), dimension bound (`abs_su2Char_le_dim`), and exact orthogonality
   (`weyl_orthogonality`) against the normalized Weyl density `(2/π) sin² θ`.
2. **Wilson Character Coefficients & Independent-Plaquette Area Law:** Under the coupling
   convention `exp (β * tr U) = exp (2 * β * cos θ)` (so `β_here = β_std / 2`), folds the
   Weyl integral around `π / 2` to prove `0 < c₁/c₀ < 1`, `c₁/c₀ ≤ tanh (2β)`, and
   `c₁/c₀ < 1/8` for `0 < β < 1/16` (i.e. `β_std < 1/8`), and evaluates the factorized
   independent-plaquette expectation `independentPlaquetteCharExpectation`.
3. **Nearest-Neighbor Lattice Walk-Counting Majorant:** Proves `walkCount d x y n ≤ (2d)^n`,
   vanishing prefix for `n < l1Dist x y`, and exponential decay of the walk generating
   function `∑' n, walkCount d x y n * ε^n` whenever `(2d) * ε < 1`, specializing at `d = 4`
   with `ε = c₁(β) / c₀(β) < 1/8` for `0 < β < 1/16`.

## Honest Scope Notice (What Is NOT Formalized Here)

**These are kernel-checked finite-model and analytic building blocks, NOT a proof of a 4D
interacting Yang–Mills mass gap or continuum limit** (the Clay Millennium problem remains
open). Specifically:
- **Coupling convention:** The Wilson weight here is `exp (β * su2Char 1 θ) = exp (2β cos θ)`,
  so `β_here = β_std / 2` relative to the `exp (β_std cos θ)` convention; `β < 1/16`
  corresponds to `β_std < 1/8`.
- **Peter–Weyl completeness not proved:** `su2Char_mul`, `weyl_orthogonality`,
  `weylIntegral_one`, and `abs_su2Char_le_dim` are proved independently and are not on the
  dependency path of `su2Coeff`; completeness `exp (β χ₁) = ∑ d_n c_n χ_n` is not formalized.
- **Independent-plaquette modeling hypothesis (no Migdal–Witten reduction):**
  `independentPlaquetteCharExpectation` builds independent-plaquette factorization into its
  definition on an arbitrary finite index set `P`. The Migdal–Witten loop-to-plaquette
  convolution identity (`E[χ_j(UV)]/d_j = (E[χ_j(U)]/d_j)(E[χ_j(V)]/d_j)`) and axial-gauge
  reduction from links/holonomies are **not** formalized here.
- **Walk majorant, not an interacting 4D polymer expansion or transfer-matrix gap:**
  `walkDecayRate d ε = -log (2d ε)` bounds the nearest-neighbor walk generating function
  (counting walks with backtracking) and is **not** a transfer-matrix/Hamiltonian spectral
  gap or an interacting 4D plaquette-polymer cluster expansion. In particular, `β < 1/16` is
  the convergence threshold for the 4D walk majorant (`8ε < 1`) only, not a 4D strong-coupling
  cluster-expansion convergence radius (where plaquette-polymer entropy exceeds `2d` per step).
-/

open scoped BigOperators

noncomputable section

namespace YangMillsSU2Phase2

/-! ## Weyl characters and their products -/

open Polynomial.Chebyshev

/-- Spin-`n/2` character as a function of the SU(2) conjugacy angle. -/
def su2Char (n : ℕ) (θ : ℝ) : ℝ := (U ℝ n).eval (Real.cos θ)

@[simp] theorem su2Char_zero (θ : ℝ) : su2Char 0 θ = 1 := by simp [su2Char]

@[simp] theorem su2Char_one (θ : ℝ) : su2Char 1 θ = 2 * Real.cos θ := by simp [su2Char]

theorem su2Char_two (θ : ℝ) : su2Char 2 θ = 4 * (Real.cos θ) ^ 2 - 1 := by
  norm_num [su2Char, U_two]

theorem su2Char_mul_sin (n : ℕ) (θ : ℝ) :
    su2Char n θ * Real.sin θ = Real.sin ((n + 1 : ℕ) * θ) := by
  simp [su2Char]

theorem su2Char_eq_sin_div_sin (n : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    su2Char n θ = Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ :=
  (eq_div_iff hθ).2 (su2Char_mul_sin n θ)

theorem su2Char_zero_angle (n : ℕ) : su2Char n 0 = (n : ℝ) + 1 := by
  simp [su2Char, U_eval_one]

theorem su2Char_pi (n : ℕ) :
    su2Char n Real.pi = (-1 : ℝ) ^ n * ((n : ℝ) + 1) := by
  simp [su2Char]

theorem su2Char_symm (n : ℕ) (θ : ℝ) :
    su2Char n (Real.pi - θ) = (-1 : ℝ) ^ n * su2Char n θ := by
  simp [su2Char, Real.cos_pi_sub, U_eval_neg]

theorem abs_su2Char_le_dim (n : ℕ) (θ : ℝ) : |su2Char n θ| ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : su2Char (n + 1) θ = Real.cos θ * su2Char n θ + Real.cos ((n + 1 : ℝ) * θ) := by
      simp [su2Char, U_eq_X_mul_U_add_T ℝ (n : ℤ)]
    rw [h]
    calc
      _ ≤ |Real.cos θ| * |su2Char n θ| + |Real.cos ((n + 1 : ℝ) * θ)| := by
        simpa only [abs_mul] using abs_add_le (Real.cos θ * su2Char n θ) _
      _ ≤ (n : ℝ) + 1 + 1 := by
        grw [Real.abs_cos_le_one, Real.abs_cos_le_one, one_mul, ih]
      _ = _ := by push_cast; ring

private theorem char_recurrence (n : ℕ) (θ : ℝ) :
    su2Char (n + 2) θ = 2 * Real.cos θ * su2Char (n + 1) θ - su2Char n θ := by
  simp [su2Char, U_add_two ℝ (n : ℤ)]

theorem su2Char_one_mul_succ (n : ℕ) (θ : ℝ) :
    su2Char 1 θ * su2Char (n + 1) θ = su2Char n θ + su2Char (n + 2) θ := by
  rw [su2Char_one, char_recurrence]
  ring

theorem su2Char_one_mul_zero (θ : ℝ) : su2Char 1 θ * su2Char 0 θ = su2Char 1 θ := by simp

/-- Removing the outermost summand lowers both tensor indices by one. -/
private theorem char_product_step (m n : ℕ) (θ : ℝ) :
    su2Char (m + 1) θ * su2Char (n + 1) θ =
      su2Char (m + n + 2) θ + su2Char m θ * su2Char n θ := by
  induction m generalizing n with
  | zero => simpa [add_comm] using su2Char_one_mul_succ n θ
  | succ m ih =>
    have h := ih (n + 1)
    rw [show m + (n + 1) + 2 = m + 1 + n + 2 by omega] at h
    rw [char_recurrence n] at h
    rw [char_recurrence m]
    linarith only [h]

/-- Clebsch–Gordan decomposition in the character ring, including spin zero. -/
theorem su2Char_mul (m n : ℕ) (θ : ℝ) :
    su2Char m θ * su2Char n θ =
      ∑ k ∈ Finset.range (min m n + 1), su2Char (m + n - 2 * k) θ := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [char_product_step, ih, show min (m + 1) (n + 1) = min m n + 1 by omega]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [mul_zero, Nat.sub_zero]
      rw [add_comm (∑ _ ∈ _, _)]
      rw [show m.succ + n.succ = m + n + 2 by omega]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega

/-! ## Weyl integration -/

/-- Normalized Weyl integral in the conjugacy angle. -/
def weylIntegral (f : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ ^ 2

private theorem integral_cos_mode (k : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos (k * θ)) = if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]
  · rw [intervalIntegral.integral_comp_mul_left Real.cos (by exact_mod_cast hk), integral_cos]
    simp [Real.sin_int_mul_pi]

theorem weyl_orthogonality (m n : ℕ) :
    weylIntegral (fun θ => su2Char m θ * su2Char n θ) = if m = n then 1 else 0 := by
  let a : ℤ := m + 1
  let b : ℤ := n + 1
  have h (θ : ℝ) : su2Char m θ * su2Char n θ * Real.sin θ ^ 2 =
      (Real.cos (((a - b : ℤ) : ℝ) * θ) - Real.cos (((a + b : ℤ) : ℝ) * θ)) / 2 := by
    have hm := su2Char_mul_sin m θ
    have hn := su2Char_mul_sin n θ
    have ht := Real.two_mul_sin_mul_sin ((a : ℝ) * θ) ((b : ℝ) * θ)
    simp only [Int.cast_sub, Int.cast_add, sub_mul, add_mul]
    rw [← ht]
    simp [a, b] at *
    rw [← hm, ← hn]
    ring
  unfold weylIntegral
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..), integral_cos_mode, integral_cos_mode,
    ite_eq_right (show a + b ≠ 0 by dsimp [a, b]; omega)]
  by_cases hmn : m = n
  · simp [hmn, a, b, Real.pi_ne_zero]
  · simp [ite_eq_right (show a - b ≠ 0 by dsimp [a, b]; omega), hmn]

theorem weylIntegral_one : weylIntegral (fun _ => 1) = 1 := by
  simpa using weyl_orthogonality 0 0

/-! ## Wilson coefficients and the independent-plaquette area law -/

open Real (exp cos sin sinh cosh tanh)
open scoped Real

/-- Wilson character coefficient divided by the representation dimension `n + 1`,
under the coupling convention `exp (β * su2Char 1 θ) = exp (2 * β * cos θ)`
(i.e. `β_here = β_std / 2`). -/
def su2Coeff (n : ℕ) (β : ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * weylIntegral (fun θ => exp (β * su2Char 1 θ) * su2Char n θ)

theorem su2Coeff_zero_integral (β : ℝ) : su2Coeff 0 β =
    (2 / π) * ∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * sin θ ^ 2 := by
  simp [su2Coeff, weylIntegral, mul_left_comm, mul_assoc]

theorem su2Coeff_one_integral (β : ℝ) : su2Coeff 1 β =
    (2 / π) * ∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * cos θ * sin θ ^ 2 := by
  simp only [su2Coeff, Nat.cast_one, su2Char_one, weylIntegral]
  have h (θ : ℝ) : exp (β * (2 * cos θ)) * (2 * cos θ) * sin θ ^ 2 =
      2 * (exp (2 * β * cos θ) * cos θ * sin θ ^ 2) := by ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Reflect the second half of the interval around its midpoint. -/
private theorem integral_fold (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ θ in (0 : ℝ)..π, f θ) = ∫ θ in (0 : ℝ)..π / 2, f θ + f (π - θ) := by
  have hr : Continuous (fun θ => f (π - θ)) := by fun_prop
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hr.intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_left, sub_zero, show π - π / 2 = π / 2 by ring,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..)]

theorem su2Coeff_zero_folded (β : ℝ) : su2Coeff 0 β =
    (4 / π) * ∫ θ in (0 : ℝ)..π / 2, cosh (2 * β * cos θ) * sin θ ^ 2 := by
  rw [su2Coeff_zero_integral, integral_fold _ (by fun_prop)]
  have h (θ : ℝ) : exp (2 * β * cos θ) * sin θ ^ 2 +
      exp (2 * β * cos (π - θ)) * sin (π - θ) ^ 2 =
      2 * (cosh (2 * β * cos θ) * sin θ ^ 2) := by
    rw [Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, Real.cosh_eq]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem su2Coeff_one_folded (β : ℝ) : su2Coeff 1 β =
    (4 / π) * ∫ θ in (0 : ℝ)..π / 2, sinh (2 * β * cos θ) * cos θ * sin θ ^ 2 := by
  rw [su2Coeff_one_integral, integral_fold _ (by fun_prop)]
  have h (θ : ℝ) : exp (2 * β * cos θ) * cos θ * sin θ ^ 2 +
      exp (2 * β * cos (π - θ)) * cos (π - θ) * sin (π - θ) ^ 2 =
      2 * (sinh (2 * β * cos θ) * cos θ * sin θ ^ 2) := by
    simp only [Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, Real.sinh_eq]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem integral_pos_of_witness {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ x ∈ Set.Ioc 0 b, 0 ≤ f x)
    (hp : ∃ x ∈ Set.Icc 0 b, 0 < f x) : 0 < ∫ x in (0 : ℝ)..b, f x := by
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) hb continuousOn_const hf.continuousOn hn hp

theorem su2Coeff_zero_pos (β : ℝ) : 0 < su2Coeff 0 β := by
  rw [su2Coeff_zero_integral]
  apply mul_pos (by positivity)
  apply integral_pos_of_witness Real.pi_pos _ (by fun_prop) (fun _ _ => by positivity)
  exact ⟨π / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩

private theorem cos_nonneg_half {θ : ℝ} (h : θ ∈ Set.Icc 0 (π / 2)) : 0 ≤ cos θ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2⟩

theorem su2Coeff_one_pos {β : ℝ} (hβ : 0 < β) : 0 < su2Coeff 1 β := by
  rw [su2Coeff_one_folded]
  apply mul_pos (by positivity)
  apply integral_pos_of_witness (by positivity) _ (by fun_prop)
  · intro θ h
    have hc := cos_nonneg_half ⟨h.1.le, h.2⟩
    exact mul_nonneg (mul_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) hc) (sq_nonneg _)
  · have hc : 0 < cos (π / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < π / 4 by positivity)
      (show π / 4 < π by linarith [Real.pi_pos])
    exact ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩,
      mul_pos (mul_pos (Real.sinh_pos_iff.2 (by positivity)) hc) (pow_pos hs 2)⟩

theorem su2Coeff_one_lt_zero (β : ℝ) : su2Coeff 1 β < su2Coeff 0 β := by
  rw [su2Coeff_one_integral, su2Coeff_zero_integral]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos (by fun_prop) (by fun_prop)
  · intro θ _
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) (sq_nonneg _)
  · exact ⟨π / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩

theorem su2Coeff_ratio_bounds {β : ℝ} (hβ : 0 < β) :
    0 < su2Coeff 1 β / su2Coeff 0 β ∧ su2Coeff 1 β / su2Coeff 0 β < 1 :=
  ⟨div_pos (su2Coeff_one_pos hβ) (su2Coeff_zero_pos β),
    (div_lt_one (su2Coeff_zero_pos β)).2 (su2Coeff_one_lt_zero β)⟩

theorem su2Coeff_ratio_le_tanh {β : ℝ} (hβ : 0 < β) :
    su2Coeff 1 β / su2Coeff 0 β ≤ tanh (2 * β) := by
  apply (div_le_iff₀ (su2Coeff_zero_pos β)).2
  rw [su2Coeff_zero_folded, su2Coeff_one_folded, mul_left_comm (tanh _),
    ← intervalIntegral.integral_const_mul (tanh _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity)
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)
  intro θ h
  let u := 2 * β * cos θ
  have hu : 0 ≤ u := mul_nonneg (by positivity) (cos_nonneg_half h)
  have hub : u ≤ 2 * β := mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  have hs := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hub)
  rw [Real.sinh_sub] at hs
  have hle : sinh u ≤ tanh (2 * β) * cosh u := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, le_div_iff₀ (Real.cosh_pos _)]
    linarith only [hs]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (Real.sinh_nonneg_iff.2 hu) (Real.cos_le_one θ)).trans hle)
    (sq_nonneg _)

/-- Bounding the derivative of sinh on the interval gives tanh x ≤ x for x ≥ 0. -/
private theorem tanh_le_argument {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  have hi : (∫ t in (0 : ℝ)..x, cosh t) = sinh x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sinh t)
      (Real.continuous_cosh.intervalIntegrable ..)]
    simp
  rw [← hi]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..x, cosh x := by
      apply intervalIntegral.integral_mono_on hx (Real.continuous_cosh.intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..)
      intro t ht
      exact Real.cosh_le_cosh.2 (by simpa only [abs_of_nonneg ht.1, abs_of_nonneg hx] using ht.2)
    _ = _ := by simp

/-- Walk-majorant threshold: for `0 < β < 1/16` (equivalently `β_std < 1/8` under
`exp (2β cos θ)`), the character ratio satisfies `c₁/c₀ < 1/8`, which is the convergence
threshold `(2d)ε < 1` at `d = 4` for the nearest-neighbor walk majorant below (not a 4D
interacting plaquette-polymer cluster-expansion radius). -/
theorem su2Coeff_ratio_lt_one_eighth {β : ℝ} (hβ : 0 < β) (hb : β < 1 / 16) :
    su2Coeff 1 β / su2Coeff 0 β < 1 / 8 :=
  ((su2Coeff_ratio_le_tanh hβ).trans (tanh_le_argument (by positivity))).trans_lt (by linarith)

/-- Per-plaquette fundamental string tension (in lattice units) under the `exp (2β cos θ)`
coupling convention. -/
def su2StringTension (β : ℝ) : ℝ := -Real.log (su2Coeff 1 β / su2Coeff 0 β)

theorem su2StringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < su2StringTension β :=
  neg_pos.2 (Real.log_neg (su2Coeff_ratio_bounds hβ).1 (su2Coeff_ratio_bounds hβ).2)

/-- Fundamental character normalized to one at the identity. -/
def fundCharNorm (θ : ℝ) : ℝ := su2Char 1 θ / 2

@[simp] theorem fundCharNorm_eq_cos (θ : ℝ) : fundCharNorm θ = cos θ := by
  simp [fundCharNorm]

private theorem coeff_one_insertion (β : ℝ) :
    weylIntegral (fun θ => exp (β * su2Char 1 θ) * fundCharNorm θ) = su2Coeff 1 β := by
  rw [su2Coeff_one_integral]
  simp [weylIntegral, mul_left_comm, mul_assoc]

private theorem coeff_zero_weight (β : ℝ) :
    weylIntegral (fun θ => exp (β * su2Char 1 θ)) = su2Coeff 0 β := by simp [su2Coeff]

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Modeling hypothesis: plaquette variables on `P` are independent; the Migdal–Witten
loop-to-plaquette convolution reduction is not formalized here. This defines the normalized
product of independent per-plaquette Weyl integrals with `fundCharNorm` inserted on `R`. -/
def independentPlaquetteCharExpectation (β : ℝ) (R : Finset P) : ℝ :=
  (∏ p : P, if p ∈ R then weylIntegral (fun θ => exp (β * su2Char 1 θ) * fundCharNorm θ)
    else weylIntegral (fun θ => exp (β * su2Char 1 θ))) / ∏ _ : P, su2Coeff 0 β

theorem independentPlaquetteCharExpectation_eq_ratio_pow (β : ℝ) (R : Finset P) :
    independentPlaquetteCharExpectation β R = (su2Coeff 1 β / su2Coeff 0 β) ^ R.card := by
  unfold independentPlaquetteCharExpectation
  rw [coeff_one_insertion, coeff_zero_weight, ← Finset.prod_div_distrib]
  simp_rw [ite_div, div_self (su2Coeff_zero_pos β).ne']
  simp [div_pow]

theorem independentPlaquetteCharExpectation_eq_exp_neg_area {β : ℝ} (hβ : 0 < β) (R : Finset P) :
    independentPlaquetteCharExpectation β R = exp (-su2StringTension β * (R.card : ℝ)) := by
  rw [independentPlaquetteCharExpectation_eq_ratio_pow, su2StringTension, neg_neg, mul_comm,
    Real.exp_nat_mul, Real.exp_log (su2Coeff_ratio_bounds hβ).1]

theorem independentPlaquetteChar_rectangle {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    independentPlaquetteCharExpectation β (Finset.univ : Finset (Fin m × Fin n)) =
      exp (-su2StringTension β * ((m * n : ℕ) : ℝ)) := by
  simp [independentPlaquetteCharExpectation_eq_exp_neg_area hβ]

/-! ## Nearest-neighbor walks and the walk-counting majorant -/

/-- Integer lattice of dimension `d`. -/
abbrev LatticePoint (d : ℕ) := Fin d → ℤ

/-- Lattice `ℓ¹` (Manhattan) distance between two points in `ℤ^d`. -/
def l1Dist {d : ℕ} (x y : LatticePoint d) : ℕ :=
  ∑ i : Fin d, Int.natAbs (x i - y i)

/-- A coordinate and a sign, with `true` denoting its positive direction. -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- Apply a single nearest-neighbor unit step in `ℤ^d`. -/
def applyStep {d : ℕ} (x : LatticePoint d) (s : Step d) : LatticePoint d :=
  fun i => x i + if i = s.1 then (if s.2 then 1 else -1) else 0

/-- Follow the steps in increasing order of their indices. -/
def walkEnd {d : ℕ} (x : LatticePoint d) {n : ℕ} (w : Fin n → Step d) : LatticePoint d :=
  match n with
  | 0 => x
  | _ + 1 => walkEnd (applyStep x (w 0)) (Fin.tail w)

/-- Number of `n`-step nearest-neighbor walks in `ℤ^d` from `x` to `y`
(includes backtracking walks). -/
def walkCount (d : ℕ) (x y : LatticePoint d) (n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → Step d // walkEnd x w = y}

private theorem l1_triangle {d : ℕ} (x z y : LatticePoint d) :
    l1Dist x y ≤ l1Dist x z + l1Dist z y := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sub_add_sub_cancel] using Int.natAbs_add_le (x i - z i) (z i - y i)

private theorem l1_step {d : ℕ} (x : LatticePoint d) (s : Step d) :
    l1Dist x (applyStep x s) = 1 := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [l1Dist, applyStep, apply_ite Int.natAbs]

theorem l1Dist_le_length {d n : ℕ} {x y : LatticePoint d} {w : Fin n → Step d}
    (hw : walkEnd x w = y) : l1Dist x y ≤ n := by
  subst y
  induction n generalizing x with
  | zero => simp [walkEnd, l1Dist]
  | succ n ih =>
    let z := applyStep x (w 0)
    have ht := l1_triangle x z (walkEnd z (Fin.tail w))
    have hs : l1Dist x z = 1 := l1_step x (w 0)
    have hi := ih (x := z) (w := Fin.tail w)
    change l1Dist x (walkEnd z (Fin.tail w)) ≤ n + 1
    omega

theorem walkCount_eq_zero_of_lt {d n : ℕ} {x y : LatticePoint d} (h : n < l1Dist x y) :
    walkCount d x y n = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun w => h.not_ge (l1Dist_le_length w.2)⟩

theorem walkCount_le_pow (d : ℕ) (x y : LatticePoint d) (n : ℕ) :
    walkCount d x y n ≤ (2 * d) ^ n := by
  calc
    _ ≤ Fintype.card (Fin n → Step d) := Fintype.card_le_of_injective _ Subtype.val_injective
    _ = _ := by simp [Step, mul_comm]

/-- Geometric-series prefactor `(1 - 2d ε)⁻¹` for the nearest-neighbor walk majorant. -/
def walkPrefactor (d : ℕ) (ε : ℝ) : ℝ := (1 - (2 * d : ℝ) * ε)⁻¹

/-- Exponential decay rate `-log (2d ε)` of the geometric nearest-neighbor walk majorant
(not a transfer-matrix or Hamiltonian spectral gap). -/
def walkDecayRate (d : ℕ) (ε : ℝ) : ℝ := -Real.log ((2 * d : ℝ) * ε)

private theorem activity_lt_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (he : ε < 1 / (2 * d : ℝ)) : (2 * d : ℝ) * ε < 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  simpa only [mul_comm ε] using (lt_div_iff₀ (show 0 < (2 * d : ℝ) by positivity)).1 he

theorem walkPrefactor_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (he : ε < 1 / (2 * d : ℝ)) : 0 < walkPrefactor d ε :=
  inv_pos.2 (sub_pos.2 (activity_lt_one hd he))

theorem walkDecayRate_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (he : ε < 1 / (2 * d : ℝ)) : 0 < walkDecayRate d ε := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact neg_pos.2 (Real.log_neg (by positivity) (activity_lt_one hd he))

private theorem walkWeight_le {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x y : LatticePoint d) (n : ℕ) :
    (walkCount d x y n : ℝ) * ε ^ n ≤ ((2 * d : ℝ) * ε) ^ n := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hε n)
  exact_mod_cast walkCount_le_pow d x y n

theorem walkSum_summable {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (he : (2 * d : ℝ) * ε < 1) (x y : LatticePoint d) :
    Summable (fun n : ℕ => (walkCount d x y n : ℝ) * ε ^ n) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (walkWeight_le hε.le x y)
    (summable_geometric_of_lt_one (by positivity) he)

/-- The prefix below the endpoint distance vanishes. Summing the remaining
geometric tail retains the full distance in the exponent. -/
theorem walkSum_tsum_le_exp_decay {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (he : (2 * d : ℝ) * ε < 1) (x y : LatticePoint d) :
    ∑' n : ℕ, (walkCount d x y n : ℝ) * ε ^ n ≤
      walkPrefactor d ε * exp (-walkDecayRate d ε * (l1Dist x y : ℝ)) := by
  let r := (2 * d : ℝ) * ε
  let L := l1Dist x y
  let f := fun n : ℕ => (walkCount d x y n : ℝ) * ε ^ n
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : Summable f := walkSum_summable hε he x y
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr.le he
  have hprefix : ∑ n ∈ Finset.range L, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [f, walkCount_eq_zero_of_lt (Finset.mem_range.1 hn : n < L)]
  change ∑' n, f n ≤ _
  rw [← hs.sum_add_tsum_nat_add L, hprefix, zero_add]
  calc
    _ ≤ ∑' n : ℕ, r ^ (n + L) :=
      ((summable_nat_add_iff L).2 hs).tsum_le_tsum (fun n => walkWeight_le hε.le x y (n + L))
        ((summable_nat_add_iff L).2 hg)
    _ = (1 - r)⁻¹ * r ^ L := by
      simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr.le he]
    _ = _ := by
      unfold walkDecayRate walkPrefactor
      rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hr]

theorem walkSum_fin_le_exp_decay {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (he : (2 * d : ℝ) * ε < 1) (x y : LatticePoint d) (N : ℕ) :
    ∑ n ∈ Finset.range N, (walkCount d x y n : ℝ) * ε ^ n ≤
      walkPrefactor d ε * exp (-walkDecayRate d ε * (l1Dist x y : ℝ)) :=
  ((walkSum_summable hε he x y).sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans
    (walkSum_tsum_le_exp_decay hd hε he x y)

theorem walkSum_4D_le_exp_decay {ε : ℝ} (hε : 0 < ε) (he : ε < 1 / 8)
    (x y : LatticePoint 4) :
    0 < -Real.log (8 * ε) ∧
      ∑' n : ℕ, (walkCount 4 x y n : ℝ) * ε ^ n ≤
        (1 - 8 * ε)⁻¹ * exp (-(-Real.log (8 * ε)) * (l1Dist x y : ℝ)) := by
  have hr : (2 * (4 : ℕ) : ℝ) * ε < 1 := by norm_num; linarith
  constructor
  · exact neg_pos.2 (Real.log_neg (by positivity) (by linarith))
  · simpa [walkPrefactor, walkDecayRate, show (2 : ℝ) * 4 = 8 by norm_num] using
      walkSum_tsum_le_exp_decay (d := 4) (by decide) hε hr x y

/-- The Wilson coefficient ratio `ε = c₁(β)/c₀(β)` is an admissible activity for the
four-dimensional nearest-neighbor walk majorant throughout `0 < β < 1/16` (i.e. `β_std < 1/8`
under `exp (2β cos θ)`). Note: this is a walk-majorant convergence bound, not an interacting
4D plaquette-polymer cluster expansion or transfer-matrix spectral gap. -/
theorem walkSum_4D_su2_activity {β : ℝ} (hβ : 0 < β) (hb : β < 1 / 16)
    (x y : LatticePoint 4) :
    let ε := su2Coeff 1 β / su2Coeff 0 β
    0 < ε ∧ ε < 1 / 8 ∧ 0 < walkDecayRate 4 ε ∧
      ∑' n : ℕ, (walkCount 4 x y n : ℝ) * ε ^ n ≤
        walkPrefactor 4 ε * exp (-walkDecayRate 4 ε * (l1Dist x y : ℝ)) := by
  let ε := su2Coeff 1 β / su2Coeff 0 β
  have hε : 0 < ε := (su2Coeff_ratio_bounds hβ).1
  have he : ε < 1 / 8 := su2Coeff_ratio_lt_one_eighth hβ hb
  obtain ⟨hgap, hsum⟩ := walkSum_4D_le_exp_decay hε he x y
  exact ⟨hε, he, by simpa [walkDecayRate, show (2 : ℝ) * 4 = 8 by norm_num] using hgap,
    by simpa [walkDecayRate, walkPrefactor, show (2 : ℝ) * 4 = 8 by norm_num] using hsum⟩

end YangMillsSU2Phase2

#print axioms YangMillsSU2Phase2.weyl_orthogonality
#print axioms YangMillsSU2Phase2.su2Coeff_ratio_lt_one_eighth
#print axioms YangMillsSU2Phase2.independentPlaquetteCharExpectation_eq_exp_neg_area
#print axioms YangMillsSU2Phase2.walkSum_4D_su2_activity
