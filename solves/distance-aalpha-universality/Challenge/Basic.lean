import Mathlib

/-!
# Algebraic bridge for the distance `A_α` rank transitions

Scope. This file formalises the *algebra* behind the theorem in `BLACKBOARD.md`:

* the reparametrisation `D_α = α (T + θ D)` with `θ = (1-α)/α`, the identities
  `1 + θ = 1/α`, `θ ≤ 1 ↔ α ≥ 1/2`, and antitonicity of `θ` in `α`;
* the two cubic branches `F_b` of the limiting rank profile and the factorisations
  that come from integrating the transmission measure;
* the transition `c(b) = (√(9+18b-3b²) - (3+b))/2`: it is the positive root of the first-branch
  quadratic, `0 < c(b) < b`, the sign pattern of `F_b`, and the exact radicals
  `c(1) = √6 - 2`, `c(1/2) = (√69 - 7)/4` (so `α = 1/2` recovers `3-√6` and `(9-√69)/4`);
* the binomial bookkeeping `C(r+2,3) = r³/6 + r²/2 + r/3` and the full-rank excess of a path;
* an abstract monotonicity lemma: a convex function minimised at `0` is monotone on `[0,∞)`,
  hence the excess is antitone in `α`, so the violation sets are nested.

Not formalised (stated as hypotheses where they enter): the spectral input that
`θ ↦ (sum of the r largest eigenvalues of T + θD)` is convex and dominates the coordinate
(diagonal) projection, and the uniform estimate `|E - n³F| ≤ Θ(n² + (n-1)R)`.
-/

namespace DistanceAAlpha

/-! ## 1. The `α`-reparametrisation -/

/-- `θ(α) = (1-α)/α`, so that `α T + (1-α) D = α (T + θ(α) D)`. -/
noncomputable def theta (α : ℝ) : ℝ := (1 - α) / α

theorem alpha_scaling (α x y : ℝ) (hα : α ≠ 0) :
    α * x + (1 - α) * y = α * (x + theta α * y) := by
  unfold theta
  field_simp

theorem one_add_theta (α : ℝ) (hα : α ≠ 0) : 1 + theta α = 1 / α := by
  unfold theta
  field_simp
  ring

theorem theta_half : theta (1 / 2) = 1 := by
  unfold theta
  norm_num

theorem theta_le_one_iff {α : ℝ} (h : 0 < α) : theta α ≤ 1 ↔ 1 / 2 ≤ α := by
  unfold theta
  rw [div_le_one h]
  constructor <;> intro h' <;> linarith

theorem theta_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : theta b ≤ theta a := by
  unfold theta
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ hb ha]
  nlinarith

theorem theta_nonneg {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) : 0 ≤ theta α := by
  unfold theta
  exact div_nonneg (by linarith) h0.le

/-- The error multiplier `max 1 |θ|` equals `1` for `α ≥ 1/2` and `θ = 1/α - 1` below. -/
theorem bigTheta_eq {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    max 1 |theta α| = if 1 / 2 ≤ α then 1 else 1 / α - 1 := by
  have hnn : 0 ≤ theta α := theta_nonneg h0 h1
  rw [abs_of_nonneg hnn]
  split_ifs with h
  · exact max_eq_left ((theta_le_one_iff h0).2 h)
  · have hlt : 1 ≤ theta α := by
      by_contra hc
      exact h ((theta_le_one_iff h0).1 (by linarith))
    rw [max_eq_right hlt]
    have := one_add_theta α h0.ne'
    linarith

/-! ## 2. The limiting rank profile -/

/-- First branch (outer shell selected): `12 F_b(a) = (b-a)(a² + (b+3)a + b² - 3b)`. -/
noncomputable def firstBranch (a b : ℝ) : ℝ := (b - a) * (a ^ 2 + (b + 3) * a + b ^ 2 - 3 * b) / 12

/-- Second branch (all of the continuous part): `12 F_b(a) = -(a-b)(2a² + 2ab - b²)`. -/
noncomputable def secondBranch (a b : ℝ) : ℝ := -(a - b) * (2 * a ^ 2 + 2 * a * b - b ^ 2) / 12

/-- Half the mean transmission of the measure `1_{[-b/2,b/2]} dx + (1-b) δ₀`. -/
noncomputable def halfMean (b : ℝ) : ℝ := b ^ 2 * (3 - b) / 12

/-- Integral of the largest mass `a ≤ b` of transmissions. -/
noncomputable def hFirst (a b : ℝ) : ℝ := b * a / 2 - a ^ 2 / 4 + a ^ 3 / 12

/-- Integral of the largest mass `a ≥ b` of transmissions. -/
noncomputable def hSecond (a b : ℝ) : ℝ := 2 * halfMean b - (1 - a) * b ^ 2 / 4

theorem first_factorisation (a b : ℝ) :
    hFirst a b - halfMean b - a ^ 3 / 6 = firstBranch a b := by
  unfold hFirst halfMean firstBranch
  ring

theorem second_factorisation (a b : ℝ) :
    hSecond a b - halfMean b - a ^ 3 / 6 = secondBranch a b := by
  unfold hSecond halfMean secondBranch
  ring

theorem branches_vanish_at_b (b : ℝ) : firstBranch b b = 0 ∧ secondBranch b b = 0 := by
  unfold firstBranch secondBranch
  constructor <;> ring

theorem path_limit (a : ℝ) : firstBranch a 1 = (1 - a) * (a ^ 2 + 4 * a - 2) / 12 := by
  unfold firstBranch
  ring

/-! ## 3. The transition `c(b)` -/

/-- Discriminant of the first-branch quadratic `a² + (b+3)a + (b² - 3b)`. -/
def disc (b : ℝ) : ℝ := 9 + 18 * b - 3 * b ^ 2

theorem disc_eq (b : ℝ) : disc b = (b + 3) ^ 2 - 4 * (b ^ 2 - 3 * b) := by
  unfold disc
  ring

/-- The lower transition `c(b) = (√(9+18b-3b²) - (3+b))/2`. -/
noncomputable def cRoot (b : ℝ) : ℝ := (Real.sqrt (disc b) - (3 + b)) / 2

/-- The quadratic factor of the first branch. -/
def quadFactor (a b : ℝ) : ℝ := a ^ 2 + (b + 3) * a + b ^ 2 - 3 * b

theorem disc_nonneg {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : 0 ≤ disc b := by
  unfold disc
  nlinarith

theorem cRoot_isRoot {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : quadFactor (cRoot b) b = 0 := by
  have hs : Real.sqrt (disc b) ^ 2 = disc b := Real.sq_sqrt (disc_nonneg h0 h1)
  unfold quadFactor cRoot
  have hd : disc b = 9 + 18 * b - 3 * b ^ 2 := rfl
  nlinarith [hs, hd]

theorem cRoot_pos {b : ℝ} (h0 : 0 < b) (h1 : b ≤ 1) : 0 < cRoot b := by
  unfold cRoot
  have hnn : 0 ≤ disc b := disc_nonneg h0.le h1
  have hlt : 3 + b < Real.sqrt (disc b) := by
    apply Real.lt_sqrt_of_sq_lt
    unfold disc
    nlinarith
  linarith

theorem cRoot_lt {b : ℝ} (h0 : 0 < b) (_h1 : b ≤ 1) : cRoot b < b := by
  unfold cRoot
  have hlt : Real.sqrt (disc b) < 3 + 3 * b := by
    rw [Real.sqrt_lt' (by linarith)]
    unfold disc
    nlinarith
  linarith

/-- Uniqueness: the positive root of the first-branch quadratic is `c(b)`. -/
theorem cRoot_unique {a b : ℝ} (h0 : 0 < b) (h1 : b ≤ 1) (ha : 0 < a)
    (hq : quadFactor a b = 0) : a = cRoot b := by
  have hc := cRoot_isRoot h0.le h1
  have hcp := cRoot_pos h0 h1
  have key : (a - cRoot b) * (a + cRoot b + b + 3) = 0 := by
    unfold quadFactor at hq hc
    nlinarith [hq, hc]
  have hpos : 0 < a + cRoot b + b + 3 := by linarith
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · linarith

/-- Factorisation of the quadratic through its two roots. -/
theorem quad_factor_eq {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) (a : ℝ) :
    quadFactor a b = (a - cRoot b) * (a + cRoot b + b + 3) := by
  have hc := cRoot_isRoot h0 h1
  unfold quadFactor at hc ⊢
  nlinarith [hc]

/-- Sign of the first branch on `0 ≤ a < b`: positive exactly beyond `c(b)`. -/
theorem firstBranch_pos_iff {a b : ℝ} (h0 : 0 < b) (h1 : b ≤ 1) (ha0 : 0 ≤ a) (hab : a < b) :
    0 < firstBranch a b ↔ cRoot b < a := by
  have hcp := cRoot_pos h0 h1
  have hfac : firstBranch a b = (b - a) * ((a - cRoot b) * (a + cRoot b + b + 3)) / 12 := by
    unfold firstBranch
    rw [← quad_factor_eq h0.le h1 a]
    unfold quadFactor
    ring
  have hba : 0 < b - a := by linarith
  have hs : 0 < a + cRoot b + b + 3 := by linarith
  rw [hfac]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : (b - a) * ((a - cRoot b) * (a + cRoot b + b + 3)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hba.le (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
    linarith
  · intro h
    have : 0 < (b - a) * ((a - cRoot b) * (a + cRoot b + b + 3)) :=
      mul_pos hba (mul_pos (by linarith) hs)
    linarith

/-- The second branch is strictly negative for `a > b > 0`. -/
theorem secondBranch_neg {a b : ℝ} (hb : 0 < b) (hab : b < a) : secondBranch a b < 0 := by
  unfold secondBranch
  have h1 : 0 < 2 * a ^ 2 + 2 * a * b - b ^ 2 := by nlinarith
  have h2 : 0 < (a - b) * (2 * a ^ 2 + 2 * a * b - b ^ 2) := mul_pos (by linarith) h1
  have : -(a - b) * (2 * a ^ 2 + 2 * a * b - b ^ 2) < 0 := by linarith
  linarith

/-- `α = 1/2` recovery (b = 1): `c(1) = √6 - 2`, hence the fraction `1 - c(1) = 3 - √6`. -/
theorem cRoot_one : cRoot 1 = Real.sqrt 6 - 2 := by
  unfold cRoot disc
  have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have : (9 : ℝ) + 18 * 1 - 3 * 1 ^ 2 = 24 := by norm_num
  rw [this, h24]
  ring

theorem fraction_one : 1 - cRoot 1 = 3 - Real.sqrt 6 := by
  rw [cRoot_one]
  ring

/-- `α = 1/2` recovery (b = 1/2): `c(1/2) = (√69 - 7)/4`, fraction `(9 - √69)/4`. -/
theorem cRoot_half : cRoot (1 / 2) = (Real.sqrt 69 - 7) / 4 := by
  unfold cRoot disc
  have h : Real.sqrt (9 + 18 * (1 / 2 : ℝ) - 3 * (1 / 2 : ℝ) ^ 2) = Real.sqrt 69 / 2 := by
    rw [show (9 + 18 * (1 / 2 : ℝ) - 3 * (1 / 2 : ℝ) ^ 2) = 69 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  ring

theorem fraction_half : 1 / 2 - cRoot (1 / 2) = (9 - Real.sqrt 69) / 4 := by
  rw [cRoot_half]
  ring

/-! ## 4. Binomial bookkeeping -/

theorem choose_cubic (r : ℕ) : 6 * Nat.choose (r + 2) 3 = r * (r + 1) * (r + 2) := by
  induction r with
  | zero => decide
  | succ k ih =>
    have h : Nat.choose (k + 3) 3 = Nat.choose (k + 2) 2 + Nat.choose (k + 2) 3 := by
      rw [show k + 3 = (k + 2) + 1 from rfl, Nat.choose_succ_succ]
    have h2 : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := by
      have := Nat.choose_two_right (k + 2)
      have hd : (k + 2) * (k + 2 - 1) / 2 * 2 = (k + 2) * (k + 2 - 1) :=
        Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 2)).two_dvd
      simp at this hd ⊢
      nlinarith [this, hd]
    show 6 * Nat.choose (k + 1 + 2) 3 = (k + 1) * (k + 1 + 1) * (k + 1 + 2)
    rw [show k + 1 + 2 = k + 3 from rfl, h]
    nlinarith [ih, h2]

theorem choose_cubic_rat (r : ℕ) :
    (Nat.choose (r + 2) 3 : ℚ) = (r : ℚ) ^ 3 / 6 + (r : ℚ) ^ 2 / 2 + (r : ℚ) / 3 := by
  have h : (6 : ℚ) * Nat.choose (r + 2) 3 = r * (r + 1) * (r + 2) := by exact_mod_cast choose_cubic r
  linarith [h, show (r : ℚ) * (r + 1) * (r + 2) = r ^ 3 + 3 * r ^ 2 + 2 * r by ring]

/-- Wiener index of the path `P_n` is `(n³ - n)/6`; with trace `2W` at full rank the
excess is `W - C(n+2,3) = -n(n+1)/2`, independent of `α`. -/
theorem full_rank_path_excess (n : ℕ) :
    ((n : ℚ) ^ 3 - n) / 6 - (Nat.choose (n + 2) 3 : ℚ) = -((n : ℚ) * (n + 1)) / 2 := by
  rw [choose_cubic_rat]
  ring

/-! ## 5. Monotonicity in `α` -/

/-- A convex function on `ℝ` minimised at `0` is monotone on `[0, ∞)`. -/
theorem convex_min_monotoneOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (h0 : ∀ x, f 0 ≤ f x) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  rcases eq_or_lt_of_le hx0 with hz | hpos
  · rw [← hz]; exact h0 y
  · have hy0 : 0 < y := lt_of_lt_of_le hpos hxy
    have hlam : 0 ≤ x / y := div_nonneg hx0 hy0.le
    have hlam1 : 0 ≤ 1 - x / y := by
      rw [sub_nonneg, div_le_one hy0]; exact hxy
    have := hf.2 (Set.mem_univ y) (Set.mem_univ 0) hlam hlam1 (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at this
    have hxy' : x / y * y = x := by field_simp
    rw [hxy'] at this
    have hf0 := h0 y
    have : f x ≤ x / y * f y + (1 - x / y) * f 0 := this
    nlinarith [this, hf0, h0 y, hlam, hlam1]

/-- The excess `E(θ)`, convex in `θ` and minimised at `θ = 0`, is antitone in `α ∈ (0,1]`. -/
theorem excess_antitone_in_alpha {E : ℝ → ℝ} (hE : ConvexOn ℝ Set.univ E)
    (h0 : ∀ x, E 0 ≤ E x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    E (theta b) ≤ E (theta a) := by
  have hmono := convex_min_monotoneOn hE h0
  have hbn : 0 ≤ theta b := theta_nonneg (lt_of_lt_of_le ha hab) hb1
  exact hmono (Set.mem_Ici.2 hbn) (Set.mem_Ici.2 (le_trans hbn (theta_anti ha hab))) (theta_anti ha hab)

/-- Nesting of violation sets: if rank `r` violates at `b`, it violates at every `a ≤ b`. -/
theorem violation_nested {E : ℕ → ℝ → ℝ} (hE : ∀ r, ConvexOn ℝ Set.univ (E r))
    (h0 : ∀ r x, E r 0 ≤ E r x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) {r : ℕ}
    (hr : 0 < E r (theta b)) : 0 < E r (theta a) :=
  lt_of_lt_of_le hr (excess_antitone_in_alpha (hE r) (h0 r) ha hab hb1)

end DistanceAAlpha

#print axioms DistanceAAlpha.alpha_scaling
#print axioms DistanceAAlpha.one_add_theta
#print axioms DistanceAAlpha.theta_le_one_iff
#print axioms DistanceAAlpha.theta_anti
#print axioms DistanceAAlpha.bigTheta_eq
#print axioms DistanceAAlpha.first_factorisation
#print axioms DistanceAAlpha.second_factorisation
#print axioms DistanceAAlpha.cRoot_isRoot
#print axioms DistanceAAlpha.cRoot_pos
#print axioms DistanceAAlpha.cRoot_lt
#print axioms DistanceAAlpha.cRoot_unique
#print axioms DistanceAAlpha.firstBranch_pos_iff
#print axioms DistanceAAlpha.secondBranch_neg
#print axioms DistanceAAlpha.fraction_one
#print axioms DistanceAAlpha.fraction_half
#print axioms DistanceAAlpha.choose_cubic
#print axioms DistanceAAlpha.full_rank_path_excess
#print axioms DistanceAAlpha.convex_min_monotoneOn
#print axioms DistanceAAlpha.excess_antitone_in_alpha
#print axioms DistanceAAlpha.violation_nested
