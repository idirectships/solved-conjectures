import Mathlib.Tactic

/-!
# Finite second moments and finite-`n` triangle bounds in `G(n, p)`

This module develops finite-space second-moment inequalities and applies them to
Rademacher sums and triangle counts in the Erdős–Rényi random graph `G(n, p)`:

- **Finite probability spaces** (`Fintype` spaces with `ℝ≥0`-valued weight functions):
  Markov's inequality, weighted Cauchy–Schwarz, Chebyshev's inequality, Cantelli's
  one-sided inequality, the Paley–Zygmund inequality, and three forms of the
  second-moment method. Weight-only lemmas (`markov_mul`, `markov`,
  `weighted_cauchy_schwarz`, `chebyshev_inequality`, `second_moment_method`) hold for
  arbitrary non-negative weights without requiring `IsProbability`. Under Lean's
  `x / 0 = 0` convention, `paley_zygmund` and `second_moment_method` remain true
  trivially when `E[X²] = 0`.
- **Rademacher sums** on `Fin n → Bool` with uniform weight `2⁻ⁿ`: exact 2nd and 4th
  moments, the 4th-moment comparison `E[S⁴] ≤ 3 (E[S²])²`, and the `L¹`/`L²` Khintchine
  lower bound with the non-sharp constant `1 / √3` (the sharp constant is `1 / √2`;
  only the lower bound is proved here).
- **Erdős–Rényi random graphs `G(n, p)`** on labelled vertices `Fin n` with independent
  Bernoulli(`p`) edges (represented directly as `Edge n → Bool` rather than Mathlib's
  `SimpleGraph`): exact triangle expectation `C(n, 3) p³`, exact triangle variance
  `C(n, 3) p³ (1 - p³) + 12 C(n, 4) p⁵ (1 - p)`, and the finite-`n` first- and
  second-moment bounds `P(X ≥ 1) ≤ C(n, 3) p³ ≤ (n p)³ / 6` and
  `P(X = 0) ≤ 1 / E[X] + 18 / (n² p)`. The `0`-statement and `1`-statement of the
  `n⁻¹` triangle threshold follow from these finite-`n` inequalities, but asymptotic
  limits (`Filter.Tendsto`) are not formalized here.
-/

namespace SecondMomentRandomGraphCore

noncomputable section

open Finset Real
open scoped BigOperators NNReal

section FiniteSpace

variable {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ≥0)

/-- Normalization of a finite weight function. -/
def IsProbability : Prop := ∑ ω, μ ω = 1

/-- Weight of a finite event. -/
def prob (E : Finset Ω) : ℝ := ∑ ω ∈ E, (μ ω : ℝ)

/-- Weighted expectation. -/
def expect (X : Ω → ℝ) : ℝ := ∑ ω, (μ ω : ℝ) * X ω

/-- The second centered moment. -/
def variance (X : Ω → ℝ) : ℝ := expect μ fun ω => (X ω - expect μ X) ^ 2

omit [Fintype Ω] in
theorem prob_nonneg (E : Finset Ω) : 0 ≤ prob μ E :=
  sum_nonneg fun _ _ => NNReal.coe_nonneg _

omit [Fintype Ω] in
theorem prob_mono {E F : Finset Ω} (h : E ⊆ F) : prob μ E ≤ prob μ F :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => NNReal.coe_nonneg _

theorem prob_univ (hμ : IsProbability μ) : prob μ univ = 1 := by
  unfold prob
  exact_mod_cast (show ∑ ω, μ ω = 1 from hμ)

theorem prob_le_one (hμ : IsProbability μ) (E : Finset Ω) : prob μ E ≤ 1 :=
  (prob_mono μ (subset_univ E)).trans_eq (prob_univ μ hμ)

theorem expect_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : expect μ X ≤ expect μ Y :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ ω).coe_nonneg

theorem expect_nonneg {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) : 0 ≤ expect μ X :=
  sum_nonneg fun ω _ => mul_nonneg (μ ω).coe_nonneg (h ω)

theorem expect_add (X Y : Ω → ℝ) :
    expect μ (fun ω => X ω + Y ω) = expect μ X + expect μ Y := by
  simp [expect, mul_add, sum_add_distrib]

theorem expect_sub (X Y : Ω → ℝ) :
    expect μ (fun ω => X ω - Y ω) = expect μ X - expect μ Y := by
  simp [expect, mul_sub, sum_sub_distrib]

theorem expect_const_mul (a : ℝ) (X : Ω → ℝ) :
    expect μ (fun ω => a * X ω) = a * expect μ X := by
  simp [expect, mul_sum, mul_left_comm]

theorem expect_const (hμ : IsProbability μ) (a : ℝ) : expect μ (fun _ => a) = a := by
  rw [expect, ← sum_mul, ← prob, prob_univ μ hμ, one_mul]

theorem expect_indicator (P : Ω → Prop) [DecidablePred P] :
    expect μ (fun ω => if P ω then 1 else 0) = prob μ (univ.filter P) := by
  simp [expect, prob, sum_filter, mul_ite]

theorem expect_sum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) :
    expect μ (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, expect μ (X i) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem expect_sub_expect (hμ : IsProbability μ) (X : Ω → ℝ) :
    expect μ (fun ω => X ω - expect μ X) = 0 := by
  rw [expect_sub, expect_const μ hμ, sub_self]

/-- Markov's inequality before division by the threshold. -/
theorem markov_mul {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} :
    a * prob μ (univ.filter fun ω => a ≤ X ω) ≤ expect μ X := by
  classical
  rw [prob, mul_sum]
  calc
    _ ≤ ∑ ω ∈ univ.filter (fun ω => a ≤ X ω), (μ ω : ℝ) * X ω := by
      apply sum_le_sum
      intro ω hω
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hω).2 (μ ω).coe_nonneg
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      fun ω _ _ => mul_nonneg (μ ω).coe_nonneg (hX ω)

theorem markov {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    prob μ (univ.filter fun ω => a ≤ X ω) ≤ expect μ X / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact markov_mul μ hX

theorem prob_compl [DecidableEq Ω] (hμ : IsProbability μ) (E : Finset Ω) :
    prob μ Eᶜ = 1 - prob μ E := by
  rw [eq_sub_iff_add_eq, ← prob_univ μ hμ]
  exact E.sum_compl_add_sum _

theorem variance_nonneg (X : Ω → ℝ) : 0 ≤ variance μ X :=
  expect_nonneg μ fun _ => sq_nonneg _

private theorem expect_affine_sq (hμ : IsProbability μ) (X : Ω → ℝ) (a b : ℝ) :
    expect μ (fun ω => (a * X ω + b) ^ 2) =
      a ^ 2 * expect μ (fun ω => X ω ^ 2) + (2 * a * b) * expect μ X + b ^ 2 := by
  simp_rw [show ∀ x : ℝ, (a * x + b) ^ 2 = a ^ 2 * x ^ 2 + (2 * a * b) * x + b ^ 2 by intro x; ring]
  rw [expect_add, expect_add, expect_const_mul, expect_const_mul, expect_const μ hμ]

theorem variance_eq_expect_sq_sub_sq (hμ : IsProbability μ) (X : Ω → ℝ) :
    variance μ X = expect μ (fun ω => X ω ^ 2) - (expect μ X) ^ 2 := by
  have h := expect_affine_sq μ hμ X 1 (-expect μ X)
  simp only [one_mul, one_pow, ← sub_eq_add_neg] at h
  unfold variance
  rw [h]
  ring

/-- A pointwise quadratic bound lifts to a bound on three weighted sums. -/
private theorem expect_sq_le_mul {R F H : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ F ω) (hh : ∀ ω, 0 ≤ H ω)
    (hr : ∀ ω, R ω ^ 2 ≤ F ω * H ω) :
    (expect μ R) ^ 2 ≤ expect μ F * expect μ H := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
  · exact fun ω _ => mul_nonneg (μ ω).coe_nonneg (hf ω)
  · exact fun ω _ => mul_nonneg (μ ω).coe_nonneg (hh ω)
  · intro ω _
    rw [mul_pow]
    convert mul_le_mul_of_nonneg_left (hr ω) (sq_nonneg (μ ω : ℝ)) using 1
    ring

/-- Weighted Cauchy–Schwarz inequality (holds for arbitrary non-negative weights). -/
theorem weighted_cauchy_schwarz (X Y : Ω → ℝ) :
    (expect μ (fun ω => X ω * Y ω)) ^ 2 ≤
      expect μ (fun ω => X ω ^ 2) * expect μ (fun ω => Y ω ^ 2) :=
  expect_sq_le_mul μ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => (mul_pow ..).le)

/-- Two-sided Chebyshev inequality (holds for arbitrary non-negative weights). -/
theorem chebyshev_inequality (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    prob μ (univ.filter fun ω => t ≤ |X ω - expect μ X|) ≤ variance μ X / t ^ 2 := by
  refine (prob_mono μ ?_).trans (markov μ (fun ω => sq_nonneg (X ω - expect μ X))
    (sq_pos_of_pos ht))
  intro ω h
  have h' := pow_le_pow_left₀ ht.le (mem_filter.mp h).2 2
  exact mem_filter.mpr ⟨mem_univ _, by simpa only [sq_abs] using h'⟩

/-- Cantelli's one-sided Chebyshev inequality for `0 ≤ t` with `0 < Var(X) + t²`. -/
theorem cantelli_inequality (hμ : IsProbability μ) (X : Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hd : 0 < variance μ X + t ^ 2) :
    prob μ (univ.filter fun ω => t ≤ X ω - expect μ X) ≤
      variance μ X / (variance μ X + t ^ 2) := by
  -- On the upper tail, the shifted variable t * D + v is at least t² + v.
  let v := variance μ X
  let D := fun ω => X ω - expect μ X
  have hm := markov μ (fun ω => sq_nonneg (t * D ω + v)) (sq_pos_of_pos hd)
  have hb : prob μ (univ.filter fun ω => t ≤ D ω) ≤
      expect μ (fun ω => (t * D ω + v) ^ 2) / (v + t ^ 2) ^ 2 := by
    apply (prob_mono μ ?_).trans hm
    intro ω h
    apply mem_filter.mpr
    refine ⟨mem_univ _, pow_le_pow_left₀ hd.le ?_ 2⟩
    have := mul_le_mul_of_nonneg_left (mem_filter.mp h).2 ht
    change t * t ≤ t * D ω at this
    dsimp only [v]
    nlinarith
  rw [expect_affine_sq μ hμ D, show expect μ D = 0 from expect_sub_expect μ hμ X] at hb
  change prob μ _ ≤ v / (v + t ^ 2)
  refine hb.trans_eq ?_
  change (t ^ 2 * v + (2 * t * v) * 0 + v ^ 2) / (v + t ^ 2) ^ 2 = _
  have hd' : v + t ^ 2 ≠ 0 := hd.ne'
  field_simp
  ring

/-- Cantelli's one-sided inequality for strictly positive `t > 0`. -/
theorem cantelli_inequality_pos (hμ : IsProbability μ) (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    prob μ (univ.filter fun ω => t ≤ X ω - expect μ X) ≤
      variance μ X / (variance μ X + t ^ 2) :=
  cantelli_inequality μ hμ X ht.le (add_pos_of_nonneg_of_pos (variance_nonneg μ X) (sq_pos_of_pos ht))

/-- Paley–Zygmund lower tail inequality for non-negative `X` and `θ ∈ [0, 1]`.
When `E[X²] = 0`, Lean's `x / 0 = 0` convention makes the bound `0 ≤ prob` hold trivially. -/
theorem paley_zygmund (hμ : IsProbability μ) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (1 - θ) ^ 2 * (expect μ X) ^ 2 / expect μ (fun ω => X ω ^ 2) ≤
      prob μ (univ.filter fun ω => θ * expect μ X < X ω) := by
  let I := fun ω => if θ * expect μ X < X ω then (1 : ℝ) else 0
  have hm := expect_nonneg μ hX
  have h := expect_mono μ (X := X) (Y := fun ω => θ * expect μ X + X ω * I ω) (by
    intro ω
    dsimp [I]
    split_ifs with hi
    · simpa using mul_nonneg hθ hm
    · simpa using le_of_not_gt hi)
  rw [expect_add, expect_const μ hμ] at h
  have hl : (1 - θ) * expect μ X ≤ expect μ (fun ω => X ω * I ω) := by linarith
  have hs := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ') hm) hl 2
  rw [mul_pow] at hs
  have hc := weighted_cauchy_schwarz μ X I
  have hi : (fun ω => I ω ^ 2) = I := by funext ω; dsimp [I]; split <;> norm_num
  rw [hi, show expect μ I = _ from expect_indicator μ (fun ω => θ * expect μ X < X ω),
    mul_comm] at hc
  rcases (expect_nonneg μ fun ω => sq_nonneg (X ω)).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact prob_nonneg μ _
  · exact (div_le_iff₀ hp).mpr (hs.trans hc)

/-- Second-moment lower bound `E[X]² / E[X²] ≤ P(X > 0)` for non-negative `X`
(holds for arbitrary non-negative weights; trivially `0 ≤ prob` when `E[X²] = 0`). -/
theorem second_moment_method {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    (expect μ X) ^ 2 / expect μ (fun ω => X ω ^ 2) ≤ prob μ (univ.filter fun ω => 0 < X ω) := by
  let I := fun ω => if 0 < X ω then (1 : ℝ) else 0
  have hc := weighted_cauchy_schwarz μ I X
  have hi : (fun ω => I ω ^ 2) = I := by funext ω; dsimp [I]; split <;> norm_num
  have hx : (fun ω => I ω * X ω) = X := by
    funext ω
    dsimp [I]
    split_ifs with h
    · simp
    · simp [le_antisymm (le_of_not_gt h) (hX ω)]
  rw [hi, hx, show expect μ I = _ from expect_indicator μ (fun ω => 0 < X ω)] at hc
  rcases (expect_nonneg μ fun ω => sq_nonneg (X ω)).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact prob_nonneg μ _
  · exact (div_le_iff₀ hp).mpr hc

/-- Sharp variance form of the second-moment method: `P(X = 0) ≤ Var(X) / E[X²]`. -/
theorem second_moment_variance_sharp (hμ : IsProbability μ) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hm : 0 < expect μ X) :
    prob μ (univ.filter fun ω => X ω = 0) ≤ variance μ X / expect μ (fun ω => X ω ^ 2) := by
  classical
  have hv := variance_nonneg μ X
  rw [variance_eq_expect_sq_sub_sq μ hμ] at hv ⊢
  have hs : 0 < expect μ (fun ω => X ω ^ 2) := by nlinarith [sq_pos_of_pos hm]
  have he : (univ.filter fun ω => X ω = 0) = (univ.filter fun ω => 0 < X ω)ᶜ := by
    ext ω
    simp [le_antisymm_iff, hX ω]
  rw [he, prob_compl μ hμ, sub_div, div_self hs.ne']
  linarith [second_moment_method μ hX]

/-- Standard variance form of the second-moment method: `P(X = 0) ≤ Var(X) / E[X]²`. -/
theorem second_moment_variance (hμ : IsProbability μ) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (hm : 0 < expect μ X) :
    prob μ (univ.filter fun ω => X ω = 0) ≤ variance μ X / (expect μ X) ^ 2 := by
  refine (second_moment_variance_sharp μ hμ hX hm).trans ?_
  apply div_le_div_of_nonneg_left (variance_nonneg μ X) (sq_pos_of_pos hm)
  have := variance_nonneg μ X
  rwa [variance_eq_expect_sq_sub_sq μ hμ, sub_nonneg] at this

end FiniteSpace

section Rademacher

/-- Uniform product probability weight `2⁻ⁿ` on `Fin n → Bool`. -/
def rademacherMeasure (n : ℕ) : (Fin n → Bool) → ℝ≥0 := fun _ => (2 : ℝ≥0)⁻¹ ^ n

/-- Rademacher sign `{+1, -1}` encoded by `Bool`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else - 1

/-- Linear Rademacher sum `∑ i, a i * ε i`. -/
def rademacherSum {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i, a i * rademacherSign (ε i)

theorem rademacherMeasure_isProbability (n : ℕ) : IsProbability (rademacherMeasure n) := by
  simp [IsProbability, rademacherMeasure]

/-- Average over the first sign before averaging over the remaining signs. -/
private theorem rademacher_step {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    expect (rademacherMeasure (n + 1)) F = expect (rademacherMeasure n)
      (fun ε => (F (Fin.cons false ε) + F (Fin.cons true ε)) / 2) := by
  rw [expect, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  apply sum_congr rfl
  intro ε _
  simp [rademacherMeasure, Fin.consEquiv, pow_succ]
  ring

private theorem rademacher_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Bool) (ε : Fin n → Bool) :
    rademacherSum a (Fin.cons b ε) =
      a 0 * rademacherSign b + rademacherSum (fun i => a i.succ) ε := by
  simp [rademacherSum, Fin.sum_univ_succ]

private theorem rademacher_moments {n : ℕ} (a : Fin n → ℝ) :
    expect (rademacherMeasure n) (fun ε => rademacherSum a ε ^ 2) = ∑ i, a i ^ 2 ∧
    expect (rademacherMeasure n) (fun ε => rademacherSum a ε ^ 4) =
      3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  induction n with
  | zero => simp [expect, rademacherSum]
  | succ n ih =>
    let b := fun i : Fin n => a i.succ
    obtain ⟨h₂, h₄⟩ := ih b
    have hμ := rademacherMeasure_isProbability n
    constructor
    · rw [rademacher_step, Fin.sum_univ_succ]
      simp only [rademacher_cons, rademacherSign, Bool.false_eq_true, ite_false, ite_true,
        mul_neg_one, mul_one]
      change expect _ (fun ε => ((-a 0 + rademacherSum b ε) ^ 2 +
        (a 0 + rademacherSum b ε) ^ 2) / 2) = _
      simp_rw [show ∀ x : ℝ, ((-a 0 + x) ^ 2 + (a 0 + x) ^ 2) / 2 = a 0 ^ 2 + x ^ 2 by intro x; ring]
      rw [expect_add, expect_const _ hμ, h₂]
    · rw [rademacher_step, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => a i ^ 4)]
      simp only [rademacher_cons, rademacherSign, Bool.false_eq_true, ite_false, ite_true,
        mul_neg_one, mul_one]
      change expect _ (fun ε => ((-a 0 + rademacherSum b ε) ^ 4 +
        (a 0 + rademacherSum b ε) ^ 4) / 2) = _
      simp_rw [show ∀ x : ℝ, ((-a 0 + x) ^ 4 + (a 0 + x) ^ 4) / 2 =
        a 0 ^ 4 + (6 * a 0 ^ 2) * x ^ 2 + x ^ 4 by intro x; ring]
      rw [expect_add, expect_add, expect_const _ hμ, expect_const_mul, h₂, h₄]
      dsimp [b]
      ring

/-- Exact second moment of a linear Rademacher sum: `E[S²] = ∑ aᵢ²`. -/
theorem rademacherSum_expect_sq {n : ℕ} (a : Fin n → ℝ) :
    expect (rademacherMeasure n) (fun ε => rademacherSum a ε ^ 2) = ∑ i, a i ^ 2 :=
  (rademacher_moments a).1

/-- Exact fourth moment of a linear Rademacher sum: `E[S⁴] = 3 (∑ aᵢ²)² - 2 ∑ aᵢ⁴`. -/
theorem rademacherSum_expect_pow_four {n : ℕ} (a : Fin n → ℝ) :
    expect (rademacherMeasure n) (fun ε => rademacherSum a ε ^ 4) =
      3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := (rademacher_moments a).2

/-- Fourth-moment comparison `E[S⁴] ≤ 3 (E[S²])²` for linear Rademacher sums
(the `q = 4, p = 2` degree-1 case, not general Bonami hypercontractivity). -/
theorem rademacherSum_hypercontractive {n : ℕ} (a : Fin n → ℝ) :
    expect (rademacherMeasure n) (fun ε => rademacherSum a ε ^ 4) ≤ 3 * (∑ i, a i ^ 2) ^ 2 := by
  rw [rademacherSum_expect_pow_four]
  exact sub_le_self _ (by positivity)

/-- `L¹`/`L²` Khintchine lower bound with the non-sharp constant `1 / √3`
(the optimal constant is `1 / √2`; only the lower bound is stated here). -/
theorem khintchine_l1_l2_lower_bound {n : ℕ} (a : Fin n → ℝ) :
    (1 / Real.sqrt 3) * Real.sqrt (∑ i, a i ^ 2) ≤
      expect (rademacherMeasure n) (fun ε => |rademacherSum a ε|) := by
  let μ := rademacherMeasure n
  let S := rademacherSum a
  let m := expect μ fun ε => |S ε|
  let q := ∑ i, a i ^ 2
  let c := expect μ fun ε => |S ε| ^ 3
  have hm : 0 ≤ m := expect_nonneg _ fun _ => abs_nonneg _
  have hq : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : expect μ (fun ε => S ε ^ 2) = q := rademacherSum_expect_sq a
  have h₄ := rademacherSum_hypercontractive a
  -- Interpolate the second and third absolute moments between their neighbors.
  have h₁ : q ^ 2 ≤ m * c := by
    rw [← h₂]
    apply expect_sq_le_mul μ (fun _ => abs_nonneg _) (fun _ => pow_nonneg (abs_nonneg _) 3)
    intro ε
    calc
      (S ε ^ 2) ^ 2 = (|S ε| ^ 2) ^ 2 := by rw [sq_abs]
      _ ≤ |S ε| * |S ε| ^ 3 := le_of_eq (by ring)
  have h₃ : c ^ 2 ≤ q * (3 * q ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ hq)
    rw [← h₂]
    apply expect_sq_le_mul μ (fun ε => sq_nonneg (S ε)) (fun ε => (by positivity : 0 ≤ S ε ^ 4))
    intro ε
    rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, sq_abs]
    exact le_of_eq (by ring)
  have h : q ≤ 3 * m ^ 2 := by
    rcases hq.eq_or_lt with hz | hp
    · rw [← hz]; positivity
    · have hsq := pow_le_pow_left₀ (sq_nonneg q) h₁ 2
      rw [mul_pow] at hsq
      have hc := mul_le_mul_of_nonneg_left h₃ (sq_nonneg m)
      apply le_of_mul_le_mul_left (a := q ^ 3) _ (by positivity)
      nlinarith only [hsq, hc]
  have ht := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hm] at ht
  change (1 / √3) * √q ≤ m
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < √(3 : ℝ))]
  exact ht

end Rademacher

section RandomGraph

/-- Undirected edge on labelled vertices `Fin n`, canonically ordered `i < j`. -/
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Simple graph on `Fin n` represented as an edge-indicator function `Edge n → Bool`
(a lightweight finite-space encoding distinct from Mathlib's `SimpleGraph`). -/
abbrev Graph (n : ℕ) := Edge n → Bool

/-- Erdős–Rényi `G(n, p)` product Bernoulli weight on `Graph n`.
The unused witness `_hp : p ≤ 1` is carried so callers pass a valid probability parameter
consistently with `erMeasure_isProbability`. -/
def erMeasure (n : ℕ) (p : ℝ≥0) (_hp : p ≤ 1) (G : Graph n) : ℝ≥0 :=
  ∏ e, if G e then p else 1 - p

theorem erMeasure_isProbability (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbability (erMeasure n p hp) := by
  unfold IsProbability erMeasure
  rw [← Fintype.prod_sum (fun (_ : Edge n) (b : Bool) => if b then p else 1 - p)]
  simp [add_tsub_cancel_of_le hp]

theorem er_edges_present_expect (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Edge n)) :
    expect (erMeasure n p hp) (fun G => if ∀ e ∈ S, G e = true then 1 else 0) =
      (p : ℝ) ^ S.card := by
  let w := fun (e : Edge n) (b : Bool) =>
    if e ∈ S → b = true then (if b then (p : ℝ) else 1 - p) else 0
  have hsum (e : Edge n) : ∑ b, w e b = if e ∈ S then (p : ℝ) else 1 := by
    by_cases he : e ∈ S <;> simp [w, he]
  calc
    _ = ∑ G : Graph n, ∏ e, w e (G e) := by
      apply sum_congr rfl
      intro G _
      simp only [w, Fintype.prod_ite_zero, erMeasure, NNReal.coe_prod]
      split_ifs with h
      · simp [apply_ite ((↑) : ℝ≥0 → ℝ), NNReal.coe_sub hp]
      · simp
    _ = ∏ e, ∑ b, w e b := (Fintype.prod_sum w).symm
    _ = _ := by simp_rw [hsum]; simp

/-- Unordered triangle on `Fin n`, canonically ordered `a < b < c`. -/
abbrev Triangle (n : ℕ) := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- The three edges of a triangle `t`. -/
def triangleEdges {n : ℕ} (t : Triangle n) : Finset (Edge n) :=
  {⟨(t.val.1, t.val.2.1), t.property.1⟩, ⟨(t.val.1, t.val.2.2), t.property.1.trans t.property.2⟩,
    ⟨(t.val.2.1, t.val.2.2), t.property.2⟩}

/-- `{0, 1}`-valued indicator that all three edges of `t` are present in `G`. -/
def triangleIndicator {n : ℕ} (t : Triangle n) (G : Graph n) : ℝ :=
  if ∀ e ∈ triangleEdges t, G e = true then 1 else 0

/-- Total number of triangles in `G`, cast to `ℝ`. -/
def triangleCount (n : ℕ) (G : Graph n) : ℝ := ∑ t, triangleIndicator t G

private def vertices {n : ℕ} (t : Triangle n) : Finset (Fin n) :=
  {t.val.1, t.val.2.1, t.val.2.2}

private def ends {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.val.1, e.val.2}

private theorem card_ends {n : ℕ} (e : Edge n) : (ends e).card = 2 :=
  card_pair e.property.ne

private theorem card_vertices {n : ℕ} (t : Triangle n) : (vertices t).card = 3 := by
  obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := t
  simp [vertices, hab.ne, hbc.ne, (hab.trans hbc).ne]

private theorem card_triangleEdges {n : ℕ} (t : Triangle n) : (triangleEdges t).card = 3 := by
  obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := t
  simp [triangleEdges, hab.ne, hbc.ne]

private theorem ends_injective {n : ℕ} : Function.Injective (@ends n) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
  simp only [ends] at h
  have hmem := Finset.ext_iff.mp h
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  simp only [mem_insert, mem_singleton] at hmem
  grind [hmem a, hmem b]

private theorem vertices_injective {n : ℕ} : Function.Injective (@vertices n) := by
  rintro ⟨⟨a, b, c⟩, hab, hbc⟩ ⟨⟨d, e, f⟩, hde, hef⟩ h
  have hmem := Finset.ext_iff.mp h
  simp only [vertices, mem_insert, mem_singleton] at hmem
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  grind [hmem a, hmem b, hmem c]

private def sortedTriangle {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) : Triangle n :=
  let f := s.orderEmbOfFin hs
  ⟨(f 0, f 1, f 2), f.strictMono (by decide), f.strictMono (by decide)⟩

private theorem vertices_sorted {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) :
    vertices (sortedTriangle s hs) = s := by
  apply eq_of_subset_of_card_le _ (by rw [card_vertices, hs])
  intro x hx
  simp only [vertices, sortedTriangle, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> apply orderEmbOfFin_mem

theorem card_triangle (n : ℕ) : Fintype.card (Triangle n) = n.choose 3 := by
  trans ((univ : Finset (Fin n)).powersetCard 3).card
  swap
  · simp [card_powersetCard]
  rw [← card_univ]
  apply card_nbij vertices
  · exact fun t _ => mem_powersetCard.mpr ⟨subset_univ _, card_vertices t⟩
  · exact vertices_injective.injOn
  · intro s hs
    have h := (mem_powersetCard.mp hs).2
    exact ⟨sortedTriangle s h, mem_univ _, vertices_sorted s h⟩

private theorem mem_triangleEdges {n : ℕ} (t : Triangle n) (e : Edge n) :
    e ∈ triangleEdges t ↔ ends e ⊆ vertices t := by
  obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := t
  obtain ⟨⟨u, v⟩, huv⟩ := e
  simp only [triangleEdges, ends, vertices, mem_insert, mem_singleton, Subtype.mk.injEq,
    Prod.mk.injEq, insert_subset_iff, singleton_subset_iff]
  grind

private theorem common_edge_unique {n : ℕ} {t u : Triangle n} (htu : t ≠ u)
    {e f : Edge n} (het : e ∈ triangleEdges t) (heu : e ∈ triangleEdges u)
    (hft : f ∈ triangleEdges t) (hfu : f ∈ triangleEdges u) : e = f := by
  let V := vertices t ∩ vertices u
  have hlt : V.card < 3 := by
    by_contra! h
    have ht := eq_of_subset_of_card_le (inter_subset_left (s₁ := vertices t) (s₂ := vertices u))
      (by simpa only [card_vertices] using h)
    have hu := eq_of_subset_of_card_le (inter_subset_right (s₁ := vertices t) (s₂ := vertices u))
      (by simpa only [card_vertices] using h)
    exact htu (vertices_injective (ht.symm.trans hu))
  have sub {d : Edge n} (ht : d ∈ triangleEdges t) (hu : d ∈ triangleEdges u) : ends d = V := by
    apply eq_of_subset_of_card_le (subset_inter ((mem_triangleEdges ..).mp ht)
      ((mem_triangleEdges ..).mp hu))
    rw [card_ends]
    exact Nat.le_of_lt_succ hlt
  exact ends_injective ((sub het heu).trans (sub hft hfu).symm)

/-- Ordered pairs `(t, u)` of distinct triangles sharing an edge (cardinality `12 * C(n, 4)`). -/
def edgeSharingTrianglePairs (n : ℕ) : Finset (Triangle n × Triangle n) :=
  univ.filter fun (t, u) => t ≠ u ∧ (triangleEdges t ∩ triangleEdges u).Nonempty

/-- For a fixed triangle, choose the shared edge and the new vertex. -/
private theorem card_neighbors {n : ℕ} (t : Triangle n) :
    (univ.filter fun u => t ≠ u ∧ (triangleEdges t ∩ triangleEdges u).Nonempty).card =
      3 * (n - 3) := by
  let A := triangleEdges t ×ˢ (vertices t)ᶜ
  have hA : A.card = 3 * (n - 3) := by simp [A, card_triangleEdges, card_vertices, card_compl]
  rw [← hA]
  symm
  have hin {z : Edge n × Fin n} (hz : z ∈ A) :
      z.1 ∈ triangleEdges t ∧ z.2 ∉ vertices t := by simpa [A] using hz
  have hnew {z : Edge n × Fin n} (hz : z ∈ A) : z.2 ∉ ends z.1 :=
    fun h => (hin hz).2 (((mem_triangleEdges ..).mp (hin hz).1) h)
  have hsize {z : Edge n × Fin n} (hz : z ∈ A) : (insert z.2 (ends z.1)).card = 3 := by
    rw [card_insert_of_notMem (hnew hz), card_ends]
  let mk := fun z (hz : z ∈ A) => sortedTriangle _ (hsize hz)
  have hv {z} (hz : z ∈ A) : vertices (mk z hz) = insert z.2 (ends z.1) := vertices_sorted ..
  have he {z} (hz : z ∈ A) : z.1 ∈ triangleEdges (mk z hz) :=
    (mem_triangleEdges ..).mpr ((hv hz).symm ▸ subset_insert ..)
  have hne {z} (hz : z ∈ A) : t ≠ mk z hz := by
    intro ht
    apply (hin hz).2
    rw [ht, hv hz]
    exact mem_insert_self ..
  apply card_bij mk
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, hne hz, z.1, mem_inter.mpr ⟨(hin hz).1, he hz⟩⟩
  · intro z hz w hw h
    have hed := common_edge_unique (hne hz) (hin hz).1 (he hz) (hin hw).1 (h ▸ he hw)
    have hsets := (hv hz).symm.trans ((congrArg vertices h).trans (hv hw))
    apply Prod.ext hed
    have hm : z.2 ∈ insert w.2 (ends w.1) := hsets ▸ mem_insert_self ..
    exact (mem_insert.mp hm).resolve_right (hed ▸ hnew hz)
  · intro u hu
    obtain ⟨_, htu, e, hem⟩ := mem_filter.mp hu
    obtain ⟨het, heu⟩ := mem_inter.mp hem
    have hsub := (mem_triangleEdges u e).mp heu
    have hd : (vertices u \ ends e).card = 1 := by rw [card_sdiff_of_subset hsub, card_vertices, card_ends]
    obtain ⟨x, hx⟩ := card_eq_one.mp hd
    have hs : insert x (ends e) = vertices u := by
      rw [← singleton_union, ← hx, sdiff_union_of_subset hsub]
    have hxt : x ∉ vertices t := by
      intro h
      apply htu
      apply vertices_injective
      symm
      apply eq_of_subset_of_card_le _ (by rw [card_vertices, card_vertices])
      rw [← hs]
      exact insert_subset h ((mem_triangleEdges ..).mp het)
    have hz : (e, x) ∈ A := by simpa [A] using And.intro het hxt
    exact ⟨(e, x), hz, vertices_injective ((hv hz).trans hs)⟩

theorem card_edge_sharing_triangle_pairs (n : ℕ) :
    (edgeSharingTrianglePairs n).card = 12 * n.choose 4 := by
  classical
  rw [edgeSharingTrianglePairs, card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, card_neighbors, sum_const, card_univ, card_triangle, smul_eq_mul]
  have h := Nat.choose_succ_right_eq n 3
  calc
    _ = 3 * (n.choose 3 * (n - 3)) := by ring
    _ = _ := by rw [← h]; ring

/-- Exact expected number of triangles in `G(n, p)`: `C(n, 3) p³`. -/
theorem er_triangleCount_expect (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    expect (erMeasure n p hp) (triangleCount n) = (n.choose 3 : ℝ) * (p : ℝ) ^ 3 := by
  have h (t : Triangle n) : expect (erMeasure n p hp) (triangleIndicator t) = (p : ℝ) ^ 3 := by
    unfold triangleIndicator
    rw [er_edges_present_expect, card_triangleEdges]
  unfold triangleCount
  rw [expect_sum _ univ (triangleIndicator (n := n))]
  simp [h, card_triangle]

private theorem triangle_joint {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1) (t u : Triangle n) :
    expect (erMeasure n p hp) (fun G => triangleIndicator t G * triangleIndicator u G) =
      (p : ℝ) ^ (triangleEdges t ∪ triangleEdges u).card := by
  rw [← er_edges_present_expect n p hp]
  congr 1
  funext G
  simp only [triangleIndicator, Finset.forall_mem_union]
  split_ifs <;> simp_all

/-- The union requires three edges on the diagonal, five for an edge-sharing pair,
and six for every other pair. -/
private theorem joint_expansion {n : ℕ} (r : ℝ) (z : Triangle n × Triangle n) :
    r ^ (triangleEdges z.1 ∪ triangleEdges z.2).card = r ^ 6 +
      (if z.1 = z.2 then 1 else 0) * (r ^ 3 - r ^ 6) +
      (if z ∈ edgeSharingTrianglePairs n then 1 else 0) * (r ^ 5 - r ^ 6) := by
  obtain ⟨t, u⟩ := z
  by_cases h : t = u
  · subst u
    simp [edgeSharingTrianglePairs, card_triangleEdges]
  · have hc := card_union_add_card_inter (triangleEdges t) (triangleEdges u)
    rw [card_triangleEdges, card_triangleEdges] at hc
    by_cases hs : (triangleEdges t ∩ triangleEdges u).Nonempty
    · have hle : (triangleEdges t ∩ triangleEdges u).card ≤ 1 := by
        apply card_le_one.mpr
        intro e he f hf
        exact common_edge_unique h (mem_inter.mp he).1 (mem_inter.mp he).2
          (mem_inter.mp hf).1 (mem_inter.mp hf).2
      have hpos := card_pos.mpr hs
      have hu : (triangleEdges t ∪ triangleEdges u).card = 5 := by omega
      simp [hu, edgeSharingTrianglePairs, h, hs]
    · have he := not_nonempty_iff_eq_empty.mp hs
      rw [he, card_empty] at hc
      simp [show (triangleEdges t ∪ triangleEdges u).card = 6 by omega,
        edgeSharingTrianglePairs, h, hs]

/-- Exact variance of the triangle count in `G(n, p)`:
`C(n, 3) p³ (1 - p³) + 12 C(n, 4) p⁵ (1 - p)`. -/
theorem er_triangleCount_variance (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    variance (erMeasure n p hp) (triangleCount n) =
      (n.choose 3 : ℝ) * (p : ℝ) ^ 3 * (1 - (p : ℝ) ^ 3) +
      12 * (n.choose 4 : ℝ) * (p : ℝ) ^ 5 * (1 - (p : ℝ)) := by
  have hsq (G : Graph n) : triangleCount n G ^ 2 =
      ∑ z : Triangle n × Triangle n, triangleIndicator z.1 G * triangleIndicator z.2 G := by
    simp [triangleCount, sq, sum_mul, mul_sum, Fintype.sum_prod_type]
    exact sum_comm
  have hdiag : (∑ z : Triangle n × Triangle n, if z.1 = z.2 then (1 : ℝ) else 0) =
      (n.choose 3 : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [card_triangle]
  have hshare : (∑ z : Triangle n × Triangle n, if z ∈ edgeSharingTrianglePairs n then (1 : ℝ)
      else 0) = 12 * (n.choose 4 : ℝ) := by simp [card_edge_sharing_triangle_pairs]
  rw [variance_eq_expect_sq_sub_sq _ (erMeasure_isProbability ..), er_triangleCount_expect]
  simp_rw [hsq]
  rw [expect_sum]
  simp_rw [triangle_joint, joint_expansion]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hdiag, hshare]
  simp [card_triangle]
  ring

private theorem triangleCount_nonneg {n : ℕ} (G : Graph n) : 0 ≤ triangleCount n G := by
  apply sum_nonneg
  intro t _
  unfold triangleIndicator
  split <;> norm_num

/-- Finite-`n` first-moment upper bound on triangle existence: `P(X ≥ 1) ≤ C(n, 3) p³`. -/
theorem er_triangle_first_moment (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    prob (erMeasure n p hp) (univ.filter fun G => 1 ≤ triangleCount n G) ≤
      (n.choose 3 : ℝ) * (p : ℝ) ^ 3 := by
  simpa [er_triangleCount_expect] using
    markov (erMeasure n p hp) triangleCount_nonneg (zero_lt_one : (0 : ℝ) < 1)

/-- Relaxed first-moment bound `P(X ≥ 1) ≤ (n p)³ / 6`. -/
theorem er_triangle_first_moment_cube (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    prob (erMeasure n p hp) (univ.filter fun G => 1 ≤ triangleCount n G) ≤
      ((n : ℝ) * (p : ℝ)) ^ 3 / 6 := by
  refine (er_triangle_first_moment n p hp).trans ?_
  have h := Nat.choose_le_pow_div (α := ℝ) 3 n
  norm_num [Nat.factorial] at h
  convert mul_le_mul_of_nonneg_right h (pow_nonneg p.coe_nonneg 3) using 1
  ring

private theorem triangle_mean_pos {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0} (hp : p ≤ 1) (hpos : 0 < (p : ℝ)) :
    0 < expect (erMeasure n p hp) (triangleCount n) := by
  rw [er_triangleCount_expect]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hn)) (pow_pos hpos _)

/-- Variance-ratio second-moment upper bound on triangle-freeness in `G(n, p)`. -/
theorem er_triangle_second_moment {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0} (hp : p ≤ 1) (hpos : 0 < (p : ℝ)) :
    prob (erMeasure n p hp) (univ.filter fun G => triangleCount n G = 0) ≤
      variance (erMeasure n p hp) (triangleCount n) / (expect (erMeasure n p hp) (triangleCount n)) ^ 2 :=
  second_moment_variance _ (erMeasure_isProbability ..) triangleCount_nonneg (triangle_mean_pos hn hp hpos)

/-- Clearing the binomial coefficients leaves the inequality
`n * (n - 3) ≤ (n - 1) * (n - 2)`. -/
private theorem overlap_coefficient {n : ℕ} (hn : 3 ≤ n) :
    12 * (n.choose 4 : ℝ) * (n : ℝ) ^ 2 ≤ 18 * (n.choose 3 : ℝ) ^ 2 := by
  have h₄ : (n.choose 4 : ℝ) * 4 = (n.choose 3 : ℝ) * ((n : ℝ) - 3) := by
    exact_mod_cast (Nat.choose_succ_right_eq n 3 : n.choose 4 * 4 = n.choose 3 * (n - 3))
  have h₃ := Nat.descFactorial_eq_factorial_mul_choose n 3
  have he : 6 * n.choose 3 = (n - 2) * (n - 1) * n := by
    simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc] using h₃.symm
  have he' : 6 * (n.choose 3 : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 1) * n := by
    have hh := congrArg (fun k : ℕ => (k : ℝ)) he
    push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)] at hh
    exact hh
  have hl : ((n : ℝ) - 3) * n ^ 2 ≤ 6 * (n.choose 3 : ℝ) := by rw [he']; nlinarith
  calc
    _ = 3 * (n.choose 3 : ℝ) * (((n : ℝ) - 3) * n ^ 2) := by linear_combination 3 * (n : ℝ) ^ 2 * h₄
    _ ≤ 3 * (n.choose 3 : ℝ) * (6 * (n.choose 3 : ℝ)) := by gcongr
    _ = _ := by ring

/-- Explicit finite-`n` second-moment bound on triangle-freeness in `G(n, p)`:
`P(X = 0) ≤ 1 / E[X] + 18 / (n² p)` (tends to `0` as `n p → ∞`, giving the `1`-statement
of the `n⁻¹` triangle threshold). -/
theorem er_triangle_second_moment_bound {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0} (hp : p ≤ 1)
    (hpos : 0 < (p : ℝ)) :
    prob (erMeasure n p hp) (univ.filter fun G => triangleCount n G = 0) ≤
      1 / expect (erMeasure n p hp) (triangleCount n) + 18 / ((n : ℝ) ^ 2 * (p : ℝ)) := by
  refine (er_triangle_second_moment hn hp hpos).trans ?_
  have hmean := triangle_mean_pos hn hp hpos
  rw [er_triangleCount_expect] at hmean
  rw [er_triangleCount_expect, er_triangleCount_variance]
  let m := (n.choose 3 : ℝ) * (p : ℝ) ^ 3
  have hm : 0 < m := hmean
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  change (m * (1 - (p : ℝ) ^ 3) + 12 * (n.choose 4 : ℝ) * (p : ℝ) ^ 5 * (1 - p)) / m ^ 2 ≤ _
  rw [add_div]
  apply add_le_add
  · calc
      _ ≤ m / m ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_of_le_one_right hm.le (sub_le_self _ (pow_nonneg p.coe_nonneg _))
      _ = 1 / m := by field_simp
  · calc
      _ ≤ (12 * (n.choose 4 : ℝ) * (p : ℝ) ^ 5) / m ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_of_le_one_right (by positivity) (sub_le_self _ p.coe_nonneg)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hm) (by positivity)]
        dsimp only [m]
        convert mul_le_mul_of_nonneg_right (overlap_coefficient hn) (pow_nonneg p.coe_nonneg 6)
          using 1 <;> ring

end RandomGraph

end

end SecondMomentRandomGraphCore
