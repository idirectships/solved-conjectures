import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt

/-!
# The (2, 4) Bonami–Beckner inequality on the Boolean cube

We normalize expectation uniformly by `2 ^ n` and work in the Walsh–Fourier basis.
The main results are:
- `bonami_beckner_2_4` / `bonami_beckner_2_4_sq`: `(2, 4)`-hypercontractivity
  `‖T_ρ f‖₄ ≤ ‖f‖₂` for `|ρ| ≤ 1 / √3`, proved by splitting off one bit and combining
  the two-point inequality (`bonami_two_point`) with Cauchy–Schwarz.
- `bonami_degree_le`: the degree-`d` fourth-moment bound `E[f⁴] ≤ 9^d (E[f²])²`.
- `khintchine_fourth_moment_exact` and `khintchine_L4_L2`: exact fourth moment and
  sharp `L⁴`/`L²` Khintchine bound for Rademacher linear forms.
- `bonami_anticoncentration_prob` and `bonami_support_card_lower_bound`: the
  `1 / 9^d` anticoncentration probability and `2^n / 9^d` support cardinality lower bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonamiHypercontractivity

noncomputable section

open Finset
open scoped BigOperators

variable {n : ℕ}

section Expectation

/-- Uniform expectation over the Boolean cube `{false, true} ^ n`. -/
def expect (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / (2 ^ n : ℝ)

@[simp] theorem expect_const (c : ℝ) : expect (n := n) (fun _ => c) = c := by
  simp [expect, nsmul_eq_mul, mul_div_cancel_left₀]

theorem expect_add (f g : (Fin n → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  simp [expect, sum_add_distrib, add_div]

theorem expect_sub (f g : (Fin n → Bool) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  simp [expect, sum_sub_distrib, sub_div]

theorem expect_smul (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  simp [expect, ← mul_sum, mul_div_assoc]

theorem expect_mul_const (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    expect (fun x => f x * c) = expect f * c := by
  simpa only [mul_comm c] using expect_smul c f

theorem expect_sum {α : Type*} (s : Finset α) (f : α → (Fin n → Bool) → ℝ) :
    expect (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, expect (f a) := by
  unfold expect
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

theorem expect_nonneg {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ expect f :=
  div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

end Expectation

section Characters

/-- Sign encoding of a Boolean bit: `false ↦ 1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}`. -/
def walsh (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

@[simp] theorem walsh_empty (x : Fin n → Bool) : walsh ∅ x = 1 := by simp [walsh]

private theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

theorem walsh_sq (S : Finset (Fin n)) (x : Fin n → Bool) : walsh S x ^ 2 = 1 := by
  simp [walsh, ← prod_pow, bitSign_sq]

private theorem walsh_univ (S : Finset (Fin n)) (x : Fin n → Bool) :
    walsh S x = ∏ i, if i ∈ S then bitSign (x i) else 1 := by
  simp [walsh]

theorem walsh_mul (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  simp only [walsh_univ, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [mem_symmDiff, hs, ht, ← sq, bitSign_sq]

theorem expect_walsh (S : Finset (Fin n)) :
    expect (walsh S) = if S = ∅ then 1 else 0 := by
  classical
  by_cases hs : S = ∅
  · subst S
    simp [show walsh (∅ : Finset (Fin n)) = fun _ => 1 by funext x; simp]
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hs
  simp only [expect, walsh_univ, ite_eq_right hs]
  rw [← Fintype.prod_sum (fun j (b : Bool) => if j ∈ S then bitSign b else 1)]
  have hz : (∑ b : Bool, if i ∈ S then bitSign b else 1) = 0 := by
    simp [hi, bitSign]
  rw [prod_eq_zero (mem_univ i) hz, zero_div]

theorem walsh_orthonormal (S T : Finset (Fin n)) :
    expect (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  simp only [walsh_mul, expect_walsh, symmDiff_eq_empty]

/-- Summing over frequencies gives the pointwise orthogonality kernel. -/
theorem walsh_dual_orthogonality (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walsh S x * walsh S y = if x = y then (2 ^ n : ℝ) else 0 := by
  classical
  have kernel : (∑ S : Finset (Fin n), walsh S x * walsh S y) =
      ∏ i, (bitSign (x i) * bitSign (y i) + 1) := by
    simpa [walsh, prod_mul_distrib] using
      (Fintype.prod_add (fun i => bitSign (x i) * bitSign (y i)) (fun _ => (1 : ℝ))).symm
  rw [kernel]
  by_cases h : x = y
  · subst y
    norm_num [← sq, bitSign_sq]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [bitSign]

end Characters

section Fourier

/-- Walsh–Fourier coefficient `f̂(S) = E[f · χ_S]`. -/
def fourierCoeff (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  expect (fun x => f x * walsh S x)

@[simp] theorem fourierCoeff_empty (f : (Fin n → Bool) → ℝ) :
    fourierCoeff f ∅ = expect f := by simp [fourierCoeff]

theorem fourierCoeff_smul (c : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  simp only [fourierCoeff, mul_assoc, expect_smul]

theorem fourierCoeff_sum {α : Type*} (s : Finset α) (f : α → (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ a ∈ s, f a x) S = ∑ a ∈ s, fourierCoeff (f a) S := by
  simp only [fourierCoeff, sum_mul, expect_sum]

theorem fourierCoeff_walsh (S T : Finset (Fin n)) :
    fourierCoeff (walsh S) T = if S = T then 1 else 0 := walsh_orthonormal S T

theorem fourier_expansion (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * walsh S x := by
  classical
  symm
  simp only [fourierCoeff, ← expect_mul_const, ← expect_sum, mul_assoc, ← mul_sum,
    walsh_dual_orthogonality]
  simp [expect, mul_ite]

theorem plancherel (f g : (Fin n → Bool) → ℝ) :
    expect (fun x => f x * g x) = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  calc
    _ = expect (fun x => ∑ S, (f x * walsh S x) * fourierCoeff g S) := by
      congr 1
      funext x
      rw [fourier_expansion g x, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [expect_sum, expect_mul_const, fourierCoeff]

theorem parseval (f : (Fin n → Bool) → ℝ) :
    expect (fun x => (f x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
  simpa only [sq] using plancherel f f

end Fourier

section Noise

/-- Spectral Bonami–Beckner noise operator `(T_ρ f)(x) = ∑_S ρ^|S| f̂(S) χ_S(x)`.
Defined for all `ρ : ℝ`; for `|ρ| ≤ 1` this agrees with the probabilistic `ρ`-correlated
noise operator via the product kernel `∏_i (1 + ρ x_i y_i)`. -/
def noiseOp (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * walsh S x

theorem fourierCoeff_noiseOp (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S := by
  unfold noiseOp
  rw [fourierCoeff_sum]
  simp [fourierCoeff_smul, fourierCoeff_walsh, mul_ite]

theorem noiseOp_comp (ρ₁ ρ₂ : ℝ) (f : (Fin n → Bool) → ℝ) :
    noiseOp ρ₁ (noiseOp ρ₂ f) = noiseOp (ρ₁ * ρ₂) f := by
  funext x
  unfold noiseOp
  change (∑ S : Finset (Fin n), ρ₁ ^ S.card * fourierCoeff (noiseOp ρ₂ f) S * walsh S x) = _
  simp only [fourierCoeff_noiseOp, mul_pow, mul_assoc]

theorem noiseOp_one (f : (Fin n → Bool) → ℝ) : noiseOp 1 f = f := by
  funext x
  simpa [noiseOp] using (fourier_expansion f x).symm

theorem expect_sq_noiseOp (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin n), ρ ^ (2 * S.card) * (fourierCoeff f S) ^ 2 := by
  rw [parseval]
  simp only [fourierCoeff_noiseOp, mul_pow, ← pow_mul, Nat.mul_comm 2]

end Noise

theorem expect_cauchy_schwarz (f g : (Fin n → Bool) → ℝ) :
    (expect (fun x => f x * g x)) ^ 2 ≤
      expect (fun x => (f x) ^ 2) * expect (fun x => (g x) ^ 2) := by
  unfold expect
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

private theorem expect_mono {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

section TwoPoint

/-- Two-point `(2, 4)` Bonami inequality under the algebraic condition `ρ² ≤ 1 / 3`. -/
theorem bonami_two_point_sq (a b ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3) :
    (1 / 2 : ℝ) * ((a + ρ * b) ^ 4 + (a - ρ * b) ^ 4) ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have h₂ : 0 ≤ 2 - 6 * ρ ^ 2 := by linarith
  have h₄ : 0 ≤ 1 - ρ ^ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - ρ ^ 2 by linarith)
      (show 0 ≤ 1 + ρ ^ 2 by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg h₂ (sq_nonneg a)) (sq_nonneg b),
    mul_nonneg h₄ (show 0 ≤ b ^ 4 by positivity)]

private theorem sq_le_third {ρ : ℝ} (hρ : |ρ| ≤ 1 / Real.sqrt 3) : ρ ^ 2 ≤ 1 / 3 := by
  have h := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
  simpa only [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using h

/-- Two-point `(2, 4)` Bonami inequality for `|ρ| ≤ 1 / √3`. -/
theorem bonami_two_point (a b ρ : ℝ) (hρ : |ρ| ≤ 1 / Real.sqrt 3) :
    (1 / 2 : ℝ) * ((a + ρ * b) ^ 4 + (a - ρ * b) ^ 4) ≤ (a ^ 2 + b ^ 2) ^ 2 :=
  bonami_two_point_sq a b ρ (sq_le_third hρ)

end TwoPoint

section Coordinate

/-- Average over the head bit before averaging over the tail. -/
theorem expect_cons (f : (Fin (n + 1) → Bool) → ℝ) :
    expect f = expect (fun x => (f (Fin.cons false x) + f (Fin.cons true x)) / 2) := by
  unfold expect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  change ((∑ x, f (Fin.cons true x)) + ∑ x, f (Fin.cons false x)) / _ = _
  simp only [pow_succ, div_eq_mul_inv, ← sum_mul, sum_add_distrib, mul_inv_rev]
  ring

/-- Even (head-bit average) component of `f` on the remaining `n` coordinates. -/
def headMean (f : (Fin (n + 1) → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f (Fin.cons false x) + f (Fin.cons true x)) / 2

/-- Odd (head-bit half-difference) component of `f` on the remaining `n` coordinates. -/
def headDiff (f : (Fin (n + 1) → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f (Fin.cons false x) - f (Fin.cons true x)) / 2

theorem decompose_cons (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (x : Fin n → Bool) :
    f (Fin.cons b x) = headMean f x + bitSign b * headDiff f x := by
  cases b <;> simp [bitSign, headMean, headDiff] <;> ring

theorem expect_sq_cons (f : (Fin (n + 1) → Bool) → ℝ) :
    expect (fun x => (f x) ^ 2) =
      expect (fun x => (headMean f x) ^ 2) + expect (fun x => (headDiff f x) ^ 2) := by
  rw [expect_cons, ← expect_add]
  congr 1
  funext x
  unfold headMean headDiff
  ring

/-- The product form of the Walsh multiplier makes its coordinate dependence explicit. -/
private def kernel (ρ : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i, (ρ * bitSign (y i) * bitSign (x i) + 1)

private theorem kernel_eq_sum (ρ : ℝ) (x y : Fin n → Bool) :
    kernel ρ x y = ∑ S : Finset (Fin n), ρ ^ S.card * walsh S y * walsh S x := by
  simpa [kernel, walsh, prod_mul_distrib] using
    (Fintype.prod_add (fun i => ρ * bitSign (y i) * bitSign (x i)) (fun _ => (1 : ℝ)))

private theorem noiseOp_eq_expect (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    noiseOp ρ f x = expect (fun y => f y * kernel ρ x y) := by
  simp only [noiseOp, kernel_eq_sum, mul_sum, expect_sum]
  apply sum_congr rfl
  intro S _
  unfold fourierCoeff
  rw [← expect_smul, ← expect_mul_const]
  congr 1
  funext y
  ring

private theorem kernel_cons (ρ : ℝ) (b c : Bool) (x y : Fin n → Bool) :
    kernel ρ (Fin.cons b x) (Fin.cons c y) =
      (ρ * bitSign c * bitSign b + 1) * kernel ρ x y := by
  rw [kernel, Fin.prod_univ_succ]
  rfl

theorem noiseOp_cons (ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (x : Fin n → Bool) :
    noiseOp ρ f (Fin.cons b x) = noiseOp ρ (headMean f) x +
      ρ * bitSign b * noiseOp ρ (headDiff f) x := by
  simp only [noiseOp_eq_expect]
  rw [expect_cons, ← expect_smul, ← expect_add]
  congr 1
  funext y
  simp only [kernel_cons, headMean, headDiff, bitSign, Bool.false_eq_true, ite_false, ite_true]
  ring

end Coordinate

section Hypercontractivity

/-- Bound the mixed second-moment product `E[u² v²]` via Cauchy–Schwarz. -/
private theorem mixed_moment_le (u v : (Fin n → Bool) → ℝ) {G H : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hu : expect (fun x => u x ^ 4) ≤ G ^ 2) (hv : expect (fun x => v x ^ 4) ≤ H ^ 2) :
    expect (fun x => u x ^ 2 * v x ^ 2) ≤ G * H := by
  apply le_of_sq_le_sq _ (mul_nonneg hG hH)
  rw [mul_pow]
  have h := expect_cauchy_schwarz (fun x => u x ^ 2) (fun x => v x ^ 2)
  simp only [← pow_mul] at h
  exact h.trans (mul_le_mul hu hv (expect_nonneg fun x => show 0 ≤ v x ^ 4 by positivity) (sq_nonneg G))

/-- `(2, 4)` Bonami–Beckner hypercontractivity `E[(T_ρ f)⁴] ≤ (E[f²])²` (i.e. `‖T_ρ f‖₄ ≤ ‖f‖₂`)
for `ρ² ≤ 1 / 3`. -/
theorem bonami_beckner_2_4_sq (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (hρ : ρ ^ 2 ≤ 1 / 3) :
    expect (fun x => (noiseOp ρ f x) ^ 4) ≤ (expect (fun x => (f x) ^ 2)) ^ 2 := by
  induction n with
  | zero =>
    simp [noiseOp_eq_expect, kernel, expect, ← pow_mul]
  | succ n ih =>
    let g := headMean f
    let h := headDiff f
    let u := noiseOp ρ g
    let v := noiseOp ρ h
    let G := expect (fun x => (g x) ^ 2)
    let H := expect (fun x => (h x) ^ 2)
    have hu : expect (fun x => u x ^ 4) ≤ G ^ 2 := ih g
    have hv : expect (fun x => v x ^ 4) ≤ H ^ 2 := ih h
    have huv := mixed_moment_le u v (G := G) (H := H)
      (expect_nonneg fun x => sq_nonneg (g x)) (expect_nonneg fun x => sq_nonneg (h x)) hu hv
    rw [expect_sq_cons, expect_cons]
    calc
      _ ≤ expect (fun x => (u x ^ 2 + v x ^ 2) ^ 2) := by
        apply expect_mono
        intro x
        simpa [noiseOp_cons, u, v, g, h, bitSign, sub_eq_add_neg, div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹]
          using bonami_two_point_sq (u x) (v x) ρ hρ
      _ = expect (fun x => u x ^ 4) + 2 * expect (fun x => u x ^ 2 * v x ^ 2) +
          expect (fun x => v x ^ 4) := by
        rw [← expect_smul, ← expect_add, ← expect_add]
        congr 1
        funext x
        ring
      _ ≤ (G + H) ^ 2 := by linarith [show (G + H) ^ 2 = G ^ 2 + 2 * (G * H) + H ^ 2 by ring]

/-- `(2, 4)` Bonami–Beckner hypercontractivity `‖T_ρ f‖₄ ≤ ‖f‖₂` for `|ρ| ≤ 1 / √3`. -/
theorem bonami_beckner_2_4 (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (hρ : |ρ| ≤ 1 / Real.sqrt 3) :
    expect (fun x => (noiseOp ρ f x) ^ 4) ≤ (expect (fun x => (f x) ^ 2)) ^ 2 :=
  bonami_beckner_2_4_sq ρ f (sq_le_third hρ)

/-- Fourier degree at most `d`: all Walsh–Fourier coefficients of weight `> d` vanish. -/
def HasDegreeLe (d : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → fourierCoeff f S = 0

/-- Bonami's fourth-moment bound for degree-`≤ d` Boolean functions: `E[f⁴] ≤ 9^d (E[f²])²`. -/
theorem bonami_degree_le (d : ℕ) (f : (Fin n → Bool) → ℝ) (hf : HasDegreeLe d f) :
    expect (fun x => (f x) ^ 4) ≤ (9 : ℝ) ^ d * (expect (fun x => (f x) ^ 2)) ^ 2 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hρ : (1 / Real.sqrt 3) ^ 2 ≤ 1 / 3 := by rw [div_pow, one_pow, hs]
  have h := bonami_beckner_2_4_sq _ (noiseOp (Real.sqrt 3) f) hρ
  rw [noiseOp_comp, one_div_mul_cancel (by positivity), noiseOp_one] at h
  have henergy : expect (fun x => noiseOp (Real.sqrt 3) f x ^ 2) ≤
      3 ^ d * expect (fun x => f x ^ 2) := by
    rw [expect_sq_noiseOp, parseval, mul_sum]
    apply sum_le_sum
    intro S _
    by_cases hS : S.card ≤ d
    · rw [pow_mul, hs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) (sq_nonneg _)
    · simp [hf S (lt_of_not_ge hS)]
  calc
    _ ≤ _ := h
    _ ≤ (3 ^ d * expect (fun x => f x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (expect_nonneg fun x => sq_nonneg _) henergy 2
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul]; norm_num

end Hypercontractivity

section LinearForms

/-- Rademacher linear form `x ↦ ∑_i a_i (-1)^{x_i}`. -/
def linearForm (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, a i * bitSign (x i)

private theorem linearForm_cons (a : Fin (n + 1) → ℝ) (b : Bool) (x : Fin n → Bool) :
    linearForm a (Fin.cons b x) = a 0 * bitSign b + linearForm (fun i => a i.succ) x := by
  rw [linearForm, Fin.sum_univ_succ]
  rfl

private theorem linearForm_second_moment (a : Fin n → ℝ) :
    expect (fun x => linearForm a x ^ 2) = ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp [linearForm, expect]
  | succ n ih =>
    rw [expect_cons, Fin.sum_univ_succ]
    calc
      _ = expect (fun x => a 0 ^ 2 + linearForm (fun i => a i.succ) x ^ 2) := by
        congr 1
        funext x
        simp only [linearForm_cons, bitSign, Bool.false_eq_true, ite_false, ite_true]
        ring
      _ = _ := by rw [expect_add, expect_const, ih]

/-- The head bit cancels the odd terms in the binomial expansion. The surviving
mixed term is six times the product of the head and tail second moments. -/
theorem khintchine_fourth_moment_exact (a : Fin n → ℝ) :
    expect (fun x => (linearForm a x) ^ 4) =
      3 * (∑ i, (a i) ^ 2) ^ 2 - 2 * ∑ i, (a i) ^ 4 := by
  induction n with
  | zero => simp [linearForm, expect]
  | succ n ih =>
    let t (i : Fin n) := a i.succ
    rw [expect_cons]
    calc
      _ = expect (fun x => (a 0 ^ 4 + (6 * a 0 ^ 2) * linearForm t x ^ 2) +
          linearForm t x ^ 4) := by
        congr 1
        funext x
        simp only [linearForm_cons, bitSign, Bool.false_eq_true, ite_false, ite_true, t]
        ring
      _ = _ := by
        rw [expect_add, expect_add, expect_const, expect_smul, linearForm_second_moment, ih]
        simp only [Fin.sum_univ_succ (n := n), t]
        ring

/-- Sharp `(4, 2)` Khintchine inequality for Rademacher linear forms:
`E[(∑ a_i x_i)⁴] ≤ 3 (∑ a_i²)²` (equivalently `‖∑ a_i x_i‖₄ ≤ 3^(1/4) ‖a‖₂`). -/
theorem khintchine_L4_L2 (a : Fin n → ℝ) :
    expect (fun x => (linearForm a x) ^ 4) ≤ 3 * (∑ i, (a i) ^ 2) ^ 2 := by
  rw [khintchine_fourth_moment_exact]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sum_nonneg fun i _ => by positivity))

end LinearForms

section Support

/-- Anticoncentration lower bound: any nonzero degree-`≤ d` function is nonzero
on at least a `1 / 9^d` fraction of the Boolean cube. -/
theorem bonami_anticoncentration_prob (d : ℕ) (f : (Fin n → Bool) → ℝ)
    (hf : HasDegreeLe d f) (hne : ∃ x, f x ≠ 0) :
    (1 : ℝ) / 9 ^ d ≤ expect (fun x => if f x ≠ 0 then 1 else 0) := by
  let ind (x : Fin n → Bool) : ℝ := if f x ≠ 0 then 1 else 0
  have hi (x : Fin n → Bool) : ind x ^ 2 = ind x := by
    by_cases hx : f x = 0 <;> simp [ind, hx]
  have hfi (x : Fin n → Bool) : f x ^ 2 * ind x = f x ^ 2 := by
    by_cases hx : f x = 0 <;> simp [ind, hx]
  have hind : 0 ≤ expect ind := expect_nonneg fun x => by dsimp [ind]; split <;> norm_num
  obtain ⟨x, hx⟩ := hne
  have hpos : 0 < expect (fun y => f y ^ 2) := by
    exact div_pos (sum_pos' (fun y _ => sq_nonneg (f y)) ⟨x, mem_univ x, sq_pos_of_ne_zero hx⟩)
      (by positivity)
  have hcs := expect_cauchy_schwarz (fun x => f x ^ 2) ind
  simp only [hfi, hi, ← pow_mul] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_right (bonami_degree_le d f hf) hind)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 9 ^ d)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  calc
    _ = (expect (fun x => f x ^ 2)) ^ 2 := one_mul _
    _ ≤ _ := hbound
    _ = _ := by ring

/-- Support cardinality lower bound: any nonzero degree-`≤ d` function on `{0, 1}^n`
has support of size at least `2^n / 9^d`. -/
theorem bonami_support_card_lower_bound (d : ℕ) (f : (Fin n → Bool) → ℝ)
    (hf : HasDegreeLe d f) (hne : ∃ x, f x ≠ 0) :
    (2 : ℝ) ^ n / 9 ^ d ≤ ((univ.filter (fun x => f x ≠ 0)).card : ℝ) := by
  have h := bonami_anticoncentration_prob d f hf hne
  have hcard : (∑ x, if f x ≠ 0 then (1 : ℝ) else 0) =
      ((univ.filter (fun x => f x ≠ 0)).card : ℝ) := by
    rw [← sum_filter]
    simp
  rw [expect, hcard] at h
  have h' := (le_div_iff₀ (by positivity)).mp h
  simpa only [div_eq_mul_inv, one_mul, mul_comm (9 ^ d : ℝ)⁻¹] using h'

end Support

end
end BonamiHypercontractivity
