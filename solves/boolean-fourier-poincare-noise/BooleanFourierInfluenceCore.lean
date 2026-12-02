import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier analysis on the Boolean cube

Core Walsh–Fourier analysis on `{false, true}^n` equipped with the uniform measure
(each point has mass `1 / 2 ^ n`): Walsh characters, Plancherel/Parseval identities,
variance, coordinate and total influence, the discrete Poincaré inequality with its
equality characterization, the Bonami–Beckner noise operator `T_ρ`, and the balanced
noise-stability bound `Stab_ρ(f) ≤ ρ` with its level-`1` equality characterization.

Characters use the sign convention `false ↦ 1`, `true ↦ -1`, so fixing a coordinate
first to `false` and then to `true` gives a discrete derivative that removes that
coordinate from a character (see `discreteDeriv_walsh`).
-/

namespace BooleanFourierInfluence

noncomputable section

open Finset
open scoped BigOperators

variable {n : ℕ}

section Expectation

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

def bitSign (b : Bool) : ℝ := if b then -1 else 1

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

def fourierCoeff (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  expect (fun x => f x * walsh S x)

@[simp] theorem fourierCoeff_empty (f : (Fin n → Bool) → ℝ) :
    fourierCoeff f ∅ = expect f := by simp [fourierCoeff]

theorem fourierCoeff_add (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  simp only [fourierCoeff, add_mul, expect_add]

theorem fourierCoeff_sub (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  simp only [fourierCoeff, sub_mul, expect_sub]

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

theorem parseval_boolean (f : (Fin n → Bool) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
  rw [← parseval]
  have h (x) : f x ^ 2 = 1 := by rcases hf x with h | h <;> norm_num [h]
  simp only [h, expect_const]

def variance (f : (Fin n → Bool) → ℝ) : ℝ := expect (fun x => (f x - expect f) ^ 2)

theorem variance_eq_expect_sq_sub (f : (Fin n → Bool) → ℝ) :
    variance f = expect (fun x => (f x) ^ 2) - (expect f) ^ 2 := by
  have h (x) : (f x - expect f) ^ 2 = (f x ^ 2 - (2 * expect f) * f x) + expect f ^ 2 := by ring
  simp only [variance, h, expect_add, expect_sub, expect_smul, expect_const]
  ring

theorem variance_eq_sum_nonempty (f : (Fin n → Bool) → ℝ) :
    variance f = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ≠ ∅), (fourierCoeff f S) ^ 2 := by
  rw [variance_eq_expect_sq_sub, parseval, sub_eq_iff_eq_add]
  simpa [sum_filter] using (sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => S ≠ ∅)
    (fun S => fourierCoeff f S ^ 2)).symm

end Fourier

section Influences

def flipCoord (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!(x i))

def discreteDeriv (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

def influence (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  expect (fun x => (discreteDeriv i f x) ^ 2)

def probDisagree (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  expect (fun x => if f x ≠ f (flipCoord i x) then 1 else 0)

theorem influence_eq_probDisagree_of_boolean (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) : influence i f = probDisagree i f := by
  unfold influence probDisagree
  congr 1
  funext x
  unfold discreteDeriv flipCoord
  cases hx : x i
  · have h : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
    rw [h]
    rcases hf x with h₀ | h₀ <;> rcases hf (Function.update x i true) with h₁ | h₁ <;>
      norm_num [h₀, h₁]
  · have h : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
    rw [h]
    rcases hf x with h₁ | h₁ <;> rcases hf (Function.update x i false) with h₀ | h₀ <;>
      norm_num [h₀, h₁]

private theorem walsh_update_of_notMem (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S)
    (x : Fin n → Bool) (b : Bool) : walsh S (Function.update x i b) = walsh S x := by
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

private theorem walsh_update_of_mem (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S)
    (x : Fin n → Bool) (b : Bool) :
    walsh S (Function.update x i b) = bitSign b * walsh (S.erase i) x := by
  calc
    _ = bitSign ((Function.update x i b) i) * walsh (S.erase i) (Function.update x i b) :=
      (mul_prod_erase S _ hi).symm
    _ = _ := by rw [Function.update_self, walsh_update_of_notMem _ (notMem_erase _ _)]

theorem discreteDeriv_walsh (i : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    discreteDeriv i (walsh S) x = if i ∈ S then walsh (S.erase i) x else 0 := by
  by_cases hi : i ∈ S
  · simp [discreteDeriv, hi, walsh_update_of_mem S hi, bitSign]
  · simp [discreteDeriv, hi, walsh_update_of_notMem S hi]

theorem discreteDeriv_eq_sum (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discreteDeriv i f x = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S),
      fourierCoeff f S * walsh (S.erase i) x := by
  calc
    _ = ∑ S, fourierCoeff f S * discreteDeriv i (walsh S) x := by
      unfold discreteDeriv
      rw [fourier_expansion f (Function.update x i false),
        fourier_expansion f (Function.update x i true), ← sum_sub_distrib]
      simp only [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [discreteDeriv_walsh, mul_ite, mul_zero, sum_filter]

/-- Erasing the distinguished coordinate bijects sets containing it with sets omitting it. -/
private theorem sum_erase_coordinate (i : Fin n) (g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), g S (S.erase i)) =
      ∑ T ∈ univ.filter (fun T : Finset (Fin n) => i ∉ T), g (insert i T) T := by
  refine sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2
  · intro T hT
    exact erase_insert (mem_filter.mp hT).2
  · intro S hS
    rw [insert_erase (mem_filter.mp hS).2]

theorem fourierCoeff_discreteDeriv (i : Fin n) (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (discreteDeriv i f) T = if i ∉ T then fourierCoeff f (insert i T) else 0 := by
  have h : discreteDeriv i f = fun x =>
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S), fourierCoeff f (insert i S) * walsh S x := by
    funext x
    exact (discreteDeriv_eq_sum i f x).trans
      (sum_erase_coordinate i (fun S T => fourierCoeff f S * walsh T x))
  rw [h, fourierCoeff_sum]
  simp [fourierCoeff_smul, fourierCoeff_walsh, mul_ite]

theorem influence_eq_sum (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    influence i f = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), (fourierCoeff f S) ^ 2 := by
  rw [influence, parseval, sum_erase_coordinate i (fun S _ => fourierCoeff f S ^ 2), sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : i ∈ T <;> simp [fourierCoeff_discreteDeriv, h]

def totalInfluence (f : (Fin n → Bool) → ℝ) : ℝ := ∑ i, influence i f

theorem totalInfluence_eq_sum (f : (Fin n → Bool) → ℝ) :
    totalInfluence f = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
  simp only [totalInfluence, influence_eq_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp [nsmul_eq_mul]

private theorem variance_term_le (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    (if S ≠ ∅ then fourierCoeff f S ^ 2 else 0) ≤ (S.card : ℝ) * fourierCoeff f S ^ 2 := by
  by_cases hS : S = ∅
  · simp [hS]
  rw [ite_eq_left hS]
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr hS))
  exact le_mul_of_one_le_left (sq_nonneg _) hc

theorem poincare_inequality (f : (Fin n → Bool) → ℝ) : variance f ≤ totalInfluence f := by
  rw [variance_eq_sum_nonempty, sum_filter, totalInfluence_eq_sum]
  exact sum_le_sum fun S _ => variance_term_le f S

theorem poincare_eq_iff (f : (Fin n → Bool) → ℝ) :
    variance f = totalInfluence f ↔ ∀ S : Finset (Fin n), 2 ≤ S.card → fourierCoeff f S = 0 := by
  rw [variance_eq_sum_nonempty, sum_filter, totalInfluence_eq_sum,
    sum_eq_sum_iff_of_le (fun S _ => variance_term_le f S)]
  constructor
  · intro h S hS
    have he := h S (mem_univ S)
    have hn : S ≠ ∅ := by intro he; simp [he] at hS
    rw [ite_eq_left hn] at he
    have hc : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    by_contra hf
    have hlt := mul_lt_mul_of_pos_right (show (1 : ℝ) < S.card by linarith) (sq_pos_of_ne_zero hf)
    linarith
  · intro h S _
    by_cases hz : S = ∅
    · simp [hz]
    by_cases ho : S.card = 1
    · simp [hz, ho]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    simp [h S (by omega), hz]

end Influences

section Noise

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

def noiseStability (ρ : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  expect (fun x => f x * noiseOp ρ f x)

theorem noiseStability_eq_sum (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    noiseStability ρ f = ∑ S : Finset (Fin n), ρ ^ S.card * (fourierCoeff f S) ^ 2 := by
  rw [noiseStability, plancherel]
  simp only [fourierCoeff_noiseOp]
  exact sum_congr rfl fun _ _ => by ring

private theorem noise_term_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (Fin n → Bool) → ℝ) (hbal : fourierCoeff f ∅ = 0) (S : Finset (Fin n)) :
    ρ ^ S.card * fourierCoeff f S ^ 2 ≤ ρ * fourierCoeff f S ^ 2 := by
  by_cases hS : S = ∅
  · subst S
    simp only [hbal, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_of_le_one hρ0 hρ1 hp) (sq_nonneg _)

private theorem sum_scaled_weights (ρ : ℝ) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S : Finset (Fin n), ρ * fourierCoeff f S ^ 2 = ρ := by
  rw [← mul_sum, parseval_boolean f hf, mul_one]

theorem noiseStability_le_rho_of_balanced_boolean (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (Fin n → Bool) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (hbal : fourierCoeff f ∅ = 0) :
    noiseStability ρ f ≤ ρ := by
  rw [noiseStability_eq_sum]
  exact (sum_le_sum fun S _ => noise_term_le hρ0 hρ1 f hbal S).trans_eq (sum_scaled_weights ρ f hf)

/-- For balanced `±1`-valued functions and `0 < ρ < 1`, noise stability attains `ρ` iff
all spectral weight lies on degree-`1` characters (`∑_{|S|=1} f̂(S)² = 1`). -/
theorem noiseStability_eq_rho_iff_of_balanced_boolean (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : (Fin n → Bool) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (hbal : fourierCoeff f ∅ = 0) :
    noiseStability ρ f = ρ ↔
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 1), (fourierCoeff f S) ^ 2 = 1 := by
  have hlevel (S : Finset (Fin n)) :
      (if S.card = 1 then fourierCoeff f S ^ 2 else 0) ≤ fourierCoeff f S ^ 2 := by
    split <;> simp [sq_nonneg]
  -- Both bounds are sums of termwise inequalities. Equality in either
  -- requires equality at every frequency; only degrees above one can be strict.
  conv_lhs => rhs; rw [← sum_scaled_weights ρ f hf]
  rw [noiseStability_eq_sum, sum_eq_sum_iff_of_le (fun S _ => noise_term_le hρ0.le hρ1.le f hbal S),
    sum_filter]
  conv_rhs => rhs; rw [← parseval_boolean f hf]
  rw [sum_eq_sum_iff_of_le (fun S _ => hlevel S)]
  apply forall_congr'
  intro S
  apply forall_congr'
  intro _
  by_cases hz : S = ∅
  · subst S
    simp [hbal]
  by_cases ho : S.card = 1
  · simp [ho]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  have hlt : ρ ^ S.card < ρ := by
    simpa using pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (show 1 < S.card by omega)
  rw [ite_eq_right ho]
  constructor
  · intro he
    by_contra hn
    exact (mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne (sq_nonneg _) hn)).ne he
  · intro he
    rw [← he, mul_zero, mul_zero]

theorem noiseStability_walsh_singleton (ρ : ℝ) (i : Fin n) : noiseStability ρ (walsh {i}) = ρ := by
  rw [noiseStability_eq_sum]
  simp [fourierCoeff_walsh, ite_pow, mul_ite]

end Noise

end
end BooleanFourierInfluence
