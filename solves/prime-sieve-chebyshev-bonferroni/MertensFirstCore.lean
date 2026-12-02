import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Mertens' first theorem with explicit constants

Taking logarithms in Legendre's formula separates the first powers of primes
from their higher powers. The primorial controls the rounding error in the
first powers. A finite geometric sum and a telescoping logarithmic estimate
control the higher powers. Partial summation then gives an explicit lower
bound for the sum of the reciprocals of the primes.
-/

set_option relaxedAutoImplicit false

namespace MertensFirstCore

open Finset

section Factorial

private theorem log_increment {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < x + 1 by linarith) hx)
  rw [Real.log_div (by positivity) hx.ne'] at h
  exact h.trans_eq (by field_simp; ring)

/-- The upper elementary factorial estimate, including the empty product. -/
theorem log_factorial_le (n : ℕ) : Real.log n.factorial ≤ n * Real.log n := by
  rw [← Real.log_pow]
  apply Real.log_le_log (Nat.cast_pos.mpr n.factorial_pos)
  exact_mod_cast n.factorial_le_pow

/-- The tangent inequality for the logarithm bounds the error at each successor. -/
theorem mul_log_sub_le_log_factorial (n : ℕ) :
    n * Real.log n - n ≤ Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · norm_num
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h := (le_div_iff₀ hx).mp (log_increment hx)
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    linarith only [ih, h]

private theorem primes_eq (n : ℕ) : (Icc 1 n).filter Nat.Prime = n.primesLE := by
  ext p
  simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

private theorem factorial_primes (n : ℕ) :
    n.factorial.primeFactors = (Icc 1 n).filter Nat.Prime := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero n.factorial_ne_zero, mem_filter, mem_Icc]
  exact ⟨fun ⟨hp, hd⟩ ↦ ⟨⟨hp.pos, hp.dvd_factorial.mp hd⟩, hp⟩,
    fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr hle⟩⟩

/-- The logarithm of the prime factorization of the factorial, with Legendre's
finite sum as the coefficient of each prime logarithm. -/
theorem log_factorial_eq_sum_primes (n : ℕ) :
    Real.log n.factorial =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime,
        (↑(∑ k ∈ Ico 1 (Nat.log p n + 1), (n / p ^ k : ℕ)) : ℝ) * Real.log p := by
  have h := Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
  rw [factorial_primes] at h
  conv_lhs => rw [h, Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_prod]
  · refine sum_congr rfl fun p hp ↦ ?_
    rw [Real.log_pow, Nat.factorization_factorial (mem_filter.mp hp).2 (Nat.lt_succ_self _)]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero)

/-- The term of exponent one and the contribution from higher powers. -/
theorem legendre_sum_split {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (∑ k ∈ Ico 1 (Nat.log p n + 1), n / p ^ k) =
      n / p + ∑ k ∈ Ico 2 (Nat.log p n + 1), n / p ^ k := by
  have h := Nat.log_pos_iff.mpr ⟨hpn, hp.one_lt⟩
  rw [sum_eq_sum_Ico_succ_bot (show 1 < Nat.log p n + 1 by omega), pow_one]

/-- A finite geometric majorant for all powers of a prime beyond the first. -/
theorem prime_power_tail_le (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Ico 2 (Nat.log p n + 1), ((n / p ^ k : ℕ) : ℝ)) ≤
      (n : ℝ) / (p * ((p : ℝ) - 1)) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p : ℝ) := by linarith
  have hr : 1 / (p : ℝ) < 1 := (div_lt_iff₀ hpos).mpr (by simpa using h)
  calc
    _ ≤ ∑ k ∈ Ico 2 (Nat.log p n + 1), (n : ℝ) * (1 / (p : ℝ)) ^ k := by
      refine sum_le_sum fun k _ ↦ ?_
      calc
        ((n / p ^ k : ℕ) : ℝ) ≤ (n : ℝ) / ↑(p ^ k) := Nat.cast_div_le
        _ = _ := by rw [Nat.cast_pow, one_div_pow, mul_one_div]
    _ = (n : ℝ) * ∑ k ∈ Ico 2 (Nat.log p n + 1), (1 / (p : ℝ)) ^ k := (mul_sum ..).symm
    _ ≤ (n : ℝ) * ((1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ))) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hr) (by positivity)
    _ = _ := by
      rw [one_sub_div hpos.ne', one_div_pow, div_div_eq_mul_div]
      field_simp [hpos.ne', (sub_pos.mpr h).ne']

end Factorial

section PrimeTails

/-- Chebyshev's first function at a natural argument. -/
noncomputable def theta (n : ℕ) : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p

/-- Chebyshev's upper bound `θ(n) ≤ n log 4`, from the primorial estimate. -/
theorem theta_le (n : ℕ) : theta n ≤ n * Real.log 4 := by
  have h : theta n = Real.log (primorial n) := by
    rw [theta, primes_eq, primorial_eq_prod_primesLE, Nat.cast_prod, Real.log_prod]
    exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero
  rw [h, ← Real.log_pow]
  apply Real.log_le_log (Nat.cast_pos.mpr (primorial_pos n))
  exact_mod_cast primorial_le_four_pow n

private theorem prime_sum_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ (Icc 1 (n + 1)).filter Nat.Prime, f p) =
      (∑ p ∈ (Icc 1 n).filter Nat.Prime, f p) + if (n + 1).Prime then f (n + 1) else 0 := by
  rw [sum_filter, sum_filter, sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

private noncomputable def tailWeight (p : ℕ) : ℝ := Real.log p / (p * ((p : ℝ) - 1))

private noncomputable def tailMajorant (n : ℕ) : ℝ := (1 + Real.log ((n : ℝ) + 1)) / n

private theorem tailMajorant_nonneg (n : ℕ) : 0 ≤ tailMajorant n := by
  unfold tailMajorant
  have h : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact div_nonneg (add_nonneg zero_le_one (Real.log_nonneg h)) (Nat.cast_nonneg _)

/-- Each weight is bounded by the difference of successive values of the majorant. -/
private theorem tail_step (n : ℕ) (hn : 0 < n) :
    tailWeight (n + 1) + tailMajorant (n + 1) ≤ tailMajorant n := by
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy : 0 < (n : ℝ) + 1 := by positivity
  have h := (le_div_iff₀ hy).mp (log_increment hy)
  have hm := Real.log_le_log hy (show (n : ℝ) + 1 ≤ n + 1 + 1 by linarith)
  simp only [tailWeight, tailMajorant, Nat.cast_add_one, add_sub_cancel_right]
  field_simp
  linarith only [h, hm]

private theorem tail_initial :
    (∑ p ∈ (Icc 1 15).filter Nat.Prime, tailWeight p) + tailMajorant 15 ≤ 1 := by
  have hS : (Icc 1 15).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide
  have h8 := Real.log_pow 2 3
  have h16 := Real.log_pow 2 4
  norm_num1 at h8 h16
  rw [hS]
  norm_num [tailWeight, tailMajorant, sum_insert]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, h8, h16,
    Real.log_le_log (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) ≤ 8),
    Real.log_le_log (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) ≤ 8),
    Real.log_le_log (by norm_num : (0 : ℝ) < 11) (by norm_num : (11 : ℝ) ≤ 16),
    Real.log_le_log (by norm_num : (0 : ℝ) < 13) (by norm_num : (13 : ℝ) ≤ 16)]

/-- The sum of the logarithmically weighted geometric tails is at most one. -/
theorem prime_tail_sum_le_one (n : ℕ) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p * ((p : ℝ) - 1)) ≤ 1 := by
  change (∑ p ∈ (Icc 1 n).filter Nat.Prime, tailWeight p) ≤ 1
  rcases le_or_gt 15 n with hn | hn
  · suffices h : (∑ p ∈ (Icc 1 n).filter Nat.Prime, tailWeight p) + tailMajorant n ≤ 1 by
      linarith only [h, tailMajorant_nonneg n]
    induction n, hn using Nat.le_induction with
    | base => exact tail_initial
    | succ n hn ih =>
      rw [prime_sum_succ]
      have hs := tail_step n (by omega)
      split
      · linarith only [ih, hs]
      · have hw : 0 ≤ tailWeight (n + 1) := by
          have hx : (1 : ℝ) ≤ ↑(n + 1) := by exact_mod_cast Nat.succ_pos n
          exact div_nonneg (Real.log_nonneg hx) (mul_nonneg (by positivity) (sub_nonneg.mpr hx))
        linarith only [ih, hs, hw]
  · have hsub : (Icc 1 n).filter Nat.Prime ⊆ (Icc 1 15).filter Nat.Prime := by
      intro p hp
      obtain ⟨h, hprime⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hn.le⟩, hprime⟩
    calc
      _ ≤ ∑ p ∈ (Icc 1 15).filter Nat.Prime, tailWeight p := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
        have hx : 1 ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
        exact div_nonneg (Real.log_nonneg hx) (mul_nonneg (by positivity) (sub_nonneg.mpr hx))
      _ ≤ 1 := by linarith only [tail_initial, tailMajorant_nonneg 15]

end PrimeTails

section Mertens

/-- The prime sum in Mertens' first theorem. -/
noncomputable def mertensSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / p

/-- Legendre's identity with the first power separated and the counts in the reals. -/
theorem log_factorial_eq_split (n : ℕ) :
    Real.log n.factorial = ∑ p ∈ (Icc 1 n).filter Nat.Prime,
      (((n / p : ℕ) : ℝ) + ∑ k ∈ Ico 2 (Nat.log p n + 1), ((n / p ^ k : ℕ) : ℝ)) *
        Real.log p := by
  rw [log_factorial_eq_sum_primes]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨h, hprime⟩ := mem_filter.mp hp
  rw [legendre_sum_split hprime (mem_Icc.mp h).2, Nat.cast_add, Nat.cast_sum]

private theorem factorial_le_mertens (n : ℕ) :
    Real.log n.factorial ≤ n * mertensSum n + n := by
  calc
    Real.log n.factorial ≤
        ∑ p ∈ (Icc 1 n).filter Nat.Prime,
          ((n : ℝ) * (Real.log p / p) + n * (Real.log p / (p * ((p : ℝ) - 1)))) := by
      rw [log_factorial_eq_split]
      refine sum_le_sum fun p hp ↦ ?_
      have hprime := (mem_filter.mp hp).2
      have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hprime.pos)
      have h := mul_le_mul_of_nonneg_right
        (add_le_add (Nat.cast_div_le (α := ℝ) (m := n) (n := p))
          (prime_power_tail_le n hprime)) hl
      exact h.trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mertensSum]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (prime_tail_sum_le_one n)
        (Nat.cast_nonneg (α := ℝ) n)).trans_eq (mul_one _))

private theorem mertens_le_factorial (n : ℕ) :
    n * mertensSum n ≤ Real.log n.factorial + theta n := by
  rw [mertensSum, mul_sum, log_factorial_eq_split, theta, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hprime := (mem_filter.mp hp).2
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hl := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hprime.pos)
  have hnat : n < (n / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hprime.pos).mp (Nat.lt_succ_self _)
  have hround : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hpos).mpr
    exact_mod_cast hnat.le
  have ht : 0 ≤ ∑ k ∈ Ico 2 (Nat.log p n + 1), ((n / p ^ k : ℕ) : ℝ) :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc
    (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p) * Real.log p := by ring
    _ ≤ (((n / p : ℕ) : ℝ) + (∑ k ∈ Ico 2 (Nat.log p n + 1), ((n / p ^ k : ℕ) : ℝ)) + 1) *
        Real.log p := mul_le_mul_of_nonneg_right (by linarith only [ht, hround]) hl
    _ = _ := by ring

/-- The lower estimate in Mertens' first theorem. -/
theorem mertens_first_lower {n : ℕ} (hn : 1 ≤ n) : Real.log n - 2 ≤ mertensSum n := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (mul_le_mul_iff_right₀ hpos).mp
  linarith only [mul_log_sub_le_log_factorial n, factorial_le_mertens n]

/-- The primorial estimate gives the constant `log 4` on the upper side. -/
theorem mertens_first_upper_log4 {n : ℕ} (hn : 1 ≤ n) :
    mertensSum n ≤ Real.log n + Real.log 4 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (mul_le_mul_iff_right₀ hpos).mp
  linarith only [mertens_le_factorial n, log_factorial_le n, theta_le n]

/-- The upper estimate in Mertens' first theorem, weakening `log 4` to `2`. -/
theorem mertens_first_upper {n : ℕ} (hn : 1 ≤ n) : mertensSum n ≤ Real.log n + 2 := by
  linarith only [mertens_first_upper_log4 hn, Real.log_four_eq, Real.log_two_lt_d9]

/-- Mertens' first theorem: `|∑_{p ≤ n} (log p)/p - log n| ≤ 2` for all `n ≥ 1`. -/
theorem mertens_first_abs {n : ℕ} (hn : 1 ≤ n) : |mertensSum n - Real.log n| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith only [mertens_first_lower hn, mertens_first_upper hn]

end Mertens

section PrimeReciprocals

/-- Partial sums of the reciprocals of the primes. -/
noncomputable def primeRecipSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 n).filter Nat.Prime, (1 : ℝ) / p

/-- Discrete partial summation with the weight reciprocal to the logarithm. -/
theorem primeRecipSum_abel (n : ℕ) (hn : 2 ≤ n) :
    primeRecipSum n = mertensSum n / Real.log n +
      ∑ k ∈ Ico 2 n, mertensSum k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hS : (Icc 1 2).filter Nat.Prime = {2} := by decide
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    simp only [primeRecipSum, mertensSum, hS, sum_singleton, Ico_self, sum_empty, add_zero,
      Nat.cast_ofNat]
    rw [div_right_comm, div_self hl]
  | succ n hn ih =>
    have hl : Real.log (n + 1 : ℕ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
    have hr := prime_sum_succ (fun p ↦ (1 : ℝ) / p) n
    have hm := prime_sum_succ (fun p ↦ Real.log p / p) n
    change primeRecipSum (n + 1) = primeRecipSum n + _ at hr
    change mertensSum (n + 1) = mertensSum n + _ at hm
    rw [hr, hm, ih, sum_Ico_succ_top hn]
    by_cases hp : (n + 1).Prime
    · simp only [ite_eq_left hp]
      have hc : (Real.log (n + 1 : ℕ) / (n + 1 : ℕ)) / Real.log (n + 1 : ℕ) =
          (1 : ℝ) / (n + 1 : ℕ) := by rw [div_right_comm, div_self hl]
      -- Expand the boundary term so that the new prime cancels its logarithm.
      rw [add_div, hc]
      ring
    · simp only [ite_eq_right hp, add_zero]
      ring

private theorem loglog_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ b * (1 / a - 1 / b) := by
  rw [← Real.log_div hb.ne' ha.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans_eq (by field_simp)

private theorem abel_term_lower {k : ℕ} (hk : 2 ≤ k) :
    Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k) ≤
      (mertensSum k + 3) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
  have hx : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hy : 0 < (k : ℝ) := by linarith
  have ha := Real.log_pos hx
  have hab : Real.log k ≤ Real.log (k + 1 : ℕ) :=
    Real.log_le_log hy (by exact_mod_cast Nat.le_succ k)
  have hd := sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
  apply (loglog_step ha (ha.trans_le hab)).trans
  apply mul_le_mul_of_nonneg_right _ hd
  have hsmall : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ hy).mpr (by linarith)
  rw [Nat.cast_add_one]
  linarith only [log_increment hy, hsmall, mertens_first_lower (show 1 ≤ k by omega)]

/-- Telescoping the logarithmic differences together with the constant error. -/
private theorem abel_sum_lower (n : ℕ) (hn : 2 ≤ n) :
    Real.log (Real.log n) - Real.log (Real.log 2) ≤
      (∑ k ∈ Ico 2 n, mertensSum k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))) +
        3 * (1 / Real.log 2 - 1 / Real.log n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn]
    linarith only [ih, abel_term_lower hn]

/-- An explicit lower bound for the sum of prime reciprocals. -/
theorem primeRecipSum_lower {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log n) - 8 ≤ primeRecipSum n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst : 3 * (1 / Real.log 2) ≤ 8 := by
    rw [mul_one_div, div_le_iff₀ h2]
    linarith only [Real.log_two_gt_d9]
  have hbase : Real.log (Real.log 2) ≤ 0 :=
    Real.log_nonpos h2.le (by linarith only [Real.log_two_lt_d9])
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hm : 0 ≤ mertensSum n := by
    unfold mertensSum
    apply sum_nonneg
    intro p hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.pos)) (by positivity)
  rw [primeRecipSum_abel n hn]
  linarith only [abel_sum_lower n hn, hbase, hconst, div_nonneg hm hl.le,
    one_div_nonneg.mpr hl.le]

/-- The partial sums of the reciprocals of the primes tend to infinity. -/
theorem tendsto_primeRecipSum_atTop : Filter.Tendsto primeRecipSum Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [h.eventually_ge_atTop (b + 8), Filter.eventually_ge_atTop (2 : ℕ)] with n hb hn
  change b + 8 ≤ Real.log (Real.log n) at hb
  linarith only [hb, primeRecipSum_lower hn]

end PrimeReciprocals

end MertensFirstCore
