import Mathlib

/-! # Algebraic bridge for the n-dimensional multi-horizon charged Penrose bound

Notation. `k = n - 1` is the dimension of a horizon sphere `S^k` in an
`n`-dimensional spatial slice (`n ≥ 3`, so `k ≥ 2`). With area radius `ρ`, put
`𝓡 = ρ^(n-2)`. Disjoint horizons add areas, so `Σ 𝓡ᵢ^((n-1)/(n-2)) = 𝓡^((n-1)/(n-2))`,
while each component obeys `Qᵢ ≤ 𝓡ᵢ`. Hölder then gives `Q ≤ s 𝓡` with
`s^(n-1) = N`. This file formalizes ONLY the algebra after that reduction: the
mass profile `F` on `[0, s]`, its optimal quadratic minorant, the dependence of
`s` on `(n, N)`, and exact rational witness arithmetic. The geometric
realization of `F` for `n ≥ 4` is NOT formalized here (see the report). -/
namespace ChargedPenroseND

/-! ## The mass profile and its affine minorants in `x²` -/

noncomputable def profile (x : ℝ) : ℝ := if x ≤ 1 then 1 + x ^ 2 else 2 * x

def Admissible (s a b : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ s → a + b * x ^ 2 ≤ profile x

theorem classification {s a b : ℝ} (hs : 1 ≤ s) :
    Admissible s a b ↔ a ≤ 1 ∧ a + b * s ^ 2 ≤ 2 * s := by
  constructor
  · intro h
    have hz := h 0 (by norm_num) (by linarith)
    have he := h s (by linarith) le_rfl
    have endpoint : profile s = 2 * s := by
      rcases eq_or_lt_of_le hs with h1 | h1
      · rw [← h1]
        norm_num [profile]
      · simp [profile, not_le.mpr h1]
    exact ⟨by simpa [profile] using hz, by simpa only [endpoint] using he⟩
  · rintro ⟨ha, hb⟩ x hx hxs
    have hs2 : 0 < s ^ 2 := pow_pos (by linarith : 0 < s) 2
    have hdiff : 0 ≤ s ^ 2 - x ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxs) (by linarith : 0 ≤ s + x)]
    have chord : s ^ 2 * (a + b * x ^ 2) ≤ s ^ 2 + (2 * s - 1) * x ^ 2 := by
      nlinarith only [mul_nonneg hdiff (sub_nonneg.mpr ha),
        mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hb)]
    apply (mul_le_mul_iff_right₀ hs2).mp
    apply chord.trans
    by_cases hlow : x ≤ 1
    · rw [profile, if_pos hlow]
      nlinarith only [mul_nonneg (sq_nonneg (s - 1)) (sq_nonneg x)]
    · rw [profile, if_neg hlow]
      have bracket : 0 ≤ (s - 1) + (2 * s - 1) * (x - 1) := by
        exact add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxs) bracket]

/-! ## The dimension-dependent charge ceiling `s = N^(1/(n-1))` -/

/-- `k = n - 1`; `sND k N = N^(1/k)`. -/
noncomputable def sND (k N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / (k : ℝ))

/-- Sharp coefficient `b_{N,n} = (2 s - 1) / s²`. -/
noncomputable def bND (k N : ℕ) : ℝ := (2 * sND k N - 1) / (sND k N) ^ 2

theorem sND_pow {k N : ℕ} (hk : 1 ≤ k) : sND k N ^ k = (N : ℝ) := by
  have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold sND
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  have : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
  rw [this, Real.rpow_one]

theorem one_le_sND {k N : ℕ} (hN : 1 ≤ N) : 1 ≤ sND k N := by
  unfold sND
  apply Real.one_le_rpow
  · exact_mod_cast hN
  · positivity

theorem one_lt_sND {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) : 1 < sND k N := by
  unfold sND
  apply Real.one_lt_rpow
  · have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity

/-- Sharp coefficient: the largest `b` with `2m ≥ 𝓡 + b Q²/𝓡` universally. -/
theorem coefficient_iff_nd {k N : ℕ} (hN : 1 ≤ N) (b : ℝ) :
    Admissible (sND k N) 1 b ↔ b ≤ bND k N := by
  have hs := one_le_sND (k := k) hN
  have hs2 : 0 < sND k N ^ 2 := pow_pos (by linarith) 2
  rw [classification hs, bND, le_div_iff₀ hs2]
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    exact ⟨le_rfl, by linarith⟩

theorem optimal_coefficient_nd {k N : ℕ} (hN : 1 ≤ N) :
    IsGreatest {b : ℝ | Admissible (sND k N) 1 b} (bND k N) := by
  constructor
  · exact (coefficient_iff_nd hN _).2 le_rfl
  · intro b hb
    exact (coefficient_iff_nd hN b).1 hb

/-! ## `n = 3` recovery (`k = 2`) -/

theorem sND_two (N : ℕ) : sND 2 N = Real.sqrt (N : ℝ) := by
  unfold sND
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- `b_{N,3} = (2√N − 1)/N`, identical to the three-dimensional paper. -/
theorem bND_three (N : ℕ) :
    bND 2 N = (2 * Real.sqrt (N : ℝ) - 1) / (N : ℝ) := by
  have hpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [bND, sND_two, Real.sq_sqrt hpos]

/-! ## Failure of the naive coefficient and monotonicity -/

theorem bND_lt_one {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) : bND k N < 1 := by
  have hs := one_lt_sND (k := k) hk hN
  have hs2 : 0 < sND k N ^ 2 := pow_pos (by linarith) 2
  rw [bND, div_lt_one hs2]
  nlinarith only [sq_pos_of_pos (sub_pos.mpr hs)]

theorem bND_one (k : ℕ) : bND k 1 = 1 := by
  norm_num [bND, sND]

/-- The naive single-horizon inequality (`a = b = 1`) is not universal
for `N ≥ 2` horizons, in every dimension. -/
theorem naive_fails {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    ¬ Admissible (sND k N) 1 1 := by
  intro h
  have := (coefficient_iff_nd (k := k) (by omega) 1).1 h
  have := bND_lt_one hk hN
  linarith

theorem b_anti {s t : ℝ} (hs : 1 ≤ s) (hst : s < t) :
    (2 * t - 1) / t ^ 2 < (2 * s - 1) / s ^ 2 := by
  have hs0 : 0 < s ^ 2 := pow_pos (by linarith) 2
  have ht0 : 0 < t ^ 2 := pow_pos (by linarith) 2
  rw [div_lt_div_iff₀ ht0 hs0]
  have : 0 < (t - s) * (t * (s - 1) + s * (t - 1)) := by
    apply mul_pos (by linarith)
    nlinarith
  nlinarith only [this]

/-- More horizons ⇒ strictly smaller sharp coefficient. -/
theorem bND_strictAnti_N {k N M : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (hNM : N < M) :
    bND k M < bND k N := by
  have hlt : sND k N < sND k M := by
    unfold sND
    apply Real.rpow_lt_rpow
    · exact Nat.cast_nonneg N
    · exact_mod_cast hNM
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
  exact b_anti (one_le_sND hN) hlt

/-- Higher dimension ⇒ strictly larger sharp coefficient (for `N ≥ 2`). -/
theorem bND_strictMono_dim {k l N : ℕ} (hk : 1 ≤ k) (hkl : k < l) (hN : 2 ≤ N) :
    bND k N < bND l N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlt : sND l N < sND k N := by
    unfold sND
    apply Real.rpow_lt_rpow_of_exponent_lt hN1
    have : (k : ℝ) < l := by exact_mod_cast hkl
    exact one_div_lt_one_div_of_lt hkpos this
  exact b_anti (one_le_sND (k := l) (by omega)) hlt

/-! ## Exact violation criterion and saturation -/

/-- At fixed `𝓡 = 1`, `x = Q/𝓡`, separated-limit mass ratio `2m = x (h + 1/h)`
(`h = (1-e)/(1+e)`). Its excess over the naive bound is `(x-h)(xh-1)/h`. -/
theorem naive_gap {x h : ℝ} (hh : h ≠ 0) :
    1 + x ^ 2 - x * (h + 1 / h) = (x - h) * (x * h - 1) / h := by
  field_simp
  ring

theorem violates_naive {x h : ℝ} (hh : 0 < h) (hxh : h < x) (hx1 : 1 < x * h) :
    x * (h + 1 / h) < 1 + x ^ 2 := by
  have := naive_gap (x := x) hh.ne'
  have hpos : 0 < (x - h) * (x * h - 1) / h :=
    div_pos (mul_pos (by linarith) (by linarith)) hh
  linarith

/-- Equal weights at ceiling `x = h s`: gap to the sharp inequality is `(s-1)(1-h²)`. -/
theorem saturation_gap {s h : ℝ} (hs : s ≠ 0) (hh : h ≠ 0) :
    h * s * (h + 1 / h) - (1 + (2 * s - 1) / s ^ 2 * (h * s) ^ 2)
      = (s - 1) * (1 - h ^ 2) := by
  field_simp
  ring

/-! ## Exact rational witnesses (`N = 2`)

Two separated holes with area-radius ratio `τ` (so `𝓡₂/𝓡₁ = τ^(n-2)`), common
`h = (1-e)/(1+e)`. The separated-limit charge ratio is `h S(τ)` with
`S(τ)^(n-1) = (1 + τ^(n-2))^(n-1) / (1 + τ^(n-1))^(n-2)` and `S(1)^(n-1) = 2`.
A target `x` is bracketed iff `S(τ₀)^(n-1) < (x/h)^(n-1) < 2`. -/

/-- `n = 3` (the 3-D paper's witness), `τ₀ = 1/4`: `x = 5/4`, `h = 9/10`. -/
theorem witness_n3 :
    (1 + (1/4 : ℚ)) ^ 2 / (1 + (1/4) ^ 2) < ((5/4) / (9/10) : ℚ) ^ 2 ∧
    ((5/4 : ℚ) / (9/10)) ^ 2 < 2 ∧
    (9/10 : ℚ) < 5/4 ∧ 1 < (5/4 : ℚ) * (9/10) ∧
    (5/4 : ℚ) * (9/10 + 1 / (9/10)) / 2 = 181/144 ∧
    (1 + (5/4 : ℚ) ^ 2) / 2 - 181/144 = 7/288 := by
  norm_num

/-- `n = 4` (5D spacetime), `τ₀ = 1/2`: `x = 23/20`, `h = 19/20` (`e = 1/39`). -/
theorem witness_n4 :
    (1 + (1/2 : ℚ) ^ 2) ^ 3 / (1 + (1/2) ^ 3) ^ 2 < ((23/20) / (19/20) : ℚ) ^ 3 ∧
    ((23/20 : ℚ) / (19/20)) ^ 3 < 2 ∧
    (19/20 : ℚ) < 23/20 ∧ 1 < (23/20 : ℚ) * (19/20) ∧
    (23/20 : ℚ) * (19/20 + 1 / (19/20)) / 2 = 17503/15200 ∧
    (1 + (23/20 : ℚ) ^ 2) / 2 - 17503/15200 = 37/3800 := by
  norm_num

/-- `n = 5` (6D spacetime), `τ₀ = 1/2`: `x = 11/10`, `h = 19/20` (`e = 1/39`). -/
theorem witness_n5 :
    (1 + (1/2 : ℚ) ^ 3) ^ 4 / (1 + (1/2) ^ 4) ^ 3 < ((11/10) / (19/20) : ℚ) ^ 4 ∧
    ((11/10 : ℚ) / (19/20)) ^ 4 < 2 ∧
    (19/20 : ℚ) < 11/10 ∧ 1 < (11/10 : ℚ) * (19/20) ∧
    (11/10 : ℚ) * (19/20 + 1 / (19/20)) / 2 = 8371/7600 ∧
    (1 + (11/10 : ℚ) ^ 2) / 2 - 8371/7600 = 27/7600 := by
  norm_num

end ChargedPenroseND

#print axioms ChargedPenroseND.classification
#print axioms ChargedPenroseND.sND_pow
#print axioms ChargedPenroseND.coefficient_iff_nd
#print axioms ChargedPenroseND.optimal_coefficient_nd
#print axioms ChargedPenroseND.bND_three
#print axioms ChargedPenroseND.naive_fails
#print axioms ChargedPenroseND.bND_strictAnti_N
#print axioms ChargedPenroseND.bND_strictMono_dim
#print axioms ChargedPenroseND.violates_naive
#print axioms ChargedPenroseND.saturation_gap
#print axioms ChargedPenroseND.witness_n3
#print axioms ChargedPenroseND.witness_n4
#print axioms ChargedPenroseND.witness_n5
