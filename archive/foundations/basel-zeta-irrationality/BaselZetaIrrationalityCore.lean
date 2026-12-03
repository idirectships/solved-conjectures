import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Basel Identities, Leibniz Tail Bounds, and Fourier's Irrationality of `e`

This module delegates four foundational series limits to Mathlib:
- `hasSum_zeta_two` (`ζ(2) = π² / 6`),
- `hasSum_zeta_four` (`ζ(4) = π⁴ / 90`),
- `Real.tendsto_sum_pi_div_four` (Leibniz series for `π / 4`), and
- `NormedSpace.expSeries_div_hasSum_exp` (`exp 1 = ∑' n, 1 / Nat.factorial n`).

Building on those four Mathlib inputs, the module proves in-file:
- even/odd parity splits and the Dirichlet eta evaluations `η(2) = π² / 12` and
  `η(4) = 7 π⁴ / 720`,
- telescoping two-sided Basel tail bounds (`1 / (N + 1) ≤ tail ≤ 1 / N`) and an explicit
  rational enclosure for `π² / 6`,
- monotone even/odd Leibniz partial-sum bracketing, paired positive-term summation, the
  `1 / (2 N + 1)` tail bound, and an explicit rational enclosure for `π / 4`, and
- geometric tail majorization for `exp 1`, an explicit rational enclosure, and Fourier's
  self-contained proof of `irrational_exp_one` (`Irrational (Real.exp 1)`).
-/

namespace BaselZetaIrrationalityCore

open Filter
open scoped Topology

theorem hasSum_basel :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two

theorem tsum_basel :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 :=
  hasSum_basel.tsum_eq

theorem hasSum_zeta_four_shifted :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 90) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_four

theorem tsum_zeta_four_shifted :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4) = Real.pi ^ 4 / 90 :=
  hasSum_zeta_four_shifted.tsum_eq

private theorem scaled_even {p : ℕ} {s : ℝ}
    (h : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ p) s) :
    HasSum (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 2) ^ p) (s / 2 ^ p) := by
  simpa only [show ∀ x : ℝ, 2 * x + 2 = (x + 1) * 2 by intro x; ring,
    mul_pow, div_div] using h.div_const (2 ^ p)

theorem hasSum_even_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 24) := by
  convert scaled_even hasSum_basel using 1
  ring

private theorem split_parity {f : ℕ → ℝ} {s e : ℝ} (h : HasSum f s)
    (he : HasSum (fun n => f (2 * n + 1)) e) :
    HasSum (fun n => f (2 * n)) (s - e) ∧
      HasSum (fun n => (-1 : ℝ) ^ n * f n) (s - 2 * e) := by
  have hs : Summable (fun n => f (2 * n)) :=
    h.summable.comp_injective (i := fun n : ℕ => 2 * n) (by intro a b hab; dsimp at hab; omega)
  have ho : HasSum (fun n => f (2 * n)) (s - e) := by
    have heq := (hs.hasSum.even_add_odd (f := f) he).unique h
    rw [← heq, add_sub_cancel_right]
    exact hs.hasSum
  refine ⟨ho, ?_⟩
  rw [show s - 2 * e = (s - e) + -e by ring]
  apply HasSum.even_add_odd
  · simpa [pow_mul] using ho
  · simpa [pow_succ, pow_mul] using he.neg

private theorem power_parity {p : ℕ} {s e : ℝ}
    (h : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ p) s)
    (he : HasSum (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 2) ^ p) e) :
    HasSum (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 1) ^ p) (s - e) ∧
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ p) (s - 2 * e) := by
  have hh := split_parity h (e := e) (by
    convert he using 2 with n
    push_cast
    ring)
  simpa [div_eq_mul_inv] using hh

theorem hasSum_odd_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  convert (power_parity hasSum_basel hasSum_even_sq).1 using 1
  ring

theorem tsum_odd_sq :
    (∑' n : ℕ, (1 : ℝ) / (2 * (n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 8 :=
  hasSum_odd_sq.tsum_eq

theorem hasSum_dirichlet_eta_two :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  convert (power_parity hasSum_basel hasSum_even_sq).2 using 1
  ring

theorem tsum_dirichlet_eta_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 12 :=
  hasSum_dirichlet_eta_two.tsum_eq

theorem hasSum_odd_fourth :
    HasSum (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 96) := by
  convert (power_parity hasSum_zeta_four_shifted (scaled_even hasSum_zeta_four_shifted)).1
    using 1
  ring

theorem hasSum_dirichlet_eta_four :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4) (7 * Real.pi ^ 4 / 720) := by
  convert (power_parity hasSum_zeta_four_shifted (scaled_even hasSum_zeta_four_shifted)).2
    using 1
  ring

theorem tsum_dirichlet_eta_four :
    (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 4) = 7 * Real.pi ^ 4 / 720 :=
  hasSum_dirichlet_eta_four.tsum_eq

private theorem tail_hasSum {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s) (N : ℕ) :
    HasSum (fun k => f (N + k)) (s - ∑ k ∈ Finset.range N, f k) := by
  simpa only [Nat.add_comm N] using (hasSum_nat_add_iff' N).2 h

theorem basel_tail_eq (N : ℕ) :
    Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 =
      ∑' k : ℕ, (1 : ℝ) / ((N + k : ℕ) + 1 : ℝ) ^ 2 :=
  (tail_hasSum hasSum_basel N).tsum_eq.symm

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
  field_simp
  ring

private theorem telescoping_reciprocals (a : ℕ) (ha : 0 < a) :
    HasSum (fun k : ℕ => (1 : ℝ) / (a + k : ℕ) - 1 / (a + (k + 1) : ℕ))
      (1 / (a : ℝ)) := by
  let f (k : ℕ) : ℝ := 1 / (a + k : ℕ)
  have hf : Tendsto f atTop (𝓝 0) := by
    apply Tendsto.const_div_atTop
    exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun k : ℕ => show k ≤ a + k by omega) tendsto_id)
  apply (hasSum_iff_tendsto_nat_of_nonneg _ _).2
  · change Tendsto (fun n => ∑ k ∈ Finset.range n, (f k - f (k + 1))) _ _
    simp_rw [Finset.sum_range_sub']
    simpa [f] using (tendsto_const_nhds (x := 1 / (a : ℝ))).sub hf
  · intro k
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.add_pos_left ha k
    · exact_mod_cast Nat.le_succ (a + k)

theorem basel_tail_bounds {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) / ((N : ℝ) + 1) ≤ (∑' k : ℕ, (1 : ℝ) / ((N + k : ℕ) + 1 : ℝ) ^ 2) ∧
      (∑' k : ℕ, (1 : ℝ) / ((N + k : ℕ) + 1 : ℝ) ^ 2) ≤ (1 : ℝ) / (N : ℝ) := by
  have hs := (tail_hasSum hasSum_basel N).summable.hasSum
  constructor
  · rw [← Nat.cast_add_one]
    apply hasSum_le _ (telescoping_reciprocals (N + 1) (by omega)) hs
    intro k
    push_cast
    rw [show (N : ℝ) + 1 + (k + 1) = (N + 1 + k : ℝ) + 1 by ring,
      reciprocal_step (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [show 0 ≤ (N : ℝ) + k + 1 by positivity]
  · apply hasSum_le _ hs (telescoping_reciprocals N hN)
    intro k
    have hx : 0 < (N : ℝ) + k := by exact_mod_cast Nat.add_pos_left hN k
    push_cast
    rw [← add_assoc, reciprocal_step hx]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hx]

theorem basel_partial_sum_enclosure {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) + 1 / ((N : ℝ) + 1) ≤
      Real.pi ^ 2 / 6 ∧ Real.pi ^ 2 / 6 ≤
      (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) + 1 / (N : ℝ) := by
  obtain ⟨lo, hi⟩ := basel_tail_bounds hN
  rw [← basel_tail_eq] at lo hi
  exact ⟨by linarith, by linarith⟩

theorem basel_rational_enclosure :
    (1169 : ℝ) / 720 ≤ Real.pi ^ 2 / 6 ∧ Real.pi ^ 2 / 6 ≤ 241 / 144 := by
  have h := basel_partial_sum_enclosure (N := 4) (by decide)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

noncomputable def leibnizPartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)

theorem tendsto_leibniz_pi_div_four :
    Tendsto leibnizPartialSum atTop (𝓝 (Real.pi / 4)) :=
  Real.tendsto_sum_pi_div_four

private theorem even_step (m : ℕ) :
    leibnizPartialSum (2 * m + 1) =
      leibnizPartialSum (2 * m) + 1 / (4 * (m : ℝ) + 1) := by
  norm_num [leibnizPartialSum, Finset.sum_range_succ, ← mul_assoc]

private theorem odd_step (m : ℕ) :
    leibnizPartialSum (2 * (m + 1)) =
      leibnizPartialSum (2 * m + 1) - 1 / (4 * (m : ℝ) + 3) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
  unfold leibnizPartialSum
  rw [Finset.sum_range_succ]
  simp [pow_succ, div_eq_mul_inv, sub_eq_add_neg, show ∀ x : ℝ, 2 * (2 * x + 1) + 1 = 4 * x + 3 by
    intro x; ring]

private theorem paired_pos (m : ℕ) :
    (0 : ℝ) < 1 / (4 * (m : ℝ) + 1) - 1 / (4 * (m : ℝ) + 3) := by
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

theorem leibniz_even_strictMono :
    StrictMono (fun m : ℕ => leibnizPartialSum (2 * m)) := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [odd_step, even_step]
  linarith [paired_pos m]

theorem leibniz_odd_strictAnti :
    StrictAnti (fun m : ℕ => leibnizPartialSum (2 * m + 1)) := by
  apply strictAnti_nat_of_succ_lt
  intro m
  rw [even_step (m + 1), odd_step m]
  have h : (1 : ℝ) / (4 * ((m : ℝ) + 1) + 1) < 1 / (4 * (m : ℝ) + 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  push_cast
  linarith

private theorem even_indices : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
  tendsto_atTop_mono (fun m => show m ≤ 2 * m by omega) tendsto_id

theorem hasSum_leibniz_paired :
    HasSum (fun n : ℕ => (1 : ℝ) / (4 * (n : ℝ) + 1) - 1 / (4 * (n : ℝ) + 3))
      (Real.pi / 4) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun m => (paired_pos m).le) _).2
  have h (m : ℕ) :
      (∑ n ∈ Finset.range m, ((1 : ℝ) / (4 * (n : ℝ) + 1) - 1 / (4 * (n : ℝ) + 3))) =
        leibnizPartialSum (2 * m) := by
    induction m with
    | zero => simp [leibnizPartialSum]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, odd_step, even_step]
      ring
  simp_rw [h]
  exact tendsto_leibniz_pi_div_four.comp even_indices

theorem leibniz_even_le_pi_div_four (m : ℕ) :
    leibnizPartialSum (2 * m) ≤ Real.pi / 4 :=
  leibniz_even_strictMono.monotone.ge_of_tendsto
    (tendsto_leibniz_pi_div_four.comp even_indices) m

theorem pi_div_four_le_leibniz_odd (m : ℕ) :
    Real.pi / 4 ≤ leibnizPartialSum (2 * m + 1) :=
  leibniz_odd_strictAnti.antitone.le_of_tendsto
    (tendsto_leibniz_pi_div_four.comp ((tendsto_add_atTop_nat 1).comp even_indices)) m

theorem leibniz_tail_bound (N : ℕ) :
    |leibnizPartialSum N - Real.pi / 4| ≤ (1 : ℝ) / (2 * (N : ℝ) + 1) := by
  obtain ⟨m, hm | hm⟩ : ∃ m, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
  · subst N
    rw [abs_of_nonpos (sub_nonpos.mpr (leibniz_even_le_pi_div_four m))]
    have h := pi_div_four_le_leibniz_odd m
    rw [even_step] at h
    push_cast
    rw [show 2 * (2 * (m : ℝ)) + 1 = 4 * m + 1 by ring]
    linarith
  · subst N
    rw [abs_of_nonneg (sub_nonneg.mpr (pi_div_four_le_leibniz_odd m))]
    have h := leibniz_even_le_pi_div_four (m + 1)
    rw [odd_step] at h
    push_cast
    rw [show 2 * (2 * (m : ℝ) + 1) + 1 = 4 * m + 3 by ring]
    linarith

theorem leibniz_rational_enclosure :
    (76 : ℝ) / 105 ≤ Real.pi / 4 ∧ Real.pi / 4 ≤ 263 / 315 := by
  have h := And.intro (leibniz_even_le_pi_div_four 2) (pi_div_four_le_leibniz_odd 2)
  norm_num [leibnizPartialSum, Finset.sum_range_succ] at h ⊢
  exact h

theorem hasSum_exp_one :
    HasSum (fun n : ℕ => (1 : ℝ) / (Nat.factorial n : ℝ)) (Real.exp 1) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)

theorem tsum_exp_one :
    (∑' n : ℕ, (1 : ℝ) / (Nat.factorial n : ℝ)) = Real.exp 1 :=
  hasSum_exp_one.tsum_eq

theorem exp_one_tail_eq (N : ℕ) :
    Real.exp 1 - ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (Nat.factorial k : ℝ) =
      ∑' k : ℕ, (1 : ℝ) / (Nat.factorial (N + 1 + k) : ℝ) :=
  (tail_hasSum hasSum_exp_one (N + 1)).tsum_eq.symm

theorem exp_one_tail_pos (N : ℕ) :
    0 < Real.exp 1 - ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (Nat.factorial k : ℝ) := by
  rw [exp_one_tail_eq]
  exact (tail_hasSum hasSum_exp_one (N + 1)).summable.tsum_pos
    (fun k => by positivity) 0 (by positivity)

private theorem factorial_ge_geometric (a k : ℕ) :
    a.factorial * a ^ k ≤ (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    rw [Nat.mul_comm (a + k + 1)]
    exact Nat.mul_le_mul ih (by omega)

theorem exp_one_tail_lt {N : ℕ} (hN : 1 ≤ N) :
    Real.exp 1 - ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (Nat.factorial k : ℝ) <
      (1 : ℝ) / ((N : ℝ) * (Nat.factorial N : ℝ)) := by
  let a := N + 1
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : 1 < (a : ℝ) := by dsimp [a]; push_cast; linarith
  have hr : 1 / (a : ℝ) < 1 := (div_lt_one (by linarith)).2 ha
  have hg := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left
    (1 / (a.factorial : ℝ))
  have hg' : HasSum (fun k : ℕ => (1 : ℝ) / ((a.factorial : ℝ) * (a : ℝ) ^ k))
      (1 / ((N : ℝ) * (N.factorial : ℝ))) := by
    convert hg using 1
    · ext k
      rw [div_pow, div_mul_div_comm, one_pow, one_mul]
    · dsimp [a]
      rw [Nat.factorial_succ]
      push_cast
      have hf : (0 : ℝ) < N.factorial := by positivity
      rw [inv_eq_one_div, one_sub_div (by positivity : (N : ℝ) + 1 ≠ 0)]
      field_simp
      simp [hn.ne']
  rw [exp_one_tail_eq, ← hg'.tsum_eq]
  apply Summable.tsum_lt_tsum (i := 1) _ _ (tail_hasSum hasSum_exp_one a).summable hg'.summable
  · intro k
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast factorial_ge_geometric a k
  · change 1 / ((a + 1).factorial : ℝ) < 1 / ((a.factorial : ℝ) * (a : ℝ) ^ 1)
    rw [pow_one, Nat.factorial_succ]
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    have hf : (0 : ℝ) < a.factorial := by positivity
    change (a.factorial : ℝ) * a < ((a : ℝ) + 1) * a.factorial
    nlinarith only [hf]

theorem exp_one_tail_squeeze {N : ℕ} (hN : 1 ≤ N) :
    0 < Real.exp 1 - ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (Nat.factorial k : ℝ) ∧
      Real.exp 1 - ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (Nat.factorial k : ℝ) <
        (1 : ℝ) / ((N : ℝ) * (Nat.factorial N : ℝ)) :=
  ⟨exp_one_tail_pos N, exp_one_tail_lt hN⟩

private theorem scaled_partial_sum (q : ℕ) :
    (q.factorial : ℝ) * (∑ k ∈ Finset.range (q + 1), (1 : ℝ) / k.factorial) =
      ((∑ k ∈ Finset.range (q + 1), q.factorial / k.factorial : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Nat.cast_div h (by positivity), mul_one_div]

theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨r, hr⟩
  let q := r.den
  have hq : 1 ≤ q := r.den_pos
  have hf : (0 : ℝ) < q.factorial := by positivity
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let z : ℤ := (q.factorial / q : ℕ) * (r.num : ℤ) -
    (∑ k ∈ Finset.range (q + 1), q.factorial / k.factorial : ℕ)
  have hz : (z : ℝ) = (q.factorial : ℝ) *
      (Real.exp 1 - ∑ k ∈ Finset.range (q + 1), (1 : ℝ) / k.factorial) := by
    rw [mul_sub, scaled_partial_sum, ← hr, Rat.cast_def]
    dsimp only [z]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div (Nat.dvd_factorial hq le_rfl) (by positivity : (q : ℝ) ≠ 0)]
    change _ / (q : ℝ) * _ - _ = _ * (_ / (q : ℝ)) - _
    ring
  obtain ⟨lo, hi⟩ := exp_one_tail_squeeze hq
  have hzpos : (0 : ℝ) < z := hz ▸ mul_pos hf lo
  have hzlt : (z : ℝ) < 1 := by
    rw [hz]
    calc
      _ < (q.factorial : ℝ) * (1 / ((q : ℝ) * q.factorial)) :=
        mul_lt_mul_of_pos_left hi hf
      _ = 1 / (q : ℝ) := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 hqr
  have h₁ : (0 : ℤ) < z := by exact_mod_cast hzpos
  have h₂ : z < (1 : ℤ) := by exact_mod_cast hzlt
  omega

theorem exp_one_rational_enclosure :
    (2 : ℝ) + 17 / 24 < Real.exp 1 ∧ Real.exp 1 < (2 : ℝ) + 13 / 18 := by
  have lo := exp_one_tail_pos 4
  have hi := exp_one_tail_lt (N := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi ⊢
  constructor <;> linarith

end BaselZetaIrrationalityCore
