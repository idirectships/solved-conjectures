import Mathlib

/-! Majorants for a finite-band Frobenius recurrence at t = 1.
The vector space may carry any norm for which the input recurrence holds. -/
namespace NeumannTail

open scoped BigOperators

/-- The chart test at N+1 controls the inverse denominator at every later n.
E, B, S, T stand for |e|, ‖B₀‖ and the two weighted coefficient sums. -/
theorem chart_budget {m n E B S T : ℝ} (hmn : m ≤ n) (hS : S < 1)
    (hden : E + B < m) (htest : E * (1 + S) + B + T ≤ m * (1 - S)) :
    0 < n - E - B ∧ (n + E) * S + T ≤ n - E - B := by
  constructor
  · linarith
  · nlinarith only [htest, mul_le_mul_of_nonneg_right hmn (sub_nonneg.mpr hS.le)]

private theorem shift_weight {n j : ℕ} (hj : j ≤ n) :
    (1 / 2 : ℝ) ^ (n - j) = (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n := by
  have cancel : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ (n - j) := by rw [cancel, one_mul]
    _ = (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + (n - j)) := by rw [pow_add, mul_assoc]
    _ = _ := by rw [show j + (n - j) = n by omega]

variable {V : Type*} [NormedAddCommGroup V]

/-- A n j bounds the norm of the lag-j numerator. D n is the positive
Neumann denominator. Only the final k seed coefficients enter the induction. -/
theorem coefficient_decay (v : ℕ → V) (A : ℕ → ℕ → ℝ) (D : ℕ → ℝ)
    {N k : ℕ} (hk : k ≤ N) {C : ℝ} (hC : 0 ≤ C)
    (seed : ∀ i, N - k < i → i ≤ N → ‖v i‖ ≤ C * (1 / 2 : ℝ) ^ i)
    (den : ∀ n, N < n → 0 < D n)
    (pos : ∀ n j, N < n → j ∈ Finset.Icc 1 k → 0 ≤ A n j)
    (recurrence : ∀ n, N < n →
      D n * ‖v n‖ ≤ ∑ j ∈ Finset.Icc 1 k, A n j * ‖v (n - j)‖)
    (budget : ∀ n, N < n →
      (∑ j ∈ Finset.Icc 1 k, A n j * (2 : ℝ) ^ j) ≤ D n) :
    ∀ n, N - k < n → ‖v n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hwindow
    by_cases hn : n ≤ N
    · exact seed n hwindow hn
    have hlate : N < n := by omega
    apply (mul_le_mul_iff_right₀ (den n hlate)).mp
    apply (recurrence n hlate).trans
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (A n j * (2 : ℝ) ^ j) * (C * (1 / 2 : ℝ) ^ n) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        have prev := ih (n - j) (by omega) (by omega)
        rw [shift_weight (show j ≤ n by omega)] at prev
        calc
          _ ≤ A n j * (C * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left prev (pos n j hlate hj)
          _ = _ := by ring
      _ = (∑ j ∈ Finset.Icc 1 k, A n j * (2 : ℝ) ^ j) *
          (C * (1 / 2 : ℝ) ^ n) := by rw [Finset.sum_mul]
      _ ≤ D n * (C * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (budget n hlate) (by positivity)

/-- Absolute majorization gives summability and the norm of the entire
omitted vector series, whose first index is N+1. -/
theorem omitted_tail [CompleteSpace V] (v : ℕ → V) (N : ℕ) (C : ℝ)
    (decay : ∀ n, N < n → ‖v n‖ ≤ C * (1 / 2 : ℝ) ^ n) :
    Summable (fun i : ℕ => v (N + 1 + i)) ∧
      ‖∑' i : ℕ, v (N + 1 + i)‖ ≤ C * (1 / 2 : ℝ) ^ N := by
  have geom : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have scaled := geom.mul_left (C * (1 / 2 : ℝ) ^ (N + 1))
  have mass : C * (1 / 2 : ℝ) ^ (N + 1) * 2 = C * (1 / 2 : ℝ) ^ N := by
    rw [pow_succ]
    ring
  rw [mass] at scaled
  have bound (i : ℕ) :
      ‖v (N + 1 + i)‖ ≤ C * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ i := by
    simpa only [pow_add (1 / 2 : ℝ) (N + 1) i, mul_assoc] using
      decay (N + 1 + i) (by omega)
  have hs : Summable (fun i : ℕ => v (N + 1 + i)) :=
    Summable.of_norm_bounded (g := fun i : ℕ =>
      C * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ i) scaled.summable bound
  exact ⟨hs, hs.hasSum.norm_le_of_bounded scaled bound⟩

end NeumannTail

#print axioms NeumannTail.chart_budget
#print axioms NeumannTail.coefficient_decay
#print axioms NeumannTail.omitted_tail
