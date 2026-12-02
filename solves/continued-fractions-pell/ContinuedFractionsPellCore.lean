import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Continued Fractions, Diophantine Approximation, and Pell's Equation Core

A standalone, fully verified Lean 4 formalization (standard axioms only) covering three
foundational pillars of Diophantine approximation and quadratic Diophantine equations:

1. **Simple Continued Fractions & Convergent Determinant Identity:**
   - Convergent recurrences `cfNum` (`p_n`) and `cfDen` (`q_n`), together with their
     `2 x 2` matrix product representation `cfMatrix`.
   - **Determinant / Cassini-style Identity:**
     `(p_{n+1} : ℤ) * q_n - p_n * q_{n+1} = (-1)^n`, and immediate coprimality
     `Nat.Coprime p_n q_n` (every convergent is automatically in lowest terms).
   - **Alternating Bracketing & Convergence Error Bound:**
     Even convergents are strictly increasing, odd convergents are strictly decreasing,
     `|p_{n+1}/q_{n+1} - p_n/q_n| = 1 / (q_n * q_{n+1})`, the sequence converges to a
     unique real limit `α` with `|α - p_n / q_n| < 1 / (q_n * q_{n+1}) ≤ 1 / q_n^2`,
     and the Gauss-map expansion of any irrational `α ≥ 0` realizes `α` as this limit.
2. **Dirichlet's Diophantine Approximation Theorem:**
   - Pigeonhole proof on fractional parts `{k * α} ∈ [0, 1)` showing that for every
     `α : ℝ` and `N : ℕ` (`1 ≤ N`), there exist integers `p, q` with `1 ≤ q ≤ N` and
     `|q * α - p| < 1 / N` (hence `|α - p / q| < 1 / (q * N) ≤ 1 / q^2`).
   - Corollary: for every irrational `α`, there exist infinitely many reduced rationals
     `p / q` satisfying `|α - p / q| < 1 / q^2`.
3. **Pell's Equation `x^2 - d * y^2 = 1`:**
   - **Brahmagupta-Fibonacci / Pell Norm Multiplicativity:**
     `(x1^2 - d * y1^2) * (x2^2 - d * y2^2) = (x1 * x2 + d * y1 * y2)^2 - d * (x1 * y2 + y1 * x2)^2`.
   - **Commutative Group Structure:** `CommGroup (PellSol d)` under Pell multiplication
     with identity `(1, 0)` and inverse `(x, -y)`.
   - **Infinite Strictly Increasing Solution Family:** given any nontrivial positive
     solution `(x1, y1)` for `d > 0`, the powers `(x1, y1)^n` yield strictly increasing
     sequences of positive integer solutions.
   - **Non-Vacuity Controls & Square Obstruction:** minimal positive solutions (in `y`)
     and infinite families for `d = 2, 3, 5, 7`, together with the obstruction
     that `x^2 - k^2 * y^2 = 1` has no solution with `y > 0` when `k ≠ 0`.
-/

set_option relaxedAutoImplicit false

namespace ContinuedFractionsPellCore

open Filter Topology

/-!
## Part 1: Simple Continued Fractions & Convergent Determinant Identity
-/

section ContinuedFractions

/-- Numerators `p_n` of the convergents of a simple continued fraction `[a_0; a_1, a_2, ...]`. -/
def cfNum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | 1 => a 1 * a 0 + 1
  | n + 2 => a (n + 2) * cfNum a (n + 1) + cfNum a n

/-- Denominators `q_n` of the convergents of a simple continued fraction `[a_0; a_1, a_2, ...]`. -/
def cfDen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 1
  | n + 2 => a (n + 2) * cfDen a (n + 1) + cfDen a n

@[simp] theorem cfNum_zero (a : ℕ → ℕ) : cfNum a 0 = a 0 := rfl
@[simp] theorem cfNum_one (a : ℕ → ℕ) : cfNum a 1 = a 1 * a 0 + 1 := rfl
@[simp] theorem cfNum_succ_succ (a : ℕ → ℕ) (n : ℕ) :
    cfNum a (n + 2) = a (n + 2) * cfNum a (n + 1) + cfNum a n := rfl

@[simp] theorem cfDen_zero (a : ℕ → ℕ) : cfDen a 0 = 1 := rfl
@[simp] theorem cfDen_one (a : ℕ → ℕ) : cfDen a 1 = a 1 := rfl
@[simp] theorem cfDen_succ_succ (a : ℕ → ℕ) (n : ℕ) :
    cfDen a (n + 2) = a (n + 2) * cfDen a (n + 1) + cfDen a n := rfl

/-- The `2 x 2` elementary step matrix `[[k, 1], [1, 0]]` over `ℤ`. -/
def cfStepMat (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![k, 1; 1, 0]

/-- Cumulative `2 x 2` convergent matrix `M_n = [[a_0, 1], [1, 0]] * ... * [[a_n, 1], [1, 0]]`. -/
def cfMatrix (a : ℕ → ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => cfStepMat (a 0)
  | n + 1 => cfMatrix a n * cfStepMat (a (n + 1))

/-- Every step matrix has determinant `-1`. -/
theorem cfStepMat_det (k : ℤ) : Matrix.det (cfStepMat k) = -1 := by
  simp [cfStepMat, Matrix.det_fin_two]

/-- The cumulative convergent matrix has determinant `(-1)^(n + 1)`. -/
theorem cfMatrix_det (a : ℕ → ℕ) (n : ℕ) :
    Matrix.det (cfMatrix a n) = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [cfMatrix, cfStepMat_det]
  | succ n ih =>
    rw [cfMatrix, Matrix.det_mul, ih, cfStepMat_det]
    ring

/-- Matrix representation of consecutive convergents:
`M_{n+1} = [[p_{n+1}, p_n], [q_{n+1}, q_n]]`. -/
theorem cfMatrix_eq (a : ℕ → ℕ) (n : ℕ) :
    cfMatrix a (n + 1) =
      !![(cfNum a (n + 1) : ℤ), (cfNum a n : ℤ);
         (cfDen a (n + 1) : ℤ), (cfDen a n : ℤ)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cfMatrix, cfStepMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  | succ n ih =>
    rw [cfMatrix, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cfStepMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **Determinant / Cassini-style Identity for Convergents:**
`(p_{n+1} : ℤ) * q_n - p_n * q_{n+1} = (-1)^n`. -/
theorem cf_determinant_identity (a : ℕ → ℕ) (n : ℕ) :
    (cfNum a (n + 1) : ℤ) * (cfDen a n : ℤ) -
      (cfNum a n : ℤ) * (cfDen a (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
  have hdet := cfMatrix_det a (n + 1)
  rw [cfMatrix_eq, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hpow : (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ n := by
    rw [pow_succ, pow_succ]
    ring
  linarith

/-- Every convergent `p_n / q_n` is automatically in lowest terms (`Nat.Coprime p_n q_n`). -/
theorem cf_coprime (a : ℕ → ℕ) (n : ℕ) : Nat.Coprime (cfNum a n) (cfDen a n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd (cfNum a n) (cfDen a n)
  have hd_p : (d : ℤ) ∣ (cfNum a n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_q : (d : ℤ) ∣ (cfDen a n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdet := cf_determinant_identity a n
  have hd_pow : (d : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_right hd_q _) (dvd_mul_of_dvd_left hd_p _)
  have hd_one : (d : ℤ) ∣ 1 := by
    have hmul : (d : ℤ) ∣ (-1 : ℤ) ^ n * (-1 : ℤ) ^ n := dvd_mul_of_dvd_left hd_pow _
    have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    rwa [hsq] at hmul
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd_one)

/-- Step-2 determinant identity:
`(p_{n+2} : ℤ) * q_n - p_n * q_{n+2} = a_{n+2} * (-1)^n`. -/
theorem cf_step2_identity (a : ℕ → ℕ) (n : ℕ) :
    (cfNum a (n + 2) : ℤ) * (cfDen a n : ℤ) -
      (cfNum a n : ℤ) * (cfDen a (n + 2) : ℤ) = (a (n + 2) : ℤ) * (-1 : ℤ) ^ n := by
  have h1 := cf_determinant_identity a n
  simp only [cfNum_succ_succ, cfDen_succ_succ, Nat.cast_add, Nat.cast_mul]
  calc
    ((a (n + 2) : ℤ) * (cfNum a (n + 1) : ℤ) + (cfNum a n : ℤ)) * (cfDen a n : ℤ) -
        (cfNum a n : ℤ) * ((a (n + 2) : ℤ) * (cfDen a (n + 1) : ℤ) + (cfDen a n : ℤ))
      = (a (n + 2) : ℤ) *
          ((cfNum a (n + 1) : ℤ) * (cfDen a n : ℤ) -
            (cfNum a n : ℤ) * (cfDen a (n + 1) : ℤ)) := by ring
    _ = (a (n + 2) : ℤ) * (-1 : ℤ) ^ n := by rw [h1]

/-- All convergent denominators are positive when `a_n ≥ 1` for `n ≥ 1`. -/
theorem cfDen_pos (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) : ∀ n, 0 < cfDen a n
  | 0 => by simp
  | 1 => lt_of_lt_of_le Nat.zero_lt_one (ha 0)
  | n + 2 => by
    have h1 := cfDen_pos a ha (n + 1)
    have h2 := cfDen_pos a ha n
    have ha2 := ha (n + 1)
    simp only [cfDen_succ_succ]
    nlinarith

/-- Convergent denominators are nondecreasing: `q_n ≤ q_{n+1}`. -/
theorem cfDen_le_succ (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) :
    ∀ n, cfDen a n ≤ cfDen a (n + 1)
  | 0 => by simpa using ha 0
  | n + 1 => by
    have ha2 := ha (n + 1)
    have hpos := cfDen_pos a ha n
    simp only [cfDen_succ_succ]
    nlinarith

/-- Convergent denominators are strictly increasing from index 1 onward: `q_{n+1} < q_{n+2}`. -/
theorem cfDen_lt_succ_of_pos (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) (n : ℕ) :
    cfDen a (n + 1) < cfDen a (n + 2) := by
  have ha2 := ha (n + 1)
  have hpos := cfDen_pos a ha n
  simp only [cfDen_succ_succ]
  nlinarith

/-- Linear lower bound `n ≤ q_n` for all `n : ℕ`. -/
theorem le_cfDen (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) : ∀ n, n ≤ cfDen a n
  | 0 => by simp
  | 1 => by simpa using ha 0
  | n + 2 => by
    have h1 := le_cfDen a ha (n + 1)
    have hpos := cfDen_pos a ha n
    have ha2 := ha (n + 1)
    simp only [cfDen_succ_succ]
    nlinarith

/-- The `n`-th real convergent `p_n / q_n`. -/
noncomputable def cfConv (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (cfNum a n : ℝ) / (cfDen a n : ℝ)

/-- Exact difference between adjacent convergents:
`p_{n+1}/q_{n+1} - p_n/q_n = (-1)^n / (q_n * q_{n+1})`. -/
theorem cfConv_succ_sub (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) (n : ℕ) :
    cfConv a (n + 1) - cfConv a n =
      (-1 : ℝ) ^ n / ((cfDen a n : ℝ) * (cfDen a (n + 1) : ℝ)) := by
  have hqn : (cfDen a n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (cfDen_pos a ha n))
  have hqn1 : (cfDen a (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (cfDen_pos a ha (n + 1)))
  have hdet_r :
      (cfNum a (n + 1) : ℝ) * (cfDen a n : ℝ) -
        (cfNum a n : ℝ) * (cfDen a (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
    exact_mod_cast cf_determinant_identity a n
  unfold cfConv
  rw [div_sub_div _ _ hqn1 hqn, mul_comm (cfDen a (n + 1) : ℝ) (cfNum a n : ℝ), hdet_r,
    mul_comm (cfDen a (n + 1) : ℝ) (cfDen a n : ℝ)]

/-- Magnitude of the gap between adjacent convergents:
`|p_{n+1}/q_{n+1} - p_n/q_n| = 1 / (q_n * q_{n+1})`. -/
theorem cfConv_abs_succ_sub (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) (n : ℕ) :
    |cfConv a (n + 1) - cfConv a n| =
      1 / ((cfDen a n : ℝ) * (cfDen a (n + 1) : ℝ)) := by
  rw [cfConv_succ_sub a ha n, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hpos : 0 < (cfDen a n : ℝ) * (cfDen a (n + 1) : ℝ) := by
    positivity [cfDen_pos a ha n, cfDen_pos a ha (n + 1)]
  rw [abs_of_pos hpos]

/-- Exact step-2 difference between convergents of the same parity. -/
theorem cfConv_add_two_sub (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) (n : ℕ) :
    cfConv a (n + 2) - cfConv a n =
      (a (n + 2) : ℝ) * (-1 : ℝ) ^ n / ((cfDen a n : ℝ) * (cfDen a (n + 2) : ℝ)) := by
  have hqn : (cfDen a n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (cfDen_pos a ha n))
  have hqn2 : (cfDen a (n + 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (cfDen_pos a ha (n + 2)))
  have hdet_r :
      (cfNum a (n + 2) : ℝ) * (cfDen a n : ℝ) -
        (cfNum a n : ℝ) * (cfDen a (n + 2) : ℝ) = (a (n + 2) : ℝ) * (-1 : ℝ) ^ n := by
    exact_mod_cast cf_step2_identity a n
  unfold cfConv
  rw [div_sub_div _ _ hqn2 hqn, mul_comm (cfDen a (n + 2) : ℝ) (cfNum a n : ℝ), hdet_r,
    mul_comm (cfDen a (n + 2) : ℝ) (cfDen a n : ℝ)]

/-- Even convergents are strictly increasing. -/
theorem cfConv_even_strictMono (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) :
    StrictMono (fun k => cfConv a (2 * k)) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have hdiff := cfConv_add_two_sub a ha (2 * k)
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  have ha_pos : (0 : ℝ) < (a (2 * k + 2) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (ha (2 * k + 1))
  have hden_pos : (0 : ℝ) < (cfDen a (2 * k) : ℝ) * (cfDen a (2 * k + 2) : ℝ) := by
    positivity [cfDen_pos a ha (2 * k), cfDen_pos a ha (2 * k + 2)]
  have hgt : 0 < cfConv a (2 * k + 2) - cfConv a (2 * k) := by
    rw [hdiff, hpow, mul_one]
    exact div_pos ha_pos hden_pos
  have hidx : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [hidx]
  linarith

/-- Odd convergents are strictly decreasing. -/
theorem cfConv_odd_strictAnti (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) :
    StrictAnti (fun k => cfConv a (2 * k + 1)) := by
  refine strictAnti_nat_of_succ_lt ?_
  intro k
  have hdiff := cfConv_add_two_sub a ha (2 * k + 1)
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  have ha_pos : (0 : ℝ) < (a (2 * k + 3) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (ha (2 * k + 2))
  have hden_pos : (0 : ℝ) < (cfDen a (2 * k + 1) : ℝ) * (cfDen a (2 * k + 3) : ℝ) := by
    positivity [cfDen_pos a ha (2 * k + 1), cfDen_pos a ha (2 * k + 3)]
  have hlt : cfConv a (2 * k + 3) - cfConv a (2 * k + 1) < 0 := by
    rw [hdiff, hpow, mul_neg_one, neg_div]
    exact neg_lt_zero.mpr (div_pos ha_pos hden_pos)
  have hidx : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
  rw [hidx]
  linarith

/-- Every even convergent is strictly less than every odd convergent. -/
theorem cfConv_even_lt_odd (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) (j k : ℕ) :
    cfConv a (2 * j) < cfConv a (2 * k + 1) := by
  set m := max j k
  have hj : cfConv a (2 * j) ≤ cfConv a (2 * m) :=
    (cfConv_even_strictMono a ha).monotone (le_max_left j k)
  have hk : cfConv a (2 * m + 1) ≤ cfConv a (2 * k + 1) :=
    (cfConv_odd_strictAnti a ha).antitone (le_max_right j k)
  have hmid : cfConv a (2 * m) < cfConv a (2 * m + 1) := by
    have hdiff := cfConv_succ_sub a ha (2 * m)
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    have hden_pos : (0 : ℝ) < (cfDen a (2 * m) : ℝ) * (cfDen a (2 * m + 1) : ℝ) := by
      positivity [cfDen_pos a ha (2 * m), cfDen_pos a ha (2 * m + 1)]
    have hpos : 0 < cfConv a (2 * m + 1) - cfConv a (2 * m) := by
      rw [hdiff, hpow]
      exact div_pos one_pos hden_pos
    linarith
  linarith

/-- Every infinite simple continued fraction with `a_{n+1} ≥ 1` converges to a real limit. -/
theorem cfConv_tendsto_exists (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) :
    ∃ α : ℝ, Tendsto (cfConv a) atTop (nhds α) := by
  have heven_bdd : BddAbove (Set.range (fun k => cfConv a (2 * k))) :=
    ⟨cfConv a 1, by rintro _ ⟨k, rfl⟩; exact le_of_lt (cfConv_even_lt_odd a ha k 0)⟩
  have hodd_bdd : BddBelow (Set.range (fun k => cfConv a (2 * k + 1))) :=
    ⟨cfConv a 0, by rintro _ ⟨k, rfl⟩; exact le_of_lt (cfConv_even_lt_odd a ha 0 k)⟩
  have heven_lim : Tendsto (fun k => cfConv a (2 * k)) atTop
      (nhds (⨆ k, cfConv a (2 * k))) :=
    tendsto_atTop_ciSup (cfConv_even_strictMono a ha).monotone heven_bdd
  have hodd_lim : Tendsto (fun k => cfConv a (2 * k + 1)) atTop
      (nhds (⨅ k, cfConv a (2 * k + 1))) :=
    tendsto_atTop_ciInf (cfConv_odd_strictAnti a ha).antitone hodd_bdd
  set α := ⨆ k, cfConv a (2 * k)
  set β := ⨅ k, cfConv a (2 * k + 1)
  have hgap_zero : Tendsto (fun k => cfConv a (2 * k + 1) - cfConv a (2 * k)) atTop (nhds 0) := by
    refine squeeze_zero (g := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k => ?_) (fun k => ?_) ?_
    · exact sub_nonneg.mpr (le_of_lt (cfConv_even_lt_odd a ha k k))
    · have hdiff := cfConv_succ_sub a ha (2 * k)
      have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [hdiff, hpow]
      have hq2 : ((k : ℝ) + 1) ≤ (cfDen a (2 * k + 1) : ℝ) := by
        have hle : k + 1 ≤ 2 * k + 1 := by omega
        have hle2 : 2 * k + 1 ≤ cfDen a (2 * k + 1) := le_cfDen a ha (2 * k + 1)
        exact_mod_cast le_trans hle hle2
      have hq0_pos : (1 : ℝ) ≤ (cfDen a (2 * k) : ℝ) := by
        exact_mod_cast cfDen_pos a ha (2 * k)
      have hprod : (k : ℝ) + 1 ≤ (cfDen a (2 * k) : ℝ) * (cfDen a (2 * k + 1) : ℝ) := by
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hprod
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hsub_lim : Tendsto (fun k => cfConv a (2 * k + 1) - cfConv a (2 * k)) atTop (nhds (β - α)) :=
    hodd_lim.sub heven_lim
  have hαβ : α = β := by
    have h0 : β - α = 0 := tendsto_nhds_unique hsub_lim hgap_zero
    linarith
  refine ⟨α, ?_⟩
  rw [Metric.tendsto_atTop] at heven_lim hodd_lim ⊢
  intro ε hε
  rcases heven_lim ε hε with ⟨N1, hN1⟩
  rcases hodd_lim ε hε with ⟨N2, hN2⟩
  refine ⟨2 * max N1 N2 + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · apply hN1 k
    omega
  · rw [hαβ]
    apply hN2 k
    omega

/-- Every even convergent lies strictly below the limit `α`. -/
theorem cfConv_even_lt_limit (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) {α : ℝ}
    (hlim : Tendsto (cfConv a) atTop (nhds α)) (k : ℕ) :
    cfConv a (2 * k) < α := by
  have heven : Tendsto (fun m => cfConv a (2 * m)) atTop (nhds α) :=
    hlim.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.mul_le_mul_left 2 h)
      (fun b => ⟨b, by omega⟩))
  have hle : cfConv a (2 * (k + 1)) ≤ α :=
    ge_of_tendsto heven (eventually_atTop.mpr ⟨k + 1, fun m hm =>
      (cfConv_even_strictMono a ha).monotone hm⟩)
  exact lt_of_lt_of_le (cfConv_even_strictMono a ha (Nat.lt_succ_self k)) hle

/-- Every odd convergent lies strictly above the limit `α`. -/
theorem cfConv_limit_lt_odd (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) {α : ℝ}
    (hlim : Tendsto (cfConv a) atTop (nhds α)) (k : ℕ) :
    α < cfConv a (2 * k + 1) := by
  have hodd : Tendsto (fun m => cfConv a (2 * m + 1)) atTop (nhds α) :=
    hlim.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
      (fun b => ⟨b, by omega⟩))
  have hle : α ≤ cfConv a (2 * (k + 1) + 1) :=
    le_of_tendsto hodd (eventually_atTop.mpr ⟨k + 1, fun m hm =>
      (cfConv_odd_strictAnti a ha).antitone hm⟩)
  exact lt_of_le_of_lt hle (cfConv_odd_strictAnti a ha (Nat.lt_succ_self k))

/-- **Continued Fraction Convergence Error Bound:**
For any limit `α` of `cfConv a` (with `a_{n+1} ≥ 1`),
`|α - p_n / q_n| < 1 / (q_n * q_{n+1}) ≤ 1 / q_n^2`. -/
theorem cfConv_approx_error (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ a (n + 1)) {α : ℝ}
    (hlim : Tendsto (cfConv a) atTop (nhds α)) (n : ℕ) :
    |α - cfConv a n| < 1 / ((cfDen a n : ℝ) * (cfDen a (n + 1) : ℝ)) ∧
      1 / ((cfDen a n : ℝ) * (cfDen a (n + 1) : ℝ)) ≤ 1 / ((cfDen a n : ℝ) ^ 2) := by
  have hlt : |α - cfConv a n| < 1 / ((cfDen a n : ℝ) * (cfDen a (n + 1) : ℝ)) := by
    rw [← cfConv_abs_succ_sub a ha n]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 := cfConv_even_lt_limit a ha hlim k
      have h2 := cfConv_limit_lt_odd a ha hlim k
      rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr (lt_trans h1 h2))]
      linarith
    · have h1 := cfConv_limit_lt_odd a ha hlim k
      have h2 : cfConv a (2 * k + 2) < α := by
        simpa [Nat.mul_add] using cfConv_even_lt_limit a ha hlim (k + 1)
      have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by ring
      rw [hidx, abs_of_neg (sub_neg.mpr h1), abs_of_neg (sub_neg.mpr (lt_trans h2 h1))]
      linarith
  refine ⟨hlt, ?_⟩
  have hqn_pos : (0 : ℝ) < (cfDen a n : ℝ) := Nat.cast_pos.mpr (cfDen_pos a ha n)
  have hqn_le : (cfDen a n : ℝ) ≤ (cfDen a (n + 1) : ℝ) :=
    Nat.cast_le.mpr (cfDen_le_succ a ha n)
  have hsq : (cfDen a n : ℝ) ^ 2 ≤ (cfDen a n : ℝ) * (cfDen a (n + 1) : ℝ) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hqn_le (le_of_lt hqn_pos)
  exact one_div_le_one_div_of_le (sq_pos_of_pos hqn_pos) hsq

/-- Gauss-map remainder sequence `α_0 = α`, `α_{n+1} = 1 / fract(α_n)` for an irrational real. -/
noncomputable def cfRem (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => (Int.fract (cfRem α n))⁻¹

/-- Partial quotients `a_n = ⌊α_n⌋₊` produced by the greedy continued fraction algorithm. -/
noncomputable def cfCoeff (α : ℝ) (n : ℕ) : ℕ :=
  ⌊cfRem α n⌋₊

private theorem irrational_fract {x : ℝ} (hx : Irrational x) : Irrational (Int.fract x) := by
  rintro ⟨q, hq⟩
  apply hx
  refine ⟨q + (⌊x⌋ : ℚ), ?_⟩
  have hfr : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  push_cast
  linarith

private theorem cfRem_irrational {α : ℝ} (hα : Irrational α) : ∀ n, Irrational (cfRem α n)
  | 0 => hα
  | n + 1 => (irrational_fract (cfRem_irrational hα n)).inv

private theorem fract_pos_of_irrational {x : ℝ} (hx : Irrational x) : 0 < Int.fract x := by
  have hne : Int.fract x ≠ 0 := by
    intro h0
    rw [Int.fract_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    exact hx ⟨(k : ℚ), by simpa using hk⟩
  exact lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hne)

private theorem cfRem_gt_one_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 < cfRem α (n + 1) := by
  have hpos : 0 < Int.fract (cfRem α n) := fract_pos_of_irrational (cfRem_irrational hα n)
  have hlt1 : Int.fract (cfRem α n) < 1 := Int.fract_lt_one (cfRem α n)
  rw [cfRem]
  exact one_lt_inv_iff₀.mpr ⟨hpos, hlt1⟩

/-- Every partial quotient `a_{n+1}` of an irrational real satisfies `1 ≤ a_{n+1}`. -/
theorem cfCoeff_pos_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 ≤ cfCoeff α (n + 1) := by
  rw [cfCoeff]
  exact Nat.le_floor (by exact_mod_cast le_of_lt (cfRem_gt_one_succ hα n))

private theorem cfRem_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα : Irrational α) :
    ∀ n, 0 ≤ cfRem α n
  | 0 => hα0
  | n + 1 => le_of_lt (lt_trans zero_lt_one (cfRem_gt_one_succ hα n))

private theorem cfRem_step {α : ℝ} (hα0 : 0 ≤ α) (hα : Irrational α) (n : ℕ) :
    cfRem α n = (cfCoeff α n : ℝ) + (cfRem α (n + 1))⁻¹ := by
  have hnn := cfRem_nonneg hα0 hα n
  have hfl_z : ⌊cfRem α n⌋ = (⌊cfRem α n⌋₊ : ℤ) := by
    apply le_antisymm
    · have hlt : (⌊cfRem α n⌋ : ℝ) < (⌊cfRem α n⌋₊ : ℝ) + 1 :=
        lt_of_le_of_lt (Int.floor_le _) (Nat.lt_floor_add_one _)
      have hlt_z : ⌊cfRem α n⌋ < (⌊cfRem α n⌋₊ : ℤ) + 1 := by exact_mod_cast hlt
      omega
    · exact Int.le_floor.mpr (by exact_mod_cast Nat.floor_le hnn)
  have hfl : (⌊cfRem α n⌋ : ℝ) = (⌊cfRem α n⌋₊ : ℝ) := by exact_mod_cast hfl_z
  have hinv : (cfRem α (n + 1))⁻¹ = Int.fract (cfRem α n) := by
    rw [cfRem, inv_inv]
  rw [cfCoeff, hinv, ← hfl, Int.fract]
  ring

/-- Exact reconstruction of an irrational `α ≥ 0` from any pair of consecutive convergents
and the next Gauss-map remainder:
`α = (α_{n+2} * p_{n+1} + p_n) / (α_{n+2} * q_{n+1} + q_n)`. -/
theorem cfRem_exact_formula {α : ℝ} (hα0 : 0 ≤ α) (hα : Irrational α) (n : ℕ) :
    α = (cfRem α (n + 2) * (cfNum (cfCoeff α) (n + 1) : ℝ) + (cfNum (cfCoeff α) n : ℝ)) /
        (cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) + (cfDen (cfCoeff α) n : ℝ)) := by
  induction n with
  | zero =>
    have h0 : α = (cfCoeff α 0 : ℝ) + (cfRem α 1)⁻¹ := cfRem_step hα0 hα 0
    have h1 : cfRem α 1 = (cfCoeff α 1 : ℝ) + (cfRem α 2)⁻¹ := cfRem_step hα0 hα 1
    have hr2_pos : 0 < cfRem α 2 := lt_trans zero_lt_one (cfRem_gt_one_succ hα 1)
    have hr2_ne : cfRem α 2 ≠ 0 := ne_of_gt hr2_pos
    have ha1_pos : (0 : ℝ) < (cfCoeff α 1 : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (cfCoeff_pos_succ hα 0)
    have hden_ne : cfRem α 2 * (cfCoeff α 1 : ℝ) + 1 ≠ 0 := by positivity
    calc
      α = (cfCoeff α 0 : ℝ) + (cfRem α 1)⁻¹ := h0
      _ = (cfCoeff α 0 : ℝ) + ((cfCoeff α 1 : ℝ) + (cfRem α 2)⁻¹)⁻¹ := by rw [h1]
      _ = (cfRem α 2 * (cfNum (cfCoeff α) 1 : ℝ) + (cfNum (cfCoeff α) 0 : ℝ)) /
          (cfRem α 2 * (cfDen (cfCoeff α) 1 : ℝ) + (cfDen (cfCoeff α) 0 : ℝ)) := by
        simp only [cfNum_one, cfNum_zero, cfDen_one, cfDen_zero, Nat.cast_add, Nat.cast_mul,
          Nat.cast_one]
        field_simp [hr2_ne, hden_ne]
        ring
  | succ n ih =>
    have hstep : cfRem α (n + 2) = (cfCoeff α (n + 2) : ℝ) + (cfRem α (n + 3))⁻¹ :=
      cfRem_step hα0 hα (n + 2)
    have hr3_pos : 0 < cfRem α (n + 3) := lt_trans zero_lt_one (cfRem_gt_one_succ hα (n + 2))
    have hr3_ne : cfRem α (n + 3) ≠ 0 := ne_of_gt hr3_pos
    have hq_pos : ∀ m, (0 : ℝ) < (cfDen (cfCoeff α) m : ℝ) :=
      fun m => Nat.cast_pos.mpr (cfDen_pos (cfCoeff α) (cfCoeff_pos_succ hα) m)
    have hden_next :
        cfRem α (n + 3) * (cfDen (cfCoeff α) (n + 2) : ℝ) + (cfDen (cfCoeff α) (n + 1) : ℝ) ≠ 0 := by
      have := hq_pos (n + 2)
      have := hq_pos (n + 1)
      positivity
    calc
      α = (cfRem α (n + 2) * (cfNum (cfCoeff α) (n + 1) : ℝ) + (cfNum (cfCoeff α) n : ℝ)) /
          (cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) + (cfDen (cfCoeff α) n : ℝ)) := ih
      _ = (((cfCoeff α (n + 2) : ℝ) + (cfRem α (n + 3))⁻¹) * (cfNum (cfCoeff α) (n + 1) : ℝ) +
            (cfNum (cfCoeff α) n : ℝ)) /
          (((cfCoeff α (n + 2) : ℝ) + (cfRem α (n + 3))⁻¹) * (cfDen (cfCoeff α) (n + 1) : ℝ) +
            (cfDen (cfCoeff α) n : ℝ)) := by rw [hstep]
      _ = (cfRem α (n + 3) * (cfNum (cfCoeff α) (n + 2) : ℝ) + (cfNum (cfCoeff α) (n + 1) : ℝ)) /
          (cfRem α (n + 3) * (cfDen (cfCoeff α) (n + 2) : ℝ) + (cfDen (cfCoeff α) (n + 1) : ℝ)) := by
        simp only [cfNum_succ_succ, cfDen_succ_succ, Nat.cast_add, Nat.cast_mul]
        field_simp [hr3_ne, hden_next]
        ring

/-- The greedy simple continued fraction convergents of any irrational `α ≥ 0` converge to `α`. -/
theorem cfConv_tendsto_of_irrational {α : ℝ} (hα0 : 0 ≤ α) (hα : Irrational α) :
    Tendsto (cfConv (cfCoeff α)) atTop (nhds α) := by
  have ha := cfCoeff_pos_succ hα
  rcases cfConv_tendsto_exists (cfCoeff α) ha with ⟨L, hL⟩
  suffices hEq : L = α by simpa [hEq] using hL
  have hdiff_zero : Tendsto (fun n => |α - cfConv (cfCoeff α) (n + 1)|) atTop (nhds 0) := by
    refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => abs_nonneg _)
      (fun n => ?_) ?_
    · have hrec := cfRem_exact_formula hα0 hα n
      have hqn : (0 : ℝ) < (cfDen (cfCoeff α) n : ℝ) :=
        Nat.cast_pos.mpr (cfDen_pos (cfCoeff α) ha n)
      have hqn1 : (0 : ℝ) < (cfDen (cfCoeff α) (n + 1) : ℝ) :=
        Nat.cast_pos.mpr (cfDen_pos (cfCoeff α) ha (n + 1))
      have hr2 : 1 < cfRem α (n + 2) := cfRem_gt_one_succ hα (n + 1)
      have hden_pos :
          0 < cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) +
              (cfDen (cfCoeff α) n : ℝ) := by positivity
      have hdet_r :
          (cfNum (cfCoeff α) (n + 1) : ℝ) * (cfDen (cfCoeff α) n : ℝ) -
            (cfNum (cfCoeff α) n : ℝ) * (cfDen (cfCoeff α) (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
        exact_mod_cast cf_determinant_identity (cfCoeff α) n
      have hsub :
          α - cfConv (cfCoeff α) (n + 1) =
            -((-1 : ℝ) ^ n) /
              ((cfDen (cfCoeff α) (n + 1) : ℝ) *
                (cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) +
                  (cfDen (cfCoeff α) n : ℝ))) := by
        have hqn1_ne : (cfDen (cfCoeff α) (n + 1) : ℝ) ≠ 0 := ne_of_gt hqn1
        have hden_ne :
            cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) +
              (cfDen (cfCoeff α) n : ℝ) ≠ 0 := ne_of_gt hden_pos
        calc
          α - cfConv (cfCoeff α) (n + 1)
            = (cfRem α (n + 2) * (cfNum (cfCoeff α) (n + 1) : ℝ) + (cfNum (cfCoeff α) n : ℝ)) /
                (cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) + (cfDen (cfCoeff α) n : ℝ)) -
              (cfNum (cfCoeff α) (n + 1) : ℝ) / (cfDen (cfCoeff α) (n + 1) : ℝ) := by
              rw [cfConv]
              exact congrArg (· - _) hrec
          _ = -((-1 : ℝ) ^ n) /
              ((cfDen (cfCoeff α) (n + 1) : ℝ) *
                (cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) +
                  (cfDen (cfCoeff α) n : ℝ))) := by
              field_simp [hqn1_ne, hden_ne]
              linarith
      rw [hsub, abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (mul_pos hqn1 hden_pos)]
      have hle_n : ((n : ℝ) + 1) ≤ (cfDen (cfCoeff α) (n + 1) : ℝ) := by
        exact_mod_cast le_cfDen (cfCoeff α) ha (n + 1)
      have hden_ge_one :
          1 ≤ cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) +
              (cfDen (cfCoeff α) n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (cfDen (cfCoeff α) (n + 1) : ℝ) := by
          exact_mod_cast cfDen_pos (cfCoeff α) ha (n + 1)
        nlinarith
      have hprod :
          (n : ℝ) + 1 ≤ (cfDen (cfCoeff α) (n + 1) : ℝ) *
            (cfRem α (n + 2) * (cfDen (cfCoeff α) (n + 1) : ℝ) +
              (cfDen (cfCoeff α) n : ℝ)) := by
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hprod
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift : Tendsto (fun n => |α - cfConv (cfCoeff α) (n + 1)|) atTop (nhds |α - L|) := by
    have h1 : Tendsto (fun n => cfConv (cfCoeff α) (n + 1)) atTop (nhds L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_const_nhds.sub h1).abs
  have habs0 : |α - L| = 0 := tendsto_nhds_unique hshift hdiff_zero
  linarith [abs_eq_zero.mp habs0]

/-- Every irrational `α ≥ 0` satisfies the sharp continued-fraction error bound
`|α - p_n / q_n| < 1 / (q_n * q_{n+1}) ≤ 1 / q_n^2` at every convergent. -/
theorem irrational_cf_approx_bound {α : ℝ} (hα0 : 0 ≤ α) (hα : Irrational α) (n : ℕ) :
    |α - cfConv (cfCoeff α) n| <
        1 / ((cfDen (cfCoeff α) n : ℝ) * (cfDen (cfCoeff α) (n + 1) : ℝ)) ∧
      1 / ((cfDen (cfCoeff α) n : ℝ) * (cfDen (cfCoeff α) (n + 1) : ℝ)) ≤
        1 / ((cfDen (cfCoeff α) n : ℝ) ^ 2) :=
  cfConv_approx_error (cfCoeff α) (cfCoeff_pos_succ hα)
    (cfConv_tendsto_of_irrational hα0 hα) n

end ContinuedFractions

/-!
## Part 2: Dirichlet's Diophantine Approximation Theorem
-/

section DirichletApproximation

/-- **Dirichlet's Diophantine Approximation Theorem:**
For every real `α` and every `N : ℕ` with `1 ≤ N`, there exist integers `p, q` with
`1 ≤ q ≤ N` and `|q * α - p| < 1 / N`. -/
theorem dirichlet_approximation (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ p q : ℤ, 1 ≤ q ∧ q ≤ (N : ℤ) ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊, by
      refine (Nat.floor_lt ?_).mpr ?_
      · exact mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _)
      · calc
          (N : ℝ) * Int.fract ((k.val : ℝ) * α) < (N : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_pos
          _ = (N : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bucket hcard with ⟨i, j, hij, hbuck⟩
  have hpair : ∃ u v : Fin (N + 1), u.val < v.val ∧ bucket u = bucket v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hbuck⟩
    · exact ⟨j, i, hgt, hbuck.symm⟩
  rcases hpair with ⟨u, v, huv, hbeq⟩
  let q : ℤ := (v.val : ℤ) - (u.val : ℤ)
  let p : ℤ := ⌊(v.val : ℝ) * α⌋ - ⌊(u.val : ℝ) * α⌋
  refine ⟨p, q, by omega, by omega, ?_⟩
  have hval_eq :
      ⌊(N : ℝ) * Int.fract ((u.val : ℝ) * α)⌋₊ =
        ⌊(N : ℝ) * Int.fract ((v.val : ℝ) * α)⌋₊ :=
    congrArg Fin.val hbeq
  set b : ℕ := ⌊(N : ℝ) * Int.fract ((u.val : ℝ) * α)⌋₊
  have hu_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((u.val : ℝ) * α) :=
    Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))
  have hu_hi : (N : ℝ) * Int.fract ((u.val : ℝ) * α) < (b : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hv_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((v.val : ℝ) * α) := by
    rw [hval_eq]
    exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))
  have hv_hi : (N : ℝ) * Int.fract ((v.val : ℝ) * α) < (b : ℝ) + 1 := by
    rw [hval_eq]
    exact Nat.lt_floor_add_one _
  have hdiff_eq :
      (q : ℝ) * α - (p : ℝ) =
        Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α) := by
    simp only [q, p, Int.fract, Int.cast_sub, Int.cast_natCast]
    ring
  have habs_scaled :
      |(N : ℝ) * (Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α))| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [hdiff_eq]
  rw [abs_mul, abs_of_pos hN_pos] at habs_scaled
  rw [lt_div_iff₀ hN_pos]
  linarith

/-- Division form of Dirichlet's theorem:
`|α - p / q| < 1 / (q * N) ≤ 1 / q^2`. -/
theorem dirichlet_approximation_div (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ p q : ℤ, 1 ≤ q ∧ q ≤ (N : ℤ) ∧
      |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N : ℝ)) ∧
      1 / ((q : ℝ) * (N : ℝ)) ≤ 1 / ((q : ℝ) ^ 2) := by
  rcases dirichlet_approximation α N hN with ⟨p, q, hq1, hqN, hlt⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le Int.zero_lt_one hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  refine ⟨p, q, hq1, hqN, ?_, ?_⟩
  · have hrew : α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) := by
      field_simp [ne_of_gt hq_pos]
    rw [hrew, abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos]
    have hmul : 1 / ((q : ℝ) * (N : ℝ)) * (q : ℝ) = 1 / (N : ℝ) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hN_pos]
    rwa [hmul]
  · have hsq : (q : ℝ) ^ 2 ≤ (q : ℝ) * (N : ℝ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hq_le_N (le_of_lt hq_pos)
    exact one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) hsq

/-- Helper: for any integer `p` and positive integer `q`, the reduced rational `r = p / q`
has denominator `r.den ≤ q`. -/
private theorem rat_den_le_of_div {p q : ℤ} (hq : 1 ≤ q) :
    (((p : ℚ) / (q : ℚ)).den : ℤ) ≤ q := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hq_ne : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hmul_q : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    have hr : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := by
      simpa [r] using Rat.num_div_den r
    field_simp [hq_ne, hden_ne] at hr
    linarith
  have hmul_z : r.num * q = p * (r.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_n : r.num.natAbs * q.natAbs = p.natAbs * r.den := by
    have := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using this
  have hdvd : r.den ∣ r.num.natAbs * q.natAbs := ⟨p.natAbs, by linarith⟩
  have hdvd_q : r.den ∣ q.natAbs := r.reduced.symm.dvd_of_dvd_mul_left hdvd
  have hq_pos_n : 0 < q.natAbs := Int.natAbs_pos.mpr (by omega)
  have hle_n : r.den ≤ q.natAbs := Nat.le_of_dvd hq_pos_n hdvd_q
  have hq_abs : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg (by omega)
  omega

/-- **Dirichlet Corollary (Infinitely Many Reduced Rationals):**
For every irrational `α`, there exist infinitely many rationals `r : ℚ`
(automatically in lowest terms `Nat.Coprime r.num.natAbs r.den`) such that
`|α - r| < 1 / r.den^2`. -/
theorem dirichlet_infinitely_many_reduced_rationals (α : ℝ) (hα : Irrational α) :
    Set.Infinite { r : ℚ | |α - (r : ℝ)| < 1 / ((r.den : ℝ) ^ 2) } := by
  intro hfin
  set F : Finset ℚ := hfin.toFinset
  have hmem : ∀ r : ℚ, r ∈ F ↔ |α - (r : ℝ)| < 1 / ((r.den : ℝ) ^ 2) := fun r =>
    Set.Finite.mem_toFinset hfin
  by_cases hne : F.Nonempty
  · set δ : ℝ := F.inf' hne (fun r : ℚ => |α - (r : ℝ)|)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro r _
      have hne_r : α ≠ (r : ℝ) := fun h => hα ⟨r, h.symm⟩
      exact abs_pos.mpr (sub_ne_zero.mpr hne_r)
    rcases exists_nat_gt (1 / δ) with ⟨N, hN_gt⟩
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos one_pos hδ_pos) hN_gt
    have hN1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp hN_pos_r)
    have hinvN_lt : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN_pos_r]
      have := (div_lt_iff₀ hδ_pos).mp hN_gt
      linarith
    rcases dirichlet_approximation_div α N hN1 with ⟨p, q, hq1, hqN, hlt_qN, hle_q2⟩
    set r : ℚ := (p : ℚ) / (q : ℚ)
    have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
      simp [r]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le Int.zero_lt_one hq1
    have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    have hden_le_q_z : (r.den : ℤ) ≤ q := rat_den_le_of_div hq1
    have hden_le_q : (r.den : ℝ) ≤ (q : ℝ) := by exact_mod_cast hden_le_q_z
    have hsq_le : (r.den : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    have hbound_r : |α - (r : ℝ)| < 1 / ((r.den : ℝ) ^ 2) := by
      rw [hr_cast]
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt_qN hle_q2)
        (one_div_le_one_div_of_le (sq_pos_of_pos hden_pos) hsq_le)
    have hrF : r ∈ F := (hmem r).mpr hbound_r
    have hδ_le : δ ≤ |α - (r : ℝ)| := Finset.inf'_le _ hrF
    have hqN_ge : (N : ℝ) ≤ (q : ℝ) * (N : ℝ) := by nlinarith
    have hlt_invN : |α - (r : ℝ)| < 1 / (N : ℝ) := by
      rw [hr_cast]
      exact lt_of_lt_of_le hlt_qN (one_div_le_one_div_of_le hN_pos_r hqN_ge)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rcases dirichlet_approximation_div α 1 (le_refl 1) with ⟨p, q, hq1, _, hlt_qN, hle_q2⟩
    set r : ℚ := (p : ℚ) / (q : ℚ)
    have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by simp [r]
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    have hden_le_q_z : (r.den : ℤ) ≤ q := rat_den_le_of_div hq1
    have hden_le_q : (r.den : ℝ) ≤ (q : ℝ) := by exact_mod_cast hden_le_q_z
    have hsq_le : (r.den : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    have hbound_r : |α - (r : ℝ)| < 1 / ((r.den : ℝ) ^ 2) := by
      rw [hr_cast]
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt_qN hle_q2)
        (one_div_le_one_div_of_le (sq_pos_of_pos hden_pos) hsq_le)
    have hrF : r ∈ F := (hmem r).mpr hbound_r
    rw [hne] at hrF
    exact Finset.notMem_empty r hrF

/-- **Dirichlet Corollary (Arbitrarily Large Coprime Denominators):**
For every irrational `α` and bound `M : ℕ`, there exist coprime `p : ℤ`, `q : ℕ` with
`M < q` and `|α - p / q| < 1 / q^2`. -/
theorem dirichlet_infinitely_many_coprime_pairs (α : ℝ) (hα : Irrational α) (M : ℕ) :
    ∃ p : ℤ, ∃ q : ℕ, M < q ∧ Nat.Coprime p.natAbs q ∧
      |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ 2) := by
  have hinf := dirichlet_infinitely_many_reduced_rationals α hα
  have hfin_bdd :
      ({ r : ℚ | |α - (r : ℝ)| < 1 / ((r.den : ℝ) ^ 2) ∧ r.den ≤ M }).Finite := by
    let bound : ℤ := ⌈(|α| + 1) * (M : ℝ)⌉ + 1
    let S_box : Set ℚ :=
      (fun pq : ℤ × ℕ => (pq.1 : ℚ) / (pq.2 : ℚ)) ''
        ((Set.Icc (-bound) bound) ×ˢ (Set.Icc 1 M))
    have hbox_fin : S_box.Finite :=
      ((Set.finite_Icc (-bound) bound).prod (Set.finite_Icc 1 M)).image _
    refine hbox_fin.subset ?_
    rintro r ⟨happrox, hdenM⟩
    refine ⟨(r.num, r.den), ⟨⟨?_, ?_⟩, ⟨r.pos, hdenM⟩⟩, ?_⟩
    · have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
      have hden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) := Nat.one_le_cast.mpr r.pos
      have hinv_le1 : 1 / ((r.den : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hden_pos)]
        nlinarith
      have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
      have hr_abs : |(r : ℝ)| ≤ |α| + 1 := by
        have htri : |(r : ℝ)| - |α| ≤ |(r : ℝ) - α| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at htri
        linarith
      have hnum_abs : |(r.num : ℝ)| ≤ (|α| + 1) * (M : ℝ) := by
        rw [hcast, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos] at hr_abs
        have hM_ge : (r.den : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hdenM
        have hα1_nn : 0 ≤ |α| + 1 := by positivity
        exact le_trans hr_abs (mul_le_mul_of_nonneg_left hM_ge hα1_nn)
      have hceil : (|α| + 1) * (M : ℝ) ≤ (bound : ℝ) := by
        have hle := Int.le_ceil ((|α| + 1) * (M : ℝ))
        have hb : (bound : ℝ) = (⌈(|α| + 1) * (M : ℝ)⌉ : ℝ) + 1 := by
          simp [bound]
        linarith
      have hlo : -(bound : ℝ) ≤ (r.num : ℝ) := by
        linarith [(abs_le.mp (le_trans hnum_abs hceil)).1]
      exact_mod_cast hlo
    · have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
      have hden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) := Nat.one_le_cast.mpr r.pos
      have hinv_le1 : 1 / ((r.den : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hden_pos)]
        nlinarith
      have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
      have hr_abs : |(r : ℝ)| ≤ |α| + 1 := by
        have htri : |(r : ℝ)| - |α| ≤ |(r : ℝ) - α| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at htri
        linarith
      have hnum_abs : |(r.num : ℝ)| ≤ (|α| + 1) * (M : ℝ) := by
        rw [hcast, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos] at hr_abs
        have hM_ge : (r.den : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hdenM
        have hα1_nn : 0 ≤ |α| + 1 := by positivity
        exact le_trans hr_abs (mul_le_mul_of_nonneg_left hM_ge hα1_nn)
      have hceil : (|α| + 1) * (M : ℝ) ≤ (bound : ℝ) := by
        have hle := Int.le_ceil ((|α| + 1) * (M : ℝ))
        have hb : (bound : ℝ) = (⌈(|α| + 1) * (M : ℝ)⌉ : ℝ) + 1 := by
          simp [bound]
        linarith
      have hhi : (r.num : ℝ) ≤ (bound : ℝ) := by
        linarith [(abs_le.mp (le_trans hnum_abs hceil)).2]
      exact_mod_cast hhi
    · simpa using Rat.num_div_den r
  have hdiff_inf :
      ({ r : ℚ | |α - (r : ℝ)| < 1 / ((r.den : ℝ) ^ 2) } \
        { r : ℚ | |α - (r : ℝ)| < 1 / ((r.den : ℝ) ^ 2) ∧ r.den ≤ M }).Infinite :=
    hinf.sdiff hfin_bdd
  rcases hdiff_inf.nonempty with ⟨r, hr_approx, hr_not⟩
  have hgt : M < r.den := by
    by_contra hle
    exact hr_not ⟨hr_approx, not_lt.mp hle⟩
  refine ⟨r.num, r.den, hgt, r.reduced, ?_⟩
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rwa [← hcast]

end DirichletApproximation

/-!
## Part 3: Pell's Equation `x^2 - d * y^2 = 1`
-/

section PellEquation

/-- The Pell quadratic norm `N_d(x, y) = x^2 - d * y^2`. -/
def pellNorm (d x y : ℤ) : ℤ := x ^ 2 - d * y ^ 2

/-- Composition of pairs corresponding to multiplication in `ℤ[√d]`:
`(x1, y1) ⋆ (x2, y2) = (x1 * x2 + d * y1 * y2, x1 * y2 + y1 * x2)`. -/
def pellMul (d : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 + d * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- **Brahmagupta-Fibonacci / Pell Norm Multiplicativity:**
`(x1^2 - d * y1^2) * (x2^2 - d * y2^2) = (x1 * x2 + d * y1 * y2)^2 - d * (x1 * y2 + y1 * x2)^2`. -/
theorem brahmagupta_fibonacci_pellNorm (d : ℤ) (u v : ℤ × ℤ) :
    pellNorm d (pellMul d u v).1 (pellMul d u v).2 =
      pellNorm d u.1 u.2 * pellNorm d v.1 v.2 := by
  simp only [pellNorm, pellMul]
  ring

/-- An integer solution `(x, y)` to Pell's equation `x^2 - d * y^2 = 1`. -/
@[ext]
structure PellSol (d : ℤ) where
  x : ℤ
  y : ℤ
  eq_one : x ^ 2 - d * y ^ 2 = 1

namespace PellSol

/-- Identity solution `(1, 0)`. -/
def one (d : ℤ) : PellSol d :=
  ⟨1, 0, by ring⟩

/-- Product of two Pell solutions via `ℤ[√d]` multiplication. -/
def mul {d : ℤ} (u v : PellSol d) : PellSol d :=
  ⟨u.x * v.x + d * u.y * v.y, u.x * v.y + u.y * v.x, by
    have h := brahmagupta_fibonacci_pellNorm d (u.x, u.y) (v.x, v.y)
    simp only [pellNorm, pellMul] at h
    rw [h, u.eq_one, v.eq_one, mul_one]⟩

/-- Inverse of a Pell solution `(x, y)⁻¹ = (x, -y)`. -/
def inv {d : ℤ} (u : PellSol d) : PellSol d :=
  ⟨u.x, -u.y, by
    have h := u.eq_one
    linarith [show (-u.y) ^ 2 = u.y ^ 2 by ring]⟩

instance instOne (d : ℤ) : One (PellSol d) := ⟨one d⟩
instance instMul (d : ℤ) : Mul (PellSol d) := ⟨mul⟩
instance instInv (d : ℤ) : Inv (PellSol d) := ⟨inv⟩

@[simp] theorem one_x (d : ℤ) : (1 : PellSol d).x = 1 := rfl
@[simp] theorem one_y (d : ℤ) : (1 : PellSol d).y = 0 := rfl
@[simp] theorem mul_x {d : ℤ} (u v : PellSol d) :
    (u * v).x = u.x * v.x + d * u.y * v.y := rfl
@[simp] theorem mul_y {d : ℤ} (u v : PellSol d) :
    (u * v).y = u.x * v.y + u.y * v.x := rfl
@[simp] theorem inv_x {d : ℤ} (u : PellSol d) : (u⁻¹).x = u.x := rfl
@[simp] theorem inv_y {d : ℤ} (u : PellSol d) : (u⁻¹).y = -u.y := rfl

/-- Integer solutions to `x^2 - d * y^2 = 1` form a commutative group. -/
instance instCommGroup (d : ℤ) : CommGroup (PellSol d) where
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_x, inv_x, inv_y, one_x]
      have h := a.eq_one
      linarith
    · simp only [mul_y, inv_x, inv_y, one_y]
      ring
  mul_comm a b := by ext <;> simp <;> ring

/-- Any positive nontrivial solution to `x^2 - d * y^2 = 1` with `d > 0` satisfies `2 ≤ x`. -/
theorem two_le_x_of_pos {d : ℤ} (hd : 0 < d) (u : PellSol d)
    (hx : 0 < u.x) (hy : 0 < u.y) : 2 ≤ u.x := by
  have hsq : u.x ^ 2 = 1 + d * u.y ^ 2 := by linarith [u.eq_one]
  have hge2 : 2 ≤ u.x ^ 2 := by nlinarith
  nlinarith

/-- Nonnegativity and positivity of coordinates along powers `u^n` (`n : ℕ`). -/
theorem pow_coords_pos {d : ℤ} (hd : 0 < d) (u : PellSol d)
    (hx : 0 < u.x) (hy : 0 < u.y) :
    ∀ n : ℕ, 0 < (u ^ n).x ∧ 0 ≤ (u ^ n).y
  | 0 => by simp
  | n + 1 => by
    have ⟨ihx, ihy⟩ := pow_coords_pos hd u hx hy n
    have hdy : 0 ≤ d * (u ^ n).y * u.y := mul_nonneg (mul_nonneg (le_of_lt hd) ihy) (le_of_lt hy)
    rw [pow_succ, mul_x, mul_y]
    constructor <;> nlinarith

/-- For `n ≥ 1`, both coordinates of `u^n` are strictly positive. -/
theorem pow_succ_y_pos {d : ℤ} (hd : 0 < d) (u : PellSol d)
    (hx : 0 < u.x) (hy : 0 < u.y) (n : ℕ) :
    0 < (u ^ (n + 1)).y := by
  have ⟨ihx, ihy⟩ := pow_coords_pos hd u hx hy n
  rw [pow_succ, mul_y]
  nlinarith

/-- The `x`-coordinates of `u^n` are strictly increasing. -/
theorem pow_x_strictMono {d : ℤ} (hd : 0 < d) (u : PellSol d)
    (hx : 0 < u.x) (hy : 0 < u.y) :
    StrictMono (fun n : ℕ => (u ^ n).x) := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  have ⟨ihx, ihy⟩ := pow_coords_pos hd u hx hy n
  have hx2 := two_le_x_of_pos hd u hx hy
  have hdy : 0 ≤ d * (u ^ n).y * u.y := mul_nonneg (mul_nonneg (le_of_lt hd) ihy) (le_of_lt hy)
  rw [pow_succ, mul_x]
  nlinarith

/-- The `y`-coordinates of `u^n` are strictly increasing. -/
theorem pow_y_strictMono {d : ℤ} (hd : 0 < d) (u : PellSol d)
    (hx : 0 < u.x) (hy : 0 < u.y) :
    StrictMono (fun n : ℕ => (u ^ n).y) := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  have ⟨ihx, ihy⟩ := pow_coords_pos hd u hx hy n
  have hx2 := two_le_x_of_pos hd u hx hy
  rw [pow_succ, mul_y]
  nlinarith

end PellSol

/-- **Infinite Positive Solution Family for Pell's Equation:**
If `d > 0` and `x^2 - d * y^2 = 1` has a single positive integer solution `u`,
then it has infinitely many positive integer solutions. -/
theorem pell_infinitely_many_positive_solutions {d : ℤ} (hd : 0 < d) (u : PellSol d)
    (hx : 0 < u.x) (hy : 0 < u.y) :
    Set.Infinite { p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - d * (p.2 : ℤ) ^ 2 = 1 } := by
  let f : ℕ → ℕ × ℕ := fun n => ((u ^ (n + 1)).x.toNat, (u ^ (n + 1)).y.toNat)
  have hf_mem : ∀ n, f n ∈
      { p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - d * (p.2 : ℤ) ^ 2 = 1 } := by
    intro n
    have hxn : 0 < (u ^ (n + 1)).x := (PellSol.pow_coords_pos hd u hx hy (n + 1)).1
    have hyn : 0 < (u ^ (n + 1)).y := PellSol.pow_succ_y_pos hd u hx hy n
    have hxc : ((u ^ (n + 1)).x.toNat : ℤ) = (u ^ (n + 1)).x := Int.toNat_of_nonneg (by omega)
    have hyc : ((u ^ (n + 1)).y.toNat : ℤ) = (u ^ (n + 1)).y := Int.toNat_of_nonneg (by omega)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [f]; omega
    · dsimp only [f]; omega
    · simpa [f, hxc, hyc] using (u ^ (n + 1)).eq_one
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hfst : (u ^ (m + 1)).x.toNat = (u ^ (n + 1)).x.toNat := congrArg Prod.fst hmn
    have hxm : 0 < (u ^ (m + 1)).x := (PellSol.pow_coords_pos hd u hx hy (m + 1)).1
    have hxn : 0 < (u ^ (n + 1)).x := (PellSol.pow_coords_pos hd u hx hy (n + 1)).1
    have heq_x : (u ^ (m + 1)).x = (u ^ (n + 1)).x := by omega
    have hsucc : m + 1 = n + 1 := (PellSol.pow_x_strictMono hd u hx hy).injective heq_x
    omega
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-!
### Non-Vacuity Controls (`d = 2, 3, 5, 7`) and Perfect-Square Obstruction
-/

/-- Minimal positive solution (in `y`) `(3, 2)` for `x^2 - 2 * y^2 = 1`. -/
def pell_d2_fund : PellSol 2 := ⟨3, 2, by norm_num⟩

theorem pell_d2_fund_minimal (u : PellSol 2) (hy : 0 < u.y) : 2 ≤ u.y := by
  by_contra hlt
  have hy1 : u.y = 1 := by omega
  have hsq : u.x ^ 2 = 3 := by
    have h := u.eq_one
    rw [hy1] at h
    linarith
  have h1 : u.x ≤ 1 ∨ 2 ≤ u.x := by omega
  rcases h1 with hle | hge
  · have h2 : u.x ≤ -2 ∨ -1 ≤ u.x := by omega
    rcases h2 with hneg | hmid <;> nlinarith
  · nlinarith

theorem pell_d2_infinite :
    Set.Infinite { p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - 2 * (p.2 : ℤ) ^ 2 = 1 } :=
  pell_infinitely_many_positive_solutions (by norm_num) pell_d2_fund
    (by simp [pell_d2_fund]) (by simp [pell_d2_fund])

/-- Minimal positive solution (in `y`) `(2, 1)` for `x^2 - 3 * y^2 = 1`. -/
def pell_d3_fund : PellSol 3 := ⟨2, 1, by norm_num⟩

theorem pell_d3_fund_minimal (u : PellSol 3) (hx : 0 < u.x) (hy : 0 < u.y) :
    2 ≤ u.x ∧ 1 ≤ u.y := by
  have hy1 : 1 ≤ u.y := by omega
  have hsq : 4 ≤ u.x ^ 2 := by
    have h := u.eq_one
    nlinarith
  have hx2 : 2 ≤ u.x := by nlinarith
  exact ⟨hx2, hy1⟩

theorem pell_d3_infinite :
    Set.Infinite { p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - 3 * (p.2 : ℤ) ^ 2 = 1 } :=
  pell_infinitely_many_positive_solutions (by norm_num) pell_d3_fund
    (by simp [pell_d3_fund]) (by simp [pell_d3_fund])

/-- Minimal positive solution (in `y`) `(9, 4)` for `x^2 - 5 * y^2 = 1`. -/
def pell_d5_fund : PellSol 5 := ⟨9, 4, by norm_num⟩

theorem pell_d5_fund_minimal (u : PellSol 5) (hy : 0 < u.y) : 4 ≤ u.y := by
  by_contra hlt
  have hcases : u.y = 1 ∨ u.y = 2 ∨ u.y = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · have hsq : u.x ^ 2 = 6 := by have h := u.eq_one; rw [h1] at h; linarith
    have hsplit : u.x ≤ -3 ∨ (-2 ≤ u.x ∧ u.x ≤ 2) ∨ 3 ≤ u.x := by omega
    rcases hsplit with h | ⟨hlo, hhi⟩ | h <;> nlinarith
  · have hsq : u.x ^ 2 = 21 := by have h := u.eq_one; rw [h2] at h; linarith
    have hsplit : u.x ≤ -5 ∨ (-4 ≤ u.x ∧ u.x ≤ 4) ∨ 5 ≤ u.x := by omega
    rcases hsplit with h | ⟨hlo, hhi⟩ | h <;> nlinarith
  · have hsq : u.x ^ 2 = 46 := by have h := u.eq_one; rw [h3] at h; linarith
    have hsplit : u.x ≤ -7 ∨ (-6 ≤ u.x ∧ u.x ≤ 6) ∨ 7 ≤ u.x := by omega
    rcases hsplit with h | ⟨hlo, hhi⟩ | h <;> nlinarith

theorem pell_d5_infinite :
    Set.Infinite { p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - 5 * (p.2 : ℤ) ^ 2 = 1 } :=
  pell_infinitely_many_positive_solutions (by norm_num) pell_d5_fund
    (by simp [pell_d5_fund]) (by simp [pell_d5_fund])

/-- Minimal positive solution (in `y`) `(8, 3)` for `x^2 - 7 * y^2 = 1`. -/
def pell_d7_fund : PellSol 7 := ⟨8, 3, by norm_num⟩

theorem pell_d7_fund_minimal (u : PellSol 7) (hy : 0 < u.y) : 3 ≤ u.y := by
  by_contra hlt
  have hcases : u.y = 1 ∨ u.y = 2 := by omega
  rcases hcases with h1 | h2
  · have hsq : u.x ^ 2 = 8 := by have h := u.eq_one; rw [h1] at h; linarith
    have hsplit : u.x ≤ -3 ∨ (-2 ≤ u.x ∧ u.x ≤ 2) ∨ 3 ≤ u.x := by omega
    rcases hsplit with h | ⟨hlo, hhi⟩ | h <;> nlinarith
  · have hsq : u.x ^ 2 = 29 := by have h := u.eq_one; rw [h2] at h; linarith
    have hsplit : u.x ≤ -6 ∨ (-5 ≤ u.x ∧ u.x ≤ 5) ∨ 6 ≤ u.x := by omega
    rcases hsplit with h | ⟨hlo, hhi⟩ | h <;> nlinarith

theorem pell_d7_infinite :
    Set.Infinite { p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - 7 * (p.2 : ℤ) ^ 2 = 1 } :=
  pell_infinitely_many_positive_solutions (by norm_num) pell_d7_fund
    (by simp [pell_d7_fund]) (by simp [pell_d7_fund])

/-- **Perfect-Square Obstruction:**
If `d = k^2` with `k ≠ 0`, then `x^2 - d * y^2 = 1` has no solution with `y > 0`. -/
theorem pell_no_positive_solution_of_sq {k : ℤ} (hk : k ≠ 0) (x y : ℤ) (hy : 0 < y) :
    x ^ 2 - k ^ 2 * y ^ 2 ≠ 1 := by
  intro heq
  set m : ℤ := |k| * y
  have hm_pos : 1 ≤ m := by
    have hk_abs : 1 ≤ |k| := Int.one_le_abs hk
    nlinarith
  have hsq : x ^ 2 = m ^ 2 + 1 := by
    have hmsq : m ^ 2 = k ^ 2 * y ^ 2 := by
      simp only [m, mul_pow, sq_abs]
    linarith
  have hx_abs_sq : |x| ^ 2 = m ^ 2 + 1 := by
    simpa [sq_abs] using hsq
  have hle : |x| ≤ m ∨ m + 1 ≤ |x| := by omega
  rcases hle with h1 | h2
  · have : |x| ^ 2 ≤ m ^ 2 := by nlinarith [abs_nonneg x]
    linarith
  · have : (m + 1) ^ 2 ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
    nlinarith

end PellEquation

end ContinuedFractionsPellCore

