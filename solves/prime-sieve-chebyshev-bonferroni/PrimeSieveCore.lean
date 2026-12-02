import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Explicit prime-number and elementary sieve inequalities

The primorial (via Mathlib) and the central binomial coefficient give Chebyshev's
upper bound for `θ(n)` and explicit Chebyshev lower bounds for `π(2n)` at even
arguments. Finite inclusion–exclusion gives Legendre's exact sifting identity and
two-sided Bonferroni (truncated inclusion–exclusion) bounds—the truncation step
underlying Brun's pure sieve—for counts of integers surviving a sieve on a
translated interval.
-/

namespace PrimeSieveCore

open Finset

section Primorial

theorem central_choose_le (n : ℕ) : (2 * n).choose n ≤ 4 ^ n :=
  Nat.centralBinom_le_four_pow n

theorem central_choose_lt {n : ℕ} (hn : 1 ≤ n) : (2 * n).choose n < 4 ^ n :=
  Nat.centralBinom_lt_four_pow (by omega)

theorem odd_middle_choose_le (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m :=
  Nat.choose_middle_le_pow m

private theorem prime_interval_prod_dvd {a b c : ℕ} (ha : a ≤ c) (hb : b - a ≤ c) :
    (∏ p ∈ (Ioc c b).filter Nat.Prime, p) ∣ b.choose a := by
  refine prod_primes_dvd _ (fun _ h ↦ (mem_filter.mp h).2.prime) ?_
  intro p hp
  obtain ⟨h, hprime⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp h
  exact hprime.dvd_choose (ha.trans_lt hl) (hb.trans_lt hl) hu

theorem prime_prod_dvd_central_choose (n : ℕ) :
    (∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p) ∣ (2 * n).choose n :=
  prime_interval_prod_dvd le_rfl (by omega)

theorem prime_prod_dvd_odd_choose (m : ℕ) :
    (∏ p ∈ (Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣ (2 * m + 1).choose m :=
  prime_interval_prod_dvd (by omega) (by omega)

theorem primes_Icc_eq_primesLE (n : ℕ) : (Icc 1 n).filter Nat.Prime = n.primesLE := by
  ext p
  simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

/-- Erdős's primorial estimate in closed-interval notation (restated from Mathlib). -/
theorem prime_prod_le_four_pow (n : ℕ) : (∏ p ∈ (Icc 1 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  rw [primes_Icc_eq_primesLE, ← primorial_eq_prod_primesLE]
  exact primorial_le_four_pow n

theorem prime_prod_lt_four_pow {n : ℕ} (hn : 1 ≤ n) :
    (∏ p ∈ (Icc 1 n).filter Nat.Prime, p) < 4 ^ n := by
  rw [primes_Icc_eq_primesLE, ← primorial_eq_prod_primesLE]
  exact primorial_lt_four_pow n (by omega)

/-- Chebyshev's first function at a natural argument. -/
noncomputable def theta (n : ℕ) : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p

theorem theta_eq_log_primorial (n : ℕ) : theta n = Real.log (primorial n) := by
  rw [theta, primes_Icc_eq_primesLE, primorial_eq_prod_primesLE, Nat.cast_prod, Real.log_prod]
  exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero

theorem theta_lt {n : ℕ} (hn : 1 ≤ n) : theta n < n * Real.log 4 := by
  rw [theta_eq_log_primorial, ← Real.log_pow]
  apply Real.log_lt_log (Nat.cast_pos.mpr (primorial_pos n))
  exact_mod_cast primorial_lt_four_pow n (by omega)

theorem theta_le (n : ℕ) : theta n ≤ n * Real.log 4 := by
  cases n with
  | zero => simp [theta_eq_log_primorial]
  | succ n => exact (theta_lt (by omega)).le

end Primorial

section Valuation

/-- The number of primes in the closed interval from one to `n`. -/
def primeCount (n : ℕ) : ℕ := ((Icc 1 n).filter Nat.Prime).card

theorem primeCount_eq_primeCounting (n : ℕ) : primeCount n = Nat.primeCounting n := by
  rw [primeCount, primes_Icc_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

private theorem double_div_eq (n : ℕ) {d : ℕ} (hd : 0 < d) :
    2 * n / d = 2 * (n / d) + if d ≤ n % d + n % d then 1 else 0 := by
  rw [two_mul, Nat.add_div hd, two_mul]

theorem legendre_summand_le_one (n : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    2 * n / p ^ k - 2 * (n / p ^ k) ≤ 1 := by
  rw [double_div_eq n (pow_pos hp.pos _)]
  split <;> omega

theorem legendre_summand_eq_zero {n p k : ℕ} (h : 2 * n < p ^ k) :
    2 * n / p ^ k - 2 * (n / p ^ k) = 0 := by
  simp [Nat.div_eq_of_lt h]

/-- Legendre's factorial formula, with any exclusive `Ico` upper bound `b > Nat.log p (2 * n)`. -/
theorem padicValNat_central_choose {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    padicValNat p ((2 * n).choose n) =
      ∑ k ∈ Ico 1 b, (2 * n / p ^ k - 2 * (n / p ^ k)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : n ≤ 2 * n := by omega
  have hsmall : Nat.log p n < b := (Nat.log_mono_right hn).trans_lt hb
  rw [Nat.choose_eq_factorial_div_factorial hn, padicValNat.div_of_dvd
    (Nat.factorial_mul_factorial_dvd_factorial hn), show 2 * n - n = n by omega,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    padicValNat_factorial hb, padicValNat_factorial hsmall, ← two_mul, mul_sum,
    sum_tsub_distrib]
  intro k _
  rw [double_div_eq n (pow_pos hp.pos _)]
  omega

/-- With the canonical cutoff the sum ends at the largest relevant exponent. -/
theorem padicValNat_central_choose_eq_sum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p ((2 * n).choose n) =
      ∑ k ∈ Ico 1 (Nat.log p (2 * n) + 1), (2 * n / p ^ k - 2 * (n / p ^ k)) :=
  padicValNat_central_choose hp (Nat.lt_succ_self _)

theorem prime_pow_padicValNat_central_choose_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    p ^ padicValNat p ((2 * n).choose n) ≤ 2 * n := by
  rw [← Nat.factorization_def _ hp]
  exact Nat.pow_factorization_choose_le (by omega)

theorem central_choose_le_pow_primeCount (n : ℕ) :
    (2 * n).choose n ≤ (2 * n) ^ primeCount (2 * n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · decide
  let f := fun p ↦ p ^ ((2 * n).choose n).factorization p
  have hprod : ∏ p ∈ (2 * n).primesLE, f p = (2 * n).choose n := by
    rw [Nat.primesLE_eq_filter_range, prod_filter]
    convert Nat.prod_pow_factorization_choose (2 * n) n (by omega) using 1
    apply prod_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [hp, f, Nat.factorization_eq_zero_of_not_prime]
  calc
    (2 * n).choose n = ∏ p ∈ (2 * n).primesLE, f p := hprod.symm
    _ ≤ ∏ _p ∈ (2 * n).primesLE, 2 * n :=
      prod_le_prod fun _ _ ↦ Nat.pow_factorization_choose_le (by omega)
    _ = _ := by simp [primeCount, primes_Icc_eq_primesLE]

theorem two_pow_le_central_choose (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  change 2 ^ n ≤ n.centralBinom
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n + 1 by omega)
    rw [Nat.succ_mul_centralBinom_succ]
    calc
      (n + 1) * (2 ^ n * 2) = (2 * (n + 1)) * 2 ^ n := by ring
      _ ≤ (2 * (2 * n + 1)) * n.centralBinom := by gcongr; omega

theorem four_pow_le_mul_central_choose (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * (2 * n).choose n :=
  Nat.four_pow_le_two_mul_add_one_mul_centralBinom n

private theorem log_two_mul_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log (2 * (n : ℝ)) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < 2 * n by omega)

theorem chebyshev_lower {n : ℕ} (hn : 1 ≤ n) :
    n * Real.log 2 / Real.log (2 * n) ≤ primeCount (2 * n) := by
  apply (div_le_iff₀ (log_two_mul_pos hn)).mpr
  rw [← Real.log_pow, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (two_pow_le_central_choose n).trans (central_choose_le_pow_primeCount n)

/-- Chebyshev lower bound with asymptotic constant `Real.log 4` (stronger than
`chebyshev_lower` for `n ≥ 3`). -/
theorem chebyshev_lower_sharp {n : ℕ} (hn : 1 ≤ n) :
    (n * Real.log 4 - Real.log (2 * n + 1)) / Real.log (2 * n) ≤ primeCount (2 * n) := by
  apply (div_le_iff₀ (log_two_mul_pos hn)).mpr
  rw [sub_le_iff_le_add', ← Real.log_pow, ← Real.log_pow, ← Real.log_mul (by positivity)
    (pow_ne_zero _ (by positivity))]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (four_pow_le_mul_central_choose n).trans
    (Nat.mul_le_mul_left _ (central_choose_le_pow_primeCount n))

end Valuation

section Sieve

/-- Alternating Pascal sums telescope, including when the cutoff exceeds the row. -/
theorem alternating_choose_sum {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * t.choose j =
      (-1 : ℤ) ^ k * (t - 1).choose k := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  exact Int.alternating_sum_range_choose_eq_choose

/-- Subsets of at most `k` sieving primes. -/
def sieveSubsets (P : Finset ℕ) (k : ℕ) := P.powerset.filter (fun D ↦ D.card ≤ k)

/-- The signed contribution of one subset of sieving primes at `m`. -/
def sieveWeight (D : Finset ℕ) (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ D.card * (if (∏ p ∈ D, p) ∣ m then 1 else 0)

/-- Indicator of coprimality to the product of the sieving primes. -/
def siftIndicator (P : Finset ℕ) (m : ℕ) : ℤ :=
  if (∏ p ∈ P, p).Coprime m then 1 else 0

private theorem siftIndicator_eq (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (m : ℕ) :
    siftIndicator P m = if P.filter (· ∣ m) = ∅ then 1 else 0 := by
  have h : (∏ p ∈ P, p).Coprime m ↔ P.filter (· ∣ m) = ∅ := by
    rw [Nat.coprime_prod_left_iff, filter_eq_empty_iff]
    exact forall₂_congr fun p hp ↦ (hP p hp).coprime_iff_not_dvd
  simp only [siftIndicator, h]

/-- A squarefree product divides exactly when all its prime factors divide. -/
theorem prime_prod_dvd_iff {D : Finset ℕ} (hD : ∀ p ∈ D, Nat.Prime p) (m : ℕ) :
    (∏ p ∈ D, p) ∣ m ↔ ∀ p ∈ D, p ∣ m :=
  ⟨fun h _ hp ↦ (dvd_prod_of_mem id hp).trans h,
    prod_primes_dvd _ (fun p hp ↦ (hD p hp).prime)⟩

private theorem restrict_sieve_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (m : ℕ)
    (q : Finset ℕ → Prop) [DecidablePred q] :
    ∑ D ∈ P.powerset.filter q, sieveWeight D m =
      ∑ D ∈ (P.filter (· ∣ m)).powerset.filter q, (-1 : ℤ) ^ D.card := by
  simp only [sieveWeight, mul_ite, mul_one, mul_zero, ← sum_filter]
  apply sum_congr _ fun _ _ ↦ rfl
  ext D
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨hDP, hq⟩, hd⟩
    have h := (prime_prod_dvd_iff (fun p hp ↦ hP p (hDP hp)) m).mp hd
    exact ⟨fun p hp ↦ mem_filter.mpr ⟨hDP hp, h p hp⟩, hq⟩
  · rintro ⟨hD, hq⟩
    have hDP : D ⊆ P := hD.trans (filter_subset _ _)
    exact ⟨⟨hDP, hq⟩, (prime_prod_dvd_iff (fun p hp ↦ hP p (hDP hp)) m).mpr
      (fun p hp ↦ (mem_filter.mp (hD hp)).2)⟩

theorem legendre_indicator (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (m : ℕ) :
    siftIndicator P m = ∑ D ∈ P.powerset, sieveWeight D m := by
  have h := restrict_sieve_sum P hP m (fun _ ↦ True)
  simpa [sum_powerset_neg_one_pow_card, siftIndicator_eq P hP m] using h.symm

private theorem sum_sieveSubsets (Q : Finset ℕ) (k : ℕ) :
    ∑ D ∈ sieveSubsets Q k, (-1 : ℤ) ^ D.card =
      ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * Q.card.choose j := by
  have hmap (D : Finset ℕ) (hD : D ∈ sieveSubsets Q k) : D.card ∈ range (k + 1) :=
    mem_range_succ_iff.mpr (mem_filter.mp hD).2
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun j hj ↦ ?_
  have hf : (sieveSubsets Q k).filter (fun D ↦ D.card = j) = Q.powersetCard j := by
    ext D
    simp only [sieveSubsets, mem_filter, mem_powerset, mem_powersetCard]
    have := mem_range_succ_iff.mp hj
    grind
  rw [hf]
  calc
    _ = ∑ _D ∈ Q.powersetCard j, (-1 : ℤ) ^ j :=
      sum_congr rfl fun D hD ↦ congrArg _ (mem_powersetCard.mp hD).2
    _ = _ := by simp [mul_comm]

/-- At a point hit by at least one prime, the truncated sieve is a single signed
binomial coefficient. At a surviving point only the empty subset contributes. -/
theorem truncated_indicator_eq (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (m k : ℕ) :
    ∑ D ∈ sieveSubsets P k, sieveWeight D m =
      if P.filter (· ∣ m) = ∅ then 1
      else (-1 : ℤ) ^ k * ((P.filter (· ∣ m)).card - 1).choose k := by
  rw [sieveSubsets, restrict_sieve_sum P hP]
  by_cases h : P.filter (· ∣ m) = ∅
  · simp [h, filter_singleton]
  · rw [ite_eq_right h, ← sieveSubsets, sum_sieveSubsets]
    exact alternating_choose_sum (card_pos.mpr (nonempty_iff_ne_empty.mpr h)) k

/-- Even-cutoff Bonferroni (truncated inclusion–exclusion) upper indicator bound,
the truncation step underlying Brun's pure sieve. -/
theorem brun_indicator_upper (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (m r : ℕ) :
    siftIndicator P m ≤ ∑ D ∈ sieveSubsets P (2 * r), sieveWeight D m := by
  rw [truncated_indicator_eq P hP, siftIndicator_eq P hP]
  split <;> simp [pow_mul]

/-- Odd-cutoff Bonferroni (truncated inclusion–exclusion) lower indicator bound,
the truncation step underlying Brun's pure sieve. -/
theorem brun_indicator_lower (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (m r : ℕ) :
    ∑ D ∈ sieveSubsets P (2 * r + 1), sieveWeight D m ≤ siftIndicator P m := by
  rw [truncated_indicator_eq P hP, siftIndicator_eq P hP]
  split <;> simp [pow_succ, pow_mul]

/-- Signed divisibility weight for an arbitrary integer, including zero. -/
def intSieveWeight (D : Finset ℕ) (z : ℤ) : ℤ :=
  (-1 : ℤ) ^ D.card * (if (∏ p ∈ D, (p : ℤ)) ∣ z then 1 else 0)

theorem intSieveWeight_eq (D : Finset ℕ) (z : ℤ) :
    intSieveWeight D z = sieveWeight D z.natAbs := by
  rw [intSieveWeight, sieveWeight, ← Nat.cast_prod]
  simp only [Int.natCast_dvd]

theorem legendre_indicator_int (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (z : ℤ) :
    siftIndicator P z.natAbs = ∑ D ∈ P.powerset, intSieveWeight D z := by
  simpa only [intSieveWeight_eq] using legendre_indicator P hP z.natAbs

theorem brun_indicator_int (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (z : ℤ) (r : ℕ) :
    (∑ D ∈ sieveSubsets P (2 * r + 1), intSieveWeight D z) ≤ siftIndicator P z.natAbs ∧
      siftIndicator P z.natAbs ≤ ∑ D ∈ sieveSubsets P (2 * r), intSieveWeight D z := by
  simpa only [intSieveWeight_eq] using
    And.intro (brun_indicator_lower P hP z.natAbs r) (brun_indicator_upper P hP z.natAbs r)

/-- Number of multiples of `d` in the interval `(a, a + N]`. -/
def multCount (a N d : ℕ) : ℕ := ((Ioc a (a + N)).filter (fun m ↦ d ∣ m)).card

theorem multCount_zero (N d : ℕ) : multCount 0 N d = N / d := by
  simpa [multCount] using Nat.Ioc_filter_dvd_card_eq_div N d

/-- Counting on adjacent intervals gives an exact difference of floors. -/
theorem multCount_add_div (a N d : ℕ) : multCount a N d + a / d = (a + N) / d := by
  have h := sum_Ioc_consecutive (fun m ↦ if d ∣ m then (1 : ℕ) else 0)
    (Nat.zero_le a) (Nat.le_add_right a N)
  simpa only [sum_boole, Nat.cast_id, Nat.Ioc_filter_dvd_card_eq_div, multCount, add_comm] using h

theorem multCount_bounds (a N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    N / d ≤ multCount a N d ∧ multCount a N d ≤ N / d + 1 := by
  have h := multCount_add_div a N d
  rw [Nat.add_div hd] at h
  split at h <;> omega

/-- The endpoint residues control the error, including for intervals shorter than `d`. -/
theorem abs_multCount_sub_le_one (a N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |(multCount a N d : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have h := multCount_add_div a N d
  have hres : multCount a N d * d + (a + N) % d = N + a % d := by
    have hmul := congrArg (· * d) h
    rw [add_mul] at hmul
    have ha := Nat.div_add_mod a d
    have hb := Nat.div_add_mod (a + N) d
    rw [mul_comm d] at ha hb
    omega
  have hreal : (multCount a N d : ℝ) * d + ((a + N) % d : ℕ) = N + (a % d : ℕ) := by
    exact_mod_cast hres
  have ha : ((a % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt a hd
  have hb : (((a + N) % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt (a + N) hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_div' (ne_of_gt hd'), abs_div, abs_of_pos hd', div_le_iff₀ hd', abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a % d),
    Nat.cast_nonneg (α := ℝ) ((a + N) % d)]

/-- Number of elements of `(a, a + N]` coprime to the product of `P`. -/
def siftCount (P : Finset ℕ) (a N : ℕ) : ℕ :=
  ((Ioc a (a + N)).filter (fun m ↦ (∏ p ∈ P, p).Coprime m)).card

theorem sum_siftIndicator (P : Finset ℕ) (a N : ℕ) :
    ∑ m ∈ Ioc a (a + N), siftIndicator P m = (siftCount P a N : ℤ) := by
  simp [siftIndicator, siftCount]

/-- Exchange the interval sum with any finite family of sieve terms. -/
theorem sum_sieveWeight (S : Finset (Finset ℕ)) (a N : ℕ) :
    ∑ m ∈ Ioc a (a + N), ∑ D ∈ S, sieveWeight D m =
      ∑ D ∈ S, (-1 : ℤ) ^ D.card * multCount a N (∏ p ∈ D, p) := by
  rw [sum_comm]
  simp only [sieveWeight, ← mul_sum, sum_boole, multCount]

theorem legendre_siftCount (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a N : ℕ) :
    (siftCount P a N : ℤ) =
      ∑ D ∈ P.powerset, (-1 : ℤ) ^ D.card * multCount a N (∏ p ∈ D, p) := by
  simp_rw [← sum_siftIndicator, legendre_indicator P hP, sum_sieveWeight]

theorem legendre_siftCount_Icc (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    ((((Icc 1 N).filter (fun m ↦ (∏ p ∈ P, p).Coprime m)).card : ℕ) : ℤ) =
      ∑ D ∈ P.powerset, (-1 : ℤ) ^ D.card * ((N / ∏ p ∈ D, p : ℕ) : ℤ) := by
  have hI : Ioc 0 N = Icc 1 N := by ext m; simp only [mem_Ioc, mem_Icc, Nat.succ_le_iff]
  simpa only [siftCount, zero_add, hI, multCount_zero] using legendre_siftCount P hP 0 N

theorem brun_siftCount_upper (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a N r : ℕ) :
    (siftCount P a N : ℤ) ≤
      ∑ D ∈ sieveSubsets P (2 * r), (-1 : ℤ) ^ D.card * multCount a N (∏ p ∈ D, p) := by
  rw [← sum_siftIndicator, ← sum_sieveWeight]
  exact sum_le_sum fun m _ ↦ brun_indicator_upper P hP m r

theorem brun_siftCount_lower (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a N r : ℕ) :
    (∑ D ∈ sieveSubsets P (2 * r + 1), (-1 : ℤ) ^ D.card * multCount a N (∏ p ∈ D, p)) ≤
      siftCount P a N := by
  rw [← sum_siftIndicator, ← sum_sieveWeight]
  exact sum_le_sum fun m _ ↦ brun_indicator_lower P hP m r

/-- Replacing each divisibility count by its density incurs at most one unit of
absolute error per subset. This estimate also applies to incomplete families. -/
theorem sieve_remainder_le (S : Finset (Finset ℕ)) (a N : ℕ)
    (hS : ∀ D ∈ S, 0 < ∏ p ∈ D, p) :
    |(∑ D ∈ S, (-1 : ℝ) ^ D.card * multCount a N (∏ p ∈ D, p)) -
      N * (∑ D ∈ S, (-1 : ℝ) ^ D.card / (∏ p ∈ D, (p : ℝ)))| ≤ S.card := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun D hD ↦ ?_
      rw [← Nat.cast_prod, mul_div_assoc', mul_comm (N : ℝ), mul_div_assoc, ← mul_sub, abs_mul,
        abs_neg_one_pow, one_mul]
      exact abs_multCount_sub_le_one a N (hS D hD)
    _ = _ := by simp

private theorem sieveSubsets_prod_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {k : ℕ} (D : Finset ℕ) (hD : D ∈ sieveSubsets P k) : 0 < ∏ p ∈ D, p :=
  prod_pos fun p hp ↦ (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)).pos

/-- Even truncation gives the Bonferroni (truncated inclusion–exclusion) upper bound
with an explicit per-subset interval error (the truncation step behind Brun's pure sieve). -/
theorem brun_siftCount_upper_real (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a N r : ℕ) :
    (siftCount P a N : ℝ) ≤
      N * (∑ D ∈ sieveSubsets P (2 * r), (-1 : ℝ) ^ D.card / (∏ p ∈ D, (p : ℝ))) +
        (sieveSubsets P (2 * r)).card := by
  have h := (abs_le.mp (sieve_remainder_le (sieveSubsets P (2 * r)) a N
    (sieveSubsets_prod_pos hP))).2
  apply le_trans _ (sub_le_iff_le_add'.mp h)
  exact_mod_cast brun_siftCount_upper P hP a N r

/-- Odd truncation gives the corresponding Bonferroni (truncated inclusion–exclusion)
lower bound with the same per-subset error (the truncation step behind Brun's pure sieve). -/
theorem brun_siftCount_lower_real (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a N r : ℕ) :
    N * (∑ D ∈ sieveSubsets P (2 * r + 1), (-1 : ℝ) ^ D.card / (∏ p ∈ D, (p : ℝ))) -
        (sieveSubsets P (2 * r + 1)).card ≤ (siftCount P a N : ℝ) := by
  have h := (abs_le.mp (sieve_remainder_le (sieveSubsets P (2 * r + 1)) a N
    (sieveSubsets_prod_pos hP))).1
  calc
    _ ≤ ∑ D ∈ sieveSubsets P (2 * r + 1), (-1 : ℝ) ^ D.card * multCount a N (∏ p ∈ D, p) := by
      linarith only [h]
    _ ≤ _ := by exact_mod_cast brun_siftCount_lower P hP a N r

end Sieve

end PrimeSieveCore
