import Mathlib.Analysis.MeanInequalities

/-!
# Finite rearrangement, mean, and norm inequalities

Finite-sum classical inequalities over `Fin n → ℝ`, verified on Lean `v4.35.0`
with Mathlib (`Mathlib.Analysis.MeanInequalities`) and standard axioms
`[propext, Classical.choice, Quot.sound]` only.

## Scope and provenance
- **Self-contained proofs:** inversion-descent rearrangement inequality
  (`inversions_swap_lt`, `rearrangement_swap_step`, `rearrangement_le`,
  `rearrangement_ge`, `rearrangement_inequality`), Chebyshev's sum inequality
  (`chebyshev_sum_monotone`, `chebyshev_sum_antitone`), HM–GM via reciprocals
  (`hm_le_gm`, `hm_eq_gm_iff`), `variance_identity`, AM–QM (`am_le_qm`,
  `am_eq_qm_iff`), and Lagrange's identity / Cauchy–Schwarz with the
  linear-dependence equality criterion (`lagrange_identity`,
  `cauchy_schwarz_sq`, `cauchy_schwarz_sq_eq_iff`).
- **Thin Mathlib wrappers:** `log_le_sub_one`, `log_eq_sub_one_iff`,
  `gm_le_am`, `gm_eq_am_iff`, `young_inequality`, `young_inequality_eq_iff`,
  `discrete_holder`, and `discrete_minkowski` wrap the corresponding
  `Mathlib.Analysis.MeanInequalities` theorems under uniform `Fin n → ℝ`
  signatures.
-/

set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace AnalyticInequalitiesCore

noncomputable section

open scoped BigOperators
open Finset

/-! ## Rearrangement and Chebyshev -/

/-- Count each inverted pair of positions once, at its smaller position. -/
def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then 1 else 0

private def others {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  (univ.erase i).erase j

private theorem sum_split_two {n : ℕ} {M : Type*} [AddCommMonoid M]
    {i j : Fin n} (h : i ≠ j) (f : Fin n → M) :
    ∑ k, f k = (∑ k ∈ others i j, f k) + f j + f i := by
  unfold others
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨h.symm, mem_univ _⟩),
    sum_erase_add _ _ (mem_univ i)]

/-- Separate the pairs meeting neither, one, or both of the two positions. -/
private theorem double_sum_split {n : ℕ} {i j : Fin n} (h : i ≠ j) (f : Fin n → Fin n → ℕ) :
    ∑ k, ∑ l, f k l =
      (∑ k ∈ others i j, ∑ l ∈ others i j, f k l) +
      (∑ k ∈ others i j, (f k j + f k i + f j k + f i k)) +
      (f j j + f j i + f i j + f i i) := by
  rw [sum_split_two h (fun k => ∑ l, f k l)]
  simp only [sum_split_two h, sum_add_distrib]
  ac_rfl

private theorem swap_fixed {n : ℕ} {i j k : Fin n} (hk : k ∈ others i j) :
    Equiv.swap i j k = k := by
  obtain ⟨hkj, hki, _⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ univ by simpa [others] using hk)
  exact Equiv.swap_apply_of_ne_of_ne hki hkj

theorem inversions_swap_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hinv : σ j < σ i) : inversions (σ * Equiv.swap i j) < inversions σ := by
  let f (τ : Equiv.Perm (Fin n)) (k l : Fin n) : ℕ := if k < l ∧ τ l < τ k then 1 else 0
  let τ := σ * Equiv.swap i j
  change ∑ k, ∑ l, f τ k l < ∑ k, ∑ l, f σ k l
  rw [double_sum_split hij.ne (f τ), double_sum_split hij.ne (f σ)]
  have outside : (∑ k ∈ others i j, ∑ l ∈ others i j, f τ k l) =
      ∑ k ∈ others i j, ∑ l ∈ others i j, f σ k l := by
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    simp only [f, τ, Equiv.Perm.mul_apply, swap_fixed hk, swap_fixed hl]
  -- For a third position, compare the four ordered pairs it forms with i and j.
  have cross := sum_le_sum (s := others i j) (f := fun k => f τ k j + f τ k i + f τ j k + f τ i k)
      (g := fun k => f σ k j + f σ k i + f σ j k + f σ i k) (by
    intro k hk
    simp only [f, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      swap_fixed hk]
    rcases lt_trichotomy k i with h | rfl | h <;>
      rcases lt_trichotomy k j with h' | rfl | h' <;>
      simp_all <;> split_ifs <;> omega)
  apply add_lt_add_of_le_of_lt (add_le_add outside.le cross)
  simp [f, τ, hij, hinv, hij.not_gt, hinv.not_gt]

/-- Correcting an inverted pair decreases its inversion count and improves its dot product. -/
theorem rearrangement_swap_step {n : ℕ} {a b : Fin n → ℝ} (ha : Monotone a) (hb : Monotone b)
    (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i < j) (hinv : σ j < σ i) :
    inversions (σ * Equiv.swap i j) < inversions σ ∧
    ∑ k, a k * b (σ k) ≤ ∑ k, a k * b ((σ * Equiv.swap i j) k) := by
  refine ⟨inversions_swap_lt σ hij hinv, ?_⟩
  rw [sum_split_two hij.ne, sum_split_two hij.ne (fun k => a k * b ((σ * Equiv.swap i j) k))]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have he : (∑ k ∈ others i j, a k * b (σ (Equiv.swap i j k))) =
      ∑ k ∈ others i j, a k * b (σ k) :=
    sum_congr rfl fun k hk => by rw [swap_fixed hk]
  rw [he]
  linarith [mul_nonneg (sub_nonneg.mpr (ha hij.le)) (sub_nonneg.mpr (hb hinv.le))]

theorem rearrangement_le {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, a i * b (σ i) ≤ ∑ i : Fin n, a i * b i := by
  induction m : inversions σ using Nat.strong_induction_on generalizing σ with
  | h m ih =>
    by_cases h : ∃ i j, i < j ∧ σ j < σ i
    · obtain ⟨i, j, hij, hinv⟩ := h
      obtain ⟨hlt, hle⟩ := rearrangement_swap_step ha hb σ hij hinv
      exact hle.trans (ih _ (m ▸ hlt) _ rfl)
    · have hs : StrictMono σ := fun i j hij =>
        lt_of_le_of_ne (le_of_not_gt fun hh => h ⟨i, j, hij, hh⟩) (σ.injective.ne hij.ne)
      simp only [hs.apply_eq, le_refl]

theorem rearrangement_ge {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, a i * b (Fin.rev i) ≤ ∑ i : Fin n, a i * b (σ i) := by
  have hm : Monotone (fun i : Fin n => -b i.rev) :=
    fun _ _ hij => neg_le_neg (hb (Fin.rev_le_rev.mpr hij))
  simpa [Fin.revPerm, mul_neg] using rearrangement_le ha hm (σ.trans Fin.revPerm)

/-- Two-sided rearrangement inequality: reversed pairing ≤ arbitrary permutation ≤ identity pairing. -/
theorem rearrangement_inequality {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, a i * b (Fin.rev i) ≤ ∑ i : Fin n, a i * b (σ i) ∧
    ∑ i : Fin n, a i * b (σ i) ≤ ∑ i : Fin n, a i * b i :=
  ⟨rearrangement_ge ha hb σ, rearrangement_le ha hb σ⟩

/-- Chebyshev's sum inequality for two monotone sequences over `Fin n`. -/
theorem chebyshev_sum_monotone {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Monotone b) :
    (∑ i : Fin n, a i) * (∑ i : Fin n, b i) ≤ (n : ℝ) * ∑ i : Fin n, a i * b i := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ = ∑ i, ∑ t, a i * b (i + t) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
        exact congrArg (a i * ·) (Equiv.sum_comp (Equiv.addLeft i) b).symm
      _ = ∑ t, ∑ i, a i * b (i + t) := sum_comm
      _ ≤ ∑ _t : Fin (n + 1), ∑ i, a i * b i :=
        sum_le_sum fun t _ => rearrangement_le ha hb (Equiv.addRight t)
      _ = _ := by simp

/-- Chebyshev's sum inequality for a monotone and an antitone sequence over `Fin n`. -/
theorem chebyshev_sum_antitone {n : ℕ} {a b : Fin n → ℝ}
    (ha : Monotone a) (hb : Antitone b) :
    (n : ℝ) * ∑ i : Fin n, a i * b i ≤ (∑ i : Fin n, a i) * (∑ i : Fin n, b i) := by
  simpa [mul_neg] using chebyshev_sum_monotone ha (fun _ _ hij => neg_le_neg (hb hij))

/-! ## Harmonic, geometric, arithmetic, and quadratic means -/

/-- Harmonic mean of `a : Fin n → ℝ` (returns `0` at `n = 0` by Lean's division convention;
mean inequalities below require `0 < n` and strictly positive entries). -/
def harmonicMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ∑ i, (a i)⁻¹

/-- Geometric mean of `a : Fin n → ℝ` (intended for `0 < n` and strictly positive entries). -/
def geometricMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∏ i, a i) ^ (n : ℝ)⁻¹

/-- Arithmetic mean of `a : Fin n → ℝ` (returns `0` at `n = 0` by Lean's division convention). -/
def arithmeticMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ i, a i) / (n : ℝ)

/-- Quadratic (root-mean-square) mean of `a : Fin n → ℝ` (returns `0` at `n = 0`). -/
def quadraticMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i, a i ^ 2) / (n : ℝ))

theorem log_le_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 :=
  Real.log_le_sub_one_of_pos hx

theorem log_eq_sub_one_iff {x : ℝ} (hx : 0 < x) : Real.log x = x - 1 ↔ x = 1 := by
  refine ⟨fun h => by_contra fun hn => (Real.log_lt_sub_one_of_pos hx hn).ne h, ?_⟩
  rintro rfl
  simp

theorem gm_le_am {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    geometricMean a ≤ arithmeticMean a := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simpa [geometricMean, arithmeticMean] using
    Real.geom_mean_le_arith_mean univ (fun _ : Fin n => (1 : ℝ)) a
      (fun _ _ => zero_le_one) (by simpa using hn') (fun i _ => (ha i).le)

theorem gm_eq_am_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    geometricMean a = arithmeticMean a ↔ ∀ i j : Fin n, a i = a j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn'.ne']
  simpa [geometricMean, arithmeticMean, Real.finsetProd_rpow _ _ (fun i _ => (ha i).le),
    ← mul_sum, div_eq_inv_mul] using
    Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ (fun _ => (n : ℝ)⁻¹) a
      (fun _ _ => inv_pos.mpr hn') hw (fun i _ => (ha i).le)

private theorem arithmeticMean_pos {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) : 0 < arithmeticMean a := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact div_pos (sum_pos (fun i _ => ha i) univ_nonempty) (by exact_mod_cast hn)

private theorem geometricMean_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    0 < geometricMean a :=
  Real.rpow_pos_of_pos (prod_pos fun i _ => ha i) _

private theorem inv_am_reciprocal {n : ℕ} (a : Fin n → ℝ) :
    (arithmeticMean (fun i => (a i)⁻¹))⁻¹ = harmonicMean a := by
  simp [arithmeticMean, harmonicMean]

private theorem gm_reciprocal {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    geometricMean (fun i => (a i)⁻¹) = (geometricMean a)⁻¹ := by
  simp only [geometricMean, prod_inv_distrib, Real.inv_rpow (prod_nonneg fun i _ => (ha i).le)]

theorem hm_le_gm {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    harmonicMean a ≤ geometricMean a := by
  have hpos (i : Fin n) := inv_pos.mpr (ha i)
  have h := (inv_le_inv₀ (arithmeticMean_pos hn hpos) (geometricMean_pos hpos)).mpr (gm_le_am hn hpos)
  simpa only [inv_am_reciprocal, gm_reciprocal ha, inv_inv] using h

theorem hm_eq_gm_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    harmonicMean a = geometricMean a ↔ ∀ i j : Fin n, a i = a j := by
  have h := gm_eq_am_iff hn (fun i => inv_pos.mpr (ha i))
  rw [gm_reciprocal ha] at h
  rw [← inv_am_reciprocal, inv_eq_iff_eq_inv]
  simpa only [inv_inj, eq_comm] using h

private theorem sum_eq_card_mul_mean {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∑ i, a i = (n : ℝ) * arithmeticMean a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [arithmeticMean, hn', mul_comm (n : ℝ)]

/-- Parallel-axis variance identity (`hn` is used in the proof; both sides also vanish at `n = 0`). -/
theorem variance_identity {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∑ i, (a i - arithmeticMean a) ^ 2 = ∑ i, a i ^ 2 - (n : ℝ) * arithmeticMean a ^ 2 := by
  let m := arithmeticMean a
  change ∑ i, (a i - m) ^ 2 = ∑ i, a i ^ 2 - (n : ℝ) * m ^ 2
  simp_rw [show ∀ x : ℝ, (x - m) ^ 2 = x ^ 2 - x * (2 * m) + m ^ 2 by intro x; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_eq_card_mul_mean hn a]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ - (n * m) * (2 * m) + _ = _
  ring

private theorem qm_sq {n : ℕ} (a : Fin n → ℝ) :
    quadraticMean a ^ 2 = (∑ i, a i ^ 2) / (n : ℝ) :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun i _ => sq_nonneg (a i)) (Nat.cast_nonneg _))

/-- AM ≤ QM for positive entries (matches the HM–GM–AM–QM chain; AM ≤ QM also holds for all reals). -/
theorem am_le_qm {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    arithmeticMean a ≤ quadraticMean a := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv := sum_nonneg (s := univ) (fun i _ => sq_nonneg (a i - arithmeticMean a))
  rw [variance_identity hn] at hv
  have hs : arithmeticMean a ^ 2 ≤ quadraticMean a ^ 2 := by
    rw [qm_sq, le_div_iff₀ hn', mul_comm]
    linarith
  exact (sq_le_sq₀ (arithmeticMean_pos hn ha).le (Real.sqrt_nonneg _)).mp hs

/-- AM = QM holds for positive entries if and only if all entries are equal. -/
theorem am_eq_qm_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    arithmeticMean a = quadraticMean a ↔ ∀ i j : Fin n, a i = a j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro he
    have hs := qm_sq a
    rw [← he, eq_div_iff hn'.ne'] at hs
    have hv : ∑ i, (a i - arithmeticMean a) ^ 2 = 0 := by
      rw [variance_identity hn]
      linarith
    have h i := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i - arithmeticMean a))).mp hv
      i (mem_univ i)
    intro i j
    have hm (k : Fin n) : a k = arithmeticMean a := sub_eq_zero.mp (by simpa using h k)
    exact (hm i).trans (hm j).symm
  · intro h
    let k : Fin n := ⟨0, hn⟩
    rw [show a = fun _ => a k from funext fun i => h i k]
    simp [arithmeticMean, quadraticMean, hn'.ne', Real.sqrt_sq (ha k).le]

/-- Full classical mean chain `HM ≤ GM ≤ AM ≤ QM` for nonempty positive sequences. -/
theorem hm_le_gm_le_am_le_qm {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    harmonicMean a ≤ geometricMean a ∧ geometricMean a ≤ arithmeticMean a ∧
    arithmeticMean a ≤ quadraticMean a :=
  ⟨hm_le_gm hn ha, gm_le_am hn ha, am_le_qm hn ha⟩

/-! ## Cauchy–Schwarz, Young, Hölder, and Minkowski -/

private theorem sum_separable {n : ℕ} (u v : Fin n → ℝ) :
    ∑ i, ∑ j, u i * v j = (∑ i, u i) * ∑ j, v j := by
  simp only [← mul_sum, ← sum_mul]

theorem lagrange_identity {n : ℕ} (a b : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) - (∑ i : Fin n, a i * b i) ^ 2) := by
  have expand (i j : Fin n) : (a i * b j - a j * b i) ^ 2 =
      a i ^ 2 * b j ^ 2 + b i ^ 2 * a j ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by ring
  simp_rw [expand]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum _ _ (2 : ℝ), sum_separable]
  ring

theorem cauchy_schwarz_sq {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, a i * b i) ^ 2 ≤ (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) := by
  have h := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => sq_nonneg (a i * b j - a j * b i)
  rw [lagrange_identity] at h
  linarith

/-- Cauchy–Schwarz equality holds if and only if `a` and `b` are linearly dependent. -/
theorem cauchy_schwarz_sq_eq_iff {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, a i * b i) ^ 2 = (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) ↔
      ∃ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) ∧ ∀ i : Fin n, c * a i = d * b i := by
  have hid := lagrange_identity a b
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at hid
    have row i := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      sum_nonneg fun j _ => sq_nonneg (a i * b j - a j * b i))).mp hid i (mem_univ i)
    by_cases h : ∃ k, a k ≠ 0
    · obtain ⟨k, hk⟩ := h
      refine ⟨b k, a k, Or.inr hk, fun i => ?_⟩
      have hz := (sum_eq_zero_iff_of_nonneg (fun j _ =>
        sq_nonneg (a i * b j - a j * b i))).mp (row i) k (mem_univ k)
      have hm := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)
      simpa only [mul_comm (b k)] using hm
    · exact ⟨1, 0, Or.inl one_ne_zero, fun i => by simp [not_ne_iff.mp (fun hi => h ⟨i, hi⟩)]⟩
  · rintro ⟨c, d, hcd, h⟩
    have minor (i j : Fin n) : a i * b j - a j * b i = 0 := by
      rcases hcd with hc | hd
      · apply (mul_eq_zero.mp (show c * (a i * b j - a j * b i) = 0 by
          linear_combination b j * h i - b i * h j)).resolve_left hc
      · apply (mul_eq_zero.mp (show d * (a i * b j - a j * b i) = 0 by
          linear_combination a j * h i - a i * h j)).resolve_left hd
    simp only [minor, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hid
    linarith

private theorem conjugate_of_reciprocals {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    Real.HolderConjugate p q :=
  Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩

/-- Young's inequality for conjugate exponents `1 < p`, `1 / p + 1 / q = 1` (Mathlib wrapper). -/
theorem young_inequality {p q a b : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ a ^ p / p + b ^ q / q :=
  Real.young_inequality_of_nonneg ha hb (conjugate_of_reciprocals hp hpq)

/-- Equality criterion `a ^ p = b ^ q` for Young's inequality (Mathlib wrapper). -/
theorem young_inequality_eq_iff {p q a b : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b = a ^ p / p + b ^ q / q ↔ a ^ p = b ^ q :=
  Real.young_inequality_eq_iff_of_nonneg ha hb (conjugate_of_reciprocals hp hpq)

/-- Discrete Hölder's inequality for conjugate exponents `1 < p` (so `p = 1` is excluded and
`1 / p + 1 / q = 1` forces `1 < q`; Mathlib wrapper). -/
theorem discrete_holder {n : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    (a b : Fin n → ℝ) :
    ∑ i : Fin n, |a i * b i| ≤
      (∑ i : Fin n, |a i| ^ p) ^ (1 / p) * (∑ i : Fin n, |b i| ^ q) ^ (1 / q) := by
  simpa only [Real.rpow_one] using
    Real.Lr_rpow_le_Lp_mul_Lq univ a b (conjugate_of_reciprocals hp hpq)

/-- Discrete Minkowski's triangle inequality for `1 ≤ p` (Mathlib wrapper). -/
theorem discrete_minkowski {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (a b : Fin n → ℝ) :
    (∑ i : Fin n, |a i + b i| ^ p) ^ (1 / p) ≤
      (∑ i : Fin n, |a i| ^ p) ^ (1 / p) + (∑ i : Fin n, |b i| ^ p) ^ (1 / p) :=
  Real.Lp_add_le univ a b hp

end
end AnalyticInequalitiesCore
