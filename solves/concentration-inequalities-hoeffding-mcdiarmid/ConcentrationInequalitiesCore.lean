import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic

/-!
# Concentration inequalities on finite probability spaces

This module develops core finite-space concentration inequalities using `ℝ≥0`-valued
weight functions on `Fintype` spaces (rather than general measure spaces):

- Markov's inequality, Chernoff–Cramér exponential tail bounds, and subgaussian tails.
- Hoeffding's lemma and Hoeffding's inequality for sums of bounded random variables.
  The independence hypothesis used for sums is MGF factorization (`MGFIndependent`),
  which is strictly weaker than mutual independence in general and is proved for
  product-space coordinates in `mgfIndependent_coordinates`.
- Multiplicative Chernoff bounds (upper and lower tails) for sums of Bernoulli variables.
- McDiarmid's bounded-differences inequality on finite product spaces with product weights.
  The proof follows the Doob-martingale telescoping argument via successive partial
  conditional expectations (`condExpect`) over finite coordinate sets, without
  formalizing filtrations or martingale objects.
-/

noncomputable section

open Finset Real
open scoped BigOperators NNReal

namespace ConcentrationInequalitiesCore

section FiniteSpace

variable {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ≥0)

/-- Normalization of a finite `ℝ≥0`-valued weight function. `prob` and `expect` below
are defined for arbitrary nonnegative weights; normalization is assumed only where needed. -/
def IsProbability : Prop := ∑ ω, μ ω = 1

theorem IsProbability.nonempty {ν : Ω → ℝ≥0} (hν : IsProbability ν) : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  simp [IsProbability] at hν

/-- Weight of a finite event. -/
def prob (E : Finset Ω) : ℝ := ∑ ω ∈ E, (μ ω : ℝ)

/-- Weighted expectation. -/
def expect (X : Ω → ℝ) : ℝ := ∑ ω, (μ ω : ℝ) * X ω

/-- Moment-generating function at a real parameter. -/
def mgf (X : Ω → ℝ) (t : ℝ) : ℝ := expect μ fun ω => exp (t * X ω)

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

omit [Fintype Ω] in
theorem prob_union_le [DecidableEq Ω] (E F : Finset Ω) :
    prob μ (E ∪ F) ≤ prob μ E + prob μ F := by
  have h := sum_union_inter (s₁ := E) (s₂ := F) (f := fun ω => (μ ω : ℝ))
  exact le_of_le_of_eq (le_add_of_nonneg_right (prob_nonneg μ (E ∩ F))) h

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

theorem mgf_nonneg (X : Ω → ℝ) (t : ℝ) : 0 ≤ mgf μ X t :=
  expect_nonneg μ fun _ => exp_nonneg _

theorem mgf_sub_const (X : Ω → ℝ) (a t : ℝ) :
    mgf μ (fun ω => X ω - a) t = exp (-t * a) * mgf μ X t := by
  simp only [mgf, sub_eq_neg_add, mul_add, mul_neg, neg_mul, exp_add, expect_const_mul]

/-- Markov's inequality before division by the threshold. -/
theorem markov_mul {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (_ha : 0 ≤ a) :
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

/-- Markov's inequality for a nonnegative random variable and positive threshold `a`. -/
theorem markov {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    prob μ (univ.filter fun ω => a ≤ X ω) ≤ expect μ X / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact markov_mul μ hX ha.le

/-- Upper-tail Chernoff–Cramér exponential moment bound for `t ≥ 0`. -/
theorem chernoff_cramer_upper (X : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    prob μ (univ.filter fun ω => a ≤ X ω) ≤ exp (-t * a) * mgf μ X t := by
  calc
    _ ≤ prob μ (univ.filter fun ω => exp (t * a) ≤ exp (t * X ω)) := by
      apply prob_mono
      intro ω h
      exact mem_filter.mpr ⟨mem_univ _, exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mem_filter.mp h).2 ht)⟩
    _ ≤ _ := by
      simpa [mgf, div_eq_inv_mul, ← exp_neg, neg_mul] using
        markov μ (fun ω => exp_nonneg (t * X ω)) (exp_pos (t * a))

/-- Lower-tail Chernoff–Cramér exponential moment bound for `t ≥ 0`. -/
theorem chernoff_cramer_lower (X : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    prob μ (univ.filter fun ω => X ω ≤ a) ≤ exp (t * a) * mgf μ X (-t) := by
  simpa [mgf, neg_mul] using chernoff_cramer_upper μ (fun ω => -X ω) ht (-a)

/-- Subgaussian upper-tail bound for variance proxy `v > 0` and deviation `ε ≥ 0`. -/
theorem subgaussian_upper {X : Ω → ℝ} {v ε : ℝ} (hv : 0 < v) (hε : 0 ≤ ε)
    (h : ∀ t ≥ 0, mgf μ X t ≤ exp (v * t ^ 2 / 2)) :
    prob μ (univ.filter fun ω => ε ≤ X ω) ≤ exp (-ε ^ 2 / (2 * v)) := by
  have ht := div_nonneg hε hv.le
  refine (chernoff_cramer_upper μ X ht ε).trans ?_
  refine (mul_le_mul_of_nonneg_left (h _ ht) (exp_nonneg _)).trans_eq ?_
  rw [← exp_add]
  congr 1
  field_simp
  ring

private theorem abs_tail_le (X : Ω → ℝ) (ε : ℝ) :
    prob μ (univ.filter fun ω => ε ≤ |X ω|) ≤
      prob μ (univ.filter fun ω => ε ≤ X ω) + prob μ (univ.filter fun ω => ε ≤ -X ω) := by
  classical
  refine (prob_mono μ ?_).trans (prob_union_le μ _ _)
  intro ω
  simp only [mem_filter, mem_univ, true_and, mem_union, le_abs']
  grind

/-- Two-sided subgaussian tail bound via a union bound over `X` and `-X`. -/
theorem subgaussian_two_sided {X : Ω → ℝ} {v ε : ℝ} (hv : 0 < v) (hε : 0 ≤ ε)
    (h : ∀ t, mgf μ X t ≤ exp (v * t ^ 2 / 2)) :
    prob μ (univ.filter fun ω => ε ≤ |X ω|) ≤ 2 * exp (-ε ^ 2 / (2 * v)) := by
  rw [two_mul]
  refine (abs_tail_le μ X ε).trans (add_le_add (subgaussian_upper μ hv hε fun t _ => h t) ?_)
  apply subgaussian_upper μ hv hε
  intro t _
  simpa [mgf, neg_mul] using h (-t)

end FiniteSpace

section HoeffdingLemma

/-- Comparison of endpoint values using a nonnegative derivative in the interior. -/
private theorem endpoint_le {F D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (D x) x)
    (hs : ∀ x ∈ Set.Ioo a b, 0 ≤ D x) : F a ≤ F b := by
  rcases hab.eq_or_lt with rfl | h
  · rfl
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F D h hc hd
  have := hs x hx
  rw [he] at this
  have := (le_div_iff₀ (sub_pos.mpr h)).mp this
  linarith

/-- The two-point exponential moment estimate with Hoeffding's sharp quadratic constant. -/
theorem hoeffding_scalar {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (u : ℝ) :
    1 - p + p * exp u ≤ exp (p * u + u ^ 2 / 8) := by
  let Z := fun x : ℝ => 1 - p + p * exp x
  have hZ (x : ℝ) : 0 < Z x := by
    dsimp [Z]
    rcases eq_or_lt_of_le hp with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp') (mul_pos h (exp_pos _))
  have dZ (x : ℝ) : HasDerivAt Z (p * exp x) x :=
    ((hasDerivAt_exp x).const_mul p).const_add _
  let F := fun x : ℝ => p * x + x ^ 2 / 8 - log (Z x)
  let D := fun x : ℝ => p + x / 4 - p * exp x / Z x
  have dF (x : ℝ) : HasDerivAt F (D x) x := by
    convert ((((hasDerivAt_id x).const_mul p).add
      (((hasDerivAt_id x).pow 2).div_const 8)).sub ((dZ x).log (hZ x).ne')) using 1
    · rfl
    · simp [D]; ring
  have hD : Monotone D := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => 1 / 4 -
      ((p * exp x * Z x - p * exp x * (p * exp x)) / (Z x) ^ 2))
    · intro x
      convert (((hasDerivAt_id x).div_const 4).const_add p).sub
        (((hasDerivAt_exp x).const_mul p).div (dZ x) (hZ x).ne') using 1
      rfl
    · intro x
      dsimp
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos (hZ x))]
      nlinarith [sq_nonneg (Z x - 2 * (p * exp x))]
  have d0 : D 0 = 0 := by simp [D, Z]
  have hmin : F 0 ≤ F u := by
    rcases le_total 0 u with h | h
    · exact endpoint_le h (fun x _ => (dF x).continuousAt.continuousWithinAt)
        (fun x _ => dF x) fun x hx => d0 ▸ hD hx.1.le
    · have := endpoint_le (F := fun x => -F x) h
        (fun x _ => (dF x).neg.continuousAt.continuousWithinAt)
        (fun x _ => (dF x).neg) (fun x hx => neg_nonneg.mpr ((hD hx.2.le).trans_eq d0))
      linarith
  change Z u ≤ _
  rw [← exp_log (hZ u)]
  apply exp_le_exp.mpr
  simpa [F, Z] using hmin

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ≥0} {X : Ω → ℝ} {a b : ℝ}

/-- The exponential lies below the chord joining its values at the endpoints. -/
theorem exp_le_chord {x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) (t : ℝ) :
    exp (t * x) ≤ exp (t * a) + ((x - a) / (b - a)) * (exp (t * b) - exp (t * a)) := by
  let q := (x - a) / (b - a)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
  have hq' : q ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have hc := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b))
    (sub_nonneg.mpr hq') hq (sub_add_cancel 1 q)
  simp only [smul_eq_mul] at hc
  have he : (1 - q) * (t * a) + q * (t * b) = t * x := by
    dsimp [q]
    field_simp
    ring
  rw [he] at hc
  linarith

/-- Hoeffding's lemma for a centered variable taking values in a finite interval. -/
theorem hoeffding_lemma_centered (hμ : IsProbability μ)
    (hX : ∀ ω, a ≤ X ω ∧ X ω ≤ b) (t : ℝ) :
    mgf μ (fun ω => X ω - expect μ X) t ≤ exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  let m := expect μ X
  have ham : a ≤ m := (expect_const μ hμ a) ▸ expect_mono μ (fun ω => (hX ω).1)
  have hmb : m ≤ b := (expect_mono μ (fun ω => (hX ω).2)).trans_eq (expect_const μ hμ b)
  rcases (ham.trans hmb).eq_or_lt with he | hab
  · have hc (ω : Ω) : X ω - m = 0 := by have := hX ω; grind
    change expect μ (fun ω => exp (t * (X ω - m))) ≤ _
    simp [hc, expect_const μ hμ, he]
  let p := (m - a) / (b - a)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ham) (sub_nonneg.mpr hab.le)
  have hp' : p ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have hpw : p * (b - a) = m - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  let k := (exp (t * b) - exp (t * a)) / (b - a)
  have hch : mgf μ X t ≤ exp (t * a) + k * (m - a) := by
    calc
      _ ≤ expect μ (fun ω => exp (t * a) + k * (X ω - a)) := by
        apply expect_mono
        intro ω
        exact (exp_le_chord hab (hX ω).1 (hX ω).2 t).trans_eq (by dsimp [k]; ring)
      _ = _ := by rw [expect_add, expect_const_mul, expect_sub, expect_const μ hμ,
                    expect_const μ hμ]
  rw [mgf_sub_const]
  change exp (-t * m) * mgf μ X t ≤ _
  calc
    _ ≤ exp (-t * m) * (exp (t * a) + k * (m - a)) :=
      mul_le_mul_of_nonneg_left hch (exp_nonneg _)
    _ = exp (t * (a - m)) * (1 - p + p * exp (t * (b - a))) := by
      have hb : exp (t * b) = exp (t * a) * exp (t * (b - a)) := by
        rw [← exp_add]; congr 1; ring
      rw [show t * (a - m) = -t * m + t * a by ring, exp_add]
      dsimp [k, p]
      rw [hb]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hoeffding_scalar hp hp' _) (exp_nonneg _)).trans_eq (by
      rw [← exp_add]; congr 1; linear_combination t * hpw)

/-- Hoeffding's lemma for a mean-zero variable. -/
theorem hoeffding_lemma (hμ : IsProbability μ) (hX : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (hm : expect μ X = 0) (t : ℝ) : mgf μ X t ≤ exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  simpa [hm] using hoeffding_lemma_centered hμ hX t

end HoeffdingLemma

section IndependentSums

variable {Ω ι : Type*} [Fintype Ω] {μ : Ω → ℝ≥0}

/-- Factorization of the exponential moment of a sum on the specified index set `s`.
Implied by mutual independence on product spaces (`mgfIndependent_coordinates`);
strictly weaker than mutual independence in general. -/
def MGFIndependent (μ : Ω → ℝ≥0) (s : Finset ι) (X : ι → Ω → ℝ) : Prop :=
  ∀ t, mgf μ (fun ω => ∑ i ∈ s, X i ω) t = ∏ i ∈ s, mgf μ (X i) t

theorem MGFIndependent.sub_const {s : Finset ι} {X : ι → Ω → ℝ}
    (h : MGFIndependent μ s X) (d : ι → ℝ) :
    MGFIndependent μ s (fun i ω => X i ω - d i) := by
  intro t
  simp only [sum_sub_distrib, mgf_sub_const, h t, prod_mul_distrib, mul_sum, exp_sum]

/-- Exponential moment of a centered sum of independent bounded variables. -/
theorem hoeffding_sum_mgf {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hμ : IsProbability μ) (hi : MGFIndependent μ s X)
    (hb : ∀ i ∈ s, ∀ ω, a i ≤ X i ω ∧ X i ω ≤ b i) (t : ℝ) :
    mgf μ (fun ω => (∑ i ∈ s, X i ω) - expect μ (fun z => ∑ i ∈ s, X i z)) t ≤
      exp (t ^ 2 * (∑ i ∈ s, (b i - a i) ^ 2) / 8) := by
  rw [expect_sum]
  simp_rw [← sum_sub_distrib]
  rw [hi.sub_const (fun i => expect μ (X i)) t]
  calc
    _ ≤ ∏ i ∈ s, exp (t ^ 2 * (b i - a i) ^ 2 / 8) :=
      prod_le_prod₀ (fun _ _ => mgf_nonneg ..) fun i h => hoeffding_lemma_centered hμ (hb i h) t
    _ = _ := by rw [← exp_sum, mul_sum, sum_div]

/-- Tail consequences of the quadratic moment bound with range parameter `V`. -/
private theorem range_tails {X : Ω → ℝ} {V ε : ℝ} (hV : 0 < V) (hε : 0 ≤ ε)
    (h : ∀ t, mgf μ X t ≤ exp (t ^ 2 * V / 8)) :
    prob μ (univ.filter fun ω => ε ≤ X ω) ≤ exp (-2 * ε ^ 2 / V) ∧
    prob μ (univ.filter fun ω => ε ≤ -X ω) ≤ exp (-2 * ε ^ 2 / V) ∧
    prob μ (univ.filter fun ω => ε ≤ |X ω|) ≤ 2 * exp (-2 * ε ^ 2 / V) := by
  have hv : 0 < V / 4 := by positivity
  have hm (t : ℝ) : mgf μ X t ≤ exp (V / 4 * t ^ 2 / 2) := (h t).trans_eq (by ring_nf)
  have he : -ε ^ 2 / (2 * (V / 4)) = -2 * ε ^ 2 / V := by ring
  rw [← he]
  refine ⟨subgaussian_upper μ hv hε (fun t _ => hm t), subgaussian_upper μ hv hε ?_,
    subgaussian_two_sided μ hv hε hm⟩
  intro t _
  simpa [mgf, neg_mul] using hm (-t)

variable {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ} {ε : ℝ}
variable (hμ : IsProbability μ) (hi : MGFIndependent μ s X)
variable (hb : ∀ i ∈ s, ∀ ω, a i ≤ X i ω ∧ X i ω ≤ b i)
variable (hV : 0 < ∑ i ∈ s, (b i - a i) ^ 2) (hε : 0 ≤ ε)

include hμ hi hb hV hε

/-- Hoeffding's upper-tail inequality for `ε ≥ 0` and positive squared-range sum `hV`. -/
theorem hoeffding_ineq_upper :
    let S := fun ω => ∑ i ∈ s, X i ω
    prob μ (univ.filter fun ω => ε ≤ S ω - expect μ S) ≤
      exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) :=
  (range_tails hV hε (hoeffding_sum_mgf hμ hi hb)).1

/-- Hoeffding's lower-tail inequality for `ε ≥ 0` and positive squared-range sum `hV`. -/
theorem hoeffding_ineq_lower :
    let S := fun ω => ∑ i ∈ s, X i ω
    prob μ (univ.filter fun ω => ε ≤ expect μ S - S ω) ≤
      exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  simpa only [neg_sub] using (range_tails hV hε (hoeffding_sum_mgf hμ hi hb)).2.1

/-- Two-sided Hoeffding inequality for `ε ≥ 0` and positive squared-range sum `hV`. -/
theorem hoeffding_ineq_two_sided :
    let S := fun ω => ∑ i ∈ s, X i ω
    prob μ (univ.filter fun ω => ε ≤ |S ω - expect μ S|) ≤
      2 * exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) :=
  (range_tails hV hε (hoeffding_sum_mgf hμ hi hb)).2.2

end IndependentSums

section Bernoulli

variable {Ω ι : Type*} [Fintype Ω] {μ : Ω → ℝ≥0}

/-- The Bernoulli moment formula depends only on the mean. -/
theorem bernoulli_mgf_eq (hμ : IsProbability μ) {Y : Ω → ℝ}
    (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) (t : ℝ) :
    mgf μ Y t = 1 + expect μ Y * (exp t - 1) := by
  have he (ω : Ω) : exp (t * Y ω) = 1 + (exp t - 1) * Y ω := by
    rcases hY ω with h | h <;> simp [h]
  simp only [mgf, he, expect_add, expect_const μ hμ, expect_const_mul]
  ring

theorem bernoulli_mgf_le (hμ : IsProbability μ) {Y : Ω → ℝ}
    (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) (t : ℝ) :
    mgf μ Y t ≤ exp (expect μ Y * (exp t - 1)) := by
  rw [bernoulli_mgf_eq hμ hY, add_comm]
  exact add_one_le_exp _

variable {s : Finset ι} {X : ι → Ω → ℝ}
variable (hμ : IsProbability μ) (hi : MGFIndependent μ s X)
variable (hB : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)

include hμ hi hB in
theorem bernoulli_sum_mgf_le (t : ℝ) :
    let S := fun ω => ∑ i ∈ s, X i ω
    mgf μ S t ≤ exp (expect μ S * (exp t - 1)) := by
  dsimp only
  rw [hi t, expect_sum, sum_mul, exp_sum]
  exact prod_le_prod₀ (fun _ _ => mgf_nonneg ..) fun i h => bernoulli_mgf_le hμ (hB i h) t

include hB in
private theorem bernoulli_sum_mean_nonneg :
    0 ≤ expect μ (fun ω => ∑ i ∈ s, X i ω) := by
  apply expect_nonneg
  exact fun ω => sum_nonneg fun i h => by rcases hB i h ω with he | he <;> simp [he]

/-- The logarithmic exponent of the upper tail admits a rational quadratic bound. -/
private theorem chernoff_upper_exponent {δ : ℝ} (hδ : 0 ≤ δ) :
    δ - (1 + δ) * log (1 + δ) ≤ -δ ^ 2 / (2 + δ) := by
  let F := fun x : ℝ => log (1 + x) - 2 * x / (2 + x)
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt F (1 / (1 + x) - (2 * (2 + x) - 2 * x) / (2 + x) ^ 2) x := by
    have d (a : ℝ) := (hasDerivAt_id x).const_add a
    convert ((d 1).log (by dsimp; positivity)).sub
      (((hasDerivAt_id x).const_mul 2).div (d 2) (by dsimp; positivity)) using 1
    · rfl
    · simp
  have hh := endpoint_le hδ (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hd x hx.1.le) (fun x hx => by
      rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos (by linarith [hx.1] : 0 < 2 + x))
        (by linarith [hx.1] : 0 < 1 + x)]
      nlinarith [sq_nonneg x])
  have hl : 2 * δ / (2 + δ) ≤ log (1 + δ) := by simpa [F] using hh
  have h := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 + δ)
  calc
    _ ≤ δ - (1 + δ) * (2 * δ / (2 + δ)) := by linarith
    _ = _ := by field_simp; ring

/-- The lower-tail rate dominates half the squared relative deviation. -/
private theorem chernoff_lower_exponent {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    -δ - (1 - δ) * log (1 - δ) ≤ -δ ^ 2 / 2 := by
  let F := fun x : ℝ => x + (1 - x) * log (1 - x) - x ^ 2 / 2
  have hd (x : ℝ) (hx : x < 1) : HasDerivAt F (-log (1 - x) - x) x := by
    have d := (hasDerivAt_id x).const_sub 1
    convert ((hasDerivAt_id x).add (d.mul (d.log (by dsimp; linarith)))).sub
      (((hasDerivAt_id x).pow 2).div_const 2) using 1
    · rfl
    · simp only [id_eq]
      field_simp
      ring
  have hh := endpoint_le hδ (fun x hx => (hd x (hx.2.trans_lt hδ')).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hx.2.trans hδ')) (fun x hx => by
      have hl := log_le_sub_one_of_pos (show 0 < 1 - x by linarith [hx.2])
      linarith)
  simp [F] at hh
  linarith

include hμ hi hB

/-- Upper-tail bound with the optimized Chernoff exponent in logarithmic form,
valid for every nonnegative relative deviation `δ ≥ 0`. -/
theorem chernoff_bernoulli_upper_exact {δ : ℝ} (hδ : 0 ≤ δ) :
    let S := fun ω => ∑ i ∈ s, X i ω
    let m := expect μ S
    prob μ (univ.filter fun ω => (1 + δ) * m ≤ S ω) ≤
      exp (m * (δ - (1 + δ) * log (1 + δ))) := by
  dsimp only
  have ht := log_nonneg (show 1 ≤ 1 + δ by linarith)
  refine (chernoff_cramer_upper μ _ ht _).trans ?_
  refine (mul_le_mul_of_nonneg_left (bernoulli_sum_mgf_le hμ hi hB _) (exp_nonneg _)).trans_eq ?_
  rw [← exp_add, exp_log (by linarith : 0 < 1 + δ)]
  congr 1
  ring

/-- Rational upper-tail bound for every nonnegative relative deviation. -/
theorem chernoff_bernoulli_upper {δ : ℝ} (hδ : 0 ≤ δ) :
    let S := fun ω => ∑ i ∈ s, X i ω
    prob μ (univ.filter fun ω => (1 + δ) * expect μ S ≤ S ω) ≤
      exp (-δ ^ 2 * expect μ S / (2 + δ)) := by
  refine (chernoff_bernoulli_upper_exact hμ hi hB hδ).trans (exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_left (chernoff_upper_exponent hδ)
    (bernoulli_sum_mean_nonneg (μ := μ) hB)).trans_eq (by ring)

/-- The usual constant-three upper bound for relative deviations at most one. -/
theorem chernoff_bernoulli_upper_of_le_one {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    let S := fun ω => ∑ i ∈ s, X i ω
    prob μ (univ.filter fun ω => (1 + δ) * expect μ S ≤ S ω) ≤
      exp (-δ ^ 2 * expect μ S / 3) := by
  refine (chernoff_bernoulli_upper hμ hi hB hδ).trans (exp_le_exp.mpr ?_)
  have hm := bernoulli_sum_mean_nonneg (μ := μ) hB
  have hn := mul_nonneg (sq_nonneg δ) hm
  rw [div_le_div_iff₀ (by linarith : 0 < 2 + δ) (by norm_num : (0 : ℝ) < 3)]
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hδ')]

/-- Multiplicative lower tail for deviations strictly smaller than one. -/
theorem chernoff_bernoulli_lower {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    let S := fun ω => ∑ i ∈ s, X i ω
    prob μ (univ.filter fun ω => S ω ≤ (1 - δ) * expect μ S) ≤
      exp (-δ ^ 2 * expect μ S / 2) := by
  have hp : 0 < 1 - δ := by linarith
  have ht := neg_nonneg.mpr (log_nonpos hp.le (by linarith : 1 - δ ≤ 1))
  refine (chernoff_cramer_lower μ _ ht _).trans ?_
  refine (mul_le_mul_of_nonneg_left (bernoulli_sum_mgf_le hμ hi hB _) (exp_nonneg _)).trans ?_
  rw [← exp_add, neg_neg, exp_log hp]
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (chernoff_lower_exponent hδ hδ')
    (bernoulli_sum_mean_nonneg (μ := μ) hB)
  linarith

end Bernoulli

section ProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
variable (μ : ∀ i, Ω i → ℝ≥0)

/-- Product weights on the space of coordinate assignments. -/
def prodProb (x : ∀ i, Ω i) : ℝ≥0 := ∏ i, μ i (x i)

theorem prodProb_normalized (hμ : ∀ i, IsProbability (μ i)) : IsProbability (prodProb μ) := by
  unfold IsProbability prodProb
  calc
    _ = ∏ i, ∑ y, μ i y := by
      simpa using (prod_univ_sum (fun i => (univ : Finset (Ω i))) μ).symm
    _ = 1 := by simp [show ∀ i, ∑ y, μ i y = 1 from hμ]

/-- Finite product integration for arbitrary products of coordinate observables. -/
theorem expect_prod_coordinates (g : ∀ i, Ω i → ℝ) :
    expect (prodProb μ) (fun x => ∏ i, g i (x i)) = ∏ i, expect (μ i) (g i) := by
  unfold expect prodProb
  simp only [NNReal.coe_prod, ← prod_mul_distrib]
  simpa using (prod_univ_sum (fun i => (univ : Finset (Ω i)))
    (fun i y => (μ i y : ℝ) * g i y)).symm

theorem expect_prod_coordinates_finset (hμ : ∀ i, IsProbability (μ i))
    (s : Finset ι) (g : ∀ i, Ω i → ℝ) :
    expect (prodProb μ) (fun x => ∏ i ∈ s, g i (x i)) = ∏ i ∈ s, expect (μ i) (g i) := by
  have he (i : ι) : expect (μ i) (fun y => if i ∈ s then g i y else 1) =
      if i ∈ s then expect (μ i) (g i) else 1 := by
    by_cases h : i ∈ s <;> simp [h, expect_const _ (hμ i)]
  simpa only [prod_ite_mem_eq, he] using
    expect_prod_coordinates μ (fun i y => if i ∈ s then g i y else 1)

theorem expect_coordinate (hμ : ∀ i, IsProbability (μ i)) (g : ∀ i, Ω i → ℝ) (i : ι) :
    expect (prodProb μ) (fun x => g i (x i)) = expect (μ i) (g i) := by
  simpa using expect_prod_coordinates_finset μ hμ {i} g

/-- Mutual independence of coordinate events on every finite subfamily. -/
theorem prob_coordinate_events (hμ : ∀ i, IsProbability (μ i)) (s : Finset ι)
    (P : ∀ i, Ω i → Prop) [∀ i, DecidablePred (P i)] :
    prob (prodProb μ) (univ.filter fun x => ∀ i ∈ s, P i (x i)) =
      ∏ i ∈ s, prob (μ i) (univ.filter (P i)) := by
  have he (x : ∀ i, Ω i) : (∏ i ∈ s, if P i (x i) then (1 : ℝ) else 0) =
      if ∀ i ∈ s, P i (x i) then 1 else 0 := by
    by_cases h : ∀ i ∈ s, P i (x i)
    · rw [ite_eq_left h]
      exact prod_eq_one fun i hi => ite_eq_left (h i hi)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, hn⟩ := h
      exact prod_eq_zero hi (ite_eq_right hn)
  simpa only [he, expect_indicator] using
    expect_prod_coordinates_finset μ hμ s (fun i y => if P i y then 1 else 0)

/-- Product coordinates factorize the MGF on every subfamily. -/
theorem mgfIndependent_coordinates (hμ : ∀ i, IsProbability (μ i)) (s : Finset ι)
    (g : ∀ i, Ω i → ℝ) : MGFIndependent (prodProb μ) s (fun i x => g i (x i)) := by
  intro t
  simp only [mgf, mul_sum, exp_sum, expect_coordinate μ hμ (fun i y => exp (t * g i y))]
  exact expect_prod_coordinates_finset μ hμ s (fun i y => exp (t * g i y))

/-- Integrate over the coordinates in `s`, fixing the remaining coordinates at `x`. -/
def condExpect (s : Finset ι) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  expect (prodProb μ) fun z => f (s.piecewise z x)

theorem condExpect_empty (hμ : ∀ i, IsProbability (μ i)) (f : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) : condExpect μ ∅ f x = f x := by
  simp [condExpect, expect_const _ (prodProb_normalized μ hμ)]

theorem condExpect_univ (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect μ univ f x = expect (prodProb μ) f := by simp [condExpect]

omit [∀ i, Fintype (Ω i)] in
/-- Exchanging one coordinate with an independent copy preserves the joint weights. -/
private theorem exchange_weight (i : ι) (x : ∀ i, Ω i) (y : Ω i) :
    μ i y * prodProb μ x = μ i (x i) * prodProb μ (Function.update x i y) := by
  unfold prodProb
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ
    (fun j => μ j (Function.update x i y j)) (mem_univ i), Function.update_self]
  have he : (∏ j ∈ univ.erase i, μ j (Function.update x i y j)) =
      ∏ j ∈ univ.erase i, μ j (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he, mul_left_comm]

private def exchange (i : ι) : Ω i × (∀ j, Ω j) ≃ Ω i × (∀ j, Ω j) :=
  let e := fun z : Ω i × (∀ j, Ω j) => (z.2 i, Function.update z.2 i z.1)
  have hinv : Function.Involutive e := by
    rintro ⟨y, x⟩
    simp [e, Function.update_idem]
  ⟨e, e, hinv, hinv⟩

/-- Replacing one coordinate by an independent sample leaves product expectation invariant. -/
theorem expect_resample (hμ : ∀ i, IsProbability (μ i)) (i : ι) (f : (∀ j, Ω j) → ℝ) :
    expect (μ i) (fun y => expect (prodProb μ) (fun z => f (Function.update z i y))) =
      expect (prodProb μ) f := by
  calc
    _ = ∑ z : Ω i × (∀ j, Ω j), ((μ i z.1 * prodProb μ z.2 : ℝ≥0) : ℝ) *
          f (Function.update z.2 i z.1) := by
      simp [Fintype.sum_prod_type, expect, mul_sum, mul_assoc]
    _ = ∑ z : Ω i × (∀ j, Ω j), ((μ i z.1 * prodProb μ z.2 : ℝ≥0) : ℝ) * f z.2 := by
      apply Fintype.sum_equiv (exchange i)
      intro z
      change _ = ((μ i (z.2 i) * prodProb μ (Function.update z.2 i z.1) : ℝ≥0) : ℝ) * _
      rw [exchange_weight μ]
      rfl
    _ = expect (prodProb μ) f := by
      rw [← expect_const (μ i) (hμ i) (expect (prodProb μ) f)]
      simp [Fintype.sum_prod_type, expect, mul_sum, mul_assoc]

/-- One-coordinate tower property for successive partial expectations. -/
theorem condExpect_insert (hμ : ∀ i, IsProbability (μ i)) {s : Finset ι} {i : ι}
    (hi : i ∉ s) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    condExpect μ (insert i s) f x =
      expect (μ i) (fun y => condExpect μ s f (Function.update x i y)) := by
  unfold condExpect
  rw [← expect_resample μ hμ i]
  congr 1
  funext y
  congr 1
  funext z
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp [piecewise, hi]
  · by_cases h : j ∈ s <;> simp [piecewise, hj, h, Function.update_of_ne]

/-- The tower property for nested sets of averaged coordinates. -/
theorem condExpect_tower (hμ : ∀ i, IsProbability (μ i)) {s t : Finset ι} (hst : s ⊆ t)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condExpect μ t (condExpect μ s f) x = condExpect μ t f x := by
  have base (z : ∀ i, Ω i) : condExpect μ s (condExpect μ s f) z = condExpect μ s f z := by
    simp [condExpect, expect_const _ (prodProb_normalized μ hμ)]
  have hu (u : Finset ι) (z : ∀ i, Ω i) :
      condExpect μ (s ∪ u) (condExpect μ s f) z = condExpect μ (s ∪ u) f z := by
    induction u using Finset.induction_on generalizing z with
    | empty => simpa using base z
    | @insert i u _ ih =>
      rw [union_insert]
      by_cases hi : i ∈ s ∪ u
      · simpa only [insert_eq_of_mem hi] using ih z
      · simp only [condExpect_insert μ hμ hi, ih]
  simpa only [union_eq_right.mpr hst] using hu t x

/-- A change of the `i`th coordinate changes the function value by at most `c i`. -/
def HasBoundedDifferences (f : (∀ i, Ω i) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ i x (y : Ω i), |f x - f (Function.update x i y)| ≤ c i

variable {f : (∀ i, Ω i) → ℝ} {c : ι → ℝ}

omit [Fintype ι] [∀ i, Fintype (Ω i)] in
theorem HasBoundedDifferences.nonneg (hf : HasBoundedDifferences f c)
    (x : ∀ i, Ω i) (i : ι) : 0 ≤ c i :=
  (abs_nonneg _).trans (hf i x (x i))

/-- Averaging over other coordinates preserves the oscillation bound in coordinate `i`. -/
theorem condExpect_bounded_difference (hμ : ∀ i, IsProbability (μ i))
    (hf : HasBoundedDifferences f c) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (x : ∀ j, Ω j) (y : Ω i) :
    |condExpect μ s f x - condExpect μ s f (Function.update x i y)| ≤ c i := by
  have he (z : ∀ j, Ω j) :
      s.piecewise z (Function.update x i y) = Function.update (s.piecewise z x) i y := by
    funext j
    by_cases hj : j = i
    · subst j; simp [piecewise, hi]
    · by_cases h : j ∈ s <;> simp [piecewise, h, Function.update_of_ne hj]
  simp only [condExpect, he, ← expect_sub, abs_le]
  constructor
  · exact (expect_const _ (prodProb_normalized μ hμ) _).symm.le.trans
      (expect_mono _ fun z => (abs_le.mp (hf i (s.piecewise z x) y)).1)
  · exact (expect_mono _ fun z => (abs_le.mp (hf i (s.piecewise z x) y)).2).trans_eq
      (expect_const _ (prodProb_normalized μ hμ) _)

/-- The possible next conditional means lie in one interval of width `c i`. -/
theorem condExpect_range (hμ : ∀ i, IsProbability (μ i)) (hf : HasBoundedDifferences f c)
    {s : Finset ι} {i : ι} (hi : i ∉ s) (x : ∀ j, Ω j) :
    ∃ a : ℝ, ∀ y : Ω i, a ≤ condExpect μ s f (Function.update x i y) ∧
      condExpect μ s f (Function.update x i y) ≤ a + c i := by
  let A := fun y => condExpect μ s f (Function.update x i y)
  let : Nonempty (Ω i) := ⟨x i⟩
  obtain ⟨z, hz⟩ := Finite.exists_min A
  refine ⟨A z, fun y => ⟨hz y, ?_⟩⟩
  have h := (abs_le.mp (condExpect_bounded_difference μ hμ hf hi (Function.update x i y) z)).2
  simp only [Function.update_idem] at h
  dsimp [A]
  linarith

/-- Conditional exponential moment estimate. The induction step integrates the
previous estimate, then controls the newly exposed conditional mean by Hoeffding's lemma. -/
theorem mcdiarmid_cond_mgf (hμ : ∀ i, IsProbability (μ i)) (hf : HasBoundedDifferences f c)
    (t : ℝ) (s : Finset ι) (x : ∀ i, Ω i) :
    condExpect μ s (fun z => exp (t * f z)) x ≤
      exp (t * condExpect μ s f x + t ^ 2 * (∑ i ∈ s, (c i) ^ 2) / 8) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [condExpect_empty μ hμ]
  | @insert i s hi ih =>
    let A := fun y => condExpect μ s f (Function.update x i y)
    let m := expect (μ i) A
    let R := t ^ 2 * (∑ j ∈ s, (c j) ^ 2) / 8
    obtain ⟨a, ha⟩ := condExpect_range μ hμ hf hi x
    have hstep : mgf (μ i) (fun y => A y - m) t ≤ exp (t ^ 2 * (c i) ^ 2 / 8) := by
      simpa only [add_sub_cancel_left] using hoeffding_lemma_centered (hμ i) ha t
    rw [condExpect_insert μ hμ hi, condExpect_insert μ hμ hi, sum_insert hi]
    calc
      _ ≤ expect (μ i) (fun y => exp (t * A y + R)) :=
        expect_mono _ fun y => ih (Function.update x i y)
      _ = exp (t * m + R) * mgf (μ i) (fun y => A y - m) t := by
        rw [mgf, ← expect_const_mul]
        congr 1
        funext y
        rw [← exp_add]
        congr 1
        ring
      _ ≤ exp (t * m + R) * exp (t ^ 2 * (c i) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hstep (exp_nonneg _)
      _ = _ := by rw [← exp_add]; congr 1; dsimp [R, m, A]; ring

/-- Global exponential moment bound for a bounded-differences function on a finite
product space with product weights. -/
theorem mcdiarmid_mgf (hμ : ∀ i, IsProbability (μ i)) (hf : HasBoundedDifferences f c)
    (t : ℝ) :
    mgf (prodProb μ) (fun x => f x - expect (prodProb μ) f) t ≤
      exp (t ^ 2 * (∑ i, (c i) ^ 2) / 8) := by
  classical
  let x : ∀ i, Ω i := fun i => Classical.choice (hμ i).nonempty
  have h := mcdiarmid_cond_mgf μ hμ hf t univ x
  simp only [condExpect_univ] at h
  rw [mgf_sub_const]
  refine (mul_le_mul_of_nonneg_left h (exp_nonneg _)).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

variable {ε : ℝ} (hμ : ∀ i, IsProbability (μ i)) (hf : HasBoundedDifferences f c)
variable (hV : 0 < ∑ i, (c i) ^ 2) (hε : 0 ≤ ε)
include hμ hf hV hε

/-- McDiarmid's upper-tail bounded-differences inequality on a finite product space,
for `ε ≥ 0` and positive squared-differences sum `hV`. -/
theorem mcdiarmid_ineq_upper :
    prob (prodProb μ) (univ.filter fun x => ε ≤ f x - expect (prodProb μ) f) ≤
      exp (-2 * ε ^ 2 / ∑ i, (c i) ^ 2) :=
  (range_tails hV hε (mcdiarmid_mgf μ hμ hf)).1

/-- McDiarmid's lower-tail bounded-differences inequality on a finite product space,
for `ε ≥ 0` and positive squared-differences sum `hV`. -/
theorem mcdiarmid_ineq_lower :
    prob (prodProb μ) (univ.filter fun x => ε ≤ expect (prodProb μ) f - f x) ≤
      exp (-2 * ε ^ 2 / ∑ i, (c i) ^ 2) := by
  simpa only [neg_sub] using (range_tails hV hε (mcdiarmid_mgf μ hμ hf)).2.1

/-- Two-sided McDiarmid bounded-differences inequality on a finite product space,
for `ε ≥ 0` and positive squared-differences sum `hV`. -/
theorem mcdiarmid_ineq_two_sided :
    prob (prodProb μ) (univ.filter fun x => ε ≤ |f x - expect (prodProb μ) f|) ≤
      2 * exp (-2 * ε ^ 2 / ∑ i, (c i) ^ 2) :=
  (range_tails hV hε (mcdiarmid_mgf μ hμ hf)).2.2

end ProductSpace

end ConcentrationInequalitiesCore
