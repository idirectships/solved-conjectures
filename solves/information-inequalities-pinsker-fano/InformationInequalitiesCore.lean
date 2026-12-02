import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Information Inequalities for Finite Distributions

Formalizes foundational finite-alphabet information-theoretic inequalities in nats
(natural logarithms), following Cover & Thomas, *Elements of Information Theory* (Ch. 2):

- **Gibbs' inequality** (`klDiv_nonneg`, `klDiv_eq_zero_iff`)
- **Log-sum inequality** (`log_sum_ineq`)
- **Shannon entropy bounds** (`entropy_nonneg`, `entropy_le_log_card`, `entropy_eq_log_card_iff`)
- **Chain rule, mutual information, subadditivity, and conditioning**
  (`entropy_chain_rule`, `mutualInfo_eq_klDiv`, `mutualInfo_nonneg`,
  `mutualInfo_eq_zero_iff`, `entropy_subadditivity`, `condEntropy_le_entropy`)
- **Pinsker's inequality** (`binary_pinsker`, `klDiv_ge_binKlDiv`, `pinsker_ineq`)
- **Fano's inequality** (`fano_ineq`)

Conditioning uses normalized fibers, with the unconditional marginal as a
representative on fibers of probability zero.
-/

set_option autoImplicit false

namespace InformationInequalities

open Finset

noncomputable section

/-- A probability mass function on a finite alphabet. -/
@[ext] structure FinDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_eq_one : ∑ x, pmf x = 1

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Shannon entropy in nats, with the continuous value zero at mass zero. -/
def entropy (p : FinDist α) : ℝ := -(∑ x, p.pmf x * Real.log (p.pmf x))

/-- Shannon entropy of a finite distribution is nonnegative. -/
theorem entropy_nonneg (p : FinDist α) : 0 ≤ entropy p := by
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro x _
  apply Real.mul_log_nonpos (p.nonneg x)
  exact (single_le_sum (fun y _ => p.nonneg y) (mem_univ x)).trans_eq p.sum_eq_one

/-- Relative entropy. Its information-theoretic properties below assume
absolute continuity, since division and logarithm are total real functions. -/
def klDiv (p q : FinDist α) : ℝ := ∑ x, p.pmf x * Real.log (p.pmf x / q.pmf x)

/-- Absolute continuity on a finite alphabet is inclusion of positive supports. -/
def AbsCont (p q : FinDist α) : Prop := ∀ x, 0 < p.pmf x → 0 < q.pmf x

private theorem klein_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) (hne : a ≠ b) : a - b < a * Real.log (a / b) := by
  have hb' : 0 < b := lt_of_le_of_ne hb fun h => by
    have ha' : 0 < a := lt_of_le_of_ne ha (fun e => hne (e.symm.trans h))
    exact (hab ha').ne h
  have hr := Real.self_sub_one_lt_mul_log (div_nonneg ha hb)
    (show a / b ≠ 1 from fun h => hne ((div_eq_one_iff_eq hb'.ne').mp h))
  convert mul_lt_mul_of_pos_right hr hb' using 1 <;> field_simp

private theorem klein_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) : a - b ≤ a * Real.log (a / b) := by
  rcases eq_or_ne a b with rfl | h
  · by_cases hz : a = 0 <;> simp [hz]
  · exact (klein_strict ha hb hab h).le

/-- Gibbs' inequality. -/
theorem klDiv_nonneg {p q : FinDist α} (h : AbsCont p q) : 0 ≤ klDiv p q := by
  have hsum := sum_le_sum (s := (univ : Finset α))
    (fun x _ => klein_point (p.nonneg x) (q.nonneg x) (h x))
  simpa [sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, klDiv] using hsum

/-- Equality in Gibbs' inequality characterizes identical distributions. -/
theorem klDiv_eq_zero_iff {p q : FinDist α} (h : AbsCont p q) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro he
    ext x
    by_contra hne
    have hs := sum_lt_sum (s := (univ : Finset α))
      (fun y _ => klein_point (p.nonneg y) (q.nonneg y) (h y))
      ⟨x, mem_univ x, klein_strict (p.nonneg x) (q.nonneg x) (h x) hne⟩
    unfold klDiv at he
    simp [sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, he] at hs
  · rintro rfl
    apply sum_eq_zero
    intro x _
    by_cases hz : p.pmf x = 0 <;> simp [hz]

omit [Fintype α] in
private theorem support_sum_pos (s : Finset α) {a b : α → ℝ}
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x)
    (hab : ∀ x ∈ s, 0 < a x → 0 < b x) (h : 0 < ∑ x ∈ s, a x) :
    0 < ∑ x ∈ s, b x := by
  obtain ⟨x, hx, hp⟩ := (sum_pos_iff_of_nonneg ha).mp h
  exact (sum_pos_iff_of_nonneg hb).mpr ⟨x, hx, hab x hx hp⟩

omit [Fintype α] in
/-- Log-sum inequality: `(∑ a_x) log((∑ a_x) / (∑ b_x)) ≤ ∑ a_x log(a_x / b_x)`
for nonnegative `a, b` with `0 < a x → 0 < b x`. Proved by rescaling the reference
masses to the same total and applying the pointwise tangent inequality for `log`. -/
theorem log_sum_ineq (s : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x)
    (hab : ∀ x ∈ s, 0 < a x → 0 < b x) :
    (∑ x ∈ s, a x) * Real.log ((∑ x ∈ s, a x) / ∑ x ∈ s, b x) ≤
      ∑ x ∈ s, a x * Real.log (a x / b x) := by
  rcases (sum_nonneg ha).eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg ha).mp h.symm
    rw [← h, zero_mul, sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul])]
  let r := (∑ x ∈ s, a x) / ∑ x ∈ s, b x
  have hB := support_sum_pos s ha hb hab h
  have hr : 0 < r := div_pos h hB
  have hscale : r * (∑ x ∈ s, b x) = ∑ x ∈ s, a x := div_mul_cancel₀ _ hB.ne'
  have point (x) (hx : x ∈ s) :
      a x * Real.log r + (a x - r * b x) ≤ a x * Real.log (a x / b x) := by
    have hk := klein_point (ha x hx) (mul_nonneg hr.le (hb x hx))
      (fun hp => mul_pos hr (hab x hx hp))
    rcases (ha x hx).eq_or_lt with hz | hp
    · simpa [← hz] using hk
    · have hq := hab x hx hp
      rw [Real.log_div hp.ne' (mul_pos hr hq).ne', Real.log_mul hr.ne' hq.ne'] at hk
      rw [Real.log_div hp.ne' hq.ne']
      linarith
  simpa only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hscale,
    sub_self, add_zero, r] using sum_le_sum point

/-- The uniform law on a nonempty finite alphabet. -/
def uniformDist [Nonempty α] : FinDist α where
  pmf _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by simp [Fintype.card_ne_zero]

private theorem uniform_ac [Nonempty α] (p : FinDist α) : AbsCont p uniformDist :=
  fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

private theorem weighted_log_div {a b : ℝ} (h : a ≠ 0 → b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha (h ha), mul_sub]

private theorem klDiv_uniform [Nonempty α] (p : FinDist α) :
    klDiv p uniformDist = Real.log (Fintype.card α) - entropy p := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [klDiv, uniformDist, weighted_log_div (fun _ => inv_ne_zero hc),
    Real.log_inv, mul_neg, sub_neg_eq_add, sum_add_distrib, ← sum_mul, p.sum_eq_one,
    one_mul, entropy]
  ring

/-- Maximum entropy bound: `H(p) ≤ log |α|`. -/
theorem entropy_le_log_card [Nonempty α] (p : FinDist α) :
    entropy p ≤ Real.log (Fintype.card α) := by
  have h := klDiv_nonneg (uniform_ac p)
  rwa [klDiv_uniform, sub_nonneg] at h

/-- Maximum entropy `H(p) = log |α|` characterizes the uniform distribution. -/
theorem entropy_eq_log_card_iff [Nonempty α] (p : FinDist α) :
    entropy p = Real.log (Fintype.card α) ↔ p = uniformDist := by
  rw [← klDiv_eq_zero_iff (uniform_ac p), klDiv_uniform, sub_eq_zero, eq_comm]

/-- Marginal law of the first coordinate. -/
def marginalFst (P : FinDist (α × β)) : FinDist α where
  pmf x := ∑ y, P.pmf (x, y)
  nonneg _ := sum_nonneg fun _ _ => P.nonneg _
  sum_eq_one := (Fintype.sum_prod_type P.pmf).symm.trans P.sum_eq_one

/-- Marginal law of the second coordinate. -/
def marginalSnd (P : FinDist (α × β)) : FinDist β where
  pmf y := ∑ x, P.pmf (x, y)
  nonneg _ := sum_nonneg fun _ _ => P.nonneg _
  sum_eq_one := by rw [sum_comm, ← Fintype.sum_prod_type P.pmf, P.sum_eq_one]

/-- Joint law of independent coordinates. -/
def prodDist (p : FinDist α) (q : FinDist β) : FinDist (α × β) where
  pmf z := p.pmf z.1 * q.pmf z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_eq_one := by simp [Fintype.sum_prod_type, ← mul_sum, q.sum_eq_one, p.sum_eq_one]

/-- Conditional law of the second coordinate given the first. -/
def condDist (P : FinDist (α × β)) (x : α) : FinDist β :=
  if h : (marginalFst P).pmf x = 0 then marginalSnd P else
    { pmf := fun y => P.pmf (x, y) / (marginalFst P).pmf x
      nonneg := fun y => div_nonneg (P.nonneg _) ((marginalFst P).nonneg _)
      sum_eq_one := by rw [← sum_div]; exact div_self h }

/-- Average entropy of the conditional laws. -/
def condEntropy (P : FinDist (α × β)) : ℝ :=
  ∑ x, (marginalFst P).pmf x * entropy (condDist P x)

private theorem joint_le_fst (P : FinDist (α × β)) (x : α) (y : β) :
    P.pmf (x, y) ≤ (marginalFst P).pmf x :=
  single_le_sum (fun z _ => P.nonneg (x, z)) (mem_univ y)

private theorem joint_le_snd (P : FinDist (α × β)) (x : α) (y : β) :
    P.pmf (x, y) ≤ (marginalSnd P).pmf y :=
  single_le_sum (fun z _ => P.nonneg (z, y)) (mem_univ x)

private theorem marginal_mul_cond (P : FinDist (α × β)) (x : α) (y : β) :
    (marginalFst P).pmf x * (condDist P x).pmf y = P.pmf (x, y) := by
  by_cases h : (marginalFst P).pmf x = 0
  · rw [h, zero_mul]
    exact le_antisymm (P.nonneg _) ((joint_le_fst P x y).trans_eq h)
  · simp only [condDist, dite_eq_right h]
    field_simp

private theorem entropy_eq_sum (p : FinDist α) :
    entropy p = ∑ x, Real.negMulLog (p.pmf x) := by
  simp [entropy, Real.negMulLog_eq_neg]

/-- Chain rule for Shannon entropy: `H(X, Y) = H(X) + H(Y | X)`. -/
theorem entropy_chain_rule (P : FinDist (α × β)) :
    entropy P = entropy (marginalFst P) + condEntropy P := by
  simp only [condEntropy, entropy_eq_sum, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp_rw [← marginal_mul_cond P x, Real.negMulLog_mul]
  rw [sum_add_distrib, ← sum_mul, (condDist P x).sum_eq_one, one_mul, ← mul_sum]

/-- Mutual information in nats. -/
def mutualInfo (P : FinDist (α × β)) : ℝ :=
  entropy (marginalFst P) + entropy (marginalSnd P) - entropy P

private theorem joint_ac (P : FinDist (α × β)) :
    AbsCont P (prodDist (marginalFst P) (marginalSnd P)) :=
  fun ⟨x, y⟩ h => mul_pos (h.trans_le (joint_le_fst P x y)) (h.trans_le (joint_le_snd P x y))

/-- Mutual information equals the relative entropy of the joint law to the product of marginals. -/
theorem mutualInfo_eq_klDiv (P : FinDist (α × β)) :
    mutualInfo P = klDiv P (prodDist (marginalFst P) (marginalSnd P)) := by
  have point (z : α × β) : P.pmf z * Real.log (P.pmf z /
      (prodDist (marginalFst P) (marginalSnd P)).pmf z) =
      P.pmf z * Real.log (P.pmf z) - P.pmf z * Real.log ((marginalFst P).pmf z.1) -
      P.pmf z * Real.log ((marginalSnd P).pmf z.2) := by
    rcases (P.nonneg z).eq_or_lt with hz | hp
    · simp [← hz]
    · have hx := hp.trans_le (joint_le_fst P z.1 z.2)
      have hy := hp.trans_le (joint_le_snd P z.1 z.2)
      simp only [prodDist, Real.log_div hp.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
      ring
  have fstSum : (∑ z, P.pmf z * Real.log ((marginalFst P).pmf z.1)) =
      ∑ x, (marginalFst P).pmf x * Real.log ((marginalFst P).pmf x) := by
    simp only [Fintype.sum_prod_type, ← sum_mul, marginalFst]
  have sndSum : (∑ z, P.pmf z * Real.log ((marginalSnd P).pmf z.2)) =
      ∑ y, (marginalSnd P).pmf y * Real.log ((marginalSnd P).pmf y) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← sum_mul, marginalSnd]
  simp only [mutualInfo, entropy, klDiv, point, sum_sub_distrib, fstSum, sndSum]
  ring

/-- Nonnegativity of mutual information: `I(X; Y) ≥ 0`. -/
theorem mutualInfo_nonneg (P : FinDist (α × β)) : 0 ≤ mutualInfo P := by
  rw [mutualInfo_eq_klDiv]
  exact klDiv_nonneg (joint_ac P)

/-- Mutual information vanishes if and only if the coordinates are independent. -/
theorem mutualInfo_eq_zero_iff (P : FinDist (α × β)) :
    mutualInfo P = 0 ↔ P = prodDist (marginalFst P) (marginalSnd P) := by
  rw [mutualInfo_eq_klDiv, klDiv_eq_zero_iff (joint_ac P)]

/-- Subadditivity of Shannon entropy: `H(X, Y) ≤ H(X) + H(Y)`. -/
theorem entropy_subadditivity (P : FinDist (α × β)) :
    entropy P ≤ entropy (marginalFst P) + entropy (marginalSnd P) :=
  sub_nonneg.mp (mutualInfo_nonneg P)

/-- Conditioning reduces entropy: `H(Y | X) ≤ H(Y)`. -/
theorem condEntropy_le_entropy (P : FinDist (α × β)) :
    condEntropy P ≤ entropy (marginalSnd P) := by
  linarith [entropy_subadditivity P, entropy_chain_rule P]

/-- Total variation distance between finite probability laws. -/
def tvDist (p q : FinDist α) : ℝ := (1 / 2) * ∑ x, |p.pmf x - q.pmf x|

/-- Relative entropy of Bernoulli laws with parameters `a` and `b`. -/
def binKlDiv (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

private theorem binKlDiv_self (a : ℝ) : binKlDiv a a = 0 := by
  simp [binKlDiv]

/-- For an upward change of the Bernoulli parameter, compare the cross entropy
at the two endpoints after subtracting the quadratic Pinsker term. -/
private theorem binary_pinsker_up {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    2 * (a - b) ^ 2 ≤ binKlDiv a b := by
  let F (t : ℝ) := -(a * Real.log t + (1 - a) * Real.log (1 - t)) - 2 * (a - t) ^ 2
  let D (t : ℝ) := (t - a) * (1 / (t * (1 - t)) - 4)
  have cont : ContinuousOn F (Set.Icc a b) := by
    intro t ht
    have ht₁ : 1 - t ≠ 0 := by linarith [ht.2]
    have c₁ : ContinuousAt (fun z : ℝ => a * Real.log z) t := by
      by_cases h : a = 0
      · simp only [h, zero_mul]
        exact continuousAt_const
      · have ht₀ : t ≠ 0 := ((lt_of_le_of_ne ha (Ne.symm h)).trans_le ht.1).ne'
        fun_prop (disch := assumption)
    apply ContinuousAt.continuousWithinAt
    dsimp [F]
    fun_prop (disch := assumption)
  have derivF (t : ℝ) (ht : t ∈ Set.Ioo a b) : HasDerivAt F (D t) t := by
    have ht₀ : t ≠ 0 := (ha.trans_lt ht.1).ne'
    have ht₁ : 1 - t ≠ 0 := by linarith [ht.2]
    have hlog := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log ht₁
    have hsq := (((hasDerivAt_const t a).sub (hasDerivAt_id t)).pow 2).const_mul 2
    convert ((((Real.hasDerivAt_log ht₀).const_mul a).add (hlog.const_mul (1 - a))).neg.sub hsq)
      using 1
    · funext z
      rfl
    · change D t = -(a * t⁻¹ + (1 - a) * ((0 - 1) / (1 - t))) -
        2 * (2 * (a - t) ^ (2 - 1) * (0 - 1))
      dsimp [D]
      field_simp
      ring
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope F D hab cont derivF
  have ht₀ := ha.trans_lt ht.1
  have ht₁ : 0 < 1 - t := by linarith [ht.2]
  have hfactor : 0 ≤ 1 / (t * (1 - t)) - 4 := by
    rw [sub_nonneg, le_div_iff₀ (mul_pos ht₀ ht₁)]
    nlinarith [sq_nonneg (1 - 2 * t)]
  have hD : 0 ≤ D t := mul_nonneg (sub_nonneg.mpr ht.1.le) hfactor
  rw [hs, le_div_iff₀ (sub_pos.mpr hab), zero_mul, sub_nonneg] at hD
  dsimp [F] at hD
  rw [binKlDiv, weighted_log_div (fun _ => (ha.trans_lt hab).ne'),
    weighted_log_div (fun _ => (sub_pos.mpr hb).ne')]
  linarith

/-- Binary Pinsker inequality: `2 (a - b)^2 ≤ D_KL(Bern(a) ‖ Bern(b))` in nats. -/
theorem binary_pinsker {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b)
    (hb₁ : b ≤ 1) (h₀ : 0 < a → 0 < b) (h₁ : a < 1 → b < 1) :
    2 * (a - b) ^ 2 ≤ binKlDiv a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact binary_pinsker_up ha₀ h (h₁ (h.trans_le hb₁))
  · simp [binKlDiv_self]
  · have hc := binary_pinsker_up (sub_nonneg.mpr ha₁) (sub_lt_sub_left h 1)
      (show 1 - b < 1 by linarith [h₀ (hb₀.trans_lt h)])
    simp only [binKlDiv, sub_sub_cancel] at hc ⊢
    linarith

private theorem compl_mass [DecidableEq α] (p : FinDist α) (s : Finset α) :
    ∑ x ∈ sᶜ, p.pmf x = 1 - ∑ x ∈ s, p.pmf x := by
  linarith [s.sum_add_sum_compl p.pmf, p.sum_eq_one]

/-- Data-processing lower bound: coarse-graining to a binary partition `{s, sᶜ}`
does not increase relative entropy. -/
theorem klDiv_ge_binKlDiv {p q : FinDist α} (s : Finset α) (h : AbsCont p q) :
    binKlDiv (∑ x ∈ s, p.pmf x) (∑ x ∈ s, q.pmf x) ≤ klDiv p q := by
  classical
  have lump (t : Finset α) := log_sum_ineq t p.pmf q.pmf
    (fun x _ => p.nonneg x) (fun x _ => q.nonneg x) (fun x _ => h x)
  simpa only [compl_mass, sum_add_sum_compl, binKlDiv, klDiv] using add_le_add (lump s) (lump sᶜ)

/-- Pinsker's inequality: `2 · TV(p, q)^2 ≤ D_KL(p ‖ q)` in nats. -/
theorem pinsker_ineq {p q : FinDist α} (h : AbsCont p q) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  classical
  let s := univ.filter (fun x => q.pmf x ≤ p.pmf x)
  have abs_in : (∑ x ∈ s, |p.pmf x - q.pmf x|) = ∑ x ∈ s, (p.pmf x - q.pmf x) :=
    sum_congr rfl fun _ hx => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hx).2)
  have abs_out : (∑ x ∈ sᶜ, |p.pmf x - q.pmf x|) = ∑ x ∈ sᶜ, (q.pmf x - p.pmf x) := by
    apply sum_congr rfl
    intro x hx
    have hx' : ¬ q.pmf x ≤ p.pmf x := by simpa [s] using hx
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx'))]
    ring
  have tv : tvDist p q = (∑ x ∈ s, p.pmf x) - ∑ x ∈ s, q.pmf x := by
    rw [tvDist, ← s.sum_add_sum_compl, abs_in, abs_out]
    simp only [sum_sub_distrib, compl_mass]
    ring
  have nn (r : FinDist α) (t : Finset α) : 0 ≤ ∑ x ∈ t, r.pmf x :=
    sum_nonneg fun x _ => r.nonneg x
  have le_one (r : FinDist α) : (∑ x ∈ s, r.pmf x) ≤ 1 := by
    simpa only [compl_mass, sub_nonneg] using nn r sᶜ
  have ac (t : Finset α) := support_sum_pos t (fun x _ => p.nonneg x)
    (fun x _ => q.nonneg x) (fun x _ => h x)
  have ac' := ac sᶜ
  simp only [compl_mass, sub_pos] at ac'
  rw [tv]
  exact (binary_pinsker (nn p s) (le_one p) (nn q s) (le_one q) (ac s) ac').trans
    (klDiv_ge_binKlDiv s h)

/-- Binary Shannon entropy in nats. -/
def binEntropy (t : ℝ) : ℝ := -(t * Real.log t + (1 - t) * Real.log (1 - t))

/-- The joint law with the observation placed in the first coordinate. -/
def swapDist (P : FinDist (α × β)) : FinDist (β × α) where
  pmf z := P.pmf (z.2, z.1)
  nonneg _ := P.nonneg _
  sum_eq_one := by
    rw [Fintype.sum_prod_type, sum_comm, ← Fintype.sum_prod_type P.pmf, P.sum_eq_one]

/-- Probability that the estimate differs from the first coordinate. -/
def errorProb (P : FinDist (α × β)) (f : β → α) [DecidableEq α] : ℝ :=
  ∑ z : α × β, if z.1 ≠ f z.2 then P.pmf z else 0

private def missMass [DecidableEq α] (p : FinDist α) (i : α) : ℝ :=
  ∑ x ∈ univ.erase i, p.pmf x

private theorem missMass_add [DecidableEq α] (p : FinDist α) (i : α) :
    missMass p i + p.pmf i = 1 :=
  (sum_erase_add univ p.pmf (mem_univ i)).trans p.sum_eq_one

/-- Split a fiber into the guessed symbol and the other symbols. Log-sum
bounds the latter contribution using their number and total mass. -/
private theorem entropy_le_error [DecidableEq α] (p : FinDist α) (i : α)
    (hcard : 2 ≤ Fintype.card α) :
    entropy p ≤ binEntropy (missMass p i) +
      missMass p i * Real.log ((Fintype.card α : ℝ) - 1) := by
  let s := univ.erase i
  have hc : (s.card : ℝ) = (Fintype.card α : ℝ) - 1 := by
    simp only [s, card_erase_of_mem (mem_univ i), card_univ]
    rw [Nat.cast_sub (show 1 ≤ Fintype.card α by omega), Nat.cast_one]
  have hpos : 0 < (Fintype.card α : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
    linarith
  have h := log_sum_ineq s p.pmf (fun _ => 1) (fun x _ => p.nonneg x)
    (fun _ _ => zero_le_one) (fun _ _ _ => zero_lt_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, hc, div_one] at h
  change missMass p i * Real.log (missMass p i / _) ≤ _ at h
  rw [weighted_log_div (fun _ => hpos.ne')] at h
  have he : 1 - missMass p i = p.pmf i := by linarith [missMass_add p i]
  rw [entropy, ← sum_erase_add univ _ (mem_univ i), binEntropy, he]
  dsimp [s] at h
  linarith

/-- Log-sum with reference masses equal to the mixing weights. -/
private theorem mix_mul_log (w : FinDist β) (u : β → ℝ) (hu : ∀ y, 0 ≤ u y) :
    (∑ y, w.pmf y * u y) * Real.log (∑ y, w.pmf y * u y) ≤
      ∑ y, w.pmf y * (u y * Real.log (u y)) := by
  have h := log_sum_ineq univ (fun y => w.pmf y * u y) w.pmf
    (fun y _ => mul_nonneg (w.nonneg y) (hu y)) (fun y _ => w.nonneg y)
    (fun y _ hp => pos_of_mul_pos_left hp (hu y))
  rw [w.sum_eq_one, div_one] at h
  apply h.trans_eq
  apply sum_congr rfl
  intro y _
  by_cases hz : w.pmf y = 0
  · simp [hz]
  · rw [mul_div_cancel_left₀ _ hz, mul_assoc]

private theorem mix_binEntropy (w : FinDist β) (e : β → ℝ)
    (h₀ : ∀ y, 0 ≤ e y) (h₁ : ∀ y, e y ≤ 1) :
    (∑ y, w.pmf y * binEntropy (e y)) ≤ binEntropy (∑ y, w.pmf y * e y) := by
  have hm : (∑ y, w.pmf y * (1 - e y)) = 1 - ∑ y, w.pmf y * e y := by
    simp only [mul_sub, mul_one, sum_sub_distrib, w.sum_eq_one]
  have h := mix_mul_log w (fun y => 1 - e y) (fun y => sub_nonneg.mpr (h₁ y))
  rw [hm] at h
  simp only [binEntropy, mul_neg, mul_add, sum_neg_distrib, sum_add_distrib]
  linarith [mix_mul_log w e h₀]

/-- Fano's inequality for the conditional entropy of the first coordinate
given the second, for an arbitrary deterministic estimate. -/
theorem fano_ineq [DecidableEq α] (P : FinDist (α × β)) (f : β → α)
    (hcard : 2 ≤ Fintype.card α) :
    condEntropy (swapDist P) ≤ binEntropy (errorProb P f) +
      errorProb P f * Real.log ((Fintype.card α : ℝ) - 1) := by
  let Q := swapDist P
  let w := marginalFst Q
  let e (y : β) := missMass (condDist Q y) (f y)
  have he₀ (y : β) : 0 ≤ e y := sum_nonneg fun x _ => (condDist Q y).nonneg x
  have he₁ (y : β) : e y ≤ 1 := by
    change missMass (condDist Q y) (f y) ≤ 1
    linarith [missMass_add (condDist Q y) (f y), (condDist Q y).nonneg (f y)]
  have total : (∑ y, w.pmf y * e y) = errorProb P f := by
    rw [errorProb, Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro y _
    simp only [e, missMass, w, mul_sum, marginal_mul_cond, ← sum_filter, filter_ne']
    rfl
  have bound := sum_le_sum (s := (univ : Finset β)) (fun y _ =>
    mul_le_mul_of_nonneg_left (entropy_le_error (condDist Q y) (f y) hcard) (w.nonneg y))
  change condEntropy Q ≤ ∑ y, w.pmf y * (binEntropy (e y) +
    e y * Real.log ((Fintype.card α : ℝ) - 1)) at bound
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, total] at bound
  have avg := mix_binEntropy w e he₀ he₁
  rw [total] at avg
  exact bound.trans (add_le_add_left avg _)

end

end InformationInequalities
