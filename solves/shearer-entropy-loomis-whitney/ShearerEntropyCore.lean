import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Entropy of finite distributions

Scope: finite alphabets only, with Shannon entropy measured in nats (natural
logarithm), without general measure-theoretic machinery. Conditioning uses
normalized fibers, with the unconditional marginal as a representative on
fibers of probability zero.

Gibbs' inequality bounds the expected logarithmic loss on each fiber. This
gives monotonicity under conditioning, which controls the entropy increments
in the proof of Shearer's covering inequality. The leave-one-out cover gives
Han's inequality, and applying it to a uniform law gives the discrete
Loomis–Whitney projection inequality.
-/

namespace ShearerEntropy

open Finset
open scoped BigOperators

noncomputable section

/-- A probability mass function on a finite alphabet. -/
@[ext] structure FinDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_eq_one : ∑ x, pmf x = 1

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Shannon entropy in nats, with the continuous value zero at mass zero. -/
def entropy (p : FinDist α) : ℝ := -(∑ x, p.pmf x * Real.log (p.pmf x))

/-- Shannon entropy is nonnegative. -/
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
def AbsolutelyContinuous (p q : FinDist α) : Prop := ∀ x, 0 < p.pmf x → 0 < q.pmf x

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
theorem klDiv_nonneg {p q : FinDist α} (h : AbsolutelyContinuous p q) : 0 ≤ klDiv p q := by
  have hsum := sum_le_sum (s := (univ : Finset α))
    (fun x _ => klein_point (p.nonneg x) (q.nonneg x) (h x))
  simpa [sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, klDiv] using hsum

/-- Equality in Gibbs' inequality characterizes identical distributions. -/
theorem klDiv_eq_zero_iff {p q : FinDist α} (h : AbsolutelyContinuous p q) :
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

private theorem entropy_le_cross {p q : FinDist α} (h : AbsolutelyContinuous p q) :
    entropy p ≤ -(∑ x, p.pmf x * Real.log (q.pmf x)) := by
  have he : klDiv p q = (∑ x, p.pmf x * Real.log (p.pmf x)) -
      ∑ x, p.pmf x * Real.log (q.pmf x) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rcases (p.nonneg x).eq_or_lt with hz | hp
    · simp [← hz]
    · rw [Real.log_div hp.ne' (h x hp).ne', mul_sub]
  have := klDiv_nonneg h
  unfold entropy
  linarith

/-- The uniform law on a nonempty finite subset of the alphabet. -/
def uniformOn [DecidableEq α] (S : Finset α) (hS : S.Nonempty) : FinDist α where
  pmf x := if x ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  sum_eq_one := by
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    simp [hc]

/-- The uniform distribution on `S` has entropy `log |S|`. -/
theorem entropy_uniformOn [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    entropy (uniformOn S hS) = Real.log S.card := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp [entropy, uniformOn, apply_ite Real.log, ite_mul, hc]

/-- Entropy is bounded by `log |S|` for any finite set `S` containing the positive support. -/
theorem entropy_le_log_card_of_support (p : FinDist α) (S : Finset α)
    (hs : ∀ x, 0 < p.pmf x → x ∈ S) : entropy p ≤ Real.log S.card := by
  classical
  obtain ⟨x, _, hx⟩ := (sum_pos_iff_of_nonneg (fun x _ => p.nonneg x)).mp
    (show 0 < ∑ x, p.pmf x by rw [p.sum_eq_one]; norm_num)
  have hS : S.Nonempty := ⟨x, hs x hx⟩
  let q := uniformOn S hS
  have hq (a) (ha : 0 < p.pmf a) : q.pmf a = (S.card : ℝ)⁻¹ := ite_eq_left (hs a ha)
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  apply (entropy_le_cross (q := q) (fun a ha => (hq a ha).symm ▸ inv_pos.mpr hc)).trans_eq
  have e (a) : p.pmf a * Real.log (q.pmf a) = p.pmf a * (-Real.log S.card) := by
    rcases (p.nonneg a).eq_or_lt with hz | hp
    · simp [← hz]
    · rw [hq a hp, Real.log_inv]
  simp_rw [e]
  rw [← sum_mul, p.sum_eq_one, one_mul, neg_neg]

/-- Entropy on a finite alphabet `α` is at most `log |α|`. -/
theorem entropy_le_log_card (p : FinDist α) : entropy p ≤ Real.log (Fintype.card α) :=
  entropy_le_log_card_of_support p univ (fun x _ => mem_univ x)

/-- Pushforward by a finite observable, computed by summing over its fibers. -/
def map [DecidableEq β] (f : α → β) (p : FinDist α) : FinDist β where
  pmf y := ∑ a, if f a = y then p.pmf a else 0
  nonneg y := sum_nonneg fun a _ => by split <;> simp [p.nonneg]
  sum_eq_one := by rw [sum_comm]; simpa using p.sum_eq_one

private theorem map_sum [DecidableEq β] (f : α → β) (p : FinDist α) (u : β → ℝ) :
    (∑ y, (map f p).pmf y * u y) = ∑ a, p.pmf a * u (f a) := by
  simp only [map, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem map_pos_iff [DecidableEq β] (p : FinDist α) (f : α → β) (y : β) :
    0 < (map f p).pmf y ↔ ∃ a, f a = y ∧ 0 < p.pmf a := by
  change 0 < ∑ a, (if f a = y then p.pmf a else 0) ↔ _
  rw [sum_pos_iff_of_nonneg (fun a _ => by split <;> simp [p.nonneg])]
  simp only [mem_univ, true_and]
  apply exists_congr
  intro a
  by_cases ha : f a = y <;> simp [ha]

private theorem entropy_map [DecidableEq β] (p : FinDist α) (f : α → β) :
    entropy (map f p) = -(∑ a, p.pmf a * Real.log ((map f p).pmf (f a))) := by
  rw [entropy, map_sum]

/-- Entropy depends only on the partition into fibers. -/
theorem entropy_map_eq_of_fibers [DecidableEq β] [DecidableEq γ] (p : FinDist α)
    (f : α → β) (g : α → γ) (h : ∀ a b, f a = f b ↔ g a = g b) :
    entropy (map f p) = entropy (map g p) := by
  rw [entropy_map, entropy_map]
  simp only [map, h]

@[simp] theorem map_id (p : FinDist α) [DecidableEq α] : map id p = p := by
  ext x
  simp [map]

section Conditioning

variable [DecidableEq β] [DecidableEq γ]

private theorem joint_row (p : FinDist α) (f : α → β) (g : α → γ) (y : β) :
    (∑ z, (map (fun a => (f a, g a)) p).pmf (y, z)) = (map f p).pmf y := by
  unfold map
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : f a = y <;> simp [h]

/-- The conditional law of `g` given `f = y`, falling back to the unconditional
marginal `map g p` on fibers of probability zero. -/
def condDist (p : FinDist α) (f : α → β) (g : α → γ) (y : β) : FinDist γ :=
  if h : (map f p).pmf y = 0 then map g p else
    { pmf := fun z => (map (fun a => (f a, g a)) p).pmf (y, z) / (map f p).pmf y
      nonneg := fun z => div_nonneg ((map _ p).nonneg _) ((map f p).nonneg y)
      sum_eq_one := by rw [← sum_div, joint_row, div_self h] }

private theorem marginal_mul_cond (p : FinDist α) (f : α → β) (g : α → γ) (y : β) (z : γ) :
    (map f p).pmf y * (condDist p f g y).pmf z = (map (fun a => (f a, g a)) p).pmf (y, z) := by
  by_cases h : (map f p).pmf y = 0
  · have hz := single_le_sum (fun t _ => (map (fun a => (f a, g a)) p).nonneg (y, t))
      (mem_univ z)
    rw [joint_row, h] at hz
    rw [h, zero_mul]
    exact le_antisymm ((map _ p).nonneg _) hz
  · simp only [condDist, dite_eq_right h]
    field_simp

/-- Conditional Shannon entropy `H(g | f)` (conditioning on the first observable `f`),
defined as the average of the fiber entropies. -/
def condEntropy (p : FinDist α) (f : α → β) (g : α → γ) : ℝ :=
  ∑ y, (map f p).pmf y * entropy (condDist p f g y)

/-- Conditional Shannon entropy is nonnegative. -/
theorem condEntropy_nonneg (p : FinDist α) (f : α → β) (g : α → γ) :
    0 ≤ condEntropy p f g :=
  sum_nonneg fun y _ => mul_nonneg ((map f p).nonneg y) (entropy_nonneg _)

private theorem cond_sum (p : FinDist α) (f : α → β) (g : α → γ) (u : β → γ → ℝ) :
    (∑ y, (map f p).pmf y * ∑ z, (condDist p f g y).pmf z * u y z) =
    ∑ a, p.pmf a * u (f a) (g a) := by
  simp_rw [mul_sum, ← mul_assoc, marginal_mul_cond]
  exact (Fintype.sum_prod_type (fun t : β × γ =>
    (map (fun a => (f a, g a)) p).pmf t * u t.1 t.2)).symm.trans
      (map_sum (fun a => (f a, g a)) p (fun t => u t.1 t.2))

private theorem condEntropy_eq_sum (p : FinDist α) (f : α → β) (g : α → γ) :
    condEntropy p f g = -(∑ a, p.pmf a * Real.log ((condDist p f g (f a)).pmf (g a))) := by
  simp only [condEntropy, entropy, mul_neg, sum_neg_distrib]
  rw [cond_sum]

private theorem cond_pos (p : FinDist α) (f : α → β) (g : α → γ) {a : α} (ha : 0 < p.pmf a) :
    0 < (condDist p f g (f a)).pmf (g a) := by
  have hj := (map_pos_iff p (fun x => (f x, g x)) _).2 ⟨a, rfl, ha⟩
  rw [← marginal_mul_cond] at hj
  exact pos_of_mul_pos_right hj ((map f p).nonneg _)

/-- The chain rule for any two finite observables. -/
theorem chain_rule (p : FinDist α) (f : α → β) (g : α → γ) :
    entropy (map (fun a => (f a, g a)) p) = entropy (map f p) + condEntropy p f g := by
  rw [entropy_map, entropy_map, condEntropy_eq_sum, ← neg_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  rcases (p.nonneg a).eq_or_lt with hz | ha
  · simp [← hz]
  · rw [← marginal_mul_cond, Real.log_mul ((map_pos_iff p f _).2 ⟨a, rfl, ha⟩).ne'
        (cond_pos p f g ha).ne', mul_add]

/-- Comparing each conditional law with a candidate law bounds conditional
entropy by the expected logarithmic loss of that candidate. -/
private theorem condEntropy_le_cross (p : FinDist α) (f : α → β) (g : α → γ)
    (q : β → FinDist γ) (hq : ∀ a, 0 < p.pmf a → 0 < (q (f a)).pmf (g a)) :
    condEntropy p f g ≤ -(∑ a, p.pmf a * Real.log ((q (f a)).pmf (g a))) := by
  rw [← cond_sum p f g (fun y z => Real.log ((q y).pmf z)), ← sum_neg_distrib]
  apply sum_le_sum
  intro y _
  by_cases hy : (map f p).pmf y = 0
  · simp [hy]
  · rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ ((map f p).nonneg _)
    apply entropy_le_cross
    intro z hz
    have hj := mul_pos (lt_of_le_of_ne ((map f p).nonneg _) (Ne.symm hy)) hz
    rw [marginal_mul_cond] at hj
    obtain ⟨a, he, ha⟩ := (map_pos_iff _ _ _).1 hj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hq a ha

/-- Conditioning reduces entropy. -/
theorem condEntropy_le_entropy (p : FinDist α) (f : α → β) (g : α → γ) :
    condEntropy p f g ≤ entropy (map g p) := by
  rw [entropy_map]
  exact condEntropy_le_cross p f g (fun _ => map g p)
    (fun a ha => (map_pos_iff p g _).2 ⟨a, rfl, ha⟩)

/-- Coarsening the conditioning observable can only increase conditional entropy. -/
theorem condEntropy_le_of_factor [DecidableEq δ] (p : FinDist α)
    (f : α → β) (g : α → γ) (r : β → δ) :
    condEntropy p f g ≤ condEntropy p (r ∘ f) g := by
  rw [condEntropy_eq_sum p (r ∘ f)]
  exact condEntropy_le_cross p f g (fun y => condDist p (r ∘ f) g (r y))
    (fun _ ha => cond_pos p (r ∘ f) g ha)

/-- Conditioning on an additional observable cannot increase conditional entropy:
`H(h | f, g) ≤ H(h | f)`. -/
theorem conditioning_on_more [DecidableEq δ] (p : FinDist α)
    (f : α → β) (g : α → γ) (h : α → δ) :
    condEntropy p (fun a => (f a, g a)) h ≤ condEntropy p f h :=
  condEntropy_le_of_factor p (fun a => (f a, g a)) h Prod.fst

/-- Subadditivity of joint entropy: `H(f, g) ≤ H(f) + H(g)`. -/
theorem subadditivity (p : FinDist α) (f : α → β) (g : α → γ) :
    entropy (map (fun a => (f a, g a)) p) ≤ entropy (map f p) + entropy (map g p) := by
  rw [chain_rule]
  exact add_le_add_right (condEntropy_le_entropy p f g) _

/-- Strong subadditivity of entropy: `H(f, g, h) + H(g) ≤ H(f, g) + H(g, h)`. -/
theorem strong_subadditivity [DecidableEq δ] (p : FinDist α)
    (f : α → β) (g : α → γ) (h : α → δ) :
    entropy (map (fun a => ((f a, g a), h a)) p) + entropy (map g p) ≤
    entropy (map (fun a => (f a, g a)) p) + entropy (map (fun a => (g a, h a)) p) := by
  rw [chain_rule p (fun a => (f a, g a)) h, chain_rule p g h]
  have e : condEntropy p (fun a => (f a, g a)) h ≤ condEntropy p g h :=
    condEntropy_le_of_factor p _ h Prod.snd
  linarith

end Conditioning

/-- Adjoining a deterministic function preserves the entropy of the source. -/
theorem entropy_graph [DecidableEq α] [DecidableEq β] (p : FinDist α) (f : α → β) :
    entropy (map (fun a => (a, f a)) p) = entropy p := by
  calc
    _ = entropy (map id p) := entropy_map_eq_of_fibers p _ id (by
      intro a b
      simp [Prod.mk.injEq]
      exact congrArg f)
    _ = entropy p := congrArg entropy (map_id p)

/-- A deterministic observable cannot have more entropy than its source. -/
theorem entropy_map_le [DecidableEq β] (p : FinDist α) (f : α → β) :
    entropy (map f p) ≤ entropy p := by
  classical
  have he : entropy (map (fun a => (f a, a)) p) = entropy p := by
    rw [← entropy_graph p f]
    apply entropy_map_eq_of_fibers
    intro a b
    simp [and_comm]
  have := (chain_rule p f id).symm.trans he
  linarith [condEntropy_nonneg p f id]

section Coordinates

variable {d : ℕ} {Ω : Fin d → Type*}

/-- Restriction of a tuple to a set of coordinates. -/
def proj (S : Finset (Fin d)) (x : ∀ i, Ω i) (i : S) : Ω i := x i

private theorem proj_eq_iff (S : Finset (Fin d)) (a b : ∀ i, Ω i) :
    proj S a = proj S b ↔ ∀ i ∈ S, a i = b i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

variable [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- Entropy of the marginal on a coordinate set. -/
def coordEntropy (p : FinDist (∀ i, Ω i)) (S : Finset (Fin d)) : ℝ :=
  entropy (map (proj S) p)

@[simp] theorem coordEntropy_univ (p : FinDist (∀ i, Ω i)) : coordEntropy p univ = entropy p := by
  unfold coordEntropy
  exact (entropy_map_eq_of_fibers p _ id (by
    intro a b
    rw [proj_eq_iff]
    simp [funext_iff])).trans (congrArg entropy (map_id p))

@[simp] theorem coordEntropy_empty (p : FinDist (∀ i, Ω i)) : coordEntropy p ∅ = 0 := by
  unfold coordEntropy
  rw [entropy_map]
  have hm (a : ∀ i, Ω i) : (map (proj ∅) p).pmf (proj ∅ a) = 1 := by
    simpa [map, proj_eq_iff] using p.sum_eq_one
  simp [hm]

private theorem coordEntropy_insert (p : FinDist (∀ i, Ω i)) (S : Finset (Fin d)) (i : Fin d) :
    coordEntropy p (insert i S) = coordEntropy p S + condEntropy p (proj S) (fun x => x i) := by
  unfold coordEntropy
  rw [← chain_rule]
  apply entropy_map_eq_of_fibers
  intro a b
  simp [proj_eq_iff, and_comm]

private theorem condEntropy_proj_mono (p : FinDist (∀ i, Ω i)) {S T : Finset (Fin d)}
    (hST : S ⊆ T) (i : Fin d) :
    condEntropy p (proj T) (fun x => x i) ≤ condEntropy p (proj S) (fun x => x i) :=
  condEntropy_le_of_factor (δ := ∀ j : S, Ω j) p (proj T) (fun x => x i)
    (fun y j => y ⟨j.val, hST j.property⟩)

/-- Shearer's inequality for an indexed cover. Repetitions count toward the
multiplicity. The proof adds one coordinate at a time to all the marginals. -/
theorem shearer {ι : Type*} [Fintype ι] (p : FinDist (∀ i, Ω i))
    (F : ι → Finset (Fin d)) (k : ℕ)
    (cover : ∀ i, k ≤ (univ.filter fun j => i ∈ F j).card) :
    (k : ℝ) * entropy p ≤ ∑ j, coordEntropy p (F j) := by
  classical
  suffices step : ∀ T : Finset (Fin d),
      (k : ℝ) * coordEntropy p T ≤ ∑ j, coordEntropy p (T ∩ F j) by
    simpa using step univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T _ ih =>
    let c := condEntropy p (proj T) (fun x => x i)
    have hc : 0 ≤ c := condEntropy_nonneg _ _ _
    have hj (j : ι) : coordEntropy p (T ∩ F j) + (if i ∈ F j then c else 0) ≤
        coordEntropy p (insert i T ∩ F j) := by
      by_cases h : i ∈ F j
      · have e : insert i T ∩ F j = insert i (T ∩ F j) := by ext; simp [h]
        rw [e, coordEntropy_insert, ite_eq_left h]
        exact add_le_add_right (condEntropy_proj_mono p inter_subset_left i) _
      · have e : insert i T ∩ F j = T ∩ F j := by ext; simp; grind
        simp [e, h]
    have hk : (k : ℝ) ≤ ((univ.filter fun j => i ∈ F j).card : ℝ) := by exact_mod_cast cover i
    calc
      (k : ℝ) * coordEntropy p (insert i T) = k * coordEntropy p T + k * c := by
        rw [coordEntropy_insert, mul_add]
      _ ≤ (∑ j, coordEntropy p (T ∩ F j)) + ((univ.filter fun j => i ∈ F j).card : ℝ) * c :=
        add_le_add ih (mul_le_mul_of_nonneg_right hk hc)
      _ = ∑ j, (coordEntropy p (T ∩ F j) + (if i ∈ F j then c else 0)) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ _ := sum_le_sum fun j _ => hj j

/-- Shearer's inequality for a finite set of coordinate sets. -/
theorem shearer_finset (p : FinDist (∀ i, Ω i)) (F : Finset (Finset (Fin d))) (k : ℕ)
    (cover : ∀ i, k ≤ (F.filter fun S => i ∈ S).card) :
    (k : ℝ) * entropy p ≤ ∑ S ∈ F, coordEntropy p S := by
  classical
  have hc (i : Fin d) : k ≤ (univ.filter fun j : F => i ∈ j.val).card := by
    rw [Finset.card_filter, Finset.sum_coe_sort F (fun S => if i ∈ S then 1 else 0),
      ← Finset.card_filter]
    exact cover i
  exact (shearer p (fun j : F => j.val) k hc).trans_eq (sum_coe_sort F (coordEntropy p))

/-- Han's inequality, including dimension zero. -/
theorem han (p : FinDist (∀ i, Ω i)) :
    ((d - 1 : ℕ) : ℝ) * entropy p ≤ ∑ i : Fin d, coordEntropy p (univ.erase i) := by
  apply shearer
  intro i
  have e : (univ.filter fun j : Fin d => i ∈ univ.erase j) = univ.erase i := by
    ext j
    simp [ne_comm]
  rw [e, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

/-- Han's inequality stated with real subtraction `(d : ℝ) - 1` for `d ≥ 1`. -/
theorem han_of_one_le (hd : 1 ≤ d) (p : FinDist (∀ i, Ω i)) :
    ((d : ℝ) - 1) * entropy p ≤ ∑ i : Fin d, coordEntropy p (univ.erase i) := by
  simpa [Nat.cast_sub hd] using han p

/-- The entropy of a uniform random tuple gives the discrete Loomis–Whitney
projection bound in every dimension for a nonempty set of tuples. -/
theorem loomis_whitney_of_nonempty (A : Finset (∀ i, Ω i)) (hA : A.Nonempty) :
    A.card ^ (d - 1) ≤ ∏ i : Fin d, (A.image (proj (univ.erase i))).card := by
  let p := uniformOn A hA
  let size (i : Fin d) := (A.image (proj (univ.erase i))).card
  have hsize (i : Fin d) : 0 < (size i : ℝ) := by
    exact_mod_cast (hA.image (proj (univ.erase i))).card_pos
  have hm (i : Fin d) : coordEntropy p (univ.erase i) ≤ Real.log (size i) := by
    apply entropy_le_log_card_of_support
    intro y hy
    obtain ⟨x, rfl, hx⟩ := (map_pos_iff _ _ _).1 hy
    apply mem_image_of_mem
    by_contra h
    simp [p, uniformOn, h] at hx
  have hlog := (han p).trans (sum_le_sum (fun i _ => hm i))
  rw [entropy_uniformOn] at hlog
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hreal : (A.card : ℝ) ^ (d - 1) ≤ ∏ i, (size i : ℝ) := by
    apply (Real.log_le_log_iff (pow_pos hc _) (prod_pos fun i _ => hsize i)).mp
    rwa [Real.log_pow, Real.log_prod (fun i _ => (hsize i).ne')]
  exact_mod_cast hreal

/-- Exact characterization of when the discrete Loomis–Whitney inequality holds,
including `A = ∅` and `d = 0`: it holds iff `A` is nonempty or `d ≠ 1`. When
`A = ∅` and `d = 1`, the left side is `0^0 = 1` and the right side is `0`. -/
theorem loomis_whitney_iff (A : Finset (∀ i, Ω i)) :
    (A.card ^ (d - 1) ≤ ∏ i : Fin d, (A.image (proj (univ.erase i))).card) ↔
      A.Nonempty ∨ d ≠ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · cases d with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n => simp
  · exact iff_of_true (loomis_whitney_of_nonempty A hA) (Or.inl hA)

end Coordinates
end
end ShearerEntropy
