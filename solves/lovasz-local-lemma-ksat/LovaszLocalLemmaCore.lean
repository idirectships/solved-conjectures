import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The Lovász local lemma on finite spaces

The asymmetric lemma bounds the probability of avoiding a family of bad events.
Its induction gives a relative product bound between any two nested avoidance
events. On the Boolean cube, disjoint coordinate supports supply the required
independence, leading to criteria for hypergraph two-colorability and satisfiability.
-/

namespace LovaszLocalLemmaCore

open Finset
open scoped BigOperators

noncomputable section

section FiniteProbability

variable {Ω ι : Type*}

/-- Normalized nonnegative point masses on a finite sample space. -/
structure FiniteProbabilitySpace (Ω : Type*) [Fintype Ω] where
  μ : Ω → NNReal
  hμ : ∑ ω, μ ω = 1

/-- Total weight of an event, viewed as a real number. -/
def prob (μ : Ω → NNReal) (E : Finset Ω) : ℝ := ∑ ω ∈ E, (μ ω : ℝ)

/-- Conditional probability, using the real-valued convention for division by zero. -/
def condProb [DecidableEq Ω] (μ : Ω → NNReal) (A B : Finset Ω) : ℝ :=
  prob μ (A ∩ B) / prob μ B

theorem prob_nonneg (μ : Ω → NNReal) (E : Finset Ω) : 0 ≤ prob μ E :=
  sum_nonneg fun ω _ => (μ ω).coe_nonneg

theorem prob_mono (μ : Ω → NNReal) {E F : Finset Ω} (h : E ⊆ F) :
    prob μ E ≤ prob μ F :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => (μ ω).coe_nonneg

theorem prob_univ [Fintype Ω] {μ : Ω → NNReal} (hμ : ∑ ω, μ ω = 1) :
    prob μ univ = 1 := by
  unfold prob
  exact_mod_cast hμ

theorem prob_union_of_disjoint [DecidableEq Ω] (μ : Ω → NNReal) {E F : Finset Ω}
    (hd : Disjoint E F) : prob μ (E ∪ F) = prob μ E + prob μ F := sum_union hd

theorem prob_inter_le_right [DecidableEq Ω] (μ : Ω → NNReal) (E F : Finset Ω) :
    prob μ (E ∩ F) ≤ prob μ F := prob_mono μ inter_subset_right

theorem nonempty_of_prob_pos {μ : Ω → NNReal} {E : Finset Ω} (h : 0 < prob μ E) :
    E.Nonempty := by
  by_contra! he
  simp [he, prob] at h

variable [Fintype Ω] [DecidableEq Ω]

/-- Outcomes avoiding every event indexed by a member of the specified set. -/
def avoidEvent (A : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

@[simp] theorem mem_avoidEvent {A : ι → Finset Ω} {S : Finset ι} {ω : Ω} :
    ω ∈ avoidEvent A S ↔ ∀ j ∈ S, ω ∉ A j := by simp [avoidEvent]

@[simp] theorem avoidEvent_empty (A : ι → Finset Ω) : avoidEvent A ∅ = univ := by
  ext
  simp

theorem avoidEvent_antitone (A : ι → Finset Ω) : Antitone (avoidEvent A) :=
  fun _ _ h _ hω => mem_avoidEvent.mpr fun j hj => mem_avoidEvent.mp hω j (h hj)

variable [DecidableEq ι]

theorem avoidEvent_insert (A : ι → Finset Ω) (j : ι) (S : Finset ι) :
    avoidEvent A (insert j S) = avoidEvent A S \ A j := by
  ext
  simp [and_comm]

theorem prob_avoidEvent_insert (μ : Ω → NNReal) (A : ι → Finset Ω) (j : ι) (S : Finset ι) :
    prob μ (avoidEvent A (insert j S)) =
      prob μ (avoidEvent A S) - prob μ (A j ∩ avoidEvent A S) := by
  rw [avoidEvent_insert]
  let B := avoidEvent A S
  have h : B \ A j = B \ (A j ∩ B) := by ext; simp
  change prob μ (B \ A j) = prob μ B - prob μ (A j ∩ B)
  rw [h]
  exact sum_sdiff_eq_sub (inter_subset_right (s₁ := A j) (s₂ := B))

/-- Each event factors against joint avoidance of any family of non-neighbors. -/
def MutuallyIndepOutside (μ : Ω → NNReal) (A : ι → Finset Ω) (Γ : ι → Finset ι) : Prop :=
  ∀ i T, Disjoint T (insert i (Γ i)) →
    prob μ (A i ∩ avoidEvent A T) = prob μ (A i) * prob μ (avoidEvent A T)

end FiniteProbability

section Asymmetric

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
  {μ : Ω → NNReal} {A : ι → Finset Ω} {Γ : ι → Finset ι} {x : ι → ℝ}
  (hμ : ∑ ω, μ ω = 1) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
  (hind : MutuallyIndepOutside μ A Γ)
  (hbad : ∀ i, prob μ (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j))

include hx hind hbad in
/-- Relative avoidance and the one-event estimate, by strong induction on strict subsets
(`Finset.strongInductionOn`). The relative estimate strips off one index of the difference
at a time. -/
theorem asymmetric_lll_relative (S : Finset ι) :
    (∀ T ⊆ S, (∏ j ∈ S \ T, (1 - x j)) * prob μ (avoidEvent A T) ≤
      prob μ (avoidEvent A S)) ∧
    ∀ i ∉ S, prob μ (A i ∩ avoidEvent A S) ≤ x i * prob μ (avoidEvent A S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have relative (T : Finset ι) (hT : T ⊆ S) :
        (∏ j ∈ S \ T, (1 - x j)) * prob μ (avoidEvent A T) ≤ prob μ (avoidEvent A S) := by
      by_cases heq : S = T
      · simp [heq]
      obtain ⟨j, hjS, hjT⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hT (Ne.symm heq))
      let R := S.erase j
      have hjR : j ∉ R := notMem_erase _ _
      have hR : insert j R = S := insert_erase hjS
      have hTR : T ⊆ R := subset_erase.mpr ⟨hT, hjT⟩
      obtain ⟨hlower, hupper⟩ := ih R (erase_ssubset hjS)
      have hstep := hupper j hjR
      rw [← hR, prob_avoidEvent_insert, insert_sdiff_of_notMem _ hjT,
        prod_insert (fun h => hjR (mem_sdiff.mp h).1), mul_assoc]
      have := mul_le_mul_of_nonneg_left (hlower T hTR) (sub_nonneg.mpr (hx j).2.le)
      linarith
    refine ⟨relative, fun i hi => ?_⟩
    let T := S \ Γ i
    have hT : T ⊆ S := sdiff_subset
    have hd : Disjoint T (insert i (Γ i)) := by
      apply disjoint_left.mpr
      intro j hj
      obtain ⟨hjS, hjΓ⟩ := mem_sdiff.mp hj
      simpa [hjΓ] using (show j ≠ i from fun h => hi (h ▸ hjS))
    have hsub : S \ T ⊆ Γ i := by
      intro j hj
      by_contra hn
      exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, hn⟩)
    have hprod := prod_le_prod_of_subset_of_le_one₀ hsub
      (fun j _ => sub_nonneg.mpr (hx j).2.le)
      (fun j _ _ => sub_le_self 1 (hx j).1)
    calc
      prob μ (A i ∩ avoidEvent A S) ≤ prob μ (A i ∩ avoidEvent A T) :=
        prob_mono μ (inter_subset_inter_left (avoidEvent_antitone A hT))
      _ = prob μ (A i) * prob μ (avoidEvent A T) := hind i T hd
      _ ≤ (x i * ∏ j ∈ S \ T, (1 - x j)) * prob μ (avoidEvent A T) :=
        mul_le_mul_of_nonneg_right ((hbad i).trans (mul_le_mul_of_nonneg_left hprod (hx i).1))
          (prob_nonneg _ _)
      _ ≤ x i * prob μ (avoidEvent A S) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (relative T hT) (hx i).1

include hμ hx hind hbad in
/-- The joint product, positivity, and conditional bounds for an arbitrary subfamily. -/
theorem asymmetric_lll_invariant (S : Finset ι) :
    (∏ j ∈ S, (1 - x j)) ≤ prob μ (avoidEvent A S) ∧
    0 < prob μ (avoidEvent A S) ∧
    ∀ i ∉ S, prob μ (A i ∩ avoidEvent A S) ≤ x i * prob μ (avoidEvent A S) ∧
      condProb μ (A i) (avoidEvent A S) ≤ x i := by
  obtain ⟨hrel, hstep⟩ := asymmetric_lll_relative hx hind hbad S
  have hlow : (∏ j ∈ S, (1 - x j)) ≤ prob μ (avoidEvent A S) := by
    simpa [prob_univ hμ] using hrel ∅ (empty_subset S)
  have hpos := (prod_pos (fun j (_ : j ∈ S) => sub_pos.mpr (hx j).2)).trans_le hlow
  exact ⟨hlow, hpos, fun i hi => ⟨hstep i hi, (div_le_iff₀ hpos).mpr (hstep i hi)⟩⟩

variable [Fintype ι]
include hμ hx hind hbad

/-- Asymmetric Lovász local lemma: quantitative product lower bound on avoiding all bad events. -/
theorem asymmetric_lll_lower_bound :
    (∏ i, (1 - x i)) ≤ prob μ (avoidEvent A univ) :=
  (asymmetric_lll_invariant hμ hx hind hbad univ).1

/-- Asymmetric Lovász local lemma: avoiding all bad events has strictly positive probability. -/
theorem asymmetric_lll_pos : 0 < prob μ (avoidEvent A univ) :=
  (asymmetric_lll_invariant hμ hx hind hbad univ).2.1

/-- Asymmetric Lovász local lemma: there exists an outcome avoiding every bad event. -/
theorem asymmetric_lll_exists : ∃ ω : Ω, ∀ i : ι, ω ∉ A i := by
  obtain ⟨ω, hω⟩ := nonempty_of_prob_pos (asymmetric_lll_pos hμ hx hind hbad)
  exact ⟨ω, fun i => mem_avoidEvent.mp hω i (mem_univ i)⟩

end Asymmetric

section Symmetric

/-- The exponential constant in the degree bound, including degree zero. -/
theorem exp_inv_le_one_sub_pow (d : ℕ) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  by_cases hz : d = 0
  · simpa [hz] using inv_le_one_of_one_le₀ he.le
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hbase : 0 < 1 + 1 / (d : ℝ) := by positivity
  have hpow : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := calc
    _ ≤ Real.exp (1 / (d : ℝ)) ^ d :=
      pow_le_pow_left₀ hbase.le (by linarith [Real.add_one_le_exp (1 / (d : ℝ))]) d
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hrecip : 1 - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ := by
    field_simp
    ring
  rw [hrecip, inv_pow]
  exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos hbase d)).mpr hpow

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
  {μ : Ω → NNReal} {A : ι → Finset Ω} {Γ : ι → Finset ι} {p : ℝ} {d : ℕ}
  (hμ : ∑ ω, μ ω = 1) (hind : MutuallyIndepOutside μ A Γ)
  (hprob : ∀ i, prob μ (A i) ≤ p) (hdeg : ∀ i, (Γ i).card ≤ d)

include hμ hind hprob hdeg

/-- A constant witness for the asymmetric lemma at bounded degree. -/
theorem symmetric_lll_of_witness {r : ℝ} (hr : 0 ≤ r ∧ r < 1)
    (hw : p ≤ r * (1 - r) ^ d) :
    0 < prob μ (avoidEvent A univ) ∧ ∃ ω : Ω, ∀ i : ι, ω ∉ A i := by
  have hbad (i : ι) : prob μ (A i) ≤ r * ∏ _j ∈ Γ i, (1 - r) := by
    simp only [prod_const]
    exact (hprob i).trans (hw.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.mpr hr.2.le) (sub_le_self _ hr.1) (hdeg i)) hr.1))
  exact ⟨asymmetric_lll_pos hμ (fun _ => hr) hind hbad,
    asymmetric_lll_exists hμ (fun _ => hr) hind hbad⟩

/-- Symmetric local lemma under the exponential degree criterion. -/
theorem symmetric_lll_exp (hp : 0 ≤ p) (h : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < prob μ (avoidEvent A univ) ∧ ∃ ω : Ω, ∀ i : ι, ω ∉ A i := by
  by_cases hz : d = 0
  · subst d
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    have hlt : p < 1 := by
      by_contra! hp'
      exact (not_lt_of_ge h) ((Real.one_lt_exp_iff.mpr one_pos).trans_le
        (le_mul_of_one_le_right (Real.exp_pos _).le hp'))
    exact symmetric_lll_of_witness hμ hind hprob hdeg ⟨hp, hlt⟩ (by simp)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hden : 0 < (d : ℝ) + 1 := by positivity
  apply symmetric_lll_of_witness hμ hind hprob hdeg (r := 1 / ((d : ℝ) + 1))
    ⟨by positivity, (div_lt_one hden).mpr (by linarith)⟩
  calc
    p ≤ 1 / ((d : ℝ) + 1) * (Real.exp 1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), le_div_iff₀ hden]
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_inv_le_one_sub_pow d) (by positivity)

/-- Symmetric local lemma under the `4 * p * d ≤ 1` degree criterion for `d ≥ 1`. -/
theorem symmetric_lll_four (hp : 0 ≤ p) (hd : 1 ≤ d) (h : 4 * p * (d : ℝ) ≤ 1) :
    0 < prob μ (avoidEvent A univ) ∧ ∃ ω : Ω, ∀ i : ι, ω ∉ A i := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp' : 2 * p < 1 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hd')]
  apply symmetric_lll_of_witness hμ hind hprob hdeg (r := 2 * p) ⟨by positivity, hp'⟩
  have hbern : 1 - 2 * p * d ≤ (1 - 2 * p) ^ d := by
    simpa [sub_eq_add_neg, mul_comm (d : ℝ)] using
      (one_add_mul_le_pow (a := -(2 * p)) (by linarith) d)
  have hhalf : (1 / 2 : ℝ) ≤ (1 - 2 * p) ^ d := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hhalf)]

end Symmetric

section BooleanApplications

variable {V ι : Type*} [Fintype V]

/-- Every point of the Boolean cube has weight two to the negative dimension. -/
def uniformBoolProb (V : Type*) [Fintype V] (_ : V → Bool) : NNReal :=
  1 / 2 ^ Fintype.card V

variable [DecidableEq V]

@[simp] theorem sum_uniformBoolProb : ∑ c, uniformBoolProb V c = 1 := by
  simp [uniformBoolProb, Fintype.card_pi]

omit [DecidableEq V] in
theorem prob_uniformBool (E : Finset (V → Bool)) :
    prob (uniformBoolProb V) E = E.card / (2 : ℝ) ^ Fintype.card V := by
  simp [prob, uniformBoolProb, div_eq_mul_inv]

/-- Membership is determined by the coordinates belonging to the support. -/
def DependsOnlyOn (E : Finset (V → Bool)) (S : Finset V) : Prop :=
  ∀ c₁ c₂ : V → Bool, (∀ v ∈ S, c₁ v = c₂ v) → (c₁ ∈ E ↔ c₂ ∈ E)

/-- Swapping the coordinates of the second support between two assignments
bijects pairs satisfying the two events separately with pairs whose first
assignment satisfies both. -/
theorem prob_inter_of_disjoint_support {E F : Finset (V → Bool)} {S T : Finset V}
    (hE : DependsOnlyOn E S) (hF : DependsOnlyOn F T) (hd : Disjoint S T) :
    prob (uniformBoolProb V) (E ∩ F) = prob (uniformBoolProb V) E * prob (uniformBoolProb V) F := by
  let swap (q : (V → Bool) × (V → Bool)) : (V → Bool) × (V → Bool) :=
    (fun v => if v ∈ T then q.2 v else q.1 v, fun v => if v ∈ T then q.1 v else q.2 v)
  have hinv (q) : swap (swap q) = q := by
    apply Prod.ext <;> funext v <;> by_cases hv : v ∈ T <;> simp [swap, hv]
  let e : ((V → Bool) × (V → Bool)) ≃ _ := ⟨swap, swap, hinv, hinv⟩
  have hcard : (E ×ˢ F).card = ((E ∩ F) ×ˢ (univ : Finset (V → Bool))).card := by
    apply card_equiv e
    intro q
    have heq := hE q.1 (swap q).1 fun v hv => by simp [swap, disjoint_left.mp hd hv]
    have hfq := hF q.2 (swap q).1 fun v hv => by simp [swap, hv]
    simpa [e, mem_product] using and_congr heq hfq
  simp only [card_product, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const] at hcard
  simp only [prob_uniformBool]
  field_simp
  exact_mod_cast hcard.symm

variable [Fintype ι] [DecidableEq ι]

/-- The neighbors of an index are the other indices with overlapping supports. -/
def supportNeighbors (supp : ι → Finset V) (i : ι) : Finset ι :=
  (univ.erase i).filter fun j => ¬ Disjoint (supp i) (supp j)

omit [Fintype ι] [DecidableEq ι] in
theorem dependsOnlyOn_avoidEvent {A : ι → Finset (V → Bool)} {supp : ι → Finset V}
    (hA : ∀ i, DependsOnlyOn (A i) (supp i)) (T : Finset ι) :
    DependsOnlyOn (avoidEvent A T) (T.biUnion supp) := by
  intro a b hab
  simp only [mem_avoidEvent]
  exact forall_congr' fun j => forall_congr' fun hj =>
    not_congr (hA j a b fun v hv => hab v (mem_biUnion.mpr ⟨j, hj, hv⟩))

/-- On the uniform Boolean cube, coordinate-support events are mutually independent
outside their overlapping-support neighbors. -/
theorem mutuallyIndepOutside_of_support {A : ι → Finset (V → Bool)} {supp : ι → Finset V}
    (hA : ∀ i, DependsOnlyOn (A i) (supp i)) :
    MutuallyIndepOutside (uniformBoolProb V) A (supportNeighbors supp) := by
  intro i T hd
  apply prob_inter_of_disjoint_support (hA i) (dependsOnlyOn_avoidEvent hA T)
  apply disjoint_left.mpr
  intro v hvi hvT
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hvT
  have hout := disjoint_left.mp hd hj
  have hji : j ≠ i := fun h => hout (mem_insert.mpr (Or.inl h))
  have hmeet : ¬ Disjoint (supp i) (supp j) := fun h => disjoint_left.mp h hvi hvj
  exact hout (mem_insert_of_mem (by simp [supportNeighbors, hji, hmeet]))

/-- Assignments matching a prescribed pattern on a set of coordinates. -/
def cylinder (S : Finset V) (b : V → Bool) : Finset (V → Bool) :=
  univ.filter fun c => ∀ v ∈ S, c v = b v

@[simp] theorem mem_cylinder {S : Finset V} {b c : V → Bool} :
    c ∈ cylinder S b ↔ ∀ v ∈ S, c v = b v := by simp [cylinder]

/-- Prescribing one Boolean value on each of a set of coordinates costs one
factor of two per coordinate. -/
theorem prob_cylinder (S : Finset V) (b : V → Bool) :
    prob (uniformBoolProb V) (cylinder S b) = 1 / (2 : ℝ) ^ S.card := by
  let allowed (v : V) : Finset Bool := if v ∈ S then {b v} else univ
  have hc : cylinder S b = Fintype.piFinset allowed := by
    ext c
    simp only [mem_cylinder, Fintype.mem_piFinset]
    exact ⟨fun h v => by by_cases hv : v ∈ S <;> simp [allowed, hv, h],
      fun h v hv => by simpa [allowed, hv] using h v⟩
  have count : (cylinder S b).card * 2 ^ S.card = 2 ^ Fintype.card V := calc
    _ = (∏ v, (allowed v).card) * ∏ v, (if v ∈ S then 2 else 1) := by
      simp [hc]
    _ = ∏ _v : V, 2 := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro v _
      by_cases hv : v ∈ S <;> simp [allowed, hv]
    _ = _ := by simp
  rw [prob_uniformBool, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact_mod_cast count

/-- A support-based form convenient for events of probability at most a reciprocal. -/
theorem exists_avoiding_of_support {A : ι → Finset (V → Bool)} {supp : ι → Finset V}
    {d : ℕ} {M : ℝ} (hA : ∀ i, DependsOnlyOn (A i) (supp i))
    (hprob : ∀ i, prob (uniformBoolProb V) (A i) ≤ 1 / M)
    (hdeg : ∀ i, (supportNeighbors supp i).card ≤ d)
    (h : Real.exp 1 * ((d : ℝ) + 1) ≤ M) : ∃ c : V → Bool, ∀ i, c ∉ A i := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) h
  apply (symmetric_lll_exp sum_uniformBoolProb (mutuallyIndepOutside_of_support hA)
    hprob hdeg (by positivity) ?_).2
  calc
    Real.exp 1 * (1 / M) * ((d : ℝ) + 1) = (Real.exp 1 * ((d : ℝ) + 1)) / M := by ring
    _ ≤ 1 := (div_le_one hM).mpr h

/-! ### Hypergraph two-coloring -/

/-- An edge is monochromatic when its vertices all receive the same color. -/
def monochromaticEvent (e : Finset V) : Finset (V → Bool) :=
  cylinder e (fun _ => true) ∪ cylinder e (fun _ => false)

theorem dependsOnlyOn_monochromaticEvent (e : Finset V) :
    DependsOnlyOn (monochromaticEvent e) e := by
  intro a b hab
  simp only [monochromaticEvent, mem_union, mem_cylinder]
  constructor <;> rintro (h | h)
  · exact Or.inl fun v hv => (hab v hv).symm.trans (h v hv)
  · exact Or.inr fun v hv => (hab v hv).symm.trans (h v hv)
  · exact Or.inl fun v hv => (hab v hv).trans (h v hv)
  · exact Or.inr fun v hv => (hab v hv).trans (h v hv)

/-- On a nonempty edge, the two constant patterns are disjoint and equiprobable. -/
theorem prob_monochromaticEvent {e : Finset V} {k : ℕ} (he : e.card = k) (hk : 1 ≤ k) :
    prob (uniformBoolProb V) (monochromaticEvent e) = 2 / (2 : ℝ) ^ k := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by omega)
  have hd : Disjoint (cylinder e (fun _ => true)) (cylinder e (fun _ => false)) := by
    apply disjoint_left.mpr
    intro c htrue hfalse
    have heq := (mem_cylinder.mp htrue v hv).symm.trans (mem_cylinder.mp hfalse v hv)
    contradiction
  rw [monochromaticEvent, prob_union_of_disjoint _ hd, prob_cylinder, prob_cylinder, he]
  ring

/-- A nonempty `k`-edge is monochromatic with probability `1 / 2 ^ (k - 1)`. -/
theorem prob_monochromaticEvent_eq_inv {e : Finset V} {k : ℕ} (he : e.card = k) (hk : 1 ≤ k) :
    prob (uniformBoolProb V) (monochromaticEvent e) = 1 / (2 : ℝ) ^ (k - 1) := by
  rw [prob_monochromaticEvent he hk]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [pow_succ]
  field_simp

/-- A `k`-uniform hypergraph where each edge shares a vertex with at most `d` other edges
satisfying `e * (d + 1) ≤ 2 ^ (k - 1)` has a 2-coloring with both colors represented on
every edge. -/
theorem hypergraph_two_colorable_lll (edges : ι → Finset V) {k d : ℕ}
    (hsize : ∀ i, (edges i).card = k) (hk : 1 ≤ k)
    (hdeg : ∀ i, (supportNeighbors edges i).card ≤ d)
    (h : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (k - 1)) :
    ∃ c : V → Bool, ∀ i : ι,
      (∃ u ∈ edges i, c u = true) ∧ (∃ v ∈ edges i, c v = false) := by
  obtain ⟨c, hc⟩ := exists_avoiding_of_support
    (fun i => dependsOnlyOn_monochromaticEvent (edges i))
    (fun i => (prob_monochromaticEvent_eq_inv (hsize i) hk).le) hdeg h
  refine ⟨c, fun i => ?_⟩
  have hi := hc i
  simp only [monochromaticEvent, mem_union, mem_cylinder, not_or] at hi
  constructor
  · by_contra! hn
    exact hi.2 fun v hv => by simpa using hn v hv
  · by_contra! hn
    exact hi.1 fun v hv => by simpa using hn v hv

/-! ### Boolean satisfiability -/

/-- Assignments falsifying every literal of a clause, where a literal `(v, b)` is satisfied
when `c v = b`. -/
def falsifiedClause (C : Finset (V × Bool)) : Finset (V → Bool) :=
  univ.filter fun c => ∀ lit ∈ C, c lit.1 ≠ lit.2

@[simp] theorem mem_falsifiedClause {C : Finset (V × Bool)} {c : V → Bool} :
    c ∈ falsifiedClause C ↔ ∀ lit ∈ C, c lit.1 ≠ lit.2 := by simp [falsifiedClause]

theorem dependsOnlyOn_falsifiedClause (C : Finset (V × Bool)) :
    DependsOnlyOn (falsifiedClause C) (C.image Prod.fst) := by
  intro a b hab
  simp only [mem_falsifiedClause]
  exact forall_congr' fun lit => forall_congr' fun hl => by
    rw [hab _ (mem_image_of_mem _ hl)]

/-- Distinct variables determine a unique falsifying pattern on the clause support. -/
theorem prob_falsifiedClause {C : Finset (V × Bool)} {k : ℕ}
    (hsize : C.card = k) (hvars : (C.image Prod.fst).card = k) :
    prob (uniformBoolProb V) (falsifiedClause C) = 1 / (2 : ℝ) ^ k := by
  have hinj : Set.InjOn Prod.fst (C : Set (V × Bool)) :=
    card_image_iff.mp (hvars.trans hsize.symm)
  let b (v : V) := decide ((v, false) ∈ C)
  have hpattern (lit : V × Bool) (hl : lit ∈ C) : b lit.1 = !lit.2 := by
    obtain ⟨v, t⟩ := lit
    cases t with
    | false => simp [b, hl]
    | true =>
      have hn : (v, false) ∉ C := fun hf => by
        have heq := hinj hf hl (show (v, false).1 = (v, true).1 from rfl)
        cases heq
      simp [b, hn]
  have hevent : falsifiedClause C = cylinder (C.image Prod.fst) b := by
    ext c
    rw [mem_falsifiedClause, mem_cylinder]
    constructor
    · intro hf v hv
      obtain ⟨lit, hl, rfl⟩ := mem_image.mp hv
      rw [hpattern lit hl]
      exact Bool.eq_not.mpr (hf lit hl)
    · intro hc lit hl
      have hh := hc lit.1 (mem_image_of_mem _ hl)
      rw [hpattern lit hl] at hh
      exact Bool.eq_not.mp hh
  rw [hevent, prob_cylinder, hvars]

/-- A `k`-CNF formula with `k` distinct variables per clause where each clause shares a
variable with at most `d` other clauses satisfying `e * (d + 1) ≤ 2 ^ k` is satisfiable. -/
theorem ksat_satisfiable_lll (clauses : ι → Finset (V × Bool)) {k d : ℕ}
    (hsize : ∀ i, (clauses i).card = k)
    (hvars : ∀ i, ((clauses i).image Prod.fst).card = k)
    (hdeg : ∀ i, (supportNeighbors (fun j => (clauses j).image Prod.fst) i).card ≤ d)
    (h : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ k) :
    ∃ val : V → Bool, ∀ i : ι, ∃ lit ∈ clauses i, val lit.1 = lit.2 := by
  obtain ⟨c, hc⟩ := exists_avoiding_of_support
    (fun i => dependsOnlyOn_falsifiedClause (clauses i))
    (fun i => (prob_falsifiedClause (hsize i) (hvars i)).le) hdeg h
  refine ⟨c, fun i => ?_⟩
  by_contra hnone
  exact hc i (mem_falsifiedClause.mpr fun lit hl heq => hnone ⟨lit, hl, heq⟩)

end BooleanApplications

end
end LovaszLocalLemmaCore
