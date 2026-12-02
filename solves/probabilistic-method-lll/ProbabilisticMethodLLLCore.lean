import Mathlib

set_option autoImplicit false

namespace ProbabilisticMethodLLLCore

open Finset
open scoped BigOperators

noncomputable section

variable {Ω ι : Type*} [Fintype Ω]

def expect (w X : Ω → ℝ) : ℝ := ∑ ω, w ω * X ω

def prob (w : Ω → ℝ) (A : Set Ω) : ℝ := by
  classical exact ∑ ω, if ω ∈ A then w ω else 0

def uniform (Ω : Type*) [Fintype Ω] : Ω → ℝ := fun _ => 1 / Fintype.card Ω

theorem uniform_nonneg (ω : Ω) : 0 ≤ uniform Ω ω := by unfold uniform; positivity

theorem uniform_sum [Nonempty Ω] : ∑ ω, uniform Ω ω = 1 := by
  simp [uniform, Fintype.card_ne_zero]

variable {w : Ω → ℝ} (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)

include hw_nonneg in
theorem prob_nonneg (A : Set Ω) : 0 ≤ prob w A := by
  classical
  exact sum_nonneg fun ω _ => by split <;> simp_all

include hw_nonneg in
theorem prob_mono {A B : Set Ω} (h : A ⊆ B) : prob w A ≤ prob w B := by
  classical
  exact sum_le_sum fun ω _ => by
    by_cases ha : ω ∈ A
    · simp [ha, h ha]
    · simp [ha]; split <;> simp_all

include hw_sum in
theorem prob_univ : prob w Set.univ = 1 := by simpa [prob] using hw_sum

theorem prob_empty : prob w ∅ = 0 := by simp [prob]

include hw_nonneg in
private theorem prob_union_le (A B : Set Ω) : prob w (A ∪ B) ≤ prob w A + prob w B := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  exact sum_le_sum fun ω _ => by
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb, hw_nonneg]

include hw_nonneg in
theorem union_bound (S : Finset ι) (A : ι → Set Ω) :
    prob w (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, prob w (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prob_empty]
  | insert i S hi ih =>
    have he : (⋃ j ∈ insert i S, A j) = A i ∪ ⋃ j ∈ S, A j := by ext; simp
    rw [he, sum_insert hi]
    exact (prob_union_le hw_nonneg _ _).trans (add_le_add_right ih _)

include hw_nonneg hw_sum in
theorem exists_avoiding_of_sum_lt_one (S : Finset ι) (A : ι → Set Ω)
    (h : ∑ i ∈ S, prob w (A i) < 1) : ∃ ω, ∀ i ∈ S, ω ∉ A i := by
  classical
  by_contra hn
  push Not at hn
  have hall : (⋃ i ∈ S, A i) = Set.univ := Set.eq_univ_of_forall fun ω => by simpa using hn ω
  have hb := union_bound hw_nonneg S A
  rw [hall, prob_univ hw_sum] at hb
  linarith

include hw_sum in
private theorem univ_nonempty_of_sum : (univ : Finset Ω).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty] at hw_sum
  norm_num at hw_sum

include hw_nonneg hw_sum in
theorem exists_expect_le (X : Ω → ℝ) : ∃ ω, expect w X ≤ X ω := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ X (univ_nonempty_of_sum hw_sum)
  refine ⟨a, le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (ha ω (mem_univ ω)) (hw_nonneg ω)) ?_⟩
  rw [← sum_mul, hw_sum, one_mul]

include hw_nonneg hw_sum in
theorem exists_le_expect (X : Ω → ℝ) : ∃ ω, X ω ≤ expect w X := by
  obtain ⟨a, h⟩ := exists_expect_le hw_nonneg hw_sum (fun ω => -X ω)
  exact ⟨a, by simpa [expect] using h⟩

private theorem expect_count {α : Type*} (s : Finset α) (P : Ω → α → Prop)
    [DecidableRel P] :
    expect w (fun ω => ((s.filter (P ω)).card : ℝ)) =
      ∑ a ∈ s, prob w {ω | P ω a} := by
  classical
  simp only [expect, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, mul_sum, mul_ite, mul_one, mul_zero, prob, Set.mem_ofPred_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro ω _
  by_cases h : P ω a <;> simp [h]

private theorem prob_split (A B : Set Ω) :
    prob w (A ∩ B) + prob w (Aᶜ ∩ B) = prob w B := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by by_cases h : ω ∈ A <;> simp [h]

private theorem prob_reindex (e : Equiv.Perm Ω) (A B : Set Ω)
    (h : ∀ ω, e ω ∈ A ↔ ω ∈ B) : prob (uniform Ω) A = prob (uniform Ω) B := by
  classical
  unfold prob
  rw [← Equiv.sum_comp e (fun ω => if ω ∈ A then uniform Ω ω else 0)]
  simp only [h, uniform]

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An edge crosses a cut when its endpoint colors differ. -/
def cutEdgeCount (S : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ¬(e.map (fun v => decide (v ∈ S))).IsDiag).card

private theorem prob_colors_differ {u v : V} (huv : u ≠ v) :
    prob (uniform (V → Bool)) {a | a u ≠ a v} = 1 / 2 := by
  classical
  let E : Set (V → Bool) := {a | a u ≠ a v}
  let flip := Equiv.piCongrRight (fun z : V =>
    if z = u then Equiv.boolNot else Equiv.refl Bool)
  have h := prob_reindex flip E Eᶜ (by
    intro a
    change ((if u = u then Equiv.boolNot else Equiv.refl Bool) (a u) ≠
      (if v = u then Equiv.boolNot else Equiv.refl Bool) (a v)) ↔ ¬ a u ≠ a v
    simp [huv.symm, Equiv.boolNot])
  have hs := prob_split (w := uniform (V → Bool)) E Set.univ
  rw [Set.inter_univ, Set.inter_univ, prob_univ uniform_sum] at hs
  change prob _ E = _
  linarith

theorem max_cut :
    ∃ S : Finset V, (G.edgeFinset.card : ℝ) / 2 ≤ (cutEdgeCount G S : ℝ) ∧
      G.edgeFinset.card ≤ 2 * cutEdgeCount G S := by
  classical
  let side (a : V → Bool) := univ.filter (fun v => a v = true)
  have mean : expect (uniform (V → Bool)) (fun a => (cutEdgeCount G (side a) : ℝ)) =
      G.edgeFinset.card / 2 := by
    unfold cutEdgeCount
    rw [expect_count]
    calc
      _ = ∑ _e ∈ G.edgeFinset, (1 / 2 : ℝ) := by
        apply sum_congr rfl
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          have huv := Sym2.mk_isDiag_iff.not.mp (G.not_isDiag_of_mem_edgeFinset he)
          simpa [side] using prob_colors_differ huv
      _ = _ := by simp; ring
  obtain ⟨a, ha⟩ := exists_expect_le (uniform_nonneg (Ω := V → Bool)) uniform_sum
    (fun a => (cutEdgeCount G (side a) : ℝ))
  rw [mean] at ha
  exact ⟨side a, ha, by exact_mod_cast (show (G.edgeFinset.card : ℝ) ≤
    2 * cutEdgeCount G (side a) by linarith)⟩

/-- Permutations assign distinct ranks to the vertices of a closed neighborhood. -/
private def rank (σ : Equiv.Perm V) (v : V) := Fintype.equivFin V (σ v)

omit [DecidableEq V] in
private theorem rank_injective (σ : Equiv.Perm V) : Function.Injective (rank σ) :=
  (Fintype.equivFin V).injective.comp σ.injective

private def firstIn (s : Finset V) (σ : Equiv.Perm V) (v : V) : Prop :=
  ∀ z ∈ s, rank σ v ≤ rank σ z

private theorem prob_firstIn (s : Finset V) {v : V} (hv : v ∈ s) :
    prob (uniform (Equiv.Perm V)) {σ | firstIn s σ v} = 1 / s.card := by
  classical
  let P (z : V) := prob (uniform (Equiv.Perm V)) {σ | firstIn s σ z}
  -- Transposing two members of the set exchanges their chances of coming first.
  have equal (u : V) (hu : u ∈ s) : P u = P v := by
    let τ := Equiv.swap u v
    have closed (z : V) (hz : z ∈ s) : τ z ∈ s := by
      by_cases h : z = u
      · simpa [τ, h] using hv
      by_cases h' : z = v
      · simpa [τ, h'] using hu
      simpa [τ, Equiv.swap_apply_of_ne_of_ne h h'] using hz
    apply prob_reindex (Equiv.mulRight τ)
    intro σ
    change (∀ z ∈ s, rank σ (τ u) ≤ rank σ (τ z)) ↔ firstIn s σ v
    have hτ : τ u = v := Equiv.swap_apply_left _ _
    rw [hτ]
    exact ⟨fun h z hz => by simpa [τ] using h (τ z) (closed z hz),
      fun h z hz => h _ (closed z hz)⟩
  have count (σ : Equiv.Perm V) : (s.filter (firstIn s σ)).card = 1 := by
    obtain ⟨u, hu, hmin⟩ := exists_min_image s (rank σ) ⟨v, hv⟩
    apply card_eq_one.mpr
    refine ⟨u, ?_⟩
    ext z
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hz, h⟩ => rank_injective σ (le_antisymm (h u hu) (hmin z hz)),
      fun h => h ▸ ⟨hu, hmin⟩⟩
  have ht := expect_count (w := uniform (Equiv.Perm V)) s (firstIn s)
  simp only [count, Nat.cast_one, expect, mul_one, uniform_sum] at ht
  change 1 = ∑ u ∈ s, P u at ht
  rw [sum_congr rfl equal, sum_const, nsmul_eq_mul] at ht
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨v, hv⟩).ne')).mpr (by linarith)

private def closedNbr (v : V) := insert v (G.neighborFinset v)

theorem caro_wei : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
    ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ I.card := by
  classical
  let P (σ : Equiv.Perm V) (v : V) := firstIn (closedNbr G v) σ v
  let chosen (σ : Equiv.Perm V) := univ.filter (P σ)
  have mean := expect_count (w := uniform (Equiv.Perm V)) univ P
  obtain ⟨σ, hσ⟩ := exists_expect_le (uniform_nonneg (Ω := Equiv.Perm V)) uniform_sum
    (fun σ => ((chosen σ).card : ℝ))
  refine ⟨chosen σ, ?_, ?_⟩
  · apply G.isIndepSet_iff.mpr
    intro u hu v hv huv hadj
    have h₁ := (mem_filter.mp hu).2 v (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj))
    have h₂ := (mem_filter.mp hv).2 u (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hadj.symm))
    exact huv (rank_injective σ (le_antisymm h₁ h₂))
  · change expect _ (fun σ => ((univ.filter (P σ)).card : ℝ)) ≤ _ at hσ
    rw [mean] at hσ
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) hσ
    have h := prob_firstIn (closedNbr G v) (v := v) (mem_insert_self _ _)
    simpa [P, closedNbr, SimpleGraph.card_neighborFinset_eq_degree] using h.symm

def avgDegree : ℝ := (∑ v : V, (G.degree v : ℝ)) / Fintype.card V

theorem turan [Nonempty V] : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
    (Fintype.card V : ℝ) / (avgDegree G + 1) ≤ I.card := by
  obtain ⟨I, hi, hc⟩ := caro_wei G
  refine ⟨I, hi, le_trans ?_ hc⟩
  have cs := sq_sum_div_le_sum_sq_div univ (fun _ : V => (1 : ℝ))
    (g := fun v => (G.degree v : ℝ) + 1) (by intros; positivity)
  simp [sum_add_distrib] at cs
  simp only [one_div]
  refine le_trans (le_of_eq ?_) cs
  unfold avgDegree
  field_simp

end Graph

section LocalLemma

variable [DecidableEq ι] {A : ι → Set Ω} {Γ : ι → Finset ι} {x : ι → ℝ}

/-- The event that every index in a finite set is avoided. -/
def avoid (A : ι → Set Ω) (S : Finset ι) : Set Ω := ⋂ j ∈ S, (A j)ᶜ

omit [Fintype Ω] [DecidableEq ι] in
private theorem mem_avoid {ω : Ω} {S : Finset ι} : ω ∈ avoid A S ↔ ∀ j ∈ S, ω ∉ A j := by
  simp [avoid]

/-- Independence from simultaneous avoidance of any collection of nonneighbors. -/
def Dependency (w : Ω → ℝ) (A : ι → Set Ω) (Γ : ι → Finset ι) : Prop :=
  ∀ i T, Disjoint T (insert i (Γ i)) →
    prob w (A i ∩ avoid A T) = prob w (A i) * prob w (avoid A T)

variable (hind : Dependency w A Γ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
  (hbound : ∀ i, prob w (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j))

include hw_nonneg hind hx hbound in
private theorem local_induction (S : Finset ι) :
    (∀ T ⊆ S, (∏ j ∈ S \ T, (1 - x j)) * prob w (avoid A T) ≤ prob w (avoid A S)) ∧
    (∀ i ∉ S, prob w (A i ∩ avoid A S) ≤ x i * prob w (avoid A S)) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    -- Removing one index bounds the loss of avoidance probability by its factor.
    have lower (T : Finset ι) (hT : T ⊆ S) :
        (∏ j ∈ S \ T, (1 - x j)) * prob w (avoid A T) ≤ prob w (avoid A S) := by
      by_cases he : S ⊆ T
      · simp [Subset.antisymm he hT]
      obtain ⟨j, hj, hjT⟩ := Finset.not_subset.mp he
      let R := S.erase j
      have hr : R.card < n := hn ▸ card_lt_card (erase_ssubset hj)
      obtain ⟨lo, up⟩ := ih R.card hr R rfl
      have hTR : T ⊆ R := by
        intro a ha
        exact mem_erase.mpr ⟨fun h => hjT (h ▸ ha), hT ha⟩
      have hstep := up j (notMem_erase j S)
      have hsplit := prob_split (w := w) (A j) (avoid A R)
      have ha : (A j)ᶜ ∩ avoid A R = avoid A S := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_avoid]
        simp only [R, mem_erase]
        grind
      rw [ha] at hsplit
      have hd : S \ T = insert j (R \ T) := by
        ext a
        simp only [mem_sdiff, mem_insert, R, mem_erase]
        grind
      rw [hd, prod_insert (by simp [R]), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (lo T hTR) (sub_nonneg.mpr (hx j).2.le)).trans
        (by linarith)
    refine ⟨lower, ?_⟩
    intro i hi
    -- Independence factors out the nonneighbors. The relative bound restores the neighbors.
    let T := S \ Γ i
    have hT : T ⊆ S := sdiff_subset
    have hd : Disjoint T (insert i (Γ i)) := by
      apply Finset.disjoint_left.mpr
      intro j hj
      obtain ⟨hjS, hjΓ⟩ := mem_sdiff.mp hj
      simp only [mem_insert, not_or]
      exact ⟨fun h => hi (h ▸ hjS), hjΓ⟩
    have hs : S \ T ⊆ Γ i := by
      intro j hj
      by_contra hn
      exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, hn⟩)
    have hp := prod_le_prod_of_subset_of_le_one₀ (f := fun j => 1 - x j) hs
      (fun j _ => sub_nonneg.mpr (hx j).2.le) (fun j _ _ => sub_le_self _ (hx j).1)
    calc
      prob w (A i ∩ avoid A S) ≤ prob w (A i ∩ avoid A T) :=
        prob_mono hw_nonneg fun ω h => ⟨h.1, mem_avoid.mpr fun j hj => mem_avoid.mp h.2 j (hT hj)⟩
      _ = prob w (A i) * prob w (avoid A T) := hind i T hd
      _ ≤ (x i * ∏ j ∈ S \ T, (1 - x j)) * prob w (avoid A T) :=
        mul_le_mul_of_nonneg_right ((hbound i).trans (mul_le_mul_of_nonneg_left hp (hx i).1))
          (prob_nonneg hw_nonneg _)
      _ ≤ x i * prob w (avoid A S) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (lower T hT) (hx i).1

include hw_nonneg hw_sum hind hx hbound in
theorem local_bounds (S : Finset ι) :
    (∀ i ∉ S, prob w (A i ∩ avoid A S) ≤ x i * prob w (avoid A S)) ∧
    (∏ j ∈ S, (1 - x j)) ≤ prob w (avoid A S) ∧ 0 < prob w (avoid A S) := by
  obtain ⟨lo, up⟩ := local_induction hw_nonneg hind hx hbound S
  have h := lo ∅ (empty_subset S)
  simp [avoid, prob_univ hw_sum] at h
  exact ⟨up, h, lt_of_lt_of_le (prod_pos fun i _ => sub_pos.mpr (hx i).2) h⟩

variable [Fintype ι]

include hw_nonneg hw_sum hind hx hbound in
theorem asymmetric_lll :
    (∏ i, (1 - x i)) ≤ prob w (⋂ i, (A i)ᶜ) ∧
    0 < (∏ i, (1 - x i)) ∧ ∃ ω, ∀ i, ω ∉ A i := by
  have h := (local_bounds hw_nonneg hw_sum hind hx hbound univ).2
  simp [avoid] at h
  refine ⟨h.1, prod_pos fun i _ => sub_pos.mpr (hx i).2, ?_⟩
  have hn : (⋂ i, (A i)ᶜ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, prob_empty] at h
    linarith [h.2]
  simpa [Set.Nonempty] using hn

variable {p : ℝ} {d : ℕ}

include hw_nonneg hw_sum hind in
private theorem symmetric_of_scalar (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hp : ∀ i, prob w (A i) ≤ p) (hd : ∀ i, (Γ i).card ≤ d)
    (hs : p ≤ q * (1 - q) ^ d) : ∃ ω, ∀ i, ω ∉ A i := by
  apply (asymmetric_lll hw_nonneg hw_sum hind (x := fun _ => q) (fun _ => ⟨hq, hq'⟩) ?_).2.2
  intro i
  rw [prod_const]
  exact (hp i).trans (hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sub_nonneg.mpr hq'.le) (sub_le_self _ hq) (hd i)) hq))

include hw_nonneg hw_sum hind in
theorem symmetric_lll_exp (hp₀ : 0 ≤ p) (hp : ∀ i, prob w (A i) ≤ p)
    (hd : ∀ i, (Γ i).card ≤ d) (hc : Real.exp 1 * p * (d + 1) ≤ 1) :
    ∃ ω, ∀ i, ω ∉ A i := by
  -- With no neighbors, the event bound itself is an admissible local weight.
  by_cases hz : d = 0
  · subst d
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hp' : p < 1 := by
      simp at hc
      nlinarith [mul_nonneg (sub_nonneg.mpr he.le) hp₀]
    exact symmetric_of_scalar hw_nonneg hw_sum hind p hp₀ hp' hp hd (by simp)
  have hD : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  let q : ℝ := 1 / (d + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).mpr (by linarith)
  apply symmetric_of_scalar hw_nonneg hw_sum hind q hq.le hq' hp hd
  have hprod : (1 + (d : ℝ)⁻¹) * (1 - q) = 1 := by dsimp [q]; field_simp; ring
  have he := mul_le_mul_of_nonneg_right (Real.one_add_inv_pow_le_exp (n := d))
    (pow_nonneg (sub_nonneg.mpr hq'.le) d)
  rw [← mul_pow, hprod, one_pow] at he
  have hc' : Real.exp 1 * p ≤ q := (le_div_iff₀ (by positivity)).mpr hc
  apply le_of_mul_le_mul_left (a := Real.exp 1) _ (Real.exp_pos _)
  calc
    _ ≤ q := hc'
    _ ≤ q * (Real.exp 1 * (1 - q) ^ d) := le_mul_of_one_le_right hq.le he
    _ = _ := by ring

include hw_nonneg hw_sum hind in
theorem symmetric_lll_four (hd₁ : 1 ≤ d) (hp₀ : 0 ≤ p) (hp : ∀ i, prob w (A i) ≤ p)
    (hd : ∀ i, (Γ i).card ≤ d) (hc : 4 * p * d ≤ 1) : ∃ ω, ∀ i, ω ∉ A i := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  let q : ℝ := 1 / (2 * d)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).mpr (by linarith)
  apply symmetric_of_scalar hw_nonneg hw_sum hind q hq.le hq' hp hd
  have hb := one_add_mul_le_pow (a := -q) (by linarith) d
  have hid : (d : ℝ) * q = 1 / 2 := by dsimp [q]; field_simp
  have hhalf : 1 / 2 ≤ (1 - q) ^ d := by
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg, hid] at hb
    linarith
  have ht : 2 * p ≤ q := (le_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    p = (2 * p) * (1 / 2) := by ring
    _ ≤ q * (1 - q) ^ d := mul_le_mul_of_nonneg ht hhalf (mul_nonneg (by norm_num) hp₀)
      (pow_nonneg (sub_nonneg.mpr hq'.le) _)

end LocalLemma

section Product

private theorem uniform_as_ratio (B : Set Ω) :
    prob (uniform Ω) B = (∑ ω, B.indicator (fun _ => (1 : ℝ)) ω) / Fintype.card Ω := by
  classical
  simp only [prob, uniform, sum_div, Set.indicator_apply]
  apply sum_congr rfl
  intro ω _
  by_cases h : ω ∈ B <;> simp [h]

/-- Restricting a uniform point to the two factors gives a product distribution. -/
private theorem uniform_rectangle {L R : Type*} [Fintype L] [Fintype R]
    (e : Ω ≃ L × R) (P : Set L) (Q : Set R) :
    prob (uniform Ω) {ω | (e ω).1 ∈ P ∧ (e ω).2 ∈ Q} =
      prob (uniform L) P * prob (uniform R) Q := by
  classical
  rw [uniform_as_ratio, uniform_as_ratio, uniform_as_ratio, div_mul_div_comm,
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  congr 1
  let f (z : L × R) := P.indicator (fun _ => (1 : ℝ)) z.1 *
    Q.indicator (fun _ => (1 : ℝ)) z.2
  calc
    _ = ∑ ω, f (e ω) := by
      apply sum_congr rfl
      intro ω _
      by_cases h : (e ω).1 ∈ P <;> by_cases k : (e ω).2 ∈ Q <;> simp [f, h, k]
    _ = ∑ z, f z := Equiv.sum_comp e f
    _ = _ := by simp only [f, Fintype.sum_prod_type, sum_mul_sum]

private theorem uniform_singleton (v : Ω) :
    prob (uniform Ω) {v} = 1 / Fintype.card Ω := by
  classical
  simp [uniform_as_ratio, Set.indicator_apply]

end Product

section Satisfiability

variable {m k d : ℕ}

/-- One literal per variable, recorded by the Boolean value that makes it false. -/
structure Clause (m : ℕ) where
  vars : Finset (Fin m)
  falseValue : vars → Bool

def Clause.bad (C : Clause m) : Set (Fin m → Bool) :=
  {a | ∀ v : C.vars, a v = C.falseValue v}

def Clause.Satisfied (C : Clause m) (a : Fin m → Bool) : Prop :=
  ∃ v : C.vars, a v ≠ C.falseValue v

/-- A signed literal pairs its variable with the Boolean value that satisfies it. -/
def Clause.literals (C : Clause m) : Finset (Fin m × Bool) :=
  C.vars.attach.map ⟨fun v => (v.val, Bool.not (C.falseValue v)),
    fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩

theorem Clause.card_literals (C : Clause m) : C.literals.card = C.vars.card := by
  simp [Clause.literals]

theorem Clause.satisfied_iff_literal (C : Clause m) (a : Fin m → Bool) :
    C.Satisfied a ↔ ∃ l ∈ C.literals, a l.1 = l.2 := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨_, mem_map.mpr ⟨v, mem_attach _ _, rfl⟩, ?_⟩
    change a v = Bool.not (C.falseValue v)
    cases h : C.falseValue v <;> cases ha : a v <;> simp_all
  · rintro ⟨l, hl, ha⟩
    obtain ⟨v, _, rfl⟩ := mem_map.mp hl
    refine ⟨v, ?_⟩
    change a v = Bool.not (C.falseValue v) at ha
    cases h : C.falseValue v <;> simp_all

private def Clause.partition (C : Clause m) :
    (Fin m → Bool) ≃ (C.vars → Bool) × ({v // v ∉ C.vars} → Bool) :=
  Equiv.piEquivPiSubtypeProd (· ∈ C.vars) (fun _ => Bool)

private theorem Clause.bad_iff (C : Clause m) (a : Fin m → Bool) :
    a ∈ C.bad ↔ (C.partition a).1 = C.falseValue := funext_iff.symm

theorem bool_assignment_weight (a : Fin m → Bool) :
    uniform (Fin m → Bool) a = 1 / (2 : ℝ) ^ m := by simp [uniform]

theorem clause_bad_probability (C : Clause m) (hk : C.vars.card = k) :
    prob (uniform (Fin m → Bool)) C.bad = 1 / (2 : ℝ) ^ k := by
  let Q : Set ({v // v ∉ C.vars} → Bool) := Set.univ
  have h := uniform_rectangle C.partition {C.falseValue} Q
  have he : {a | (C.partition a).1 ∈ ({C.falseValue} : Set _) ∧ (C.partition a).2 ∈ Q} =
      C.bad := by ext a; simp [Q, C.bad_iff]
  rw [he, uniform_singleton, prob_univ uniform_sum, mul_one] at h
  simpa [Fintype.card_fun, hk] using h

variable [Fintype ι] [DecidableEq ι]

/-- Distinct clauses are neighbors exactly when they share a variable. -/
def clauseNeighbors (C : ι → Clause m) (i : ι) : Finset ι :=
  univ.filter fun j => j ≠ i ∧ ¬Disjoint (C i).vars (C j).vars

theorem clause_dependency (C : ι → Clause m) :
    Dependency (uniform (Fin m → Bool)) (fun i => (C i).bad) (clauseNeighbors C) := by
  classical
  intro i T hT
  let e := (C i).partition
  let B := avoid (fun j => (C j).bad) T
  let Q : Set ({v // v ∉ (C i).vars} → Bool) :=
    {b | e.symm ((C i).falseValue, b) ∈ B}
  have disj (j : ι) (hj : j ∈ T) : Disjoint (C i).vars (C j).vars := by
    have h := Finset.disjoint_left.mp hT hj
    by_contra hn
    have hji : j ≠ i := fun he => h (he ▸ mem_insert_self _ _)
    exact h (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hji, hn⟩))
  -- Nonneighbor clauses read only the coordinates of the complementary factor.
  have same (a : Fin m → Bool) : (e a).2 ∈ Q ↔ a ∈ B := by
    change e.symm ((C i).falseValue, (e a).2) ∈ B ↔ a ∈ B
    simp only [B, mem_avoid]
    have eqBad (j : ι) (hj : j ∈ T) :
        e.symm ((C i).falseValue, (e a).2) ∈ (C j).bad ↔ a ∈ (C j).bad := by
      unfold Clause.bad
      simp only [Set.mem_ofPred_eq]
      have eqv (v : (C j).vars) : e.symm ((C i).falseValue, (e a).2) v = a v := by
        have hv : v.val ∉ (C i).vars := fun h => Finset.disjoint_left.mp (disj j hj) h v.prop
        simp [e, Clause.partition, Equiv.piEquivPiSubtypeProd, hv]
      simp only [eqv]
    exact forall_congr' fun j => forall_congr' fun hj => not_congr (eqBad j hj)
  have hjoint := uniform_rectangle e {(C i).falseValue} Q
  have hleft := uniform_rectangle e {(C i).falseValue} Set.univ
  have hright := uniform_rectangle e Set.univ Q
  have joint : {a | (e a).1 ∈ ({(C i).falseValue} : Set _) ∧ (e a).2 ∈ Q} =
      (C i).bad ∩ B := by ext a; simp [same, Clause.bad_iff, e]
  have left : {a | (e a).1 ∈ ({(C i).falseValue} : Set _) ∧ (e a).2 ∈ Set.univ} =
      (C i).bad := by ext a; simp [e, Clause.bad_iff]
  have right : {a | (e a).1 ∈ Set.univ ∧ (e a).2 ∈ Q} = B := by ext a; simp [same]
  rw [left, prob_univ uniform_sum, mul_one] at hleft
  rw [right, prob_univ uniform_sum, one_mul] at hright
  rw [joint, ← hleft, ← hright] at hjoint
  exact hjoint

theorem kcnf_satisfiable (C : ι → Clause m) (hk : ∀ i, (C i).vars.card = k)
    (hd : ∀ i, (clauseNeighbors C i).card ≤ d)
    (hc : Real.exp 1 * (1 / (2 : ℝ) ^ k) * (d + 1) ≤ 1) :
    ∃ a : Fin m → Bool, ∀ i, (C i).Satisfied a := by
  obtain ⟨a, ha⟩ := symmetric_lll_exp uniform_nonneg uniform_sum (clause_dependency C)
    (by positivity) (fun i => (clause_bad_probability _ (hk i)).le) hd hc
  exact ⟨a, fun i => by simpa [Clause.bad, Clause.Satisfied] using ha i⟩

end Satisfiability

end

end ProbabilisticMethodLLLCore

