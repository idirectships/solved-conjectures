import Mathlib

/-!
# Extremal set-family inequalities: LYM, Sperner, Katona, and Erdős–Ko–Rado

For finite set families over `Fin n`, this module establishes the Lubell–Yamamoto–Meshalkin
(LYM) inequality and Sperner's theorem via permutation initial segments, followed by Katona's
cycle lemma on `ZMod n` and the Erdős–Ko–Rado bound for intersecting `k`-uniform families.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace HypergraphExtremalCore

open Finset

variable {n k : ℕ}

/-- A family of subsets of `Fin n` with no strict inclusion between distinct members. -/
def IsAntichainFamily (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B → A = B

/-- A family of subsets of `Fin n` in which every pair of members intersects (hence `∅ ∉ ℱ`). -/
def IsIntersecting (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty

/-- A `k`-uniform family of subsets of `Fin n`. -/
def IsUniform (k : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, A.card = k

section Permutations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation carrying one set onto another is determined by its two restrictions. -/
private def splitPermutation (s t : Finset α) :
    {σ : Equiv.Perm α // ∀ x, x ∈ s ↔ σ x ∈ t} ≃
      ((s ≃ t) × ({x : α // x ∉ s} ≃ {x : α // x ∉ t})) where
  toFun σ := (σ.1.subtypeEquiv σ.2, σ.1.subtypeEquiv fun x ↦ not_congr (σ.2 x))
  invFun p := ⟨Equiv.subtypeCongr p.1 p.2, fun x ↦ by
    by_cases hx : x ∈ s
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx, hx]
    · simpa [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx, hx] using (p.2 ⟨x, hx⟩).2⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ s
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]
  right_inv p := by
    apply Prod.ext <;> ext x <;> simp [Equiv.subtypeCongr]

theorem card_permutations_map (s t : Finset α) (h : s.card = t.card) :
    (univ.filter fun σ : Equiv.Perm α ↦ s.map σ.toEmbedding = t).card =
      s.card.factorial * (Fintype.card α - s.card).factorial := by
  classical
  have hm (σ : Equiv.Perm α) : s.map σ.toEmbedding = t ↔ ∀ x, x ∈ s ↔ σ x ∈ t := by
    constructor
    · rintro rfl x
      simp
    · intro hσ
      ext y
      obtain ⟨x, rfl⟩ := σ.surjective y
      simpa using hσ x
  simp_rw [hm]
  rw [← Fintype.card_subtype, Fintype.card_congr (splitPermutation s t), Fintype.card_prod]
  let e := Finset.equivOfCardEq h
  let ec : {x : α // x ∉ s} ≃ {x : α // x ∉ t} := Equiv.toCompl e
  rw [Fintype.card_equiv e, Fintype.card_equiv ec, Fintype.card_subtype_compl]
  simp

end Permutations

private def positionPrefix (n k : ℕ) : Finset (Fin n) := univ.filter fun x ↦ x.val < k

private theorem card_positionPrefix (hk : k ≤ n) : (positionPrefix n k).card = k := by
  apply Finset.card_eq_of_equiv_fin
  exact ⟨fun x ↦ ⟨x.1.val, (mem_filter.mp x.2).2⟩,
    fun x ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt hk⟩, by simp [positionPrefix]⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

def initialSegment (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (positionPrefix n k).map σ.toEmbedding

theorem initialSegment_mono (σ : Equiv.Perm (Fin n)) {i j : ℕ} (h : i ≤ j) :
    initialSegment σ i ⊆ initialSegment σ j :=
  map_subset_map.mpr (monotone_filter_right _ fun _ _ hx ↦ lt_of_lt_of_le hx h)

theorem card_initialSegment_permutations (A : Finset (Fin n)) :
    (univ.filter fun σ : Equiv.Perm (Fin n) ↦ initialSegment σ A.card = A).card =
      A.card.factorial * (n - A.card).factorial := by
  have h := card_positionPrefix (n := n) (k := A.card) (by simpa using A.card_le_univ)
  unfold initialSegment
  convert card_permutations_map (positionPrefix n A.card) A h using 1
  simp [h]

theorem initialSegment_pairwiseDisjoint {ℱ : Finset (Finset (Fin n))}
    (h : IsAntichainFamily ℱ) :
    (ℱ : Set (Finset (Fin n))).PairwiseDisjoint
      (fun A ↦ univ.filter fun σ : Equiv.Perm (Fin n) ↦ initialSegment σ A.card = A) := by
  intro A hA B hB hne
  apply Finset.disjoint_left.mpr
  intro σ ha hb
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  rcases le_total A.card B.card with hab | hba
  · exact hne (h A hA B hB (ea ▸ eb ▸ initialSegment_mono σ hab))
  · exact hne (h B hB A hA (eb ▸ ea ▸ initialSegment_mono σ hba)).symm

theorem lym_factorial {ℱ : Finset (Finset (Fin n))} (h : IsAntichainFamily ℱ) :
    ∑ A ∈ ℱ, A.card.factorial * (n - A.card).factorial ≤ n.factorial := by
  simp_rw [← card_initialSegment_permutations]
  rw [← card_biUnion (initialSegment_pairwiseDisjoint h)]
  simpa [Fintype.card_perm] using (Finset.card_le_univ (ℱ.biUnion fun A ↦
    univ.filter fun σ : Equiv.Perm (Fin n) ↦ initialSegment σ A.card = A))

/-- The Lubell–Yamamoto–Meshalkin (LYM) inequality over `ℚ` for an antichain on `Fin n`. -/
theorem lym_inequality {ℱ : Finset (Finset (Fin n))} (h : IsAntichainFamily ℱ) :
    ∑ A ∈ ℱ, (1 : ℚ) / (n.choose A.card : ℚ) ≤ 1 := by
  have hc (A : Finset (Fin n)) : A.card ≤ n := by simpa using A.card_le_univ
  simp_rw [Nat.cast_choose ℚ (hc _), one_div_div]
  rw [← sum_div, div_le_one (by exact_mod_cast Nat.factorial_pos n)]
  exact_mod_cast lym_factorial h

/-- Real-valued form of the LYM inequality for an antichain on `Fin n`. -/
theorem lym_inequality_real {ℱ : Finset (Finset (Fin n))} (h : IsAntichainFamily ℱ) :
    ∑ A ∈ ℱ, (1 : ℝ) / (n.choose A.card : ℝ) ≤ 1 := by
  have H := (Rat.cast_le (K := ℝ)).mpr (lym_inequality h)
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using H

/-- Sperner's theorem: an antichain on `Fin n` has size at most `C(n, ⌊n / 2⌋)`. -/
theorem sperner_theorem {ℱ : Finset (Finset (Fin n))} (h : IsAntichainFamily ℱ) :
    ℱ.card ≤ n.choose (n / 2) := by
  have hm : 0 < (n.choose (n / 2) : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have H : (ℱ.card : ℚ) / n.choose (n / 2) ≤ 1 := calc
    _ = ∑ _A ∈ ℱ, (1 : ℚ) / n.choose (n / 2) := by simp [div_eq_mul_inv]
    _ ≤ ∑ A ∈ ℱ, (1 : ℚ) / n.choose A.card := by
      apply sum_le_sum
      intro A _
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.choose_pos (by simpa using A.card_le_univ))
        (by exact_mod_cast Nat.choose_le_middle A.card n)
    _ ≤ 1 := lym_inequality h
  exact_mod_cast (div_le_one hm).mp H

/-- The `k` consecutive residues starting at `x` in the positive cyclic order (distinct when `k ≤ n`). -/
def cyclicArc (k : ℕ) (x : ZMod n) : Finset (ZMod n) :=
  (range k).image fun j : ℕ ↦ x + j

private theorem cast_inj_below {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = b) : a = b := by
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
    (ZMod.natCast_eq_natCast_iff' a b n).mp h

theorem card_cyclicArc (x : ZMod n) (hk : k ≤ n) : (cyclicArc k x).card = k := by
  rw [cyclicArc, card_image_of_injOn, card_range]
  intro a ha b hb hab
  exact cast_inj_below ((mem_range.mp ha).trans_le hk) ((mem_range.mp hb).trans_le hk)
    (add_left_cancel hab)

/-- When `2 * k ≤ n`, two length-`k` arcs whose starting points differ by `k` are disjoint. -/
theorem cyclicArc_disjoint_shift (hkn : 2 * k ≤ n) (x : ZMod n) :
    Disjoint (cyclicArc k x) (cyclicArc k (x + k)) := by
  apply disjoint_left.mpr
  rintro y hy hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  obtain ⟨b, hb, he⟩ := mem_image.mp hz
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have hc : ((k + b : ℕ) : ZMod n) = a := by
    rw [Nat.cast_add]
    exact add_left_cancel (by simpa [add_assoc] using he : x + (↑k + ↑b) = x + ↑a)
  have := cast_inj_below (by omega : k + b < n) (by omega : a < n) hc
  omega

/-- If `cyclicArc k z` meets `cyclicArc k x`, then for some `j < k`, either `x = z + j` or `x + k = z + j`. -/
private theorem exists_arc_label {z x : ZMod n}
    (h : (cyclicArc k z ∩ cyclicArc k x).Nonempty) :
    ∃ j : Fin k, x = z + (j.val : ZMod n) ∨ x + k = z + (j.val : ZMod n) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_inter.mp hy).1
  obtain ⟨b, hb, he⟩ := mem_image.mp (mem_inter.mp hy).2
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_cases hba : b ≤ a
  · refine ⟨⟨a - b, by omega⟩, Or.inl ?_⟩
    have hc : ((a - b : ℕ) : ZMod n) + b = a := by rw [← Nat.cast_add, Nat.sub_add_cancel hba]
    change x = z + ((a - b : ℕ) : ZMod n)
    linear_combination he - hc
  · refine ⟨⟨a + k - b, by omega⟩, Or.inr ?_⟩
    have hc : ((a + k - b : ℕ) : ZMod n) + b = a + k := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add]
    change x + k = z + ((a + k - b : ℕ) : ZMod n)
    linear_combination he - hc

/-- Katona's cycle lemma: at most `k` pairwise-intersecting length-`k` arcs exist on `ZMod n` when `1 ≤ k` and `2 * k ≤ n`. -/
theorem katona_cycle_lemma (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (S : Finset (ZMod n))
    (hS : (S : Set (ZMod n)).Pairwise fun x y ↦ (cyclicArc k x ∩ cyclicArc k y).Nonempty) :
    S.card ≤ k := by
  classical
  obtain h | ⟨z, hz⟩ := S.eq_empty_or_nonempty
  · simp [h]
  have labels (x : S) : ∃ j : Fin k,
      (x : ZMod n) = z + (j.val : ZMod n) ∨ (x : ZMod n) + k = z + (j.val : ZMod n) := by
    by_cases hx : z = x
    · exact ⟨⟨0, hk⟩, Or.inl (by simp [hx])⟩
    · exact exists_arc_label (hS hz x.2 hx)
  choose label hlabel using labels
  have paired (x y : S) (hxy : (x : ZMod n) + k = y) : x = y := by
    by_contra he
    have H := hS x.2 y.2 (fun e ↦ he (Subtype.ext e))
    rw [← hxy, disjoint_iff_inter_eq_empty.mp (cyclicArc_disjoint_shift hkn x)] at H
    exact not_nonempty_empty H
  have hinj : Function.Injective label := by
    intro x y he
    have hs := hlabel x
    rw [he] at hs
    rcases hs with hx | hx <;> rcases hlabel y with hy | hy
    · exact Subtype.ext (hx.trans hy.symm)
    · exact (paired y x (hy.trans hx.symm)).symm
    · exact paired x y (hx.trans hy.symm)
    · exact Subtype.ext (add_right_cancel (hx.trans hy.symm))
  simpa using Fintype.card_le_of_injective label hinj

/-- The arc in a cyclic ordering of the ground set. -/
def permutedArc [NeZero n] (k : ℕ) (σ : Equiv.Perm (Fin n)) (x : ZMod n) :
    Finset (Fin n) :=
  ((cyclicArc k x).map (ZMod.finEquiv n).symm.toEquiv.toEmbedding).map σ.toEmbedding

theorem card_arc_starts_le [NeZero n] (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hI : IsIntersecting ℱ) (σ : Equiv.Perm (Fin n)) :
    (univ.filter fun x ↦ permutedArc k σ x ∈ ℱ).card ≤ k := by
  apply katona_cycle_lemma hk hkn
  intro x hx y hy _
  have H := hI _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
  simpa only [permutedArc, ← map_inter, map_nonempty] using H

theorem card_arc_pairs [NeZero n] (A : Finset (Fin n)) (hA : A.card = k) :
    (univ.filter fun p : Equiv.Perm (Fin n) × ZMod n ↦ permutedArc k p.1 p.2 = A).card =
      n * k.factorial * (n - k).factorial := by
  have hk : k ≤ n := by simpa [← hA] using A.card_le_univ
  have H (x : ZMod n) :
      (univ.filter fun σ : Equiv.Perm (Fin n) ↦ permutedArc k σ x = A).card =
        k.factorial * (n - k).factorial := by
    let s := (cyclicArc k x).map (ZMod.finEquiv n).symm.toEquiv.toEmbedding
    have hs : s.card = k := by simp [s, card_cyclicArc x hk]
    change (univ.filter fun σ : Equiv.Perm (Fin n) ↦ s.map σ.toEmbedding = A).card = _
    convert card_permutations_map s A (hs.trans hA.symm) using 1
    simp [hs]
  rw [card_filter, Fintype.sum_prod_type_right]
  change (∑ x : ZMod n, ∑ σ : Equiv.Perm (Fin n), if permutedArc k σ x = A then 1 else 0) = _
  simp_rw [← card_filter, H]
  simp [ZMod.card, mul_assoc]

theorem erdos_ko_rado_count (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hI : IsIntersecting ℱ) (hU : IsUniform k ℱ) :
    ℱ.card * (n * k.factorial * (n - k).factorial) ≤ n.factorial * k := by
  let _ : NeZero n := ⟨by omega⟩
  let arc (p : Equiv.Perm (Fin n) × ZMod n) := permutedArc k p.1 p.2
  calc
    _ = ∑ A ∈ ℱ, (univ.filter fun p ↦ arc p = A).card :=
      (sum_const_nat fun A hA ↦ card_arc_pairs A (hU A hA)).symm
    _ = (univ.filter fun p ↦ arc p ∈ ℱ).card :=
      sum_card_fiberwise_eq_card_filter univ ℱ arc
    _ = ∑ σ : Equiv.Perm (Fin n), (univ.filter fun x ↦ permutedArc k σ x ∈ ℱ).card := by
      simp only [card_filter, Fintype.sum_prod_type, arc]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), k := sum_le_sum fun σ _ ↦ card_arc_starts_le hk hkn hI σ
    _ = _ := by simp [Fintype.card_perm]

/-- The Erdős–Ko–Rado theorem: an intersecting `k`-uniform family on `Fin n` with `1 ≤ k` and `2 * k ≤ n` has size at most `C(n - 1, k - 1)`. -/
theorem erdos_ko_rado (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hI : IsIntersecting ℱ) (hU : IsUniform k ℱ) :
    ℱ.card ≤ (n - 1).choose (k - 1) := by
  have H := erdos_ko_rado_count hk hkn hI hU
  have hbin : n * (n - 1).choose (k - 1) = n.choose k * k := by
    simpa [Nat.sub_add_cancel hk, Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  let w := n * k.factorial * (n - k).factorial
  have hw : 0 < w := by
    dsimp [w]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    ℱ.card * w ≤ n.factorial * k := H
    _ = (n.choose k * k) * k.factorial * (n - k).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)]
      ring
    _ = (n - 1).choose (k - 1) * w := by rw [← hbin]; dsimp [w]; ring

end HypergraphExtremalCore
