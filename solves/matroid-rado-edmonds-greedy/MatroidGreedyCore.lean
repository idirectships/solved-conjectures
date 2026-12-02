import Mathlib

/-!
# Finite matroids, rank submodularity, and the Rado–Edmonds greedy theorem

This module develops finite matroids from the independent-set axioms and proves:
- `basis_card_eq` and `basis_exchange`: basis equicardinality and symmetric basis exchange.
- `rk_submodular`: submodularity of the matroid rank function `rk`.
- `rado_edmonds_greedy_optimal`: for any nonnegative weight function `w` and any
  non-increasing order `L` (with arbitrary tie-breaking), `greedyOn` maximizes total weight
  over all independent sets.
- `rado_edmonds_converse` and `rado_edmonds_iff`: full Rado–Edmonds characterization —
  a finite hereditary family satisfies the augmentation axiom if and only if the greedy
  algorithm is optimal for every nonnegative weight function and every tie ordering.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace MatroidGreedyCore

open scoped Classical

/-- A finite hereditary (downward-closed, nonempty) set system on a finite ground set `E`. -/
structure FinHereditary (E : Type*) [Fintype E] [DecidableEq E] where
  Indep : Finset E → Prop
  indep_empty : Indep ∅
  indep_subset : ∀ {I J : Finset E}, I ⊆ J → Indep J → Indep I

/-- A finite matroid on `E`: a finite hereditary set system satisfying the independent-set
augmentation axiom. -/
structure FinMatroid (E : Type*) [Fintype E] [DecidableEq E] extends FinHereditary E where
  indep_aug : ∀ {I J : Finset E}, Indep I → Indep J → I.card < J.card →
    ∃ e ∈ J \ I, Indep (insert e I)

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace FinMatroid

variable (M : FinMatroid E) {A B I B₁ B₂ : Finset E} {e : E}

/-- `B` is a basis of the restriction to `A` (a maximal independent subset of `A`). -/
def IsBasisIn (A B : Finset E) : Prop :=
  B ⊆ A ∧ M.Indep B ∧ ∀ I, I ⊆ A → M.Indep I → B ⊆ I → I = B

/-- `B` is a basis of `M` (a maximal independent subset of `E`). -/
def IsBasis (B : Finset E) : Prop :=
  M.Indep B ∧ ∀ I, M.Indep I → B ⊆ I → I = B

theorem exists_basisIn_superset (hIA : I ⊆ A) (hI : M.Indep I) :
    ∃ B, I ⊆ B ∧ M.IsBasisIn A B := by
  let candidates := A.powerset.filter (fun J => I ⊆ J ∧ M.Indep J)
  have mem_iff (J : Finset E) : J ∈ candidates ↔ J ⊆ A ∧ I ⊆ J ∧ M.Indep J := by
    simp [candidates]
  obtain ⟨B, hB, hmax⟩ := candidates.exists_max_image Finset.card
    ⟨I, (mem_iff I).2 ⟨hIA, fun _ h => h, hI⟩⟩
  obtain ⟨hBA, hIB, hiB⟩ := (mem_iff B).1 hB
  refine ⟨B, hIB, hBA, hiB, fun J hJA hiJ hBJ => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hBJ
    (hmax J ((mem_iff J).2 ⟨hJA, hIB.trans hBJ, hiJ⟩))).symm

private theorem basisIn_univ_iff : M.IsBasisIn Finset.univ B ↔ M.IsBasis B := by
  simp [IsBasisIn, IsBasis]

theorem exists_basis_superset (hI : M.Indep I) : ∃ B, I ⊆ B ∧ M.IsBasis B := by
  obtain ⟨B, hIB, hB⟩ := M.exists_basisIn_superset (Finset.subset_univ I) hI
  exact ⟨B, hIB, M.basisIn_univ_iff.mp hB⟩

private theorem card_le_basisIn (hB : M.IsBasisIn A B) (hIA : I ⊆ A)
    (hI : M.Indep I) : I.card ≤ B.card := by
  by_contra! h
  obtain ⟨x, hx, hi⟩ := M.indep_aug hB.2.1 hI h
  obtain ⟨hxI, hxB⟩ := Finset.mem_sdiff.mp hx
  have heq := hB.2.2 _ (Finset.insert_subset (hIA hxI) hB.1) hi (Finset.subset_insert x B)
  exact hxB (heq ▸ Finset.mem_insert_self x B)

theorem basisIn_card_eq (h₁ : M.IsBasisIn A B₁) (h₂ : M.IsBasisIn A B₂) :
    B₁.card = B₂.card :=
  le_antisymm (M.card_le_basisIn h₂ h₁.1 h₁.2.1) (M.card_le_basisIn h₁ h₂.1 h₂.2.1)

theorem basis_card_eq (h₁ : M.IsBasis B₁) (h₂ : M.IsBasis B₂) : B₁.card = B₂.card :=
  M.basisIn_card_eq (M.basisIn_univ_iff.mpr h₁) (M.basisIn_univ_iff.mpr h₂)

/-- Basis exchange axiom: for bases `B₁, B₂` and `e ∈ B₁ \ B₂`, there exists `f ∈ B₂ \ B₁`
such that `insert f (B₁.erase e)` is a basis. -/
theorem basis_exchange (h₁ : M.IsBasis B₁) (h₂ : M.IsBasis B₂) (he : e ∈ B₁ \ B₂) :
    ∃ f ∈ B₂ \ B₁, M.IsBasis (insert f (B₁.erase e)) := by
  obtain ⟨he₁, he₂⟩ := Finset.mem_sdiff.mp he
  have hsize := Finset.card_erase_add_one he₁
  have heq := M.basis_card_eq h₁ h₂
  obtain ⟨f, hf, hi⟩ := M.indep_aug (M.indep_subset (Finset.erase_subset e B₁) h₁.1)
    h₂.1 (by omega)
  obtain ⟨hf₂, hf'⟩ := Finset.mem_sdiff.mp hf
  have hfe : f ≠ e := fun h => he₂ (h ▸ hf₂)
  refine ⟨f, Finset.mem_sdiff.mpr ⟨hf₂, fun hf₁ => hf' (Finset.mem_erase.mpr ⟨hfe, hf₁⟩)⟩,
    hi, fun J hiJ hsub => ?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_insert_of_notMem hf', hsize]
  exact M.card_le_basisIn (M.basisIn_univ_iff.mpr h₁) (Finset.subset_univ _) hiJ

/-- Matroid rank of `A`: maximum cardinality of an independent subset of `A`. -/
noncomputable def rk (A : Finset E) : ℕ :=
  (A.powerset.filter M.Indep).sup Finset.card

theorem card_le_rk (hIA : I ⊆ A) (hI : M.Indep I) : I.card ≤ M.rk A :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIA, hI⟩)

theorem basisIn_card_eq_rk (hB : M.IsBasisIn A B) : B.card = M.rk A := by
  refine le_antisymm (M.card_le_rk hB.1 hB.2.1) (Finset.sup_le fun J hJ => ?_)
  obtain ⟨hJA, hiJ⟩ := Finset.mem_filter.mp hJ
  exact M.card_le_basisIn hB (Finset.mem_powerset.mp hJA) hiJ

theorem exists_basisIn_card_eq_rk (A : Finset E) :
    ∃ B, M.IsBasisIn A B ∧ B.card = M.rk A := by
  obtain ⟨B, _, hB⟩ := M.exists_basisIn_superset (Finset.empty_subset A) M.indep_empty
  exact ⟨B, hB, M.basisIn_card_eq_rk hB⟩

theorem rk_le_card (A : Finset E) : M.rk A ≤ A.card := by
  obtain ⟨B, hB, hrank⟩ := M.exists_basisIn_card_eq_rk A
  rw [← hrank]
  exact Finset.card_le_card hB.1

theorem rk_empty : M.rk ∅ = 0 := Nat.eq_zero_of_le_zero (M.rk_le_card ∅)

theorem rk_nonneg (A : Finset E) : 0 ≤ M.rk A := Nat.zero_le _

theorem rk_mono (h : A ⊆ B) : M.rk A ≤ M.rk B := by
  obtain ⟨J, hJ, hrank⟩ := M.exists_basisIn_card_eq_rk A
  rw [← hrank]
  exact M.card_le_rk (hJ.1.trans h) hJ.2.1

theorem rk_insert_le (e : E) (A : Finset E) : M.rk (insert e A) ≤ M.rk A + 1 := by
  obtain ⟨B, hB, hrank⟩ := M.exists_basisIn_card_eq_rk (insert e A)
  rw [← hrank]
  have h : B.erase e ⊆ A := by
    intro x hx
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (hB.1 hmem)).resolve_left hne
  have hle := M.card_le_rk h (M.indep_subset (Finset.erase_subset e B) hB.2.1)
  by_cases he : e ∈ B
  · have := Finset.card_erase_add_one he
    omega
  · rw [Finset.erase_eq_of_notMem he] at hle
    omega

/-- Submodularity of the matroid rank function: `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`. -/
theorem rk_submodular (A B : Finset E) :
    M.rk (A ∪ B) + M.rk (A ∩ B) ≤ M.rk A + M.rk B := by
  obtain ⟨I, hI, hrank⟩ := M.exists_basisIn_card_eq_rk (A ∩ B)
  rw [← hrank]
  obtain ⟨J, hIJ, hJ⟩ := M.exists_basisIn_superset
    (hI.1.trans Finset.inter_subset_left) hI.2.1
  obtain ⟨K, hJK, hK⟩ := M.exists_basisIn_superset
    (hJ.1.trans (Finset.subset_union_left (s₂ := B))) hJ.2.1
  have hKA : K ∩ A = J := hJ.2.2 _ Finset.inter_subset_right
    (M.indep_subset Finset.inter_subset_left hK.2.1) (Finset.subset_inter hJK hJ.1)
  have hsub : I ∪ (K \ A) ⊆ B := by
    apply Finset.union_subset (hI.1.trans Finset.inter_subset_right)
    intro x hx
    obtain ⟨hxK, hxA⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hK.1 hxK)).resolve_left hxA
  have hle := M.card_le_rk hsub (M.indep_subset
    (Finset.union_subset (hIJ.trans hJK) Finset.sdiff_subset) hK.2.1)
  have hd : Disjoint I (K \ A) := Finset.disjoint_left.mpr fun _ hi hk =>
    (Finset.mem_sdiff.mp hk).2 ((Finset.mem_inter.mp (hI.1 hi)).1)
  rw [Finset.card_union_of_disjoint hd] at hle
  have hc := Finset.card_sdiff_add_card_inter K A
  rw [hKA] at hc
  rw [← M.basisIn_card_eq_rk hJ, ← M.basisIn_card_eq_rk hK]
  omega

end FinMatroid

/-- `L` enumerates every element of `E` without duplicates in non-increasing order of `w`
(admitting arbitrary tie-breaking). -/
def IsWeightSorted (w : E → ℝ) (L : List E) : Prop :=
  L.Nodup ∧ (∀ e : E, e ∈ L) ∧ L.Pairwise (fun a b => w b ≤ w a)

omit [DecidableEq E] in
theorem exists_weightSorted (w : E → ℝ) : ∃ L : List E, IsWeightSorted w L := by
  let L := (Finset.univ : Finset E).toList
  let cmp := fun a b => decide (w b ≤ w a)
  refine ⟨L.mergeSort cmp, (L.mergeSort_perm cmp).nodup_iff.mpr (Finset.nodup_toList _),
    fun e => List.mem_mergeSort.mpr (by simp [L]), ?_⟩
  have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
    simpa [cmp] using fun (a b c : E) (h : w b ≤ w a) (h' : w c ≤ w b) => h'.trans h
  have hall : ∀ a b, (cmp a b || cmp b a) = true := by
    simpa [cmp] using fun a b => le_total (w b) (w a)
  simpa [cmp] using List.pairwise_mergeSort ht hall L

/-- Noncomputable classical specification of the greedy scan accumulator over `L`. -/
noncomputable def greedyAux (ℱ : FinHereditary E) : List E → Finset E → Finset E
  | [], acc => acc
  | e :: es, acc => greedyAux ℱ es (if ℱ.Indep (insert e acc) then insert e acc else acc)

/-- Noncomputable classical specification of the greedy algorithm scanning `L` from `∅`. -/
noncomputable def greedyOn (ℱ : FinHereditary E) (L : List E) : Finset E :=
  greedyAux ℱ L ∅

private theorem greedyAux_indep (ℱ : FinHereditary E) (L : List E) (acc : Finset E)
    (hi : ℱ.Indep acc) : ℱ.Indep (greedyAux ℱ L acc) := by
  induction L generalizing acc with
  | nil => exact hi
  | cons e es ih =>
    rw [greedyAux]
    apply ih
    split <;> assumption

theorem greedyOn_indep (ℱ : FinHereditary E) (L : List E) : ℱ.Indep (greedyOn ℱ L) :=
  greedyAux_indep ℱ L ∅ ℱ.indep_empty

private theorem subset_greedyAux (ℱ : FinHereditary E) (L : List E) (acc : Finset E) :
    acc ⊆ greedyAux ℱ L acc := by
  induction L generalizing acc with
  | nil => exact fun _ h => h
  | cons e es ih =>
    rw [greedyAux]
    split
    · exact (Finset.subset_insert e acc).trans (ih _)
    · exact ih _

private theorem greedyAux_subset (ℱ : FinHereditary E) (L : List E) (acc : Finset E) :
    greedyAux ℱ L acc ⊆ acc ∪ L.toFinset := by
  induction L generalizing acc with
  | nil => simp [greedyAux]
  | cons e es ih =>
    rw [greedyAux]
    apply (ih _).trans
    split <;> simp only [List.toFinset_cons] <;> grind

private theorem mem_greedyAux_of_insert_indep (ℱ : FinHereditary E) (L : List E)
    (acc : Finset E) (x : E) (hx : x ∈ L) (hi : ℱ.Indep (insert x (greedyAux ℱ L acc))) :
    x ∈ greedyAux ℱ L acc := by
  induction L generalizing acc with
  | nil => simp at hx
  | cons e es ih =>
    rw [greedyAux] at hi ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · by_cases h : ℱ.Indep (insert x acc)
      · rw [ite_eq_left h]
        exact subset_greedyAux ℱ es _ (Finset.mem_insert_self _ _)
      · rw [ite_eq_right h] at hi
        exact (h (ℱ.indep_subset (Finset.insert_subset_insert _ (subset_greedyAux ℱ es acc)) hi)).elim
    · exact ih _ hx hi

/-- At the end of any prefix, the scan has constructed a basis of that prefix. -/
theorem greedyOn_isBasisIn (M : FinMatroid E) (L : List E) :
    M.IsBasisIn L.toFinset (greedyOn M.toFinHereditary L) := by
  let ℱ := M.toFinHereditary
  refine ⟨by simpa [greedyOn, ℱ] using greedyAux_subset ℱ L ∅, greedyOn_indep ℱ L, ?_⟩
  intro J hJL hiJ hGJ
  apply Finset.Subset.antisymm _ hGJ
  intro x hx
  exact mem_greedyAux_of_insert_indep ℱ L ∅ x (List.mem_toFinset.mp (hJL hx))
    (M.indep_subset (Finset.insert_subset hx hGJ) hiJ)

theorem greedyOn_isBasis (M : FinMatroid E) {w : E → ℝ} {L : List E}
    (hs : IsWeightSorted w L) : M.IsBasis (greedyOn M.toFinHereditary L) := by
  have hall : L.toFinset = Finset.univ := Finset.eq_univ_of_forall fun e => List.mem_toFinset.mpr (hs.2.1 e)
  exact M.basisIn_univ_iff.mp (hall ▸ greedyOn_isBasisIn M L)

private theorem greedyAux_append (ℱ : FinHereditary E) (L R : List E) (acc : Finset E) :
    greedyAux ℱ (L ++ R) acc = greedyAux ℱ R (greedyAux ℱ L acc) := by
  induction L generalizing acc with
  | nil => rfl
  | cons e es ih => exact ih _

omit [Fintype E] in
/-- An element `a` whose shifted weight `w a - w a = 0` vanishes can be added or skipped
without changing the shifted sum. -/
private theorem sum_shift_eq (w : E → ℝ) (a : E) {X Y : Finset E}
    (hXY : X ⊆ Y) (hYX : Y ⊆ insert a X) :
    ∑ e ∈ X, (w e - w a) = ∑ e ∈ Y, (w e - w a) := by
  apply Finset.sum_subset hXY
  intro x hx hnot
  rw [(Finset.mem_insert.mp (hYX hx)).resolve_right hnot, sub_self]

/-- Peel off the lightest weight. Its constant contribution is controlled by
the prefix rank, and the remaining weights give the induction hypothesis. -/
private theorem greedyOn_optimal_in (M : FinMatroid E) (L : List E) (w : E → ℝ)
    (hs : L.Pairwise (fun a b => w b ≤ w a)) (hn : ∀ e ∈ L, 0 ≤ w e)
    (I : Finset E) (hIL : I ⊆ L.toFinset) (hi : M.Indep I) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ greedyOn M.toFinHereditary L, w e := by
  induction L using List.reverseRecOn generalizing w I with
  | nil =>
    have hempty : I = ∅ := Finset.subset_empty.mp (by simpa using hIL)
    simp [hempty, greedyOn, greedyAux]
  | append_singleton L a ih =>
    let ℱ := M.toFinHereditary
    let G := greedyOn ℱ L
    let G' := greedyOn ℱ (L ++ [a])
    let S := I ∩ L.toFinset
    obtain ⟨hsL, _, hlast⟩ := List.pairwise_append.mp hs
    have hshift := ih (fun e => w e - w a)
      (hsL.imp fun h => sub_le_sub_right h _) (fun e he => sub_nonneg.mpr (hlast e he a (by simp)))
      S Finset.inter_subset_right (M.indep_subset Finset.inter_subset_left hi)
    have hIS : I ⊆ insert a S := by
      intro x hx
      have hmem : x = a ∨ x ∈ L := by simpa using hIL hx
      rcases hmem with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, List.mem_toFinset.mpr h⟩)
    have hstep : G' = if ℱ.Indep (insert a G) then insert a G else G := by
      simp only [G', greedyOn, greedyAux_append, greedyAux, G]
    have hg : G ⊆ G' ∧ G' ⊆ insert a G := by
      rw [hstep]
      split <;> simp
    change ∑ e ∈ S, (w e - w a) ≤ ∑ e ∈ G, (w e - w a) at hshift
    rw [sum_shift_eq w a Finset.inter_subset_left hIS, sum_shift_eq w a hg.1 hg.2] at hshift
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hshift
    have hc : I.card ≤ G'.card := M.card_le_basisIn (greedyOn_isBasisIn M _) hIL hi
    have hc' : (I.card : ℝ) * w a ≤ (G'.card : ℝ) * w a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hn a (by simp))
    change ∑ e ∈ I, w e ≤ ∑ e ∈ G', w e
    linarith

/-- Rado–Edmonds greedy optimality: on any finite matroid, for any nonnegative weight
function `w` (`0 ≤ w e` is necessary because `greedyOn` accepts every independent element)
and any non-increasing order `L`, `greedyOn` attains the maximum weight over all
independent sets. -/
theorem rado_edmonds_greedy_optimal (M : FinMatroid E) (w : E → ℝ)
    (hn : ∀ e, 0 ≤ w e) (L : List E) (hs : IsWeightSorted w L)
    (I : Finset E) (hi : M.Indep I) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ greedyOn M.toFinHereditary L, w e :=
  greedyOn_optimal_in M L w hs.2.2 (fun e _ => hn e) I
    (fun e _ => List.mem_toFinset.mpr (hs.2.1 e)) hi

/-- An independent set strictly heavier than its complement is accepted in full.
The accumulator records the elements of that set already scanned. -/
private theorem heavy_subset_greedyAux (ℱ : FinHereditary E) {I : Finset E}
    (hi : ℱ.Indep I) {w : E → ℝ}
    (heavy : ∀ x ∈ I, ∀ y ∉ I, w y < w x)
    (L : List E) (hs : L.Pairwise (fun a b => w b ≤ w a)) (acc : Finset E)
    (hacc : acc ⊆ I) (hcover : I ⊆ acc ∪ L.toFinset) : I ⊆ greedyAux ℱ L acc := by
  induction L generalizing acc with
  | nil => simpa [greedyAux] using hcover
  | cons a L ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hs
    by_cases ha : a ∈ I
    · have hsub := Finset.insert_subset ha hacc
      rw [greedyAux, ite_eq_left (ℱ.indep_subset hsub hi)]
      apply ih htail _ hsub
      intro x hx
      have hmem := hcover hx
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hmem ⊢
      tauto
    · apply Finset.Subset.trans _ (subset_greedyAux ℱ (a :: L) acc)
      intro x hx
      rcases Finset.mem_union.mp (hcover hx) with h | h
      · exact h
      · rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl | hxL
        · exact (ha hx).elim
        · exact (not_lt_of_ge (hfirst x hxL) (heavy x hx a ha)).elim

/-- Rado–Edmonds converse: if a finite hereditary set system fails augmentation, then there
exists a nonnegative weight function `w` that defeats `greedyOn` under every weight-sorted
tie ordering `L`. -/
theorem rado_edmonds_converse (ℱ : FinHereditary E)
    (hfail : ¬ (∀ I J : Finset E, ℱ.Indep I → ℱ.Indep J → I.card < J.card →
      ∃ e ∈ J \ I, ℱ.Indep (insert e I))) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ ∀ L : List E, IsWeightSorted w L →
      ∃ J : Finset E, ℱ.Indep J ∧ ∑ e ∈ greedyOn ℱ L, w e < ∑ e ∈ J, w e := by
  push Not at hfail
  obtain ⟨I, J, hi, hj, hcard, hblocked⟩ := hfail
  let k : ℝ := I.card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  let w (e : E) : ℝ := if e ∈ I then k + 2 else if e ∈ J then k + 1 else 0
  have heavy : ∀ x ∈ I, ∀ y ∉ I, w y < w x := by
    intro x hx y hy
    simp only [w, ite_eq_left hx, ite_eq_right hy]
    split <;> linarith
  refine ⟨w, fun e => ?_, fun L hs => ?_⟩
  · dsimp [w]
    split <;> (try split) <;> linarith
  · let G := greedyOn ℱ L
    have hIG : I ⊆ G := heavy_subset_greedyAux ℱ hi heavy L hs.2.2 ∅ (Finset.empty_subset I)
      (fun x _ => Finset.mem_union_right _ (List.mem_toFinset.mpr (hs.2.1 x)))
    have heq : ∑ e ∈ I, w e = ∑ e ∈ G, w e := by
      apply Finset.sum_subset hIG
      intro x hxG hxI
      have hxJ : x ∉ J := fun h =>
        hblocked x (Finset.mem_sdiff.mpr ⟨h, hxI⟩)
          (ℱ.indep_subset (Finset.insert_subset hxG hIG) (greedyOn_indep ℱ L))
      simp [w, hxI, hxJ]
    have hsumI : ∑ e ∈ I, w e = k * (k + 2) := by
      calc
        _ = ∑ _e ∈ I, (k + 2) := Finset.sum_congr rfl fun e he => ite_eq_left he
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsumJ : (J.card : ℝ) * (k + 1) ≤ ∑ e ∈ J, w e := by
      calc
        _ = ∑ _e ∈ J, (k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [w, ite_eq_left hx]
          split <;> linarith
    have hgap : k + 1 ≤ (J.card : ℝ) := by
      dsimp [k]
      exact_mod_cast Nat.succ_le_of_lt hcard
    refine ⟨J, hj, ?_⟩
    change ∑ e ∈ G, w e < ∑ e ∈ J, w e
    rw [← heq, hsumI]
    calc
      k * (k + 2) < (k + 1) * (k + 1) := by nlinarith
      _ ≤ (J.card : ℝ) * (k + 1) := mul_le_mul_of_nonneg_right hgap (by linarith)
      _ ≤ _ := hsumJ

/-- Full Rado–Edmonds theorem: a finite hereditary set system satisfies the matroid
augmentation axiom if and only if the greedy algorithm maximizes weight over all
independent sets for every nonnegative weight function and every tie ordering. -/
theorem rado_edmonds_iff (ℱ : FinHereditary E) :
    (∀ I J : Finset E, ℱ.Indep I → ℱ.Indep J → I.card < J.card →
      ∃ e ∈ J \ I, ℱ.Indep (insert e I)) ↔
    (∀ (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ L : List E, IsWeightSorted w L →
      ∀ I : Finset E, ℱ.Indep I → ∑ e ∈ I, w e ≤ ∑ e ∈ greedyOn ℱ L, w e) := by
  constructor
  · intro h
    let M : FinMatroid E := ⟨ℱ, fun {I J} => h I J⟩
    exact rado_edmonds_greedy_optimal M
  · intro h
    by_contra hfail
    obtain ⟨w, hn, hbad⟩ := rado_edmonds_converse ℱ hfail
    obtain ⟨L, hs⟩ := exists_weightSorted w
    obtain ⟨J, hj, hlt⟩ := hbad L hs
    exact (not_lt_of_ge (h w hn L hs J hj)) hlt

end MatroidGreedyCore
