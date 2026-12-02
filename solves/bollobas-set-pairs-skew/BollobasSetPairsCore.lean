import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true
namespace BollobasSetPairsCore

open Finset
open scoped BigOperators

variable {α ι : Type*} {m n a b : ℕ}

/-- Each diagonal pair is disjoint and every off-diagonal pair intersects. -/
def IsBollobasPairFamily [DecidableEq α] (A B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ (∀ i j, i ≠ j → (A i ∩ B j).Nonempty)

/-- In the skew condition only intersections above the diagonal are required. -/
def IsSkewBollobasPairFamily [DecidableEq α] (A B : Fin m → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ (∀ i j, i < j → (A i ∩ B j).Nonempty)

/-- Permutations of `Fin n` placing every element of `A` before every element of `B`. -/
def sepPerms (A B : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π ↦ ∀ x ∈ A, ∀ y ∈ B, π x < π y

@[simp] theorem mem_sepPerms {A B : Finset (Fin n)} {π : Equiv.Perm (Fin n)} :
    π ∈ sepPerms A B ↔ ∀ x ∈ A, ∀ y ∈ B, π x < π y := by
  simp [sepPerms]

/-- Separating permutation sets of a Bollobás pair family are pairwise disjoint. -/
theorem sepPerms_pairwise_disjoint {A B : ι → Finset (Fin n)}
    (h : IsBollobasPairFamily A B) :
    Pairwise (fun i j ↦ Disjoint (sepPerms (A i) (B i)) (sepPerms (A j) (B j))) := by
  intro i j hij
  obtain ⟨x, hx⟩ := h.2 i j hij
  obtain ⟨y, hy⟩ := h.2 j i hij.symm
  obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
  obtain ⟨hyj, hyi⟩ := mem_inter.mp hy
  exact disjoint_left.mpr fun π hi hj ↦
    (mem_sepPerms.mp hi x hxi y hyi).asymm (mem_sepPerms.mp hj y hyj x hxj)

private theorem twoBlocks_injective [DecidableEq α] {S T : Finset α} (h : Disjoint S T) :
    Function.Injective (Sum.elim (Subtype.val : S → α) (Subtype.val : T → α)) :=
  Subtype.val_injective.sumElim Subtype.val_injective fun x y e ↦
    disjoint_left.mp h x.property (e.symm ▸ y.property)

private theorem sep_card_congr {A B C D : Finset (Fin n)}
    (hab : Disjoint A B) (hcd : Disjoint C D)
    (ha : A.card = C.card) (hb : B.card = D.card) :
    (sepPerms A B).card = (sepPerms C D).card := by
  classical
  let e := Finset.equivOfCardEq ha
  let f := Finset.equivOfCardEq hb
  let g := Equiv.sumCongr e f
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair
    (Sum.elim (Subtype.val : A → Fin n) (Subtype.val : B → Fin n))
    ((Sum.elim (Subtype.val : C → Fin n) (Subtype.val : D → Fin n)) ∘ g)
    (twoBlocks_injective hab) ((twoBlocks_injective hcd).comp g.injective)
  have hA (x : A) : σ x = (e x).val := hs (.inl x)
  have hB (y : B) : σ y = (f y).val := hs (.inr y)
  have hC (x : C) : σ.symm x = (e.symm x).val := by
    apply σ.injective
    rw [σ.apply_symm_apply, hA, e.apply_symm_apply]
  have hD (y : D) : σ.symm y = (f.symm y).val := by
    apply σ.injective
    rw [σ.apply_symm_apply, hB, f.apply_symm_apply]
  let shift : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight σ.symm
  apply Finset.card_equiv shift
  intro π
  rw [mem_sepPerms, mem_sepPerms]
  constructor
  · intro h x hx y hy
    change π (σ.symm x) < π (σ.symm y)
    rw [hC ⟨x, hx⟩, hD ⟨y, hy⟩]
    exact h _ (e.symm ⟨x, hx⟩).property _ (f.symm ⟨y, hy⟩).property
  · intro h x hx y hy
    have H := h _ (e ⟨x, hx⟩).property _ (f ⟨y, hy⟩).property
    change π (σ.symm (e ⟨x, hx⟩).val) < π (σ.symm (f ⟨y, hy⟩).val) at H
    simpa [← hA, ← hB] using H

/-- Sorting the positions on the union gives a separated initial segment of each size. -/
private theorem exists_initial (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (hk : a ≤ U.card) :
    ∃ S ∈ U.powersetCard a, π ∈ sepPerms S (U \ S) := by
  let V := U.map π.toEmbedding
  have hk' : a ≤ V.card := by simpa [V] using hk
  let e := V.orderIsoOfFin rfl
  let g : Fin a ↪ Fin n :=
    (((Fin.castLEEmb hk').trans e.toEquiv.toEmbedding).trans
      (Function.Embedding.subtype (· ∈ V))).trans π.symm.toEmbedding
  let S := univ.map g
  have hg (i : Fin a) : π (g i) = (e (Fin.castLE hk' i)).val :=
    π.apply_symm_apply _
  refine ⟨S, mem_powersetCard.mpr ⟨?_, by simp [S]⟩, mem_sepPerms.mpr ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    have hv := (e (Fin.castLE hk' i)).property
    exact (mem_map_equiv.mp hv : π.symm _ ∈ U)
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨hyU, hyS⟩ := mem_sdiff.mp hy
    let v : V := ⟨π y, mem_map_of_mem _ hyU⟩
    let j := e.symm v
    have hj : e j = v := e.apply_symm_apply v
    have hjk : a ≤ j.val := by
      by_contra! hjk
      let l : Fin a := ⟨j.val, hjk⟩
      have hl : Fin.castLE hk' l = j := Fin.ext rfl
      apply hyS
      refine mem_map.mpr ⟨l, mem_univ _, π.injective ?_⟩
      rw [hg, hl, hj]
    rw [hg]
    change (e (Fin.castLE hk' i)).val < v.val
    rw [← hj]
    exact e.strictMono (show Fin.castLE hk' i < j from (show i.val < j.val from lt_of_lt_of_le i.isLt hjk))

private theorem cross_of_ne {S T U : Finset α} [DecidableEq α]
    (hs : S ⊆ U) (hc : S.card = T.card) (hne : S ≠ T) : (S ∩ (U \ T)).Nonempty := by
  obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp
    (fun h ↦ hne (eq_of_subset_of_card_le h hc.ge))
  exact ⟨x, mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨hs hx, hxt⟩⟩⟩

/-- `(sepPerms A B).card * Nat.choose (A.card + B.card) A.card = n!`, proved by double
counting linear orders by the set of the first `A.card` points of `A ∪ B`. -/
theorem card_sepPerms_mul_choose {A B : Finset (Fin n)} (h : Disjoint A B) :
    (sepPerms A B).card * Nat.choose (A.card + B.card) A.card = Nat.factorial n := by
  classical
  let U := A ∪ B
  let L := U.powersetCard A.card
  let events := fun S ↦ sepPerms S (U \ S)
  have hU : U.card = A.card + B.card := card_union_of_disjoint h
  have hpart : L.biUnion events = univ := by
    apply eq_univ_of_forall
    intro π
    exact mem_biUnion.mpr (exists_initial π U (by omega))
  have hd : (L : Set _).PairwiseDisjoint events := by
    intro S hS T hT hne
    obtain ⟨hSU, hs⟩ := mem_powersetCard.mp hS
    obtain ⟨hTU, ht⟩ := mem_powersetCard.mp hT
    obtain ⟨x, hx⟩ := cross_of_ne hSU (hs.trans ht.symm) hne
    obtain ⟨y, hy⟩ := cross_of_ne hTU (ht.trans hs.symm) hne.symm
    exact disjoint_left.mpr fun π hi hj ↦
      (mem_sepPerms.mp hi x (mem_inter.mp hx).1 y (mem_inter.mp hy).2).asymm
        (mem_sepPerms.mp hj y (mem_inter.mp hy).1 x (mem_inter.mp hx).2)
  have he (S) (hs : S ∈ L) : (events S).card = (sepPerms A B).card := by
    obtain ⟨hsU, hsc⟩ := mem_powersetCard.mp hs
    apply sep_card_congr disjoint_sdiff h hsc
    rw [card_sdiff_of_subset hsU, hU, hsc, Nat.add_sub_cancel_left]
  calc
    _ = L.card * (sepPerms A B).card := by simp [L, hU, Nat.mul_comm]
    _ = ∑ S ∈ L, (events S).card := by
      rw [sum_congr rfl he]
      simp
    _ = (L.biUnion events).card := (card_biUnion hd).symm
    _ = _ := by simp [hpart, Fintype.card_perm]

private theorem weighted_fin [Fintype ι] {A B : ι → Finset (Fin n)}
    (h : IsBollobasPairFamily A B) :
    ∑ i, (1 : ℚ) / ((A i).card + (B i).card).choose (A i).card ≤ 1 := by
  classical
  let s := fun i ↦ sepPerms (A i) (B i)
  have hs : ∑ i, (s i).card ≤ n.factorial := by
    have hd : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s :=
      fun _ _ _ _ hij ↦ sepPerms_pairwise_disjoint h hij
    rw [← card_biUnion hd]
    simpa [Fintype.card_perm] using (univ.biUnion s).card_le_univ
  have hp : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have term (i : ι) :
      (1 : ℚ) / ((A i).card + (B i).card).choose (A i).card = (s i).card / (n.factorial : ℚ) := by
    have hpos : 0 < ((A i).card + (B i).card).choose (A i).card :=
      Nat.choose_pos (by omega)
    have hpos' : (0 : ℚ) < ((A i).card + (B i).card).choose (A i).card := by exact_mod_cast hpos
    apply (div_eq_div_iff hpos'.ne' hp.ne').mpr
    rw [one_mul]
    exact_mod_cast (card_sepPerms_mul_choose (h.1 i)).symm
  simp_rw [term]
  rw [← Finset.sum_div, div_le_iff₀ hp, one_mul, ← Nat.cast_sum]
  exact_mod_cast hs

/-- Bollobás's two-families inequality, with rational weights. -/
theorem bollobas_two_families [Fintype ι] [Fintype α] [DecidableEq α]
    {A B : ι → Finset α} (h : IsBollobasPairFamily A B) :
    ∑ i, (1 : ℚ) / ((A i).card + (B i).card).choose (A i).card ≤ 1 := by
  let e := (Fintype.equivFin α).toEmbedding
  have H : IsBollobasPairFamily (fun i ↦ (A i).map e) (fun i ↦ (B i).map e) := by
    refine ⟨fun i ↦ (disjoint_map _).mpr (h.1 i), ?_⟩
    intro i j hij
    obtain ⟨x, hx⟩ := h.2 i j hij
    exact ⟨e x, mem_inter.mpr ⟨mem_map_of_mem _ (mem_inter.mp hx).1,
      mem_map_of_mem _ (mem_inter.mp hx).2⟩⟩
  simpa using weighted_fin H

/-- Bollobás's two-families inequality, with real weights. -/
theorem bollobas_two_families_real [Fintype ι] [Fintype α] [DecidableEq α]
    {A B : ι → Finset α} (h : IsBollobasPairFamily A B) :
    ∑ i, (1 : ℝ) / ((A i).card + (B i).card).choose (A i).card ≤ 1 := by
  have hcast :
      ((∑ i, (1 : ℚ) / ((A i).card + (B i).card).choose (A i).card : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (bollobas_two_families h)
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hcast

private theorem choose_add_mono {x y : ℕ} (hx : x ≤ a) (hy : y ≤ b) :
    (x + y).choose x ≤ (a + b).choose a := calc
  _ = (x + y).choose y := Nat.choose_symm_add
  _ ≤ (a + y).choose y := Nat.choose_le_choose _ (by omega)
  _ = (a + y).choose a := Nat.choose_symm_add.symm
  _ ≤ _ := Nat.choose_le_choose _ (by omega)

private theorem card_bound_of_weight [Fintype ι] (d : ι → ℕ) {K : ℕ}
    (hp : ∀ i, 0 < d i) (hK : 0 < K) (hle : ∀ i, d i ≤ K)
    (h : ∑ i, (1 : ℚ) / d i ≤ 1) : Fintype.card ι ≤ K := by
  have H : ∑ _ : ι, (1 : ℚ) / K ≤ 1 :=
    (sum_le_sum fun i _ ↦ one_div_le_one_div_of_le
      (by exact_mod_cast hp i) (by exact_mod_cast hle i)).trans h
  have hk : (0 : ℚ) < K := by exact_mod_cast hK
  have H' : (Fintype.card ι : ℚ) / K ≤ 1 := by simpa [div_eq_mul_inv] using H
  exact_mod_cast (show (Fintype.card ι : ℚ) ≤ K by simpa using (div_le_iff₀ hk).mp H')

/-- Bollobás's uniform cardinality bound `|ι| ≤ (a + b).choose a` for bounded set sizes. -/
theorem bollobas_bounded [Fintype ι] [Fintype α] [DecidableEq α]
    {A B : ι → Finset α} (h : IsBollobasPairFamily A B)
    (ha : ∀ i, (A i).card ≤ a) (hb : ∀ i, (B i).card ≤ b) :
    Fintype.card ι ≤ (a + b).choose a :=
  card_bound_of_weight _ (fun _ ↦ Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    (fun i ↦ choose_add_mono (ha i) (hb i)) (bollobas_two_families h)

/-- The `a`-element subsets of `α`. -/
abbrev Layer (α : Type*) (a : ℕ) := {S : Finset α // S.card = a}

/-- Tightness of `bollobas_bounded`: the `a`-layer of `Fin (a + b)` paired with complements
attains cardinality `(a + b).choose a`. -/
theorem bollobas_attainment (a b : ℕ) :
    IsBollobasPairFamily (fun S : Layer (Fin (a + b)) a ↦ S.val) (fun S ↦ S.valᶜ) ∧
    (∀ S : Layer (Fin (a + b)) a, S.val.card = a) ∧
    (∀ S : Layer (Fin (a + b)) a, S.valᶜ.card = b) ∧
    Fintype.card (Layer (Fin (a + b)) a) = (a + b).choose a := by
  refine ⟨⟨fun _ ↦ disjoint_compl_right, ?_⟩, Subtype.property, ?_, by simp [Layer]⟩
  · intro S T hne
    obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp (fun h ↦ hne (Subtype.ext
      (eq_of_subset_of_card_le h (S.property.trans T.property.symm).ge)))
    exact ⟨x, mem_inter.mpr ⟨hx, mem_compl.mpr hxt⟩⟩
  · intro S
    simp [card_compl, S.property]

section Laplace

/-- Keep exactly the two blocks matching the selected rows to the selected columns. -/
private def matched (M : Matrix (Fin n) (Fin n) ℚ) (L I : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if i ∈ L ↔ j ∈ I then M i j else 0

/-- Each Leibniz monomial survives in exactly one summand, indexed by the
inverse image of the selected row set under its permutation. -/
private theorem det_sum_matched (M : Matrix (Fin n) (Fin n) ℚ) (L : Layer (Fin n) a) :
    M.det = ∑ I : Layer (Fin n) a, (matched M L.val I.val).det := by
  classical
  let cols (σ : Equiv.Perm (Fin n)) : Layer (Fin n) a :=
    ⟨L.val.map σ.symm.toEmbedding, by simpa using L.property⟩
  have hcols (σ : Equiv.Perm (Fin n)) (I : Layer (Fin n) a) :
      (∀ j, σ j ∈ L.val ↔ j ∈ I.val) ↔ cols σ = I := by
    constructor
    · intro h
      apply Subtype.ext
      ext j
      simpa [cols, mem_map_equiv] using h j
    · rintro rfl j
      simp [cols, mem_map_equiv]
  simp_rw [Matrix.det_apply']
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp only [matched, Matrix.of_apply, Fintype.prod_ite_zero, hcols, mul_ite, mul_zero]
  simp

private abbrev Cut (a b : ℕ) := Layer (Fin (a + b)) a

private def firstRows (a b : ℕ) : Cut a b :=
  ⟨((univ : Finset (Fin a)).disjSum (∅ : Finset (Fin b))).map finSumFinEquiv.toEmbedding,
    by simp⟩

private def columns (I : Cut a b) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  finSumEquivOfFinset I.property (by simp [Finset.card_compl, I.property])

private def shuffle (I : Cut a b) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans (columns I)

private def parity (I : Cut a b) : ℚ := ((Equiv.Perm.sign (shuffle I) : ℤ) : ℚ)

private def topMinor (X : Matrix (Fin a) (Fin (a + b)) ℚ) (I : Cut a b) : ℚ :=
  (X.submatrix id (fun j ↦ columns I (.inl j))).det

private def bottomMinor (Y : Matrix (Fin b) (Fin (a + b)) ℚ) (I : Cut a b) : ℚ :=
  (Y.submatrix id (fun j ↦ columns I (.inr j))).det / parity I

private def stack (X : Matrix (Fin a) (Fin (a + b)) ℚ)
    (Y : Matrix (Fin b) (Fin (a + b)) ℚ) : Matrix (Fin (a + b)) (Fin (a + b)) ℚ :=
  Matrix.of fun i ↦ Sum.elim X Y (finSumFinEquiv.symm i)

/-- Laplace expansion along the first row block. The complement minor carries
the sign of the column shuffle. -/
private theorem det_stack (X : Matrix (Fin a) (Fin (a + b)) ℚ)
    (Y : Matrix (Fin b) (Fin (a + b)) ℚ) :
    (stack X Y).det = ∑ I : Cut a b, topMinor X I * bottomMinor Y I := by
  rw [det_sum_matched _ (firstRows a b)]
  apply sum_congr rfl
  intro I _
  let N := matched (stack X Y) (firstRows a b).val I.val
  let E : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let P := X.submatrix id (fun j ↦ columns I (.inl j))
  let Q := Y.submatrix id (fun j ↦ columns I (.inr j))
  have hl (i : Fin a) : E (.inl i) ∈ (firstRows a b).val := by
    simp [firstRows, E, mem_map_equiv]
  have hr (i : Fin b) : E (.inr i) ∉ (firstRows a b).val := by
    simp [firstRows, E, mem_map_equiv]
  have hI (i : Fin a) : columns I (.inl i) ∈ I.val := by simp [columns]
  have hJ (i : Fin b) : columns I (.inr i) ∉ I.val := by
    exact mem_compl.mp (I.valᶜ.orderEmbOfFin_mem (by simp [card_compl, I.property]) i)
  have HB : N.submatrix E (columns I) = Matrix.fromBlocks P 0 0 Q := by
    ext (i | i) (j | j) <;>
      simp [N, matched, Matrix.submatrix_apply, hl, hr, hI, hJ, P, Q] <;>
      simp [stack, E, Sum.elim]
  have H : parity I * N.det = P.det * Q.det := by
    rw [← Matrix.det_fromBlocks_zero₂₁ P (0 : Matrix (Fin a) (Fin b) ℚ) Q, ← HB]
    have he : columns I = E.trans (shuffle I) := by ext x; simp [shuffle, E]
    rw [he]
    change _ = ((N.submatrix id (shuffle I)).submatrix E E).det
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute']
    rfl
  have hn : parity I ≠ 0 := by
    unfold parity
    exact_mod_cast (Equiv.Perm.sign (shuffle I)).ne_zero
  change N.det = P.det * (Q.det / parity I)
  rw [← mul_div_assoc, eq_div_iff hn, mul_comm]
  exact H

end Laplace

/-- A linear relation evaluated against the column at its last nonzero
coefficient would have precisely one nonzero summand. -/
private theorem triangular_independent {κ : Type*} [Fintype κ]
    (u w : Fin m → κ → ℚ)
    (diagonal : ∀ i, (∑ k, u i k * w i k) ≠ 0)
    (above : ∀ i j, i < j → ∑ k, u i k * w j k = 0) :
    LinearIndependent ℚ u := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hci
  let s := univ.filter (fun j ↦ c j ≠ 0)
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hci⟩⟩
  let j := s.max' hs
  have hj : c j ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have zero_at (k : κ) : ∑ l, c l * u l k = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc k
  have pairing : ∑ l, c l * (∑ k, u l k * w j k) = 0 := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, zero_at, zero_mul]
    simp
  rw [sum_eq_single j] at pairing
  · exact (mul_ne_zero hj (diagonal j)) pairing
  · intro l _ hlj
    by_cases hl : c l = 0
    · simp [hl]
    · have hle : l ≤ j := s.le_max' l (mem_filter.mpr ⟨mem_univ _, hl⟩)
      rw [above l j (lt_of_le_of_ne hle hlj), mul_zero]
  · simp

private theorem frankl_uniform [Fintype α] [DecidableEq α] {A B : Fin m → Finset α}
    (h : IsSkewBollobasPairFamily A B) (ha : ∀ i, (A i).card = a) (hb : ∀ i, (B i).card = b) :
    m ≤ (a + b).choose a := by
  classical
  let f (x : α) : ℚ := ((Fintype.equivFin α x).val : ℚ)
  have hf : Function.Injective f := by
    intro x y he
    apply (Fintype.equivFin α).injective
    apply Fin.ext
    dsimp [f] at he
    exact_mod_cast he
  let ea (i : Fin m) := (Finset.equivFinOfCardEq (ha i)).symm
  let eb (i : Fin m) := (Finset.equivFinOfCardEq (hb i)).symm
  let nodes (i j : Fin m) (r : Fin (a + b)) : ℚ :=
    f ((Sum.elim (fun t ↦ (ea i t).val) (fun t ↦ (eb j t).val)) (finSumFinEquiv.symm r))
  let X (i : Fin m) : Matrix (Fin a) (Fin (a + b)) ℚ := Matrix.of fun t k ↦ f (ea i t) ^ k.val
  let Y (i : Fin m) : Matrix (Fin b) (Fin (a + b)) ℚ := Matrix.of fun t k ↦ f (eb i t) ^ k.val
  have matrix_eq (i j : Fin m) : Matrix.vandermonde (nodes i j) = stack (X i) (Y j) := by
    ext r k
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    cases r <;> simp [stack, nodes, X, Y, Matrix.vandermonde_apply] <;> rfl
  let u (i : Fin m) := topMinor (X i)
  let w (i : Fin m) := bottomMinor (Y i)
  have expand (i j : Fin m) : (Matrix.vandermonde (nodes i j)).det = ∑ k, u i k * w j k := by
    rw [matrix_eq]
    exact det_stack (X i) (Y j)
  have hu : LinearIndependent ℚ u := by
    apply triangular_independent u w
    · intro i
      rw [← expand, Matrix.det_vandermonde_ne_zero_iff]
      have hinj := (twoBlocks_injective (h.1 i)).comp (Equiv.sumCongr (ea i) (eb i)).injective
      apply hf.comp
      apply Function.Injective.comp _ finSumFinEquiv.symm.injective
      intro x y hxy
      apply hinj
      cases x <;> cases y <;> exact hxy
    · intro i j hij
      obtain ⟨x, hx⟩ := h.2 i j hij
      let p := (ea i).symm ⟨x, (mem_inter.mp hx).1⟩
      let q := (eb j).symm ⟨x, (mem_inter.mp hx).2⟩
      rw [← expand]
      apply Matrix.det_zero_of_row_eq (i := finSumFinEquiv (Sum.inl p))
        (j := finSumFinEquiv (Sum.inr q))
      · intro e
        cases finSumFinEquiv.injective e
      · funext k
        simp [Matrix.vandermonde_apply, nodes, p, q]
  simpa [Module.finrank_pi, Cut, Layer] using hu.fintype_card_le_finrank

/-- The first `k - d` fresh labels of a block of size `k`. -/
private def padding (k d : ℕ) : Finset (Fin k) :=
  (univ : Finset (Fin (k - d))).map (Fin.castLEEmb (Nat.sub_le _ _))

/-- Frankl's skew two-families theorem for bounded set sizes. -/
theorem frankl_skew_bollobas [Fintype α] [DecidableEq α] {A B : Fin m → Finset α}
    (h : IsSkewBollobasPairFamily A B)
    (ha : ∀ i, (A i).card ≤ a) (hb : ∀ i, (B i).card ≤ b) : m ≤ (a + b).choose a := by
  let A' (i : Fin m) : Finset (α ⊕ (Fin a ⊕ Fin b)) :=
    (A i).disjSum ((padding a (A i).card).disjSum ∅)
  let B' (i : Fin m) : Finset (α ⊕ (Fin a ⊕ Fin b)) :=
    (B i).disjSum ((∅ : Finset (Fin a)).disjSum (padding b (B i).card))
  apply frankl_uniform (A := A') (B := B')
  · constructor
    · intro i
      apply disjoint_left.mpr
      rintro (x | (x | x))
      · simpa [A', B'] using (fun hx hy ↦ disjoint_left.mp (h.1 i) hx hy :
          x ∈ A i → x ∈ B i → False)
      · simp [B']
      · simp [A']
    · intro i j hij
      obtain ⟨x, hx⟩ := h.2 i j hij
      exact ⟨.inl x, mem_inter.mpr ⟨inl_mem_disjSum.mpr (mem_inter.mp hx).1,
        inl_mem_disjSum.mpr (mem_inter.mp hx).2⟩⟩
  · intro i
    simp [A', padding, Nat.add_sub_of_le (ha i)]
  · intro i
    simp [B', padding, Nat.add_sub_of_le (hb i)]

/-- The complement pairs of an antichain give the LYM inequality. -/
theorem lym [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α))) :
    ∑ S ∈ ℱ, (1 : ℚ) / (Fintype.card α).choose S.card ≤ 1 := by
  classical
  have H : IsBollobasPairFamily (fun S : ℱ ↦ S.val) (fun S ↦ S.valᶜ) := by
    refine ⟨fun _ ↦ disjoint_compl_right, ?_⟩
    intro S T hne
    obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp
      (h S.property T.property (fun e ↦ hne (Subtype.ext e)))
    exact ⟨x, mem_inter.mpr ⟨hx, mem_compl.mpr hxt⟩⟩
  rw [← sum_coe_sort ℱ (fun S ↦ (1 : ℚ) / (Fintype.card α).choose S.card)]
  simpa only [card_add_card_compl] using bollobas_two_families H

/-- Sperner's theorem: an antichain in `Finset α` has size at most `(|α|).choose (|α| / 2)`. -/
theorem sperner [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α))) :
    ℱ.card ≤ (Fintype.card α).choose (Fintype.card α / 2) := by
  classical
  let d := fun S : ℱ ↦ (Fintype.card α).choose S.val.card
  simpa using card_bound_of_weight d (fun S ↦ Nat.choose_pos S.val.card_le_univ)
    (Nat.choose_pos (Nat.div_le_self _ _)) (fun S ↦ Nat.choose_le_middle S.val.card _)
    (by
      change ∑ i : ℱ, (1 : ℚ) / (Fintype.card α).choose i.val.card ≤ 1
      rw [sum_coe_sort ℱ (fun S ↦ (1 : ℚ) / (Fintype.card α).choose S.card)]
      exact lym h)

/-- Bollobás's bound for `τ`-critical `k`-uniform hypergraphs, with explicit witnesses: if each
edge `e ∈ ℋ` has a set `T` of size `≤ t` disjoint from `e` and meeting every other edge of `ℋ`,
then `ℋ.card ≤ (k + t).choose k`. -/
theorem transversal_critical_bound [Fintype α] [DecidableEq α] {ℋ : Finset (Finset α)}
    {k t : ℕ} (uniform : ∀ e ∈ ℋ, e.card = k)
    (witness : ∀ e ∈ ℋ, ∃ T : Finset α, T.card ≤ t ∧ Disjoint e T ∧
      ∀ d ∈ ℋ.erase e, (d ∩ T).Nonempty) : ℋ.card ≤ (k + t).choose k := by
  classical
  choose T hT using fun e : ℋ ↦ witness e.val e.property
  have H : IsBollobasPairFamily (fun e : ℋ ↦ e.val) T := by
    refine ⟨fun e ↦ (hT e).2.1, ?_⟩
    exact fun d e hde ↦ (hT e).2.2 d.val
      (mem_erase.mpr ⟨fun h ↦ hde (Subtype.ext h), d.property⟩)
  simpa using bollobas_bounded H (fun e ↦ (uniform _ e.property).le) (fun e ↦ (hT e).1)

/-- The vertex support `⋃ ℱ`. For a 2-uniform family its cardinality equals that of the
Kruskal–Katona shadow `∂ℱ`; this is distinct from Mathlib's `Finset.shadow`. -/
def shadow [DecidableEq α] (ℱ : Finset (Finset α)) : Finset α := ℱ.biUnion id

/-- Integer shadow bound for 2-uniform families: `2 * ℱ.card ≤ |shadow ℱ| * (|shadow ℱ| - 1)`. -/
theorem shadow_bound [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : ∀ e ∈ ℱ, e.card = 2) :
    2 * ℱ.card ≤ (shadow ℱ).card * ((shadow ℱ).card - 1) := by
  have H : ℱ ⊆ (shadow ℱ).powersetCard 2 :=
    fun e he ↦ mem_powersetCard.mpr ⟨fun x hx ↦ mem_biUnion.mpr ⟨e, he, hx⟩, h e he⟩
  have hh := card_le_card H
  rw [card_powersetCard, Nat.choose_two_right] at hh
  omega

/-- Lovász's shadow bound for `r = 2`: if `ℱ` is a nonempty 2-uniform family, `1 ≤ x`, and
`x * (x - 1) / 2 ≤ ℱ.card`, then `x ≤ (shadow ℱ).card`. Nonemptiness excludes only
`ℱ = ∅, x = 1` (see `shadow_empty_endpoint`). -/
theorem shadow_bound_real [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : ∀ e ∈ ℱ, e.card = 2) (hne : ℱ.Nonempty) {x : ℝ} (hx : 1 ≤ x)
    (hxF : x * (x - 1) / 2 ≤ ℱ.card) : x ≤ ((shadow ℱ).card : ℝ) := by
  obtain ⟨e, he⟩ := hne
  have hs : 2 ≤ (shadow ℱ).card := (h e he) ▸
    (card_le_card (show e ⊆ shadow ℱ from fun x hx' ↦ mem_biUnion.mpr ⟨e, he, hx'⟩))
  have hN := shadow_bound h
  have H : (2 : ℝ) * ℱ.card ≤ (shadow ℱ).card * (((shadow ℱ).card : ℝ) - 1) := by
    have hn : (↑(((shadow ℱ).card - 1) : ℕ) : ℝ) = (shadow ℱ).card - 1 := by
      rw [Nat.cast_sub (show 1 ≤ (shadow ℱ).card by omega), Nat.cast_one]
    rw [← hn]
    exact_mod_cast hN
  by_contra! hh
  have hs' : (2 : ℝ) ≤ (shadow ℱ).card := by exact_mod_cast hs
  have hprod := mul_pos (sub_pos.mpr hh)
    (show 0 < x + (shadow ℱ).card - 1 by linarith only [add_le_add hx hs'])
  nlinarith

/-- The real shadow conclusion, including the exact exceptional case. -/
theorem shadow_bound_real_or_endpoint [DecidableEq α] {ℱ : Finset (Finset α)}
    (h : ∀ e ∈ ℱ, e.card = 2) {x : ℝ} (hx : 1 ≤ x)
    (hxF : x * (x - 1) / 2 ≤ ℱ.card) :
    x ≤ ((shadow ℱ).card : ℝ) ∨ (ℱ = ∅ ∧ x = 1) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · refine Or.inr ⟨rfl, le_antisymm ?_ hx⟩
    by_contra! hlt
    have hp := mul_pos (lt_trans zero_lt_one hlt) (sub_pos.mpr hlt)
    simp only [card_empty, Nat.cast_zero] at hxF
    linarith
  · exact Or.inl (shadow_bound_real h hne hx hxF)

/-- The empty family realizes the exceptional endpoint in the real shadow statement. -/
theorem shadow_empty_endpoint :
    let ℱ : Finset (Finset (Fin 0)) := ∅
    (∀ e ∈ ℱ, e.card = 2) ∧ (1 : ℝ) * (1 - 1) / 2 ≤ ℱ.card ∧
      ¬ (1 : ℝ) ≤ (shadow ℱ).card := by
  simp [shadow]

end BollobasSetPairsCore
