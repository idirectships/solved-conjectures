import Mathlib

/-!
# Chain and antichain covers of finite posets

Height levels give Mirsky's theorem. For Dilworth's theorem we use Galvin's
induction, choosing in each chain the greatest point on a maximum antichain.
Applied to the index-value order of a sequence, the two cover theorems give
two proofs of the sharp Erdős–Szekeres bound, including sequences with ties.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace PosetDilworthMirskyCore

open Finset

section Poset

variable {α : Type*} [PartialOrder α]

def IsPosetChain (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

def IsPosetAntichain (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

def IsChainCover (S : Finset α) (𝒞 : Finset (Finset α)) : Prop :=
  (∀ C ∈ 𝒞, C ⊆ S ∧ IsPosetChain C) ∧ ∀ x ∈ S, ∃ C ∈ 𝒞, x ∈ C

def IsAntichainCover (S : Finset α) (𝒜 : Finset (Finset α)) : Prop :=
  (∀ A ∈ 𝒜, A ⊆ S ∧ IsPosetAntichain A) ∧ ∀ x ∈ S, ∃ A ∈ 𝒜, x ∈ A

section Extremum

variable {δ : Type*}

open scoped Classical in
private noncomputable def largest (S : Finset δ) (P : Finset δ → Prop) : ℕ :=
  (S.powerset.filter P).sup Finset.card

private theorem le_largest {S T : Finset δ} {P : Finset δ → Prop}
    (hT : T ⊆ S) (hP : P T) : T.card ≤ largest S P := by
  classical
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr hT, hP⟩)

private theorem largest_attained {S : Finset δ} {P : Finset δ → Prop}
    (hne : ∃ T ⊆ S, P T) : ∃ T ⊆ S, P T ∧ T.card = largest S P := by
  classical
  obtain ⟨T, hT, hP⟩ := hne
  obtain ⟨U, hU, heq⟩ := (S.powerset.filter P).exists_mem_eq_sup
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr hT, hP⟩⟩ Finset.card
  exact ⟨U, mem_powerset.mp (mem_filter.mp hU).1, (mem_filter.mp hU).2, heq.symm⟩

end Extremum

noncomputable def maxChainCard (S : Finset α) : ℕ := largest S IsPosetChain

noncomputable def maxAntichainCard (S : Finset α) : ℕ := largest S IsPosetAntichain

theorem exists_max_chain (S : Finset α) :
    ∃ C ⊆ S, IsPosetChain C ∧ C.card = maxChainCard S :=
  largest_attained ⟨∅, empty_subset _, by simp [IsPosetChain]⟩

theorem exists_max_antichain (S : Finset α) :
    ∃ A ⊆ S, IsPosetAntichain A ∧ A.card = maxAntichainCard S :=
  largest_attained ⟨∅, empty_subset _, by simp [IsPosetAntichain]⟩

private theorem unique_inter {C A : Finset α} (hc : IsPosetChain C)
    (ha : IsPosetAntichain A) {x y : α} (hx : x ∈ C) (hy : y ∈ C)
    (hxa : x ∈ A) (hya : y ∈ A) : x = y :=
  (hc x hx y hy).elim (ha x hxa y hya) (fun h ↦ (ha y hya x hxa h).symm)

theorem card_inter_le_one_of_chain_antichain [DecidableEq α] {C A : Finset α}
    (hc : IsPosetChain C) (ha : IsPosetAntichain A) : (C ∩ A).card ≤ 1 :=
  card_le_one_iff.mpr fun hx hy ↦
    unique_inter hc ha (mem_inter.mp hx).1 (mem_inter.mp hy).1
      (mem_inter.mp hx).2 (mem_inter.mp hy).2

/-- Assign each point to a covering member. If each member meets the set in at
most one point, the assignment is injective. -/
private theorem cover_assignment {δ : Type*} {T : Finset δ} {F : Finset (Finset δ)}
    (covers : ∀ x ∈ T, ∃ U ∈ F, x ∈ U)
    (uniq : ∀ U ∈ F, ∀ x ∈ T, ∀ y ∈ T, x ∈ U → y ∈ U → x = y) :
    ∃ p : T → F, Function.Injective p ∧ ∀ x, x.val ∈ (p x).val := by
  have hex (x : T) : ∃ U : F, x.val ∈ U.val := by
    obtain ⟨U, hU, hx⟩ := covers x x.property
    exact ⟨⟨U, hU⟩, hx⟩
  let p (x : T) := (hex x).choose
  have hp (x : T) : x.val ∈ (p x).val := (hex x).choose_spec
  refine ⟨p, ?_, hp⟩
  intro x y heq
  exact Subtype.ext (uniq _ (p y).property _ x.property _ y.property (heq ▸ hp x) (hp y))

private theorem antichain_assignment {S A : Finset α} {𝒞 : Finset (Finset α)}
    (hAS : A ⊆ S) (ha : IsPosetAntichain A) (hc : IsChainCover S 𝒞) :
    ∃ p : A → 𝒞, Function.Injective p ∧ ∀ x, x.val ∈ (p x).val :=
  cover_assignment (fun x hx ↦ hc.2 x (hAS hx))
    (fun C hC _ hx _ hy hxc hyc ↦ unique_inter (hc.1 C hC).2 ha hxc hyc hx hy)

theorem card_antichain_le_card_chainCover {S A : Finset α} {𝒞 : Finset (Finset α)}
    (hAS : A ⊆ S) (ha : IsPosetAntichain A) (hc : IsChainCover S 𝒞) :
    A.card ≤ 𝒞.card := by
  obtain ⟨_, hinj, _⟩ := antichain_assignment hAS ha hc
  exact card_le_card_of_injective hinj

theorem card_chain_le_card_antichainCover {S C : Finset α} {𝒜 : Finset (Finset α)}
    (hCS : C ⊆ S) (hc : IsPosetChain C) (ha : IsAntichainCover S 𝒜) :
    C.card ≤ 𝒜.card := by
  obtain ⟨_, hinj, _⟩ := cover_assignment (fun x hx ↦ ha.2 x (hCS hx))
    (fun A hA _ hx _ hy hxa hya ↦ unique_inter hc (ha.1 A hA).2 hx hy hxa hya)
  exact card_le_card_of_injective hinj

theorem maxAntichainCard_le_card_chainCover {S : Finset α} {𝒞 : Finset (Finset α)}
    (hc : IsChainCover S 𝒞) : maxAntichainCard S ≤ 𝒞.card := by
  obtain ⟨A, hA, ha, heq⟩ := exists_max_antichain S
  rw [← heq]
  exact card_antichain_le_card_chainCover hA ha hc

theorem maxChainCard_le_card_antichainCover {S : Finset α} {𝒜 : Finset (Finset α)}
    (ha : IsAntichainCover S 𝒜) : maxChainCard S ≤ 𝒜.card := by
  obtain ⟨C, hC, hc, heq⟩ := exists_max_chain S
  rw [← heq]
  exact card_chain_le_card_antichainCover hC hc ha

/-! ## Mirsky's theorem -/

private def EndsAt (x : α) (C : Finset α) : Prop :=
  IsPosetChain C ∧ x ∈ C ∧ ∀ z ∈ C, z ≤ x

noncomputable def height (S : Finset α) (x : α) : ℕ := largest S (EndsAt x)

private theorem singleton_endsAt (x : α) : EndsAt x {x} := by
  simp [EndsAt, IsPosetChain]

private theorem insert_top_chain [DecidableEq α] {C : Finset α} {x : α}
    (hc : IsPosetChain C) (htop : ∀ z ∈ C, z ≤ x) : IsPosetChain (insert x C) := by
  intro u hu v hv
  rcases mem_insert.mp hu with rfl | huC <;> rcases mem_insert.mp hv with hvx | hvC
  · exact Or.inr hvx.le
  · exact Or.inr (htop _ hvC)
  · exact Or.inl (hvx ▸ htop _ huC)
  · exact hc _ huC _ hvC

theorem height_lt_of_lt {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : height S x < height S y := by
  classical
  obtain ⟨C, hCS, ⟨hc, _, ht⟩, heq⟩ := largest_attained
    ⟨{x}, singleton_subset_iff.mpr hx, singleton_endsAt x⟩
  have hyC : y ∉ C := fun h ↦ hxy.not_ge (ht y h)
  have htop (z) (hz : z ∈ C) := (ht z hz).trans hxy.le
  have hEnd : EndsAt y (insert y C) :=
    ⟨insert_top_chain hc htop, mem_insert_self ..,
      fun z hz ↦ (mem_insert.mp hz).elim (fun e ↦ e.le) (htop z)⟩
  have h := le_largest (insert_subset hy hCS) hEnd
  simpa [height, ← heq, card_insert_of_notMem hyC] using h

open scoped Classical in
theorem height_level_antichain (S : Finset α) (k : ℕ) :
    IsPosetAntichain (S.filter (fun x ↦ height S x = k)) := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨hxS, hxk⟩ := mem_filter.mp hx
  obtain ⟨hyS, hyk⟩ := mem_filter.mp hy
  exact (height_lt_of_lt hxS hyS (lt_of_le_of_ne hxy hne)).ne (hxk.trans hyk.symm)

theorem mirsky (S : Finset α) :
    ∃ 𝒜, IsAntichainCover S 𝒜 ∧ 𝒜.card = maxChainCard S := by
  classical
  let level (k : ℕ) := S.filter (fun x ↦ height S x = k)
  let levels := (Icc 1 (maxChainCard S)).image level
  have hcov : IsAntichainCover S levels := by
    constructor
    · intro A hA
      obtain ⟨k, _, rfl⟩ := mem_image.mp hA
      exact ⟨filter_subset .., height_level_antichain S k⟩
    · intro x hx
      have hlo := le_largest (singleton_subset_iff.mpr hx) (singleton_endsAt x)
      obtain ⟨C, hCS, hEnd, hcard⟩ := largest_attained
        ⟨{x}, singleton_subset_iff.mpr hx, singleton_endsAt x⟩
      have hhi : height S x ≤ maxChainCard S := hcard.ge.trans (le_largest hCS hEnd.1)
      refine ⟨level (height S x), mem_image_of_mem _ (mem_Icc.mpr ⟨?_, hhi⟩),
        mem_filter.mpr ⟨hx, rfl⟩⟩
      simpa [height] using hlo
  refine ⟨levels, hcov, le_antisymm ?_ (maxChainCard_le_card_antichainCover hcov)⟩
  simpa [levels, Nat.card_Icc] using (card_image_le (f := level) (s := Icc 1 (maxChainCard S)))

private theorem cover_iff {δ : Type*} {P : Finset δ → Prop} {k : ℕ}
    (bound : ∀ F, P F → k ≤ F.card) (attain : ∃ F, P F ∧ F.card = k) (n : ℕ) :
    (∃ F, P F ∧ F.card ≤ n) ↔ k ≤ n := by
  constructor
  · rintro ⟨F, hF, h⟩
    exact (bound F hF).trans h
  · obtain ⟨F, hF, rfl⟩ := attain
    exact fun h ↦ ⟨F, hF, h⟩

private theorem cover_sInf {δ : Type*} {P : Finset δ → Prop} {k : ℕ}
    (bound : ∀ F, P F → k ≤ F.card) (attain : ∃ F, P F ∧ F.card = k) :
    sInf {n : ℕ | ∃ F, P F ∧ F.card = n} = k := by
  let sizes := {n : ℕ | ∃ F, P F ∧ F.card = n}
  have hk : k ∈ sizes := attain
  obtain ⟨F, hF, heq⟩ := Nat.sInf_mem (s := sizes) ⟨k, hk⟩
  exact le_antisymm (Nat.sInf_le hk) ((bound F hF).trans_eq heq)

theorem mirsky_iff (S : Finset α) (n : ℕ) :
    (∃ 𝒜, IsAntichainCover S 𝒜 ∧ 𝒜.card ≤ n) ↔ maxChainCard S ≤ n :=
  cover_iff (fun _ ↦ maxChainCard_le_card_antichainCover) (mirsky S) n

theorem mirsky_sInf (S : Finset α) :
    sInf {k : ℕ | ∃ 𝒜, IsAntichainCover S 𝒜 ∧ 𝒜.card = k} = maxChainCard S :=
  cover_sInf (fun _ ↦ maxChainCard_le_card_antichainCover) (mirsky S)

/-! ## Dilworth's theorem -/

/-- In the equality case, a maximum antichain supplies one representative per chain. -/
private theorem tight_transversal {S A : Finset α} {F : Finset (Finset α)}
    (hAS : A ⊆ S) (ha : IsPosetAntichain A) (hc : IsChainCover S F)
    (heq : A.card = F.card) : ∃ e : F ≃ A, ∀ C, (e C).val ∈ C.val := by
  obtain ⟨p, hp, hmem⟩ := antichain_assignment hAS ha hc
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).2
    ⟨hp, by simpa using heq⟩)
  refine ⟨e.symm, fun C ↦ ?_⟩
  have h : p (e.symm C) = C := e.apply_symm_apply C
  simpa only [h] using hmem (e.symm C)

private def OnMaximum (S : Finset α) (x : α) : Prop :=
  ∃ A ⊆ S, IsPosetAntichain A ∧ A.card = maxAntichainCard S ∧ x ∈ A

/-- The eligible points in each chain have a greatest element. -/
private theorem exists_chain_top {S : Finset α} {F : Finset (Finset α)}
    (hc : IsChainCover S F) (hsize : F.card = maxAntichainCard S) (C : F) :
    ∃ x ∈ C.val, OnMaximum S x ∧ ∀ y ∈ C.val, OnMaximum S y → y ≤ x := by
  classical
  obtain ⟨A, hAS, ha, hcard⟩ := exists_max_antichain S
  obtain ⟨e, he⟩ := tight_transversal hAS ha hc (hcard.trans hsize.symm)
  let eligible := C.val.filter (OnMaximum S)
  have hn : eligible.Nonempty := ⟨(e C).val, mem_filter.mpr
    ⟨he C, A, hAS, ha, hcard, (e C).property⟩⟩
  obtain ⟨x, hx, hm⟩ := eligible.exists_maximal hn
  obtain ⟨hxC, hxA⟩ := mem_filter.mp hx
  refine ⟨x, hxC, hxA, fun y hy hyA ↦ ?_⟩
  exact ((hc.1 C C.property).2 y hy x hxC).elim id (hm (mem_filter.mpr ⟨hy, hyA⟩))

open scoped Classical in
/-- The chosen tops form an antichain of full width, even for overlapping covers. -/
private theorem chain_tops {S : Finset α} {F : Finset (Finset α)}
    (hc : IsChainCover S F) (hsize : F.card = maxAntichainCard S) :
    ∃ top : F → α,
      (∀ C, top C ∈ C.val ∧ ∀ y ∈ C.val, OnMaximum S y → y ≤ top C) ∧
      Function.Injective top ∧ IsPosetAntichain (F.attach.image top) := by
  classical
  choose top hmem hon hgreat using exists_chain_top hc hsize
  refine ⟨top, fun C ↦ ⟨hmem C, hgreat C⟩, ?_, ?_⟩
  · intro C D h
    obtain ⟨A, hAS, ha, hcard, hx⟩ := hon C
    obtain ⟨e, he⟩ := tight_transversal hAS ha hc (hcard.trans hsize.symm)
    have hC := unique_inter (hc.1 C C.property).2 ha (he C) (hmem C) (e C).property hx
    have hD := unique_inter (hc.1 D D.property).2 ha (he D) (h.symm ▸ hmem D) (e D).property hx
    exact e.injective (Subtype.ext (hC.trans hD.symm))
  · intro x hx y hy hxy
    obtain ⟨C, _, rfl⟩ := mem_image.mp hx
    obtain ⟨D, _, rfl⟩ := mem_image.mp hy
    obtain ⟨A, hAS, ha, hcard, hyA⟩ := hon D
    obtain ⟨e, he⟩ := tight_transversal hAS ha hc (hcard.trans hsize.symm)
    have hle := hgreat C _ (he C) ⟨A, hAS, ha, hcard, (e C).property⟩
    have heq := ha _ (e C).property _ hyA (hle.trans hxy)
    exact le_antisymm hxy (heq ▸ hle)

private theorem finish_with_chain {S T K : Finset α} {F : Finset (Finset α)}
    (hTS : T ⊆ S) (hKS : K ⊆ S) (hk : IsPosetChain K) (hf : IsChainCover T F)
    (hsplit : ∀ x ∈ S, x ∈ K ∨ x ∈ T) (hbound : F.card + 1 ≤ maxAntichainCard S) :
    ∃ 𝒞, IsChainCover S 𝒞 ∧ 𝒞.card = maxAntichainCard S := by
  classical
  have hcov : IsChainCover S (insert K F) := by
    constructor
    · intro C hC
      rcases mem_insert.mp hC with rfl | h
      · exact ⟨hKS, hk⟩
      · exact ⟨(hf.1 C h).1.trans hTS, (hf.1 C h).2⟩
    · intro x hx
      rcases hsplit x hx with h | h
      · exact ⟨K, mem_insert_self .., h⟩
      · obtain ⟨C, hC, hxc⟩ := hf.2 x h
        exact ⟨C, mem_insert_of_mem hC, hxc⟩
  exact ⟨_, hcov, le_antisymm ((card_insert_le ..).trans hbound)
    (maxAntichainCard_le_card_chainCover hcov)⟩

/-- Galvin's induction on cardinality, removing a maximal point and, when
possible, a chain that meets every maximum antichain of the remainder. -/
theorem dilworth (S : Finset α) :
    ∃ 𝒞, IsChainCover S 𝒞 ∧ 𝒞.card = maxAntichainCard S := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, by simp [IsChainCover], ?_⟩
      obtain ⟨A, hA, _, heq⟩ := exists_max_antichain (∅ : Finset α)
      simpa [subset_empty.mp hA] using heq
    obtain ⟨a, ha, hmax⟩ := S.exists_maximal hne
    let T := S.erase a
    have hTS : T ⊆ S := erase_subset ..
    have hlt : T.card < n := hn ▸ card_erase_lt_of_mem ha
    obtain ⟨F, hF, hsize⟩ := ih T.card hlt T rfl
    obtain ⟨A, hAT, hac, hAcard⟩ := exists_max_antichain T
    have hwidth : maxAntichainCard T ≤ maxAntichainCard S :=
      hAcard.ge.trans (le_largest (hAT.trans hTS) hac)
    obtain ⟨top, ht, hinj, hanti⟩ := chain_tops hF hsize
    by_cases hbelow : ∃ C, top C ≤ a
    · obtain ⟨C, hCa⟩ := hbelow
      let L := C.val.filter (· ≤ top C)
      let K := insert a L
      have hCS := (hF.1 C C.property).1.trans hTS
      have hKS : K ⊆ S := insert_subset ha ((filter_subset ..).trans hCS)
      have hK : IsPosetChain K := insert_top_chain
        (fun x hx y hy ↦ (hF.1 C C.property).2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        (fun _ hz ↦ (mem_filter.mp hz).2.trans hCa)
      have haK : a ∈ K := mem_insert_self ..
      have hrem : S \ K ⊂ S := (ssubset_iff_of_subset sdiff_subset).2
        ⟨a, ha, fun h ↦ (mem_sdiff.mp h).2 haK⟩
      obtain ⟨B, hB, hb, hBcard⟩ := exists_max_antichain (S \ K)
      have hBT : B ⊆ T := by
        intro x hx
        obtain ⟨hxS, hxK⟩ := mem_sdiff.mp (hB hx)
        exact mem_erase.mpr ⟨fun e ↦ hxK (e ▸ haK), hxS⟩
      have hsmall : B.card < maxAntichainCard T := by
        apply lt_of_le_of_ne (le_largest hBT hb)
        intro heq
        obtain ⟨e, he⟩ := tight_transversal hBT hb hF (heq.trans hsize.symm)
        have hy := (e C).property
        have hle := (ht C).2 _ (he C) ⟨B, hBT, hb, heq, hy⟩
        exact (mem_sdiff.mp (hB hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨he C, hle⟩))
      obtain ⟨G, hG, hGcard⟩ := ih _ ((card_lt_card hrem).trans_eq hn) (S \ K) rfl
      apply finish_with_chain sdiff_subset hKS hK hG
      · intro x hx
        by_cases h : x ∈ K
        · exact Or.inl h
        · exact Or.inr (mem_sdiff.mpr ⟨hx, h⟩)
      · omega
    · let U := F.attach.image top
      have hUT : U ⊆ T := by
        intro x hx
        obtain ⟨C, _, rfl⟩ := mem_image.mp hx
        exact (hF.1 C C.property).1 (ht C).1
      have hcard : U.card = F.card := (card_image_of_injective _ hinj).trans card_attach
      have hnot (x) (hx : x ∈ U) : ¬ x ≤ a := by
        obtain ⟨C, _, rfl⟩ := mem_image.mp hx
        exact fun h ↦ hbelow ⟨C, h⟩
      have hplus : IsPosetAntichain (insert a U) := by
        intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hxU <;> rcases mem_insert.mp hy with hya | hyU
        · exact hya.symm
        · exact False.elim (hnot _ hyU (hmax (hTS (hUT hyU)) hxy))
        · exact False.elim (hnot _ hxU (hya ▸ hxy))
        · exact hanti _ hxU _ hyU hxy
      have haU : a ∉ U := fun h ↦ hnot a h le_rfl
      have hbnd := le_largest (insert_subset ha (hUT.trans hTS)) hplus
      rw [card_insert_of_notMem haU, hcard] at hbnd
      apply finish_with_chain hTS (singleton_subset_iff.mpr ha) (singleton_endsAt a).1 hF _ hbnd
      intro x hx
      by_cases he : x = a
      · exact Or.inl (mem_singleton.mpr he)
      · exact Or.inr (mem_erase.mpr ⟨he, hx⟩)

theorem dilworth_iff (S : Finset α) (n : ℕ) :
    (∃ 𝒞, IsChainCover S 𝒞 ∧ 𝒞.card ≤ n) ↔ maxAntichainCard S ≤ n :=
  cover_iff (fun _ ↦ maxAntichainCard_le_card_chainCover) (dilworth S) n

theorem dilworth_sInf (S : Finset α) :
    sInf {k : ℕ | ∃ 𝒞, IsChainCover S 𝒞 ∧ 𝒞.card = k} = maxAntichainCard S :=
  cover_sInf (fun _ ↦ maxAntichainCard_le_card_chainCover) (dilworth S)

end Poset

/-! ## Monotone subsequences -/

/-- An index in the sequence, ordered by both its index and its value. -/
@[ext] structure SeqPoset {N : ℕ} {β : Type*} (f : Fin N → β) where
  idx : Fin N

namespace SeqPoset

variable {β : Type*} {N : ℕ} {f : Fin N → β}

def indexEquiv (f : Fin N → β) : SeqPoset f ≃ Fin N where
  toFun := idx
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SeqPoset f) := Fintype.ofEquiv (Fin N) (indexEquiv f).symm

@[simp] theorem card (f : Fin N → β) : Fintype.card (SeqPoset f) = N :=
  (Fintype.card_congr (indexEquiv f)).trans (Fintype.card_fin N)

instance [PartialOrder β] : PartialOrder (SeqPoset f) :=
  PartialOrder.lift (fun x : SeqPoset f ↦ (x.idx, f x.idx))
    (fun _ _ h ↦ SeqPoset.ext (congrArg Prod.fst h))

theorem le_iff [PartialOrder β] {x y : SeqPoset f} :
    x ≤ y ↔ x.idx ≤ y.idx ∧ f x.idx ≤ f y.idx := Iff.rfl

private theorem enumerate_indices (T : Finset (SeqPoset f)) {k : ℕ} (hk : k ≤ T.card) :
    ∃ g : Fin k ↪o Fin N, ∀ i, (⟨g i⟩ : SeqPoset f) ∈ T := by
  let emb := (indexEquiv f).toEmbedding
  let indices := T.map emb
  have h : k ≤ indices.card := by simpa [indices] using hk
  refine ⟨indices.orderEmbOfCardLe h, fun i ↦ ?_⟩
  obtain ⟨x, hx, he⟩ := mem_map.mp (indices.orderEmbOfCardLe_mem h i)
  exact (SeqPoset.ext he : x = ⟨_⟩) ▸ hx

private theorem chain_subsequence_of_le [LinearOrder β] {C : Finset (SeqPoset f)}
    (hc : IsPosetChain C) {k : ℕ} (hk : k ≤ C.card) :
    ∃ g : Fin k → Fin N, StrictMono g ∧ Monotone (f ∘ g) := by
  obtain ⟨g, hg⟩ := enumerate_indices C hk
  refine ⟨g, g.strictMono, monotone_iff_forall_lt.mpr (fun i j hij ↦ ?_)⟩
  rcases hc _ (hg i) _ (hg j) with h | h
  · exact (le_iff.mp h).2
  · exact False.elim ((g.strictMono hij).not_ge (le_iff.mp h).1)

private theorem antichain_subsequence_of_le [LinearOrder β] {A : Finset (SeqPoset f)}
    (ha : IsPosetAntichain A) {k : ℕ} (hk : k ≤ A.card) :
    ∃ g : Fin k → Fin N, StrictMono g ∧ StrictAnti (f ∘ g) := by
  obtain ⟨g, hg⟩ := enumerate_indices A hk
  refine ⟨g, g.strictMono, fun i j hij ↦ lt_of_not_ge (fun h ↦ ?_)⟩
  have he := ha _ (hg i) _ (hg j) (le_iff.mpr ⟨(g.strictMono hij).le, h⟩)
  exact (g.strictMono hij).ne (congrArg idx he)

theorem chain_subsequence [LinearOrder β] {C : Finset (SeqPoset f)} (hc : IsPosetChain C) :
    ∃ g : Fin C.card → Fin N, StrictMono g ∧ Monotone (f ∘ g) :=
  chain_subsequence_of_le hc le_rfl

theorem antichain_subsequence [LinearOrder β] {A : Finset (SeqPoset f)}
    (ha : IsPosetAntichain A) :
    ∃ g : Fin A.card → Fin N, StrictMono g ∧ StrictAnti (f ∘ g) :=
  antichain_subsequence_of_le ha le_rfl

end SeqPoset

private theorem card_le_cover_mul {δ : Type*} {S : Finset δ} {F : Finset (Finset δ)} {b : ℕ}
    (hcov : ∀ x ∈ S, ∃ T ∈ F, x ∈ T) (hb : ∀ T ∈ F, T.card ≤ b) :
    S.card ≤ F.card * b := by
  classical
  calc
    S.card ≤ (F.biUnion id).card :=
      card_le_card (fun x hx ↦ mem_biUnion.mpr (hcov x hx))
    _ ≤ ∑ T ∈ F, T.card := card_biUnion_le
    _ ≤ ∑ _T ∈ F, b := sum_le_sum hb
    _ = F.card * b := by simp

section Subsequence

variable {β : Type*} [LinearOrder β] {m n : ℕ} (f : Fin (m * n + 1) → β)

private theorem subsequence_of_large
    (h : m < maxChainCard (univ : Finset (SeqPoset f)) ∨
      n < maxAntichainCard (univ : Finset (SeqPoset f))) :
    (∃ g : Fin (m + 1) → _, StrictMono g ∧ Monotone (f ∘ g)) ∨
      (∃ g : Fin (n + 1) → _, StrictMono g ∧ StrictAnti (f ∘ g)) := by
  rcases h with hc | ha
  · obtain ⟨C, _, hC, heq⟩ := exists_max_chain (univ : Finset (SeqPoset f))
    exact Or.inl (SeqPoset.chain_subsequence_of_le hC (heq ▸ hc))
  · obtain ⟨A, _, hA, heq⟩ := exists_max_antichain (univ : Finset (SeqPoset f))
    exact Or.inr (SeqPoset.antichain_subsequence_of_le hA (heq ▸ ha))

theorem erdos_szekeres_via_mirsky :
    (∃ g : Fin (m + 1) → _, StrictMono g ∧ Monotone (f ∘ g)) ∨
      (∃ g : Fin (n + 1) → _, StrictMono g ∧ StrictAnti (f ∘ g)) := by
  apply subsequence_of_large
  by_contra! h
  obtain ⟨F, hc, hF⟩ := mirsky (univ : Finset (SeqPoset f))
  have hsmall (A) (hA : A ∈ F) : A.card ≤ n :=
    (le_largest (hc.1 A hA).1 (hc.1 A hA).2).trans h.2
  have hbound := (card_le_cover_mul hc.2 hsmall).trans
    (Nat.mul_le_mul_right n (hF.trans_le h.1))
  simp at hbound

theorem erdos_szekeres_via_dilworth :
    (∃ g : Fin (m + 1) → _, StrictMono g ∧ Monotone (f ∘ g)) ∨
      (∃ g : Fin (n + 1) → _, StrictMono g ∧ StrictAnti (f ∘ g)) := by
  apply subsequence_of_large
  by_contra! h
  obtain ⟨F, hc, hF⟩ := dilworth (univ : Finset (SeqPoset f))
  have hsmall (C) (hC : C ∈ F) : C.card ≤ m :=
    (le_largest (hc.1 C hC).1 (hc.1 C hC).2).trans h.1
  have hbound := (card_le_cover_mul hc.2 hsmall).trans
    (Nat.mul_le_mul_right m (hF.trans_le h.2))
  simp [Nat.mul_comm n m] at hbound

end Subsequence

theorem erdos_szekeres_real {m n : ℕ} (f : Fin (m * n + 1) → ℝ) :
    (∃ g : Fin (m + 1) → _, StrictMono g ∧ Monotone (f ∘ g)) ∨
      (∃ g : Fin (n + 1) → _, StrictMono g ∧ StrictAnti (f ∘ g)) :=
  erdos_szekeres_via_mirsky f

/-! ## Sharpness

The witness consists of increasing blocks of length `m`. Every entry of a
later block is smaller than every entry of an earlier block.
-/

def erdosSzekeresWitness (m n : ℕ) (i : Fin (m * n)) : ℕ :=
  (n - i.val / m) * m + i.val % m

private theorem block_length_pos {m n : ℕ} (i : Fin (m * n)) : 0 < m := by
  by_contra! h
  have hm : m = 0 := by omega
  simpa [hm] using i.isLt

private theorem block_lt {m n : ℕ} (i : Fin (m * n)) : i.val / m < n :=
  (Nat.div_lt_iff_lt_mul (block_length_pos i)).mpr (Nat.mul_comm m n ▸ i.isLt)

private theorem witness_of_later_block {m n : ℕ} {i j : Fin (m * n)}
    (h : i.val / m < j.val / m) : erdosSzekeresWitness m n j < erdosSzekeresWitness m n i := by
  have hj := block_lt j
  have hgap : (n - j.val / m) + 1 ≤ n - i.val / m := by omega
  have hmul := Nat.mul_le_mul_right m hgap
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hrem := Nat.mod_lt j.val (block_length_pos j)
  unfold erdosSzekeresWitness
  omega

private theorem remainder_lt_same_block {m n : ℕ} {i j : Fin (m * n)} (hij : i < j)
    (h : i.val / m = j.val / m) : i.val % m < j.val % m := by
  have hi := Nat.div_add_mod i.val m
  rw [h] at hi
  have hj := Nat.div_add_mod j.val m
  have hlt : i.val < j.val := hij
  omega

theorem erdos_szekeres_sharp_nat (m n : ℕ) :
    ∃ f : Fin (m * n) → ℕ,
      (¬ ∃ g : Fin (m + 1) → _, StrictMono g ∧ Monotone (f ∘ g)) ∧
      (¬ ∃ g : Fin (n + 1) → _, StrictMono g ∧ StrictAnti (f ∘ g)) := by
  refine ⟨erdosSzekeresWitness m n, ?_, ?_⟩
  · rintro ⟨g, hg, hf⟩
    let offset (i : Fin (m + 1)) : Fin m :=
      ⟨(g i).val % m, Nat.mod_lt _ (block_length_pos (g i))⟩
    have hoff : StrictMono offset := by
      intro i j hij
      have hle := Nat.div_le_div_right (c := m) (show (g i).val ≤ (g j).val from (hg hij).le)
      have heq : (g i).val / m = (g j).val / m := by
        apply le_antisymm hle
        exact le_of_not_gt (fun h ↦ (witness_of_later_block h).not_ge (hf hij.le))
      exact remainder_lt_same_block (hg hij) heq
    have h := Fintype.card_le_of_injective offset hoff.injective
    simp at h
  · rintro ⟨g, hg, hf⟩
    let block (i : Fin (n + 1)) : Fin n := ⟨(g i).val / m, block_lt (g i)⟩
    have hblock : StrictMono block := by
      intro i j hij
      have hle := Nat.div_le_div_right (c := m)
        (show (g i).val ≤ (g j).val from (hg hij).le)
      apply lt_of_le_of_ne (show block i ≤ block j from hle)
      intro heq
      have he : (g i).val / m = (g j).val / m := congrArg Fin.val heq
      have hrem := remainder_lt_same_block (hg hij) he
      have hrev := hf hij
      change erdosSzekeresWitness m n (g j) < erdosSzekeresWitness m n (g i) at hrev
      simp only [erdosSzekeresWitness, he, Nat.add_lt_add_iff_left] at hrev
      exact hrem.not_gt hrev
    have h := Fintype.card_le_of_injective block hblock.injective
    simp at h

theorem erdos_szekeres_sharp_real (m n : ℕ) :
    ∃ f : Fin (m * n) → ℝ,
      (¬ ∃ g : Fin (m + 1) → _, StrictMono g ∧ Monotone (f ∘ g)) ∧
      (¬ ∃ g : Fin (n + 1) → _, StrictMono g ∧ StrictAnti (f ∘ g)) := by
  obtain ⟨f, hup, hdown⟩ := erdos_szekeres_sharp_nat m n
  refine ⟨fun i ↦ (f i : ℝ), ?_, ?_⟩
  · rintro ⟨g, hg, hf⟩
    exact hup ⟨g, hg, fun i j hij ↦ (Nat.cast_le (α := ℝ)).mp (hf hij)⟩
  · rintro ⟨g, hg, hf⟩
    exact hdown ⟨g, hg, fun i j hij ↦ (Nat.cast_lt (α := ℝ)).mp (hf hij)⟩

end PosetDilworthMirskyCore
