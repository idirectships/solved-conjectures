import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SauerShelahVCTheory

open Finset

variable {α : Type*} [DecidableEq α]
variable {ℱ 𝒢 : Finset (Finset α)} {A B U : Finset α} {d : ℕ}

/-- The restrictions of the members of a family to a coordinate set. -/
def trace (ℱ : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  ℱ.image (fun S => S ∩ A)

def Shatters (ℱ : Finset (Finset α)) (A : Finset α) : Prop :=
  trace ℱ A = A.powerset

instance (ℱ : Finset (Finset α)) (A : Finset α) : Decidable (Shatters ℱ A) :=
  inferInstanceAs (Decidable (trace ℱ A = A.powerset))

private theorem shatters_witness : Shatters ℱ A ↔ Finset.Shatters ℱ A := by
  rw [Finset.shatters_iff]
  simp only [Shatters, trace, inter_comm A]

private theorem trace_subset : trace ℱ A ⊆ A.powerset := by
  rintro _ h
  obtain ⟨S, _, rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr inter_subset_right

theorem shatters_iff_card_trace : Shatters ℱ A ↔ 2 ^ A.card ≤ (trace ℱ A).card := by
  rw [← card_powerset]
  exact ⟨fun h => le_of_eq (congrArg Finset.card h).symm,
    fun h => eq_of_subset_of_card_le trace_subset h⟩

theorem shatters_iff_card_trace_eq : Shatters ℱ A ↔ (trace ℱ A).card = 2 ^ A.card :=
  ⟨fun h => (congrArg Finset.card h).trans (card_powerset A),
    fun h => shatters_iff_card_trace.mpr h.ge⟩

theorem shatters_mono_subset (h : Shatters ℱ A) (hB : B ⊆ A) : Shatters ℱ B :=
  shatters_witness.mpr ((shatters_witness.mp h).mono_right hB)

private theorem shatters_mono_family (h : ℱ ⊆ 𝒢) (hA : Shatters ℱ A) : Shatters 𝒢 A :=
  shatters_witness.mpr ((shatters_witness.mp hA).mono_left h)

variable [Fintype α]

def shatteredSets (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter (Shatters ℱ)

@[simp] theorem mem_shatteredSets : A ∈ shatteredSets ℱ ↔ Shatters ℱ A := by
  simp [shatteredSets]

def shatterCount (ℱ : Finset (Finset α)) : ℕ := (shatteredSets ℱ).card

def vcDim (ℱ : Finset (Finset α)) : ℕ := (shatteredSets ℱ).sup Finset.card

theorem card_le_vcDim_of_shatters (h : Shatters ℱ A) : A.card ≤ vcDim ℱ :=
  le_sup (f := Finset.card) (mem_shatteredSets.mpr h)

theorem vcDim_le_iff : vcDim ℱ ≤ d ↔ ∀ A, Shatters ℱ A → A.card ≤ d := by
  simp [vcDim]

theorem exists_shatters_card_eq_vcDim (h : ℱ.Nonempty) :
    ∃ A, Shatters ℱ A ∧ A.card = vcDim ℱ := by
  have he : ∅ ∈ shatteredSets ℱ :=
    mem_shatteredSets.mpr (shatters_witness.mpr (Finset.shatters_empty.mpr h))
  obtain ⟨A, hA, hm⟩ := exists_mem_eq_sup _ ⟨_, he⟩ Finset.card
  exact ⟨A, mem_shatteredSets.mp hA, hm.symm⟩

theorem vcDim_mono (h : ℱ ⊆ 𝒢) : vcDim ℱ ≤ vcDim 𝒢 :=
  vcDim_le_iff.mpr fun _ hA => card_le_vcDim_of_shatters (shatters_mono_family h hA)

section Split

section

omit [Fintype α]

variable {x : α}

private theorem misses_coordinate (h : Shatters ℱ A) (h₀ : ∀ S ∈ ℱ, x ∉ S) : x ∉ A := by
  obtain ⟨S, hS, hAS⟩ := (shatters_witness.mp h).exists_superset
  exact fun hx => h₀ S hS (hAS hx)

private theorem misses_fixed_coordinate (h : Shatters ℱ A) (h₁ : ∀ S ∈ ℱ, x ∈ S) : x ∉ A := by
  obtain ⟨S, hS, he⟩ := shatters_witness.mp h (empty_subset A)
  intro hx
  have hm := mem_inter.mpr ⟨hx, h₁ S hS⟩
  exact notMem_empty x (he ▸ hm)

private theorem shatters_insert_of_split
    (h₀ : Shatters (ℱ.filter (fun S => x ∉ S)) A)
    (h₁ : Shatters (ℱ.filter (fun S => x ∈ S)) A) : Shatters ℱ (insert x A) := by
  apply shatters_witness.mpr
  intro T hT
  have hE := subset_insert_iff.mp hT
  by_cases hx : x ∈ T
  · obtain ⟨S, hS, he⟩ := shatters_witness.mp h₁ hE
    obtain ⟨hm, hin⟩ := mem_filter.mp hS
    exact ⟨S, hm, by rw [insert_inter_of_mem hin, he, insert_erase hx]⟩
  · obtain ⟨S, hS, he⟩ := shatters_witness.mp h₀ hE
    obtain ⟨hm, hout⟩ := mem_filter.mp hS
    exact ⟨S, hm, by rw [insert_inter_of_notMem hout, he, erase_eq_of_notMem hx]⟩

/-- A varying coordinate distinguishes two nonempty parts of the family. -/
private theorem exists_split (h : 1 < ℱ.card) :
    ∃ x, (ℱ.filter (fun S => x ∈ S)).Nonempty ∧ (ℱ.filter (fun S => x ∉ S)).Nonempty := by
  obtain ⟨S, hS, T, hT, hne⟩ := one_lt_card.mp h
  by_cases hST : S ⊆ T
  · have hTS : ¬ T ⊆ S := fun h => hne (Subset.antisymm hST h)
    obtain ⟨x, hx, hy⟩ := not_subset.mp hTS
    exact ⟨x, ⟨T, mem_filter.mpr ⟨hT, hx⟩⟩, ⟨S, mem_filter.mpr ⟨hS, hy⟩⟩⟩
  · obtain ⟨x, hx, hy⟩ := not_subset.mp hST
    exact ⟨x, ⟨S, mem_filter.mpr ⟨hS, hx⟩⟩, ⟨T, mem_filter.mpr ⟨hT, hy⟩⟩⟩

end

/-- Pajor's inequality, by strong induction on the cardinality of the family. -/
theorem pajor_lemma (ℱ : Finset (Finset α)) : ℱ.card ≤ (shatteredSets ℱ).card := by
  induction hn : ℱ.card using Nat.strong_induction_on generalizing ℱ with
  | h n ih =>
    by_cases h : 1 < ℱ.card
    · obtain ⟨x, h₁, h₀⟩ := exists_split h
      let F₁ := ℱ.filter (fun S => x ∈ S)
      let F₀ := ℱ.filter (fun S => x ∉ S)
      have hsum : F₁.card + F₀.card = ℱ.card := card_filter_add_card_filter_not _
      have hp₁ : 0 < F₁.card := card_pos.mpr h₁
      have hp₀ : 0 < F₀.card := card_pos.mpr h₀
      let P := shatteredSets F₁
      let Q := shatteredSets F₀
      have hi₁ : F₁.card ≤ P.card := ih _ (by omega) F₁ rfl
      have hi₀ : F₀.card ≤ Q.card := ih _ (by omega) F₀ rfl
      have hmiss : ∀ A ∈ P ∪ Q, x ∉ A := by
        intro A hA
        rcases mem_union.mp hA with hp | hq
        · exact misses_fixed_coordinate (mem_shatteredSets.mp hp) fun _ hS => (mem_filter.mp hS).2
        · exact misses_coordinate (mem_shatteredSets.mp hq) fun _ hS => (mem_filter.mp hS).2
      let R := (P ∩ Q).image (insert x)
      have hc : R.card = (P ∩ Q).card := by
        apply card_image_of_injOn
        intro A hA B hB he
        have hA' := hmiss A (mem_union_left Q (mem_inter.mp hA).1)
        have hB' := hmiss B (mem_union_left Q (mem_inter.mp hB).1)
        simpa [hA', hB'] using congrArg (fun C : Finset α => C.erase x) he
      have hdis : Disjoint (P ∪ Q) R := by
        apply disjoint_left.mpr
        intro A hA hr
        obtain ⟨B, _, rfl⟩ := mem_image.mp hr
        exact hmiss _ hA (mem_insert_self _ _)
      have hsub : (P ∪ Q) ∪ R ⊆ shatteredSets ℱ := by
        intro A hA
        apply mem_shatteredSets.mpr
        rcases mem_union.mp hA with hu | hr
        · rcases mem_union.mp hu with hp | hq
          · exact shatters_mono_family (filter_subset _ _) (mem_shatteredSets.mp hp)
          · exact shatters_mono_family (filter_subset _ _) (mem_shatteredSets.mp hq)
        · obtain ⟨B, hB, rfl⟩ := mem_image.mp hr
          obtain ⟨hp, hq⟩ := mem_inter.mp hB
          exact shatters_insert_of_split (mem_shatteredSets.mp hq) (mem_shatteredSets.mp hp)
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint hdis, hc, card_union_add_card_inter] at hcard
      omega
    · by_cases he : ℱ.Nonempty
      · have hm : ∅ ∈ shatteredSets ℱ :=
          mem_shatteredSets.mpr (shatters_witness.mpr (Finset.shatters_empty.mpr he))
        have hp := card_pos.mpr (show (shatteredSets ℱ).Nonempty from ⟨_, hm⟩)
        omega
      · simp [not_nonempty_iff_eq_empty.mp he] at hn
        omega

end Split

/-- The number of subsets of size at most `d` of an `n`-element set. -/
def binomSum (n d : ℕ) : ℕ := ∑ i ∈ range (d + 1), Nat.choose n i

def lowCardFamily (U : Finset α) (d : ℕ) : Finset (Finset α) :=
  U.powerset.filter (fun S => S.card ≤ d)

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_lowCardFamily : A ∈ lowCardFamily U d ↔ A ⊆ U ∧ A.card ≤ d := by
  simp [lowCardFamily]

omit [Fintype α] [DecidableEq α] in
theorem card_lowCardFamily (U : Finset α) (d : ℕ) :
    (lowCardFamily U d).card = binomSum U.card d := by
  simpa only [lowCardFamily, binomSum, mem_range, Nat.lt_succ_iff,
    ← powersetCard_eq_filter, card_powersetCard] using
    (sum_card_fiberwise_eq_card_filter U.powerset (range (d + 1)) Finset.card).symm

omit [Fintype α] in
theorem shatters_lowCardFamily_iff : Shatters (lowCardFamily U d) A ↔ A ⊆ U ∧ A.card ≤ d := by
  rw [shatters_witness]
  constructor
  · intro h
    obtain ⟨S, hS, hAS⟩ := h.exists_superset
    obtain ⟨hU, hd⟩ := mem_lowCardFamily.mp hS
    exact ⟨hAS.trans hU, (card_le_card hAS).trans hd⟩
  · rintro ⟨hU, hd⟩
    exact shatters_of_forall_subset fun _ hT =>
      mem_lowCardFamily.mpr ⟨hT.trans hU, (card_le_card hT).trans hd⟩

theorem vcDim_lowCardFamily (hd : d ≤ U.card) : vcDim (lowCardFamily U d) = d := by
  apply le_antisymm (vcDim_le_iff.mpr fun _ h => (shatters_lowCardFamily_iff.mp h).2)
  obtain ⟨A, hAU, hA⟩ := exists_subset_card_eq hd
  exact hA.ge.trans (card_le_vcDim_of_shatters (shatters_lowCardFamily_iff.mpr ⟨hAU, hA.le⟩))

theorem sauer_shelah_perles (hU : ∀ S ∈ ℱ, S ⊆ U)
    (hd : ∀ A, Shatters ℱ A → A.card ≤ d) : ℱ.card ≤ binomSum U.card d := by
  rw [← card_lowCardFamily]
  apply (pajor_lemma ℱ).trans
  apply card_le_card
  intro A hA
  have hs := mem_shatteredSets.mp hA
  obtain ⟨S, hS, hAS⟩ := (shatters_witness.mp hs).exists_superset
  exact mem_lowCardFamily.mpr ⟨hAS.trans (hU S hS), hd A hs⟩

theorem sauer_shelah_of_vcDim_le (hU : ∀ S ∈ ℱ, S ⊆ U) (hd : vcDim ℱ ≤ d) :
    ℱ.card ≤ binomSum U.card d :=
  sauer_shelah_perles hU (vcDim_le_iff.mp hd)

theorem sauer_shelah_univ (hd : vcDim ℱ ≤ d) : ℱ.card ≤ binomSum (Fintype.card α) d := by
  simpa using sauer_shelah_of_vcDim_le (fun S (_ : S ∈ ℱ) => subset_univ S) hd

theorem binomSum_le_pow_succ (n d : ℕ) : binomSum n d ≤ (n + 1) ^ d := by
  induction d with
  | zero => simp [binomSum]
  | succ d ih =>
    have hchoose : n.choose (d + 1) ≤ (n + 1) ^ d * n := calc
      n.choose (d + 1) ≤ n ^ (d + 1) := Nat.choose_le_pow _ _
      _ = n ^ d * n := pow_succ _ _
      _ ≤ (n + 1) ^ d * n := by gcongr; omega
    calc
      binomSum n (d + 1) = binomSum n d + n.choose (d + 1) := sum_range_succ _ _
      _ ≤ (n + 1) ^ d + (n + 1) ^ d * n := Nat.add_le_add ih hchoose
      _ = (n + 1) ^ (d + 1) := by rw [pow_succ]; ring

theorem binomSum_le_exp_bound {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (binomSum n d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let t : ℝ := d / n
  have ht : 0 < t := div_pos hd' hn'
  have ht₁ : t ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hdn)
  have hbound : t ^ d * (binomSum n d : ℝ) ≤ Real.exp d := calc
    _ = ∑ i ∈ range (d + 1), t ^ d * (n.choose i : ℝ) := by
      simp [binomSum, mul_sum]
    _ ≤ ∑ i ∈ range (d + 1), t ^ i * (n.choose i : ℝ) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht.le ht₁ (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
    _ ≤ ∑ i ∈ range (n + 1), t ^ i * (n.choose i : ℝ) := by
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = (t + 1) ^ n := by simp [add_pow]
    _ ≤ (Real.exp t) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) _
    _ = Real.exp d := by rw [← Real.exp_nat_mul]; congr 1; dsimp [t]; field_simp
  apply le_of_mul_le_mul_left _ (pow_pos ht d)
  calc
    t ^ d * (binomSum n d : ℝ) ≤ Real.exp d := hbound
    _ = (Real.exp 1) ^ d := by simpa only [mul_one] using Real.exp_nat_mul 1 d
    _ = t ^ d * (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
      rw [← mul_pow]; congr 1; dsimp [t]; field_simp

theorem sauer_shelah_poly_bound (hU : ∀ S ∈ ℱ, S ⊆ U) (hd : vcDim ℱ ≤ d) :
    ℱ.card ≤ (U.card + 1) ^ d :=
  (sauer_shelah_of_vcDim_le hU hd).trans (binomSum_le_pow_succ _ _)

theorem sauer_shelah_exp_bound (hU : ∀ S ∈ ℱ, S ⊆ U) (hv : vcDim ℱ ≤ d)
    (hd : 1 ≤ d) (hdU : d ≤ U.card) :
    (ℱ.card : ℝ) ≤ (Real.exp 1 * (U.card : ℝ) / (d : ℝ)) ^ d :=
  (show (ℱ.card : ℝ) ≤ (binomSum U.card d : ℝ) by
    exact_mod_cast sauer_shelah_of_vcDim_le hU hv).trans (binomSum_le_exp_bound hd hdU)

private theorem shatters_compl_image (h : Shatters ℱ A) : Shatters (ℱ.image (fun S => Sᶜ)) A := by
  apply shatters_witness.mpr
  intro T hT
  obtain ⟨S, hS, he⟩ := shatters_witness.mp h (sdiff_subset (t := T) (s := A))
  refine ⟨Sᶜ, mem_image_of_mem _ hS, ?_⟩
  ext x
  have hx := Finset.ext_iff.mp he x
  simp only [mem_inter, mem_compl, mem_sdiff] at hx ⊢
  specialize @hT x
  tauto

theorem shatters_compl_iff : Shatters (ℱ.image (fun S => Sᶜ)) A ↔ Shatters ℱ A := by
  refine ⟨fun h => ?_, shatters_compl_image⟩
  simpa [image_image, Function.comp_def] using shatters_compl_image h

theorem vcDim_compl (ℱ : Finset (Finset α)) : vcDim (ℱ.image (fun S => Sᶜ)) = vcDim ℱ := by
  apply le_antisymm <;> apply vcDim_le_iff.mpr
  · exact fun _ h => card_le_vcDim_of_shatters (shatters_compl_iff.mp h)
  · exact fun _ h => card_le_vcDim_of_shatters (shatters_compl_iff.mpr h)

omit [Fintype α] in
private theorem subset_of_shatters_trace (h : Shatters (trace ℱ A) B) : B ⊆ A := by
  obtain ⟨S, hS, hBS⟩ := (shatters_witness.mp h).exists_superset
  exact hBS.trans (mem_powerset.mp (trace_subset hS))

theorem vcDim_trace_le : vcDim (trace ℱ A) ≤ vcDim ℱ := by
  apply vcDim_le_iff.mpr
  intro B h
  have hBA := subset_of_shatters_trace h
  apply card_le_vcDim_of_shatters
  apply shatters_witness.mpr
  intro T hT
  obtain ⟨R, hR, he⟩ := shatters_witness.mp h hT
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hR
  rw [inter_comm S A, ← inter_assoc, inter_eq_left.mpr hBA] at he
  exact ⟨S, hS, he⟩

theorem vcDim_trace_le_card : vcDim (trace ℱ A) ≤ A.card :=
  vcDim_le_iff.mpr fun _ h => card_le_card (subset_of_shatters_trace h)

/-- The empty set and all singletons of the finite ground set. -/
def singletonFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  lowCardFamily univ 1

theorem card_singletonFamily_eq_binomSum (n : ℕ) :
    (singletonFamily n).card = binomSum n 1 := by
  simpa [singletonFamily] using card_lowCardFamily (univ : Finset (Fin n)) 1

theorem card_singletonFamily (n : ℕ) : (singletonFamily n).card = n + 1 := by
  rw [card_singletonFamily_eq_binomSum]
  simp [binomSum, sum_range_succ, Nat.add_comm]

theorem vcDim_singletonFamily {n : ℕ} (hn : 1 ≤ n) : vcDim (singletonFamily n) = 1 :=
  vcDim_lowCardFamily (by simpa using hn)

private def initialSegment (n k : ℕ) : Finset (Fin n) := univ.filter (fun j => j.val < k)

def thresholdFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (range (n + 1)).image (initialSegment n)

private theorem initialSegment_ne {n k l : ℕ} (hkl : k < l) (hl : l ≤ n) :
    initialSegment n k ≠ initialSegment n l := by
  intro he
  let j : Fin n := ⟨k, by omega⟩
  have hm : j ∈ initialSegment n l := by simp [initialSegment, j, hkl]
  rw [← he] at hm
  simp [initialSegment, j] at hm

theorem card_thresholdFamily (n : ℕ) : (thresholdFamily n).card = n + 1 := by
  unfold thresholdFamily
  rw [card_image_of_injOn, card_range]
  intro k hk l hl he
  rcases lt_trichotomy k l with h | h | h
  · exact (initialSegment_ne h (Nat.le_of_lt_succ (mem_range.mp hl)) he).elim
  · exact h
  · exact (initialSegment_ne h (Nat.le_of_lt_succ (mem_range.mp hk)) he.symm).elim

private theorem threshold_card_le_one {n : ℕ} {A : Finset (Fin n)}
    (h : Shatters (thresholdFamily n) A) : A.card ≤ 1 := by
  have initial : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b := by
    intro a ha b hb hab
    obtain ⟨S, hS, he⟩ := (shatters_witness.mp h).exists_inter_eq_singleton hb
    obtain ⟨k, _, rfl⟩ := mem_image.mp hS
    have hb' : b ∈ A ∩ initialSegment n k := he ▸ mem_singleton_self b
    have hak : a.val < k := lt_of_le_of_lt hab (mem_filter.mp (mem_inter.mp hb').2).2
    have ha' : a ∈ A ∩ initialSegment n k := mem_inter.mpr ⟨ha, mem_filter.mpr ⟨mem_univ a, hak⟩⟩
    exact mem_singleton.mp (he ▸ ha')
  apply card_le_one.mpr
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact initial a ha b hb hab
  · exact (initial b hb a ha hba).symm

theorem vcDim_thresholdFamily {n : ℕ} (hn : 1 ≤ n) : vcDim (thresholdFamily n) = 1 := by
  apply le_antisymm (vcDim_le_iff.mpr fun _ => threshold_card_le_one)
  let a : Fin n := ⟨0, hn⟩
  have hs : Shatters (thresholdFamily n) {a} := by
    apply shatters_witness.mpr
    intro T hT
    rcases subset_singleton_iff.mp hT with rfl | rfl
    · exact ⟨_, mem_image_of_mem (initialSegment n) (mem_range.mpr (by omega : 0 < n + 1)),
        by simp [initialSegment]⟩
    · exact ⟨_, mem_image_of_mem (initialSegment n) (mem_range.mpr (by omega : n < n + 1)),
        inter_eq_left.mpr (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ a, a.isLt⟩))⟩
  simpa using card_le_vcDim_of_shatters hs

/-- The empty set and all closed intervals in the natural order on `Fin n`. -/
def intervalFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  insert ∅ (univ.biUnion fun a : Fin n => univ.image fun b : Fin n => Icc a b)

private theorem interval_mem {n : ℕ} (a b : Fin n) : Icc a b ∈ intervalFamily n :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨a, mem_univ a, mem_image_of_mem _ (mem_univ b)⟩)

private theorem interval_convex {n : ℕ} {S : Finset (Fin n)} (hS : S ∈ intervalFamily n)
    {a b c : Fin n} (ha : a ∈ S) (hc : c ∈ S) (hab : a ≤ b) (hbc : b ≤ c) : b ∈ S := by
  rcases mem_insert.mp hS with rfl | hu
  · exact (notMem_empty _ ha).elim
  · obtain ⟨l, _, hl⟩ := mem_biUnion.mp hu
    obtain ⟨r, _, rfl⟩ := mem_image.mp hl
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans hab, hbc.trans (mem_Icc.mp hc).2⟩

theorem intervalFamily_shatters_pair {n : ℕ} {A : Finset (Fin n)} (hA : A.card = 2) :
    Shatters (intervalFamily n) A := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  apply shatters_witness.mpr
  intro T hT
  by_cases hAT : A ⊆ T
  · have hull : A ⊆ Icc (A.min' hne) (A.max' hne) :=
      fun j hj => mem_Icc.mpr ⟨min'_le _ j hj, le_max' _ j hj⟩
    exact ⟨_, interval_mem _ _, (inter_eq_left.mpr hull).trans (Subset.antisymm hAT hT)⟩
  · have hlt := card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨hT, hAT⟩)
    by_cases he : T = ∅
    · subst T
      exact ⟨∅, mem_insert_self _ _, inter_empty _⟩
    · have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      obtain ⟨j, rfl⟩ := card_eq_one.mp (by omega : T.card = 1)
      exact ⟨{j}, by simpa using interval_mem j j, inter_eq_right.mpr hT⟩

/-- The trace containing the two extreme points must also contain every point between them. -/
private theorem interval_card_le_two {n : ℕ} {A : Finset (Fin n)}
    (h : Shatters (intervalFamily n) A) : A.card ≤ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  let l := A.min' hA
  let r := A.max' hA
  have hl : l ∈ A := min'_mem _ _
  have hr : r ∈ A := max'_mem _ _
  have hsub : {l, r} ⊆ A := insert_subset hl (singleton_subset_iff.mpr hr)
  obtain ⟨S, hS, he⟩ := shatters_witness.mp h hsub
  have hext : {l, r} ⊆ S := he ▸ inter_subset_right
  have hfull : A ⊆ {l, r} := by
    intro j hj
    have hjS := interval_convex hS (hext (mem_insert_self _ _))
      (hext (mem_insert_of_mem (mem_singleton_self r))) (min'_le A j hj) (le_max' A j hj)
    exact he ▸ mem_inter.mpr ⟨hj, hjS⟩
  exact (card_le_card hfull).trans card_le_two

theorem intervalFamily_not_shatters_triple {n : ℕ} {A : Finset (Fin n)} (hA : A.card = 3) :
    ¬ Shatters (intervalFamily n) A := by
  intro h
  have := interval_card_le_two h
  omega

theorem vcDim_intervalFamily {n : ℕ} (hn : 2 ≤ n) : vcDim (intervalFamily n) = 2 := by
  apply le_antisymm (vcDim_le_iff.mpr fun _ => interval_card_le_two)
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hn)
  simpa [hA] using card_le_vcDim_of_shatters (intervalFamily_shatters_pair hA)

end SauerShelahVCTheory
