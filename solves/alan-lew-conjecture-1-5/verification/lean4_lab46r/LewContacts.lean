import Base10

open LewScissorsAndBookCovers
namespace LewLab11

abbrev Tri (n : ℕ) := KSub n 3

def contacts {n r} (A B : Finset (KSub n (r+1))) : ℕ := ∑ a ∈ A, (neighbors B a).card

theorem contacts_sym {n r} (A B : Finset (KSub n (r+1))) : contacts A B = contacts B A := by
  simp only [contacts,neighbors,Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [diff_sym]

theorem contacts_union {n r} {A B : Finset (KSub n (r+1))} (dis : Disjoint A B) (C) :
    contacts (A ∪ B) C = contacts A C + contacts B C := Finset.sum_union dis

theorem contacts_self_split {n r} {A B : Finset (KSub n (r+1))} (dis : Disjoint A B) :
    contacts (A ∪ B) (A ∪ B) = contacts A A + 2*contacts B A + contacts B B := by
  rw [contacts_union dis,contacts_sym A,contacts_union dis,contacts_sym B (A ∪ B),
    contacts_union dis,contacts_sym A B]
  omega

theorem contacts_self_le {n r} (T : Finset (KSub n (r+1))) : contacts T T ≤ T.card*(T.card-1) := by
  by_cases empty : T = ∅
  · simp [empty, contacts]
  have one := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  rw [contacts,adjacency_sum]
  apply (Nat.cast_le (α := ℝ)).mp
  simpa [Nat.cast_sub one] using pairs_le_complete T

/-- Extract the unique missing and new vertex of an adjacent facet. -/
theorem neighbor_coordinates {n r} (N : Finset (KSub n (r+1))) (R : KSub n (r+1))
    (adj : ∀ u ∈ N, (R.val \ u.val).card = 1) :
    ∃ a b : N → Fin n, (∀ u, R.val \ u.val.val = {a u}) ∧
      (∀ u, u.val.val \ R.val = {b u}) := by
  classical
  choose a ha using fun u : N => Finset.card_eq_one.mp (adj u u.property)
  choose b hb using fun u : N => Finset.card_eq_one.mp ((diff_sym u.val R).trans (adj u u.property))
  exact ⟨a,b,ha,hb⟩

theorem fan_neighbor_bound {n r} (N : Finset (KSub n (r+1))) (R : KSub n (r+1)) (a b : N → Fin n)
    (ha : ∀ u, R.val \ u.val.val = {a u}) (hb : ∀ u, u.val.val \ R.val = {b u}) (u : N) :
    (neighbors N u.val).card ≤
      ((Finset.univ.filter fun z => a z = a u).card-1) +
      ((Finset.univ.filter fun z => b z = b u).card-1) := by
  classical
  have amin (u : N) : a u ∈ R.val ∧ a u ∉ u.val.val :=
    Finset.mem_sdiff.mp ((ha u) ▸ Finset.mem_singleton_self _)
  have bmin (u : N) : b u ∈ u.val.val ∧ b u ∉ R.val :=
    Finset.mem_sdiff.mp ((hb u) ▸ Finset.mem_singleton_self _)
  let A := Finset.univ.filter fun z => a z = a u
  let B := Finset.univ.filter fun z => b z = b u
  have cover : neighbors N u.val ⊆ ((A.erase u ∪ B.erase u).image Subtype.val) := by
    intro t ht
    obtain ⟨htN,htd⟩ := Finset.mem_filter.mp ht
    let z : N := ⟨t,htN⟩
    have ne : z ≠ u := by rintro rfl; change (t.val \ t.val).card = 1 at htd; simp at htd
    refine Finset.mem_image.mpr ⟨z,?_,rfl⟩
    by_cases eq : a z = a u
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨by simp,eq⟩⟩)
    apply Finset.mem_union_right
    apply Finset.mem_erase.mpr
    refine ⟨ne,Finset.mem_filter.mpr ⟨by simp,?_⟩⟩
    by_contra neq
    have first : a z ∈ u.val.val := by
      by_contra out
      have h := Finset.mem_sdiff.mpr ⟨(amin z).1,out⟩
      exact eq (Finset.mem_singleton.mp ((ha u) ▸ h))
    have second : b u ∉ z.val.val := by
      intro mem
      have h := Finset.mem_sdiff.mpr ⟨mem,(bmin u).2⟩
      rw [hb,Finset.mem_singleton] at h
      exact neq h.symm
    have large := Finset.one_lt_card.mpr
      ⟨a z,Finset.mem_sdiff.mpr ⟨first,(amin z).2⟩,
       b u,Finset.mem_sdiff.mpr ⟨(bmin u).1,second⟩,
       fun h => (bmin u).2 (h ▸ (amin z).1)⟩
    change 1 < (u.val.val \ t.val).card at large
    omega
  have bd := (Finset.card_le_card cover).trans (Finset.card_image_le.trans (Finset.card_union_le ..))
  simpa only [Finset.card_erase_of_mem (show u ∈ A by simp [A]),
    Finset.card_erase_of_mem (show u ∈ B by simp [B]), A,B] using bd

/-- Ordered contacts split into pairs in a common row or column of the
array indexed by the missing root vertex and the new vertex. -/
theorem fan_contacts {n r} (N : Finset (KSub n (r+1))) (R : KSub n (r+1)) (a b : N → Fin n)
    (ha : ∀ u, R.val \ u.val.val = {a u}) (hb : ∀ u, u.val.val \ R.val = {b u}) :
    let U := Finset.univ.image b
    let row i := (Finset.univ.filter fun u => a u = i).card
    let col j := (Finset.univ.filter fun u => b u = j).card
    contacts N N ≤ (∑ i ∈ R.val, row i*(row i-1)) + ∑ j ∈ U, col j*(col j-1) := by
  classical
  have amin (u : N) : a u ∈ R.val ∧ a u ∉ u.val.val :=
    Finset.mem_sdiff.mp ((ha u) ▸ Finset.mem_singleton_self _)
  have bmin (u : N) : b u ∈ u.val.val ∧ b u ∉ R.val :=
    Finset.mem_sdiff.mp ((hb u) ▸ Finset.mem_singleton_self _)
  have per := fan_neighbor_bound N R a b ha hb
  dsimp only
  unfold contacts
  rw [← Finset.sum_coe_sort]
  refine (Finset.sum_le_sum (fun u _ => per u)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := R.val) (fun u _ => (amin u).1)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_congr rfl (fun u hu => congrArg (fun v => (Finset.univ.filter
      (fun z => a z = v)).card-1) (Finset.mem_filter.mp hu).2),Finset.sum_const,smul_eq_mul]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.univ.image b)
      (fun u _ => Finset.mem_image_of_mem b (Finset.mem_univ u))]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_congr rfl (fun u hu => congrArg (fun v => (Finset.univ.filter
      (fun z => b z = v)).card-1) (Finset.mem_filter.mp hu).2),Finset.sum_const,smul_eq_mul]

end LewLab11
