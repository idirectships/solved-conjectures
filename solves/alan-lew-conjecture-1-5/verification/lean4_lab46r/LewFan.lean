import LewContacts

open LewScissorsAndBookCovers
namespace LewLab11

section
variable {n r : ℕ} (R : KSub n (r+1)) (N : Finset (KSub n (r+1))) (a b : N → Fin n)
  (ha : ∀ u, R.val \ u.val.val = {a u}) (hb : ∀ u, u.val.val \ R.val = {b u})

include ha hb in
theorem fan_coordinate_inj {u v : N} (row : a u = a v) (col : b u = b v) : u = v := by
  apply Subtype.ext
  apply Subtype.ext
  have h₁ := (ha u).trans ((congrArg (fun x => ({x} : Finset _)) row).trans (ha v).symm)
  have h₂ := (hb u).trans ((congrArg (fun x => ({x} : Finset _)) col).trans (hb v).symm)
  ext x
  have s := Finset.ext_iff.mp h₁ x
  have t := Finset.ext_iff.mp h₂ x
  simp only [Finset.mem_sdiff] at s t
  tauto

include ha hb in
theorem fan_column_bound (j : Fin n) :
    (Finset.univ.filter fun u => b u = j).card ≤ r+1 := by
  refine le_trans ?_ R.property.le
  apply Finset.card_le_card_of_injOn a
  · intro u _
    exact (Finset.mem_sdiff.mp ((ha u) ▸ Finset.mem_singleton_self _)).1
  · intro u hu v hv eq
    exact fan_coordinate_inj R N a b ha hb eq ((Finset.mem_filter.mp hu).2.trans
      (Finset.mem_filter.mp hv).2.symm)

end

section
variable {n : ℕ} (R : Tri n) (N : Finset (Tri n)) (a b : N → Fin n)
  (ha : ∀ u, R.val \ u.val.val = {a u}) (hb : ∀ u, u.val.val \ R.val = {b u})

def fanVertices (R : Tri n) {N : Finset (Tri n)} (b : N → Fin n) := R.val ∪ Finset.univ.image b

include hb in
theorem fan_covers (u : N) : u.val.val ⊆ fanVertices R b := by
  intro x hx
  by_cases h : x ∈ R.val
  · exact Finset.mem_union_left _ h
  · have ex := Finset.mem_singleton.mp ((hb u) ▸ Finset.mem_sdiff.mpr ⟨hx,h⟩)
    exact Finset.mem_union_right _ (ex ▸ Finset.mem_image_of_mem b (Finset.mem_univ u))

include ha hb in
/-- An exterior triangle meeting the root in at most one vertex can only hit
neighbors through that vertex. If it introduces a new tip, at most two root
edges through the common vertex are available. -/
theorem exterior_contacts (t : Tri n) (off : (R.val ∩ t.val).card ≤ 1)
    :
    (neighbors N t).card = 0 ∨ ∃ v ∈ R.val, v ∈ t.val ∧
      (neighbors N t).card ≤ (through N v).card ∧
      (¬t.val ⊆ fanVertices R b → (neighbors N t).card ≤ 2) := by
  classical
  let D := neighbors N t
  by_cases empty : D.card = 0
  · exact Or.inl empty
  have inter (u : N) (h : u.val ∈ D) : (t.val ∩ u.val.val).card = 2 := by
    have d := (Finset.mem_filter.mp h).2
    have e := Finset.card_sdiff_add_card_inter t.val u.val.val
    rw [t.property] at e
    omega
  have share (u : N) (h : u.val ∈ D) : (R.val ∩ t.val ∩ u.val.val).Nonempty := by
    by_contra! no
    have sub : t.val ∩ u.val.val ⊆ {b u} := by
      intro x hx
      rw [← hb]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,fun hr =>
        Finset.notMem_empty x (no ▸ Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hr,(Finset.mem_inter.mp hx).1⟩,(Finset.mem_inter.mp hx).2⟩)⟩
    have bd := Finset.card_le_card sub
    rw [inter u h,Finset.card_singleton] at bd
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨v,hv⟩ := share ⟨u,(Finset.mem_filter.mp hu).1⟩ hu
  have vin := (Finset.mem_inter.mp hv).1
  have unique : R.val ∩ t.val = {v} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr vin) (by simpa using off)).symm
  have all (u : N) (h : u.val ∈ D) : v ∈ u.val.val := by
    obtain ⟨x,hx⟩ := share u h
    have eq := Finset.mem_singleton.mp (unique ▸ (Finset.mem_inter.mp hx).1)
    exact eq ▸ (Finset.mem_inter.mp hx).2
  refine Or.inr ⟨v,(Finset.mem_inter.mp vin).1,(Finset.mem_inter.mp vin).2,
    Finset.card_le_card (fun u hu => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1,all ⟨u,(Finset.mem_filter.mp hu).1⟩ hu⟩),?_⟩
  intro fresh
  obtain ⟨x,hx,hout⟩ := Finset.not_subset.mp fresh
  have xv : x ≠ v := fun eq => hout (eq ▸ Finset.mem_union_left _ (Finset.mem_inter.mp vin).1)
  let W := (t.val.erase x).erase v
  have wc : W.card = 1 := by
    rw [show W = _ from rfl,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨xv.symm,(Finset.mem_inter.mp vin).2⟩),
      Finset.card_erase_of_mem hx,t.property]
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp wc
  have tip (u : N) (h : u.val ∈ D) : b u = w := by
    have bIn : b u ∈ t.val := by
      by_contra nh
      have sub : t.val ∩ u.val.val ⊆ R.val ∩ t.val := by
        intro y hy
        obtain ⟨hyt,hyu⟩ := Finset.mem_inter.mp hy
        refine Finset.mem_inter.mpr ⟨?_,hyt⟩
        by_contra nor
        exact nh ((Finset.mem_singleton.mp ((hb u) ▸ Finset.mem_sdiff.mpr ⟨hyu,nor⟩)) ▸ hyt)
      have := Finset.card_le_card sub
      rw [inter u h] at this
      omega
    have bu := Finset.mem_sdiff.mp ((hb u) ▸ Finset.mem_singleton_self _)
    exact Finset.mem_singleton.mp (hw ▸ Finset.mem_erase.mpr
      ⟨fun eq => bu.2 (eq ▸ (Finset.mem_inter.mp vin).1),Finset.mem_erase.mpr
        ⟨fun eq => hout (eq ▸ fan_covers R N b hb u bu.1),bIn⟩⟩)
  have bound : D.card ≤ (R.val.erase v).card := by
    rw [← Fintype.card_coe D, ← Finset.card_univ]
    let inc (u : D) : N := ⟨u.val,(Finset.mem_filter.mp u.property).1⟩
    apply Finset.card_le_card_of_injOn (fun u : D => a (inc u))
    · intro u _
      have prop := Finset.mem_sdiff.mp ((ha (inc u)) ▸ Finset.mem_singleton_self _)
      exact Finset.mem_erase.mpr ⟨fun eq => prop.2 (by rw [show a (inc u) = v from eq]; exact all (inc u) u.property),prop.1⟩
    · intro u _ z _ eq
      exact Subtype.ext (congrArg (fun q : N => q.val) (fan_coordinate_inj R N a b ha hb eq
        ((tip (inc u) u.property).trans (tip (inc z) z.property).symm)))
  rwa [Finset.card_erase_of_mem (Finset.mem_inter.mp vin).1,R.property] at bound
end

end LewLab11
