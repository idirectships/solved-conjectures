import LewFan
import LewFanArithmetic

open LewScissorsAndBookCovers
namespace LewLab11

private theorem column_counts {α : Type*} [DecidableEq α] (U : Finset α) (b : α → ℕ)
    (lo : ∀ j ∈ U, 1 ≤ b j) (hi : ∀ j ∈ U, b j ≤ 3) :
    ∃ g₂ g₃ : ℕ, U.card + g₂ + 2*g₃ = ∑ j ∈ U, b j ∧ g₂+g₃ ≤ U.card ∧
      (∑ j ∈ U, b j*(b j-1)) = 2*g₂+6*g₃ := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i U out ih =>
    obtain ⟨x,y,mass,types,energy⟩ := ih (fun j h => lo j (Finset.mem_insert_of_mem h))
      (fun j h => hi j (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem out,Finset.sum_insert out,Finset.sum_insert out]
    have l := lo i (Finset.mem_insert_self ..)
    have h := hi i (Finset.mem_insert_self ..)
    rcases (show b i = 1 ∨ b i = 2 ∨ b i = 3 by omega) with e|e|e
    · exact ⟨x,y,by rw [e]; omega⟩
    · exact ⟨x+1,y,by rw [e]; omega⟩
    · exact ⟨x,y+1,by rw [e]; omega⟩

/-- With at most five facets through each vertex, a family with too many
contacts for the moment bound fits on five vertices. -/
theorem sparse_contacts {n p} (F : Finset (Tri n)) (w : (F.card,p) ∈ contactLimits)
    (stars : ∀ v, (through F v).card ≤ 5) (wide : 5 < (F.biUnion Subtype.val).card) :
    twiceRidgePairs F ≤ p := by
  classical
  have ne : F.Nonempty := by
    by_contra! empty
    simp [empty] at wide
  obtain ⟨R,hR,top⟩ := Finset.exists_max_image F (fun u => (neighbors F u).card) ne
  let N := neighbors F R
  let T := F.erase R \ N
  let d := N.card
  have ds := Finset.sum_le_sum top
  rw [adjacency_sum,Finset.sum_const,nsmul_eq_mul] at ds
  change twiceRidgePairs F ≤ F.card*d at ds
  by_cases cheap : F.card*d ≤ p
  · exact ds.trans cheap
  have rnot : R ∉ N := by simp [N,neighbors]
  have nsub : N ⊆ F.erase R := fun u hu => Finset.mem_erase.mpr
    ⟨fun eq => rnot (eq ▸ hu),(Finset.mem_filter.mp hu).1⟩
  have size : 1+d+T.card=F.card := by
    have pos := Finset.card_pos.mpr ne
    have le := Finset.card_le_card nsub
    simp only [T,Finset.card_sdiff_of_subset nsub,Finset.card_erase_of_mem hR,d] at *
    omega
  let C := {R} ∪ N
  have split : C ∪ T = F := by
    ext u
    simp only [C,T,Finset.mem_union,Finset.mem_singleton,Finset.mem_sdiff,Finset.mem_erase]
    have impl : u ∈ N → u ∈ F := fun h => (Finset.mem_filter.mp h).1
    by_cases eq : u = R <;> grind
  have dis : Disjoint C T := by
    apply Finset.disjoint_left.mpr
    intro u hu ht
    obtain ⟨er,no⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_union.mp hu with h|h
    · exact (Finset.mem_erase.mp er).1 (Finset.mem_singleton.mp h)
    · exact no h
  have sn : Disjoint ({R} : Finset _) N := Finset.disjoint_singleton_left.mpr rnot
  have cross (t) (ht : t ∈ T) : (R.val ∩ t.val).card ≤ 1 := by
    obtain ⟨er,no⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨neq,mem⟩ := Finset.mem_erase.mp er
    have nc : (R.val \ t.val).card ≠ 1 := fun e => no (Finset.mem_filter.mpr ⟨mem,e⟩)
    have nz : (R.val \ t.val).card ≠ 0 := by
      intro zero
      have sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp zero)
      exact neq (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [R.property,t.property])).symm)
    have e := Finset.card_sdiff_add_card_inter R.val t.val
    rw [R.property] at e
    omega
  have cn : contacts {R} N = d := by
    simp only [contacts,Finset.sum_singleton]
    congr 1
    exact Finset.filter_true_of_mem (fun t ht => (Finset.mem_filter.mp ht).2)
  have rt : contacts {R} T = 0 := by
    simp only [contacts,Finset.sum_singleton,neighbors,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro t ht eq
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ht).1).2,eq⟩)
  have ct : twiceRidgePairs F = 2*d + contacts N N + 2*contacts T N + contacts T T := by
    rw [← adjacency_sum]
    change contacts F F = _
    rw [← split,contacts_self_split dis,show C = {R} ∪ N from rfl,contacts_self_split sn,
      contacts_sym N {R},cn,contacts_sym T _,contacts_union sn,rt,contacts_sym N T]
    simp [contacts,neighbors]
  obtain ⟨a,b,ha,hb⟩ := neighbor_coordinates N R (fun u hu => (Finset.mem_filter.mp hu).2)
  let U := Finset.univ.image b
  let row (v : Fin n) := (Finset.univ.filter fun i => a i = v).card
  let col (v : Fin n) := (Finset.univ.filter fun i => b i = v).card
  have fan := fan_contacts N R a b ha hb
  change contacts N N ≤ (∑ i ∈ R.val, row i*(row i-1)) + ∑ j ∈ U, col j*(col j-1) at fan
  have sumR : ∑ i ∈ R.val, row i = d := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := a)
      (fun i _ => (Finset.mem_sdiff.mp ((ha i) ▸ Finset.mem_singleton_self _)).1 :
        ∀ i ∈ Finset.univ, a i ∈ R.val)]
    simp [d]
  have sumC : ∑ j ∈ U, col j = d := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := b)
      (fun i _ => Finset.mem_image_of_mem b (Finset.mem_univ i) : ∀ i ∈ Finset.univ, b i ∈ U)]
    simp [d]
  obtain ⟨g₂,g₃,cmass,types,ce⟩ := column_counts U col (fun j hj => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.card_pos.mpr ⟨i, by simp⟩) (fun j _ => fan_column_bound R N a b ha hb j)
  rw [sumC] at cmass
  have thr (v) (hv : v ∈ R.val) : (through N v).card + row v = d := by
    have iffA (u : N) : a u = v ↔ v ∉ u.val.val := by
      have h := Finset.ext_iff.mp (ha u) v
      simpa [hv,eq_comm,iff_comm] using h
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset N))
      (fun u => v ∈ u.val.val)
    simp only [row,iffA]
    convert h using 1
    · congr 1
      change (N.filter _).card = (N.attach.filter (fun u => v ∈ u.val.val)).card
      rw [Finset.filter_attach (fun t : Tri n => v ∈ t.val) N,Finset.card_map,Finset.card_attach]
    · simp [d]
  have load (v) (hv : v ∈ R.val) : 1+(through N v).card ≤ (through F v).card := by
    have sub : insert R (through N v) ⊆ through F v := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|h
      · exact Finset.mem_filter.mpr ⟨hR,hv⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
          (Finset.mem_filter.mp h).2⟩
    have bd := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (show R ∉ through N v from fun h => rnot (Finset.mem_filter.mp h).1)] at bd
    omega
  obtain ⟨x,y,z,xy,xz,yz,roots⟩ := Finset.card_eq_three.mp R.property
  have hx : x ∈ R.val := roots ▸ (by simp)
  have hy : y ∈ R.val := roots ▸ (by simp)
  have hz : z ∈ R.val := roots ▸ (by simp)
  simp [roots,xy,xz,yz] at sumR fan
  let A (v : Fin n) := exteriorAllowance d (row v)
  let q := max (A x) (max (A y) (A z))
  have per (t) (ht : t ∈ T) : (neighbors N t).card ≤ q ∧
      (¬t.val ⊆ fanVertices R b → (neighbors N t).card ≤ 2) := by
    rcases exterior_contacts R N a b ha hb t (cross t ht) with zero|⟨v,vr,vt,le,fresh⟩
    · simp [zero]
    refine ⟨?_,fresh⟩
    have extmem : t ∈ through F v := Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ht).1).2,vt⟩
    have cover : insert R (through N v) ⊆ (through F v).erase t := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|h
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ht).1).1.symm,
          Finset.mem_filter.mpr ⟨hR,vr⟩⟩
      · exact Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_sdiff.mp ht).2 (eq ▸ (Finset.mem_filter.mp h).1),
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
            (Finset.mem_filter.mp h).2⟩⟩
    have cnt := Finset.card_le_card cover
    rw [Finset.card_erase_of_mem extmem,Finset.card_insert_of_notMem
      (show R ∉ through N v from fun h => rnot (Finset.mem_filter.mp h).1)] at cnt
    have eq : d-row v = (through N v).card := by have := thr v vr; omega
    have av : A v = (through N v).card := by
      simp only [A,exteriorAllowance,eq,if_pos (show (through N v).card ≤ 3 by have := stars v; omega)]
    rw [← av] at le
    simp only [roots,Finset.mem_insert,Finset.mem_singleton] at vr
    rcases vr with rfl|rfl|rfl <;> exact le.trans (by dsimp [q]; omega)
  have fresh (hu : U.card ≤ 2) : ∃ t ∈ T, ¬t.val ⊆ fanVertices R b := by
    by_contra! cover
    have sub : F.biUnion Subtype.val ⊆ fanVertices R b := by
      intro v hv
      obtain ⟨t,ht,mem⟩ := Finset.mem_biUnion.mp hv
      rw [← split] at ht
      rcases Finset.mem_union.mp ht with hc|he
      · rcases Finset.mem_union.mp hc with hr|hn
        · exact Finset.mem_union_left _ (Finset.mem_singleton.mp hr ▸ mem)
        · exact fan_covers R N b hb ⟨t,hn⟩ mem
      · exact cover t he mem
    have bd := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    change (F.biUnion Subtype.val).card ≤ R.val.card+U.card at bd
    rw [R.property] at bd
    omega
  have extBd : contacts T N ≤ if U.card ≤ 2 then (T.card-1)*q+min q 2 else T.card*q := by
    unfold contacts
    split_ifs with hu
    · obtain ⟨t,ht,off⟩ := fresh hu
      rw [← Finset.sum_erase_add _ _ ht]
      apply Nat.add_le_add _ (le_min (per t ht).1 ((per t ht).2 off))
      have h := Finset.sum_le_sum (s := T.erase t) (fun i hi => (per i (Finset.mem_erase.mp hi).2).1)
      simpa [Finset.card_erase_of_mem ht] using h
    · simpa using Finset.sum_le_sum (fun i hi => (per i hi).1)
  have rowBound (v) (h : v ∈ R.val) : d ≤ row v+4 := by
    have := thr v h
    have := load v h
    have := stars v
    omega
  have table := fan_arithmetic w (by omega) size (by omega : row x+row y+row z=d)
    (rowBound x hx) (rowBound y hy) (rowBound z hz) cmass types (fun u => by
      obtain ⟨t,ht,_⟩ := fresh u; exact Finset.card_pos.mpr ⟨t,ht⟩)
  change 2*d+row x*(row x-1)+row y*(row y-1)+row z*(row z-1)+2*g₂+6*g₃+
    2*(if U.card ≤ 2 then (T.card-1)*q+min q 2 else T.card*q)+T.card*(T.card-1) ≤ p at table
  have res := contacts_self_le T
  omega

end LewLab11
